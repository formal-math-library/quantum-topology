import Canon.Bridge.Proofs.DrinfeldCategory.Integration
import Canon.Bridge.Proofs.FockRosly.HomLift
import Canon.Bridge.Proofs.FockRosly.LieExtension
import Canon.FockRosly.ClassicalLimit
import Canon.Lemmas.LinearAlgebraicGroup.ClosedSubgroup
import Canon.Lemmas.LinearAlgebraicGroup.Differential

/-!
# Classical limits of weight representations

For a connected reductive group matched with the data of the quantum group, every weight
representation with weights in the character lattice has a classical limit, and the
homomorphisms of classical limits lift to morphisms.

## Main results

* `Bridge.FockRosly.exists_classicalAction`: the action of the Lie algebra of the group.
* `Bridge.FockRosly.exists_isClassicalLimit`: classical limits exist.
* `Bridge.FockRosly.exists_hom_of_intertwining`: homomorphisms of classical limits lift.
-/

noncomputable section

open PowerSeries CategoryTheory LinearAlgebraicGroup
open CartanMatrix (Generators)

open scoped Matrix.Norms.L2Operator

namespace Bridge.FockRosly

open QuantumGroup (HadicWeightRep IsCartanForm)
open QuantumGroup.HadicWeightRep (weightSpace mem_weightSpace)
open Canon.SerreAlgebra (genE genF genH)
open Canon.FormalQuantumGroup

attribute [local instance] Canon.WeightRepresentation.endAlgebra
  Canon.WeightRepresentation.endAlgebra_isScalarTower
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The reduction modulo `ħ` of an action of a Lie algebra on a finite free module. -/
theorem exists_reduction {L : Type*} [LieRing L] [LieAlgebra ℂ L] {P : Type} [AddCommGroup P]
    [Module ℂ⟦X⟧ P] [Module.Free ℂ⟦X⟧ P] [Module.Finite ℂ⟦X⟧ P]
    (σ : L →ₗ⁅ℂ⁆ Module.End ℂ⟦X⟧ P) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (π : P →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V) (σ₀ : L →ₗ⁅ℂ⁆ Module.End ℂ V),
      Module.Finite ℂ V ∧ Function.Surjective π ∧
        (∀ w, π w = 0 → ∃ w', w = (PowerSeries.X : ℂ⟦X⟧) • w') ∧
        ∀ a p, σ₀ a (π p) = π (σ a p) := by
  set S : Submodule ℂ⟦X⟧ P :=
    LinearMap.range (LinearMap.lsmul ℂ⟦X⟧ P (PowerSeries.X : ℂ⟦X⟧)) with hS
  let _ : Module ℂ (P ⧸ S) := Module.compHom (P ⧸ S) (C (R := ℂ))
  have : IsScalarTower ℂ ℂ⟦X⟧ (P ⧸ S) :=
    ⟨fun r p v => by rw [PowerSeries.smul_eq_C_mul, mul_smul]; rfl⟩
  have : Module.Finite ℂ (P ⧸ S) := finite_quotient_X hS
  have hstab : ∀ a, S ≤ S.comap (σ a) := by
    rintro a _ ⟨p, rfl⟩
    exact ⟨σ a p, by simp⟩
  have hC : ∀ (r : ℂ) (p : P), S.mkQ (C r • p) = r • S.mkQ p := fun r p =>
    (map_smul S.mkQ (C r) p).trans rfl
  let σ₀ : L →ₗ⁅ℂ⁆ Module.End ℂ (P ⧸ S) :=
    { toFun := fun a => (S.mapQ S (σ a) (hstab a)).restrictScalars ℂ
      map_add' := fun a b => LinearMap.ext fun z => by
        obtain ⟨p, rfl⟩ := S.mkQ_surjective z
        simp [map_add]
      map_smul' := fun r a => LinearMap.ext fun z => by
        obtain ⟨p, rfl⟩ := S.mkQ_surjective z
        simp only [LinearMap.coe_restrictScalars, Submodule.mkQ_apply, Submodule.mapQ_apply,
          map_smul, Canon.WeightRepresentation.endAlgebra_smul, LinearMap.smul_apply,
          RingHom.id_apply]
        exact hC r _
      map_lie' := fun {a b} => LinearMap.ext fun z => by
        obtain ⟨p, rfl⟩ := S.mkQ_surjective z
        simp [LieRing.of_associative_ring_bracket, LieHom.map_lie] }
  let π : P →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] P ⧸ S :=
    { toFun := S.mkQ
      map_add' := map_add S.mkQ
      map_smul' := fun s v => by
        rw [← hC, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
          ← sub_smul s (C (constantCoeff s)) v]
        obtain ⟨t, ht⟩ := PowerSeries.X_dvd_iff.2
          (show constantCoeff (s - C (constantCoeff s)) = 0 by simp)
        exact ⟨t • v, (smul_smul (PowerSeries.X : ℂ⟦X⟧) t v).trans (congrArg (· • v) ht.symm)⟩ }
  exact ⟨P ⧸ S, inferInstance, inferInstance, π, σ₀, inferInstance, S.mkQ_surjective,
    fun w hw => (((Submodule.Quotient.mk_eq_zero S).1 hw).imp fun _ h => h.symm),
    fun a p => rfl⟩

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {ι : Type} [DecidableEq ι] [Fintype ι]
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T))}
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)} [IsCartanForm B α]
  [Fact (∀ i, α i ∈ characterLattice G T)]
  {D : Canon.CartanDatum ι} {R : Canon.RootDatum D (characterLattice G T)}
  {B₀ : characterLattice G T →ₗ[ℤ] characterLattice G T →ₗ[ℤ] ℂ}
  {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
  (h : Bridge.FormalRep.IsGroupMatch G T κ R B₀ (characterLattice G T).subtype Ψ)
  (hroot : ∀ i, (R.root i : Module.Dual ℂ (lieSubalgebra G T)) = α i)
  (hB : ∀ i (μ : characterLattice G T),
    2 * B (α i) μ.1 = B (α i) (α i) * (R.coroot i μ : ℂ))

include hroot hB in
omit [IsCartanForm B α] [Fact (∀ i, α i ∈ characterLattice G T)] [Fintype ι] [DecidableEq ι] in
/-- The Cartan numbers of the datum are those of the form. -/
theorem two_mul_form_root (i j : ι) :
    2 * B (α i) (α j) = B (α i) (α i) * (D.a i j : ℂ) := by
  rw [← hroot j, hB i (R.root j), R.coroot_root]

include h hB in
omit [Fact (∀ i, α i ∈ characterLattice G T)] [Fintype ι] in
/-- The coroot of the form is the image of the coroot of Serre's Lie algebra. -/
theorem coroot_eq_map_genH (i : ι) :
    coroot B α i = (⟨_, h.genH_mem i⟩ : lieSubalgebra G T) := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => ?_)
  have hl : l ∈ Submodule.span ℂ (Set.range (characterLattice G T).subtype) := by
    rw [h.span_range]; trivial
  induction hl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, rfl⟩ := hx
    rw [map_sub, sub_eq_zero]
    refine Eq.trans ?_ (h.apply_genH i μ).symm
    have e := hB i μ
    rw [form_root_eq B α i] at e
    have hd := IsCartanForm.root_self_ne_zero (B := B) (α := α) i
    exact mul_left_cancel₀ hd (by
      simp only [AddSubgroup.coe_subtype]
      linear_combination e)
  | zero => rfl
  | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]

variable (τ : EnvelopingTrivialisation D (scaling B α))

include h hroot hB in
/-- **The Lie algebra of the group acts on a weight representation**: Serre's Lie algebra through
the isomorphism and the torus by the weights. -/
theorem exists_classicalAction (M : HadicWeightRep (characterLattice G T) B α) :
    ∃ σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ⟦X⟧ M.M,
      (∀ a, σ (Ψ a) = restoredAction (two_mul_form_root hroot hB) τ M
        (UniversalEnvelopingAlgebra.ι ℂ a)) ∧
      ∀ x : lieSubalgebra G T, σ (x : lieAlgebra G) = M.H x := by
  set hA := two_mul_form_root hroot hB
  have hD := h.reductive.finiteType
  let θ : lieSubalgebra G T →ₗ[ℂ] Module.End ℂ⟦X⟧ M.M :=
    { toFun := M.H
      map_add' := map_add M.H
      map_smul' := fun c x => by
        rw [map_smulₛₗ, RingHom.id_apply, Canon.WeightRepresentation.endAlgebra_smul] }
  refine exists_lieHom_extension h
    ((restoredAction hA τ M).toLieHom.comp (UniversalEnvelopingAlgebra.ι ℂ)) θ ?_ ?_ ?_ ?_
  · intro x y
    refine QuantumGroup.HadicWeightRep.ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_
    change M.H x (M.H y v) - M.H y (M.H x v) = 0
    simp only [mem_weightSpace.1 hv _, map_smul, smul_smul, mul_comm, sub_self]
  · intro i
    change M.H _ = restoredAction hA τ M
      (UniversalEnvelopingAlgebra.ι ℂ (Classical.serreGen D ℂ (Generators.H i)))
    rw [restoredAction_H, coroot_eq_map_genH h hB]
  · intro x i
    have e := lie_H_restoredAction hA τ M hD (Finsupp.single i 1)
      (y := UniversalEnvelopingAlgebra.ι ℂ (Classical.serreGen D ℂ (Generators.E i)))
      (fun j => by
        rw [Finsupp.linearCombination_single, one_smul]
        exact lie_coroot_restoredAction_E hA τ M j i) x
    rw [Finsupp.linearCombination_single, one_smul] at e
    refine e.trans ?_
    rw [← Canon.WeightRepresentation.endAlgebra_smul, AddSubgroup.coe_subtype, hroot]
    rfl
  · intro x i
    have e := lie_H_restoredAction hA τ M hD (Finsupp.single i (-1))
      (y := UniversalEnvelopingAlgebra.ι ℂ (Classical.serreGen D ℂ (Generators.F i)))
      (fun j => by
        rw [Finsupp.linearCombination_single, LinearMap.smul_apply, neg_one_smul, map_neg,
          neg_smul]
        exact lie_coroot_restoredAction_F hA τ M j i) x
    rw [Finsupp.linearCombination_single, LinearMap.smul_apply, neg_one_smul, map_neg,
      neg_smul] at e
    refine e.trans (congrArg Neg.neg ?_)
    refine (Canon.WeightRepresentation.endAlgebra_smul _ _).symm.trans ?_
    exact congrArg (· • restoredAction hA τ M
      (UniversalEnvelopingAlgebra.ι ℂ (Classical.serreGen D ℂ (Generators.F i))))
      (LinearMap.congr_fun (hroot i) x).symm

variable {e f : ι → lieAlgebra G}
  (hgen : ∀ i, Ψ (genE ℂ (Matrix.of D.a) i) = e i ∧ Ψ (genF ℂ (Matrix.of D.a) i) = f i)

include h hB hgen in
omit [Fact (∀ i, α i ∈ characterLattice G T)] in
/-- The data of a form matched with Serre's generators are those of a quantum group of the group. -/
theorem isGroupData (hG : IsReductive G)
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) (hT : IsMaximalTorus G T)
    (hef : (lieSubalgebra G T).IsChevalleyGenerators α e f) :
    QuantumGroup.HadicWeightRep.IsGroupData G T B α e f := by
  refine ⟨hG, hconn, hT, hef, fun i x hx l => ?_⟩
  obtain rfl : x = ⟨_, h.genH_mem i⟩ := Subtype.ext (by
    rw [hx, ← (hgen i).1, ← (hgen i).2, ← LieHom.map_lie,
      (Canon.SerreAlgebra.isSerreFamily_gen (k := ℂ) (A := Matrix.of D.a)).lie_E_F_self i])
  rw [← coroot_eq_map_genH h hB, form_root_eq B α i]
  ring

include h hroot hB hgen in
/-- **Classical limits exist.** -/
theorem exists_isClassicalLimit (hG : IsReductive G)
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) (hT : IsMaximalTorus G T)
    (hef : (lieSubalgebra G T).IsChevalleyGenerators α e f)
    (M : HadicWeightRep (characterLattice G T) B α) :
    ∃ (W₀ : Type) (_ : AddCommGroup W₀) (_ : Module ℂ W₀) (ρ : Representation ℂ G W₀)
      (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W₀),
      Module.Finite ℂ W₀ ∧ M.IsClassicalLimit G T e f ρ π := by
  set hA := two_mul_form_root hroot hB
  obtain ⟨τ, hτ⟩ := exists_trivialisation hA h.reductive.finiteType
  obtain ⟨σ, hσΨ, hσT⟩ := exists_classicalAction h hroot hB τ M
  obtain ⟨V, _, _, π, σ₀, hfin, hsurj, hker, hσ₀⟩ := exists_reduction σ
  have hC : ∀ (r : ℂ) (p : M.M), π (C r • p) = r • π p := fun r p => by
    rw [map_smulₛₗ, constantCoeff_C]
  have hX : ∀ p, π ((PowerSeries.X : ℂ⟦X⟧) • p) = 0 := fun p => by
    rw [map_smulₛₗ, constantCoeff_X, zero_smul]
  have hdiag : Bridge.FormalRep.IsWeightDiagonal (characterLattice G T).subtype σ₀ := by
    refine eq_top_iff.2 fun z hz => ?_
    clear hz
    obtain ⟨p, rfl⟩ := hsurj z
    have hp : p ∈ ⨆ l, weightSpace M.H l := M.iSup_weightSpace ▸ Submodule.mem_top
    induction hp using Submodule.iSup_induction' with
    | mem l v hv =>
      rcases eq_or_ne v 0 with rfl | hv0
      · rw [map_zero]; exact zero_mem _
      refine Submodule.mem_iSup_of_mem
        ⟨l, M.mem_of_weightSpace_ne_bot l fun hb => hv0 ((Submodule.eq_bot_iff _).1 hb v hv)⟩
        (Bridge.FormalRep.mem_weightEigen.2 fun x => ?_)
      exact (hσ₀ _ v).trans ((congrArg π ((LinearMap.congr_fun (hσT x) v).trans
        (mem_weightSpace.1 hv x))).trans (hC (l x) v))
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  obtain ⟨ρ, hρ, hd⟩ :=
    Bridge.FormalRep.exists_isDifferential_of_isWeightDiagonal hG hconn hT σ₀ hdiag
  refine ⟨V, inferInstance, inferInstance, ρ, π, hfin, isGroupData h hB hgen hG hconn hT hef,
      hsurj, hker, hρ, σ₀,
      hd,
      fun x w => ?_,
    fun i w => ?_, fun i w => ?_⟩
  · rw [hσ₀, hσT]
  · obtain ⟨u, hu⟩ := exists_E_eq_restoredAction hA τ hτ M i w
    rw [hσ₀, ← (hgen i).1, hσΨ, hu, map_add, hX, add_zero]
    rfl
  · obtain ⟨u, hu⟩ := exists_F_eq_restoredAction hA τ hτ M i w
    rw [hσ₀, ← (hgen i).2, hσΨ, hu, map_add, hX, add_zero]
    rfl

include h hroot hB in
/-- **Homomorphisms of classical limits lift to morphisms.** -/
theorem exists_hom_of_intertwining (hG : IsReductive G)
    {M N : HadicWeightRep (characterLattice G T) B α} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {ρ' : Representation ℂ G W}
    {π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V} {π' : N.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W}
    (hπ : M.IsClassicalLimit G T e f ρ π) (hπ' : N.IsClassicalLimit G T e f ρ' π')
    (f₀ : V →ₗ[ℂ] W) (hf₀ : ∀ g, f₀ ∘ₗ ρ g = ρ' g ∘ₗ f₀) :
    ∃ g : M ⟶ N, ∀ v, π' (g.hom v) = f₀ (π v) := by
  obtain ⟨-, -, -, -, r, hr, hrH, hrE, hrF⟩ := hπ
  obtain ⟨-, hsurj, hker, -, r', hr', hr'H, hr'E, hr'F⟩ := hπ'
  have hrr : ∀ A v, f₀ (r A v) = r' A (f₀ v) := fun A v => by
    obtain ⟨γ, hγ⟩ := exists_oneParameter_of_isClosed_zariski hG.1 A
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
    have h₁ := hr A γ hγ v (φ ∘ₗ f₀)
    have h₂ := hr' A γ hγ (f₀ v) φ
    have he : (fun t : ℝ => (φ ∘ₗ f₀) (ρ (γ t) v)) = fun t : ℝ => φ (ρ' (γ t) (f₀ v)) :=
      funext fun t => congrArg φ (LinearMap.congr_fun (hf₀ (γ t)) v)
    rw [he] at h₁
    rw [map_sub, sub_eq_zero]
    exact h₁.unique h₂
  let b := Module.Free.chooseBasis ℂ⟦X⟧ M.M
  choose w hw using fun i => hsurj (f₀ (π (b i)))
  let F := b.constr ℂ⟦X⟧ w
  have hF : ∀ v, π' (F v) = f₀ (π v) := fun v => by
    conv_rhs => rw [← b.sum_repr v]
    rw [Module.Basis.constr_apply_fintype, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ, map_smulₛₗ, map_smul, hw, Module.Basis.equivFun_apply]
  have hdiv : ∀ u u', π' u = π' u' → ∃ z, u = u' + (PowerSeries.X : ℂ⟦X⟧) • z := fun u u' huu => by
    obtain ⟨z, hz⟩ := hker (u - u') (by rw [map_sub, huu, sub_self])
    exact ⟨z, by rw [← hz, add_sub_cancel]⟩
  set hA := two_mul_form_root hroot hB
  obtain ⟨τ, hτ⟩ := exists_trivialisation hA h.reductive.finiteType
  obtain ⟨g, hg⟩ := exists_hom_lift hA h.reductive.finiteType τ hτ M N F
    (fun x v => hdiv _ _ (by rw [hF, hrH, hrr, hr'H, hF]))
    (fun i v => hdiv _ _ (by rw [hF, hrE, hrr, hr'E, hF]))
    (fun i v => hdiv _ _ (by rw [hF, hrF, hrr, hr'F, hF]))
  refine ⟨g, fun v => ?_⟩
  obtain ⟨z, hz⟩ := hg v
  rw [hz, map_add, map_smulₛₗ, constantCoeff_X, zero_smul, add_zero, hF]

end Bridge.FockRosly

end
