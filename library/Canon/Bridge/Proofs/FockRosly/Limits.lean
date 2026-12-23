import Canon.Bridge.Proofs.FockRosly.Deform
import Canon.Lemmas.LinearAlgebraicGroup.CompleteReducibility
import Canon.Lemmas.LinearAlgebraicGroup.Integrable
import Canon.QuantumGroup.HadicWeightRepBraiding

/-!
# The functorial properties of classical limits

For a connected group a linear map of classical limits that is compatible with the reductions of
the generators is one of representations of the group. So the limits are functorial, the limit
of a tensor product is the tensor product of the limits, that of the unit is trivial, and a
subspace of a limit stable under the generators is stable under the group.

## Main results

* `Bridge.FockRosly.exists_limitAction`: the differential as a homomorphism of Lie algebras.
* `Bridge.FockRosly.classicalLimit_hom_equivariant`, `classicalLimit_tensor_equivariant`,
  `classicalLimit_unit_equivariant`: the limits of morphisms, tensor products and the unit.
* `Bridge.FockRosly.classicalLimit_invariant`: stable subspaces.
* `Bridge.FockRosly.exists_projection`, `exists_sum`: projections and sums.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory LinearAlgebraicGroup
open scoped TensorProduct Matrix.Norms.L2Operator Topology

namespace Bridge.FockRosly

open QuantumGroup (HadicWeightRep IsCartanForm)
open QuantumGroup.HadicWeightRep (weightSpace mem_weightSpace ext_of_iSup_weightSpace)
open Canon.SerreAlgebra (genE genF)

attribute [local instance 100] LieRing.ofAssociativeRing

section Descent

variable {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {π : M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V}

/-- A reduction is universal. -/
theorem exists_descend (hs : Function.Surjective π)
    (hk : ∀ w, π w = 0 → ∃ w', w = (PowerSeries.X : ℂ⟦X⟧) • w')
    (F : M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W) : ∃ f₀ : V →ₗ[ℂ] W, ∀ v, f₀ (π v) = F v := by
  choose s hsπ using hs
  have hwd : ∀ u u', π u = π u' → F u = F u' := fun u u' e => by
    obtain ⟨z, hz⟩ := hk (u - u') (by rw [map_sub, e, sub_self])
    rw [← sub_eq_zero, ← map_sub, hz, map_smulₛₗ, constantCoeff_X, zero_smul]
  refine ⟨{ toFun := fun x => F (s x)
            map_add' := fun x y => by
              rw [← map_add]
              exact hwd _ _ (by rw [map_add, hsπ, hsπ, hsπ])
            map_smul' := fun c x => by
              refine (hwd (s (c • x)) (C c • s x) ?_).trans ?_
              · rw [map_smulₛₗ, constantCoeff_C, hsπ, hsπ]
              · rw [map_smulₛₗ, constantCoeff_C, RingHom.id_apply] },
    fun v => hwd _ _ (hsπ _)⟩

/-- The reduction of a finite module is finite-dimensional. -/
theorem finite_of_surjective [Module.Finite ℂ⟦X⟧ M] (hs : Function.Surjective π) :
    Module.Finite ℂ V := by
  obtain ⟨m, s, hm⟩ := Module.Finite.exists_fin (R := ℂ⟦X⟧) (M := M)
  refine ⟨Submodule.fg_def.2 ⟨Set.range (π ∘ s), Set.finite_range _, eq_top_iff.2 fun x _ => ?_⟩⟩
  obtain ⟨v, rfl⟩ := hs x
  have hv : v ∈ Submodule.span ℂ⟦X⟧ (Set.range s) := hm ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)
  | smul r a _ ha => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ (ha trivial)

end Descent

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {ι : Type} [DecidableEq ι]
  [Fintype ι]
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T))}
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)} [IsCartanForm B α]
  [Fact (∀ i, α i ∈ characterLattice G T)]
  {D : Canon.CartanDatum ι} {R : Canon.RootDatum D (characterLattice G T)}
  {B₀ : characterLattice G T →ₗ[ℤ] characterLattice G T →ₗ[ℤ] ℂ}
  {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
  (h : Bridge.FormalRep.IsGroupMatch G T κ R B₀ (characterLattice G T).subtype Ψ)
  {e f : ι → lieAlgebra G}
  (hgen : ∀ i, Ψ (genE ℂ (Matrix.of D.a) i) = e i ∧ Ψ (genF ℂ (Matrix.of D.a) i) = f i)

include h hgen in
omit [IsCartanForm B α] [Fact (∀ i, α i ∈ characterLattice G T)] [Fintype ι] in
/-- The torus and the generators generate the Lie algebra. -/
theorem mem_of_generators_mem (K : LieSubalgebra ℂ (lieAlgebra G))
    (hT : ∀ x : lieSubalgebra G T, (x : lieAlgebra G) ∈ K) (hE : ∀ i, e i ∈ K) (hF : ∀ i, f i ∈ K)
    (A : lieAlgebra G) : A ∈ K := by
  obtain ⟨a, x, rfl⟩ := h.exists_add A
  have ha : a ∈ K.comap Ψ := Canon.SerreAlgebra.eq_top_of_genE_genF_mem (Matrix.of D.a) _
    (fun i => show Ψ _ ∈ K by rw [(hgen i).1]; exact hE i)
    (fun i => show Ψ _ ∈ K by rw [(hgen i).2]; exact hF i) a
  exact add_mem ha (hT x)

include h hgen in
omit [IsCartanForm B α] [Fact (∀ i, α i ∈ characterLattice G T)] [Fintype ι] in
/-- A linear map that intertwines the torus and the generators intertwines the actions. -/
theorem intertwines_of_generators {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] (σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σ' : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V') (φ : V →ₗ[ℂ] V')
    (hT : ∀ x : lieSubalgebra G T, φ ∘ₗ σ (x : lieAlgebra G) = σ' (x : lieAlgebra G) ∘ₗ φ)
    (hE : ∀ i, φ ∘ₗ σ (e i) = σ' (e i) ∘ₗ φ) (hF : ∀ i, φ ∘ₗ σ (f i) = σ' (f i) ∘ₗ φ)
    (A : lieAlgebra G) : φ ∘ₗ σ A = σ' A ∘ₗ φ :=
  mem_of_generators_mem h hgen
    { carrier := {A | φ ∘ₗ σ A = σ' A ∘ₗ φ}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, LinearMap.comp_add, LinearMap.add_comp] at ha hb ⊢
        rw [ha, hb]
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq, map_smul, LinearMap.comp_smul, LinearMap.smul_comp] at ha ⊢
        rw [ha]
      lie_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, LieHom.map_lie, LieRing.of_associative_ring_bracket,
          LinearMap.comp_sub, LinearMap.sub_comp, Module.End.mul_eq_comp] at ha hb ⊢
        rw [← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, ← LinearMap.comp_assoc,
          ← LinearMap.comp_assoc, hb, LinearMap.comp_assoc (σ a) φ (σ' b), ha,
          ← LinearMap.comp_assoc] }
    hT hE hF A

section Action

variable {W : HadicWeightRep (characterLattice G T) B α} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V}

/-- The differential of a classical limit as a homomorphism of Lie algebras. -/
theorem exists_limitAction (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))
    (hπ : W.IsClassicalLimit G T e f ρ π) :
    Module.Finite ℂ V ∧ ∃ σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V, IsDifferential G ρ σ ∧
      (∀ (x : lieSubalgebra G T) (w : W.M), π (W.H x w) = σ (x : lieAlgebra G) (π w)) ∧
      (∀ i (w : W.M), π (W.E i w) = σ (e i) (π w)) ∧
      ∀ i (w : W.M), π (W.F i w) = σ (f i) (π w) := by
  obtain ⟨-, hs, -, hρ, r, hr, hH, hE, hF⟩ := hπ
  have := finite_of_surjective hs
  refine ⟨inferInstance, ?_⟩
  obtain ⟨σ, hσ⟩ := hρ.exists_lieHom_isDifferential hG
  obtain rfl := hr.eq_of_isClosed_zariski hG hσ
  exact ⟨σ, hσ, hH, hE, hF⟩

omit [Fintype ι] in
/-- The operators `K` are the identity modulo `ħ`. -/
theorem map_K (μ : Module.Dual ℂ (lieSubalgebra G T)) (w : W.M) : π (W.K μ w) = π w := by
  have hw : w ∈ ⨆ l, weightSpace W.H l := W.iSup_weightSpace ▸ Submodule.mem_top
  induction hw using Submodule.iSup_induction' with
  | mem l v hv =>
    rw [W.K_apply μ l v hv, map_smulₛₗ]
    have : constantCoeff (QuantumGroup.hadicPow (QuantumGroup.HadicWeightRep.pairing B l μ) :
        ℂ⟦X⟧) = 1 := QuantumGroup.constantCoeff_coe_hadicPow _
    rw [this, one_smul]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]

end Action

variable (hG : IsReductive G)
  (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
  {W W' W'' : HadicWeightRep (characterLattice G T) B α}
  {V V' V'' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V''] [Module ℂ V'']
  {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'} {ρ'' : Representation ℂ G V''}
  {π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V} {π' : W'.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V'}
  (hπ : W.IsClassicalLimit G T e f ρ π) (hπ' : W'.IsClassicalLimit G T e f ρ' π')

include hG hconn in
omit [IsCartanForm B α] [Fact (∀ i, α i ∈ characterLattice G T)] in
/-- For a connected group a map of differentials is one of representations. -/
theorem map_representation_of_differential [Module.Finite ℂ V] [Module.Finite ℂ V']
    (hR : IsRational G ρ) (hR' : IsRational G ρ') {σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V}
    {σ' : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V'} (hd : IsDifferential G ρ σ)
    (hd' : IsDifferential G ρ' σ') (φ : V →ₗ[ℂ] V') (hφ : ∀ A, φ ∘ₗ σ A = σ' A ∘ₗ φ) (g : G)
    (v : V) : φ (ρ g v) = ρ' g (φ v) := by
  let P : Representation ℂ G (V × V') :=
    { toFun := fun g => (ρ g).prodMap (ρ' g)
      map_one' := LinearMap.ext fun v => by simp
      map_mul' := fun g h => LinearMap.ext fun v => by simp }
  have hP : IsRational G P := fun v ψ => by
    obtain ⟨a, ha, ha'⟩ := hR v.1 (ψ ∘ₗ LinearMap.inl ℂ V V')
    obtain ⟨b, hb, hb'⟩ := hR' v.2 (ψ ∘ₗ LinearMap.inr ℂ V V')
    refine ⟨a + b, add_mem ha hb, fun g => ?_⟩
    rw [Pi.add_apply, ← ha', ← hb']
    simp [P, ← map_add]
  have hPd : IsDifferential G P (prodHom σ σ') := fun A γ hγ v ψ => by
    have h := (hd A γ hγ v.1 (ψ ∘ₗ LinearMap.inl ℂ V V')).add
      (hd' A γ hγ v.2 (ψ ∘ₗ LinearMap.inr ℂ V V'))
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, ← map_add,
      Prod.mk_add_mk, add_zero, zero_add] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [P, ← map_add])
  have hst : IsStable (prodHom σ σ') (LinearMap.ker (φ.comp (LinearMap.fst ℂ V V') -
      LinearMap.snd ℂ V V')) := fun A x hx => by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, prodHom_apply, sub_eq_zero] at hx ⊢
    rw [← hx]
    exact LinearMap.congr_fun (hφ A) x.1
  have := hst.le_comap_of_isConnected hG.1 hconn hP hPd g (v := (v, φ v)) (by simp)
  simpa [P, sub_eq_zero] using this

include h hgen hG hconn hπ hπ' in
/-- **The limit of a morphism is equivariant.** -/
theorem classicalLimit_hom_equivariant (g : W ⟶ W') (x : G) (v v' : W.M)
    (hv : ρ x (π v) = π v') : ρ' x (π' (g.hom v)) = π' (g.hom v') := by
  obtain ⟨hfin, σ, hd, hH, hE, hF⟩ := exists_limitAction hG.1 hπ
  obtain ⟨hfin', σ', hd', hH', hE', hF'⟩ := exists_limitAction hG.1 hπ'
  obtain ⟨φ, hφ⟩ := exists_descend hπ.2.1 hπ.2.2.1 (π'.comp g.hom)
  simp only [LinearMap.comp_apply] at hφ
  have key := fun A => intertwines_of_generators h hgen σ σ' φ
    (fun y => LinearMap.ext fun z => by
      obtain ⟨u, rfl⟩ := hπ.2.1 z
      simp only [LinearMap.comp_apply, ← hH, hφ, ← hH']
      exact congrArg π' (LinearMap.congr_fun (g.comm_H y) u))
    (fun i => LinearMap.ext fun z => by
      obtain ⟨u, rfl⟩ := hπ.2.1 z
      simp only [LinearMap.comp_apply, ← hE, hφ, ← hE']
      exact congrArg π' (LinearMap.congr_fun (g.comm_E i) u))
    (fun i => LinearMap.ext fun z => by
      obtain ⟨u, rfl⟩ := hπ.2.1 z
      simp only [LinearMap.comp_apply, ← hF, hφ, ← hF']
      exact congrArg π' (LinearMap.congr_fun (g.comm_F i) u)) A
  rw [← hφ, ← hφ, ← map_representation_of_differential hG hconn hπ.2.2.2.1 hπ'.2.2.2.1 hd hd' φ key,
    hv]

include h hgen hG hconn hπ hπ' in
/-- **The limit of a tensor product is the tensor product of the limits.** -/
theorem classicalLimit_tensor_equivariant
    {π'' : (W ⊗ W').M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V''}
    (hπ'' : (W ⊗ W').IsClassicalLimit G T e f ρ'' π'') (x : G) (v v' : W.M) (w w' : W'.M)
    (hv : ρ x (π v) = π v') (hw : ρ' x (π' w) = π' w') :
    ρ'' x (π'' (v ⊗ₜ[ℂ⟦X⟧] w)) = π'' (v' ⊗ₜ[ℂ⟦X⟧] w') := by
  obtain ⟨hfin, σ, hd, hH, hE, hF⟩ := exists_limitAction hG.1 hπ
  obtain ⟨hfin', σ', hd', hH', hE', hF'⟩ := exists_limitAction hG.1 hπ'
  obtain ⟨hfin'', σ'', hd'', hH'', hE'', hF''⟩ := exists_limitAction hG.1 hπ''
  choose t ht using fun a : W.M => exists_descend hπ'.2.1 hπ'.2.2.1
    (π''.comp (TensorProduct.mk ℂ⟦X⟧ W.M W'.M a))
  have hext : ∀ {φ ψ : V' →ₗ[ℂ] V''}, (∀ u, φ (π' u) = ψ (π' u)) → φ = ψ := fun h =>
    LinearMap.ext fun z => by
      obtain ⟨u, rfl⟩ := hπ'.2.1 z
      exact h u
  let F : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V' →ₗ[ℂ] V'' :=
    { toFun := t
      map_add' := fun a b => hext fun u => by
        rw [LinearMap.add_apply, ht, ht, ht]
        exact (congrArg π'' (TensorProduct.add_tmul a b u)).trans (map_add π'' _ _)
      map_smul' := fun c a => hext fun u => by
        rw [LinearMap.smul_apply, ht, ht]
        exact (congrArg π'' (TensorProduct.smul_tmul' c a u).symm).trans (map_smulₛₗ π'' _ _) }
  obtain ⟨F₀, hF₀⟩ := exists_descend hπ.2.1 hπ.2.2.1 F
  let Φ : V ⊗[ℂ] V' →ₗ[ℂ] V'' := TensorProduct.lift F₀
  have hΦ : ∀ a u, Φ (π a ⊗ₜ π' u) = π'' (a ⊗ₜ[ℂ⟦X⟧] u) := fun a u => by
    simp only [Φ, TensorProduct.lift.tmul, hF₀]
    exact ht a u
  have hcheck : ∀ A, (∀ a u, Φ (σ A (π a) ⊗ₜ π' u + π a ⊗ₜ σ' A (π' u)) =
      σ'' A (π'' (a ⊗ₜ[ℂ⟦X⟧] u))) → Φ ∘ₗ tensorHom σ σ' A = σ'' A ∘ₗ Φ := fun A hA => by
    refine TensorProduct.ext' fun y z => ?_
    obtain ⟨a, rfl⟩ := hπ.2.1 y
    obtain ⟨u, rfl⟩ := hπ'.2.1 z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorHom_tmul, hΦ, hA]
  have key := fun A => intertwines_of_generators h hgen (tensorHom σ σ') σ'' Φ
    (fun y => hcheck _ fun a u => by
      rw [← hH, ← hH', map_add, hΦ, hΦ, ← hH'' y (a ⊗ₜ[ℂ⟦X⟧] u)]
      exact (map_add π'' _ _).symm)
    (fun i => hcheck _ fun a u => by
      have h1 : Φ (π (W.E i a) ⊗ₜ π' u) = π'' (W.E i a ⊗ₜ[ℂ⟦X⟧] W'.K (α i) u) := by
        rw [← hΦ, map_K (π := π')]
      rw [← hE, ← hE', map_add, h1, hΦ, ← hE'' i (a ⊗ₜ[ℂ⟦X⟧] u)]
      exact (map_add π'' _ _).symm)
    (fun i => hcheck _ fun a u => by
      have h1 : Φ (π a ⊗ₜ π' (W'.F i u)) = π'' (W.K (-α i) a ⊗ₜ[ℂ⟦X⟧] W'.F i u) := by
        rw [← hΦ, map_K (π := π)]
      rw [← hF, ← hF', map_add, hΦ, h1, ← hF'' i (a ⊗ₜ[ℂ⟦X⟧] u)]
      exact (map_add π'' _ _).symm) A
  have := map_representation_of_differential hG hconn (isRational_tprod G hπ.2.2.2.1 hπ'.2.2.2.1)
    hπ''.2.2.2.1 (σ := tensorHom σ σ') (isDifferential_tprod G hd hd') hd'' Φ key x (π v ⊗ₜ π' w)
  rw [Representation.tprod_apply, TensorProduct.map_tmul, hv, hw, hΦ, hΦ] at this
  exact this.symm

include h hgen hG hconn in
/-- **The limit of the unit is trivial.** -/
theorem classicalLimit_unit_equivariant
    {π₁ : (𝟙_ (HadicWeightRep (characterLattice G T) B α)).M
      →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V}
    (hπ₁ : (𝟙_ (HadicWeightRep (characterLattice G T) B α)).IsClassicalLimit G T e f ρ π₁)
    (x : G) (v : (𝟙_ (HadicWeightRep (characterLattice G T) B α)).M) :
    ρ x (π₁ v) = π₁ v := by
  obtain ⟨hfin, σ, hd, hH, hE, hF⟩ := exists_limitAction hG.1 hπ₁
  have hext : ∀ {φ ψ : V →ₗ[ℂ] V}, (∀ u, φ (π₁ u) = ψ (π₁ u)) → φ = ψ := fun h =>
    LinearMap.ext fun z => by
      obtain ⟨u, rfl⟩ := hπ₁.2.1 z
      exact h u
  have key := fun A => intertwines_of_generators h hgen σ (0 : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V)
    LinearMap.id
    (fun y => hext fun u => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← hH]
      exact map_zero π₁)
    (fun i => hext fun u => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← hE]
      exact map_zero π₁)
    (fun i => hext fun u => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← hF]
      exact map_zero π₁) A
  exact map_representation_of_differential hG hconn hπ₁.2.2.2.1 (isRational_trivial G) hd
    (σ' := 0) (isDifferential_trivial G) LinearMap.id key x (π₁ v)

include h hgen hG hconn hπ in
/-- **A subspace stable under the generators is stable under the group.** -/
theorem classicalLimit_invariant (U : Submodule ℂ V)
    (hH₀ : ∀ x v, π v ∈ U → π (W.H x v) ∈ U) (hE₀ : ∀ i v, π v ∈ U → π (W.E i v) ∈ U)
    (hF₀ : ∀ i v, π v ∈ U → π (W.F i v) ∈ U) (g : G) {u : V} (hu : u ∈ U) : ρ g u ∈ U := by
  obtain ⟨hfin, σ, hd, hH, hE, hF⟩ := exists_limitAction hG.1 hπ
  have hst : IsStable σ U := fun A => mem_of_generators_mem h hgen
    { carrier := {A | ∀ v ∈ U, σ A v ∈ U}
      add_mem' := fun {a b} ha hb v hv => by
        rw [map_add]
        exact add_mem (ha v hv) (hb v hv)
      zero_mem' := fun v _ => by simp
      smul_mem' := fun c a ha v hv => by
        rw [map_smul]
        exact U.smul_mem c (ha v hv)
      lie_mem' := fun {a b} ha hb v hv => by
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
        exact sub_mem (ha _ (hb v hv)) (hb _ (ha v hv)) }
    (fun y v hv => by
      obtain ⟨w, rfl⟩ := hπ.2.1 v
      exact hH y w ▸ hH₀ y w hv)
    (fun i v hv => by
      obtain ⟨w, rfl⟩ := hπ.2.1 v
      exact hE i w ▸ hE₀ i w hv)
    (fun i v hv => by
      obtain ⟨w, rfl⟩ := hπ.2.1 v
      exact hF i w ▸ hF₀ i w hv) A
  exact hst.le_comap_of_isConnected hG.1 hconn hπ.2.2.2.1 hd g hu

variable (hroot : ∀ i, (R.root i : Module.Dual ℂ (lieSubalgebra G T)) = α i)
  (hB : ∀ i (μ : characterLattice G T),
    2 * B (α i) μ.1 = B (α i) (α i) * (R.coroot i μ : ℂ))

include h hroot hB hgen hG hconn hπ in
/-- **A stable subspace is the image of a projection of the representation.** -/
theorem exists_projection (U : Submodule ℂ V)
    (hH₀ : ∀ x v, π v ∈ U → π (W.H x v) ∈ U) (hE₀ : ∀ i v, π v ∈ U → π (W.E i v) ∈ U)
    (hF₀ : ∀ i v, π v ∈ U → π (W.F i v) ∈ U) :
    ∃ p : W ⟶ W, (∀ v, π (p.hom v) ∈ U) ∧ ∀ v, π v ∈ U → π (p.hom v) = π v := by
  have := finite_of_surjective hπ.2.1
  have hU : ∀ g, ∀ u ∈ U, ρ g u ∈ U := fun g u hu =>
    classicalLimit_invariant h hgen hG hconn hπ U hH₀ hE₀ hF₀ g hu
  obtain ⟨U', hU', hc⟩ := hG.exists_isCompl hπ.2.2.2.1 hU
  let q : V →ₗ[ℂ] V := U.projection U' hc
  have hq : ∀ g, q ∘ₗ ρ g = ρ g ∘ₗ q := fun g => LinearMap.ext fun z => by
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Submodule.mem_sup.1 (hc.sup_eq_top.symm ▸ Submodule.mem_top : z ∈ U ⊔ U')
    simp only [q, LinearMap.comp_apply, map_add,
      Submodule.projection_apply_of_mem_left hc ha,
      Submodule.projection_apply_of_mem_right hc hb,
      Submodule.projection_apply_of_mem_left hc (hU g a ha),
      Submodule.projection_apply_of_mem_right hc (hU' g b hb), map_zero]
  obtain ⟨p, hp⟩ := exists_hom_of_intertwining h hroot hB hG hπ hπ q hq
  refine ⟨p, fun v => ?_, fun v hv => ?_⟩
  · rw [hp]
    exact Submodule.projection_apply_mem hc _
  · rw [hp]
    exact Submodule.projection_apply_of_mem_left hc hv

include h hroot hB hgen hG hπ hπ' in
/-- **Two representations are summands of a third, modulo `ħ`.** -/
theorem exists_sum (hT : IsMaximalTorus G T) :
    ∃ (X : HadicWeightRep (characterLattice G T) B α) (i : W ⟶ X) (p : X ⟶ W) (i' : W' ⟶ X)
      (p' : X ⟶ W'), (∀ v, π (p.hom (i.hom v)) = π v) ∧ (∀ v, π' (p'.hom (i'.hom v)) = π' v) ∧
        (∀ v, π (p.hom (i'.hom v)) = 0) ∧ ∀ v, π' (p'.hom (i.hom v)) = 0 := by
  have := finite_of_surjective hπ.2.1
  have := finite_of_surjective hπ'.2.1
  let P : Representation ℂ G (V × V') :=
    { toFun := fun g => (ρ g).prodMap (ρ' g)
      map_one' := LinearMap.ext fun v => by simp
      map_mul' := fun g h => LinearMap.ext fun v => by simp }
  have hP : IsRational G P := fun v ψ => by
    obtain ⟨a, ha, ha'⟩ := hπ.2.2.2.1 v.1 (ψ ∘ₗ LinearMap.inl ℂ V V')
    obtain ⟨b, hb, hb'⟩ := hπ'.2.2.2.1 v.2 (ψ ∘ₗ LinearMap.inr ℂ V V')
    refine ⟨a + b, add_mem ha hb, fun g => ?_⟩
    rw [Pi.add_apply, ← ha', ← hb']
    simp [P, ← map_add]
  obtain ⟨X, πX, hX⟩ := exists_isClassicalLimit_of_isRational h hroot hB hgen hG hπ.1.2.1 hT
    hπ.1.2.2.2.1 P hP
  have hlift := fun {A B' : HadicWeightRep (characterLattice G T) B α} {U U' : Type}
      [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U'] {r : Representation ℂ G U}
      {r' : Representation ℂ G U'} {q : A.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] U}
      {q' : B'.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] U'}
      (a : A.IsClassicalLimit G T e f r q) (b : B'.IsClassicalLimit G T e f r' q') (φ) (hφ) =>
    exists_hom_of_intertwining h hroot hB hG a b φ hφ
  obtain ⟨i, hi⟩ := hlift hπ hX (LinearMap.inl ℂ V V')
    (fun g => LinearMap.ext fun z => by simp [P])
  obtain ⟨p, hp⟩ := hlift hX hπ (LinearMap.fst ℂ V V')
    (fun g => LinearMap.ext fun z => by simp [P])
  obtain ⟨i', hi'⟩ := hlift hπ' hX (LinearMap.inr ℂ V V')
    (fun g => LinearMap.ext fun z => by simp [P])
  obtain ⟨p', hp'⟩ := hlift hX hπ' (LinearMap.snd ℂ V V')
    (fun g => LinearMap.ext fun z => by simp [P])
  exact ⟨X, i, p, i', p', fun v => by rw [hp, hi]; rfl, fun v => by rw [hp', hi']; rfl,
    fun v => by rw [hp, hi']; rfl, fun v => by rw [hp', hi]; rfl⟩

end Bridge.FockRosly

end
