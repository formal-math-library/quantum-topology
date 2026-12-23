import Canon.Bridge.Proofs.DrinfeldCategory.Weights
import Canon.Bridge.Proofs.FockRosly.ClassicalLimit
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.HighestDeformed

/-!
# Every rational representation is a classical limit

An action of the Lie algebra of the group on a finite free module over `ℂ⟦X⟧` whose torus acts
diagonally with weights in the lattice gives a weight representation: `E i` and `F i` act by
their images in `U(𝔤)⟦ħ⟧`. Applied to the base change of the differential of a rational
representation this gives a weight representation with that classical limit.

## Main definitions

* `Bridge.FockRosly.deformRep`: the weight representation of such an action.

## Main results

* `Bridge.FockRosly.exists_isClassicalLimit_of_isRational`: every rational representation is a
  classical limit.
-/

noncomputable section

open PowerSeries CategoryTheory LinearAlgebraicGroup
open CartanMatrix (Generators)

open scoped Matrix.Norms.L2Operator

namespace Bridge.FockRosly

open QuantumGroup (HadicWeightRep hadicPow IsCartanForm)
open QuantumGroup.HadicWeightRep (pairing weightSpace mem_weightSpace ext_of_iSup_weightSpace
  iSupIndep_weightSpace)
open Canon (adicEval adicEval_C adicEval_eq adicEval_intertwine)
open Canon.SerreAlgebra (genE genF genH)
open Canon.FormalQuantumGroup
open Canon.FormalQuantumGroup.Classical (serreGen)

attribute [local instance] Canon.WeightRepresentation.endAlgebra
  Canon.WeightRepresentation.endAlgebra_isScalarTower
attribute [local instance 100] LieRing.ofAssociativeRing

section Generic

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α]

/-- Where the symbol `H i` is the value of a weight on the coroot, the series `K i` and its
inverse are the powers of `q` of that weight. -/
theorem adicEval_kSeries_eigenvector {P : Type*} [AddCommGroup P] [Module ℂ⟦X⟧ P]
    [Module.Free ℂ⟦X⟧ P] [Module.Finite ℂ⟦X⟧ P] (φ : Free ι ℂ →ₐ[ℂ] Module.End ℂ⟦X⟧ P) (i : ι)
    {l : Module.Dual ℂ 𝔥} {v : P} (hv : φ (freeH i) v = C (l (coroot B α i)) • v) :
    adicEval φ (kSeries (k := ℂ) (scaling B α) i (freeH i)) v =
        (hadicPow (pairing B l (α i)) : ℂ⟦X⟧) • v ∧
      adicEval φ (kSeries (k := ℂ) (scaling B α) i (-freeH i)) v =
        (hadicPow (pairing B l (-α i)) : ℂ⟦X⟧) • v := by
  have e := Canon.WeightRepresentation.adicEval_map_apply_eigenvector _ hv
    (expSeries (k := ℂ) (half (scaling B α) i • (Polynomial.X : Polynomial ℂ)))
  have e' := Canon.WeightRepresentation.adicEval_map_apply_eigenvector _ hv
    (expSeries (k := ℂ) (half (scaling B α) i • (-Polynomial.X : Polynomial ℂ)))
  rw [mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply, map_smul, map_smul,
    Polynomial.aeval_X, Polynomial.aeval_X] at e
  rw [mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply, map_smul, map_smul, map_neg,
    map_neg, Polynomial.aeval_X, Polynomial.aeval_X] at e'
  have hp : pairing B l (α i) = B (α i) (α i) / 2 * l (coroot B α i) := pairing_root_eq B α i l
  have hn : pairing B l (-α i) = -(B (α i) (α i) / 2 * l (coroot B α i)) := by
    rw [QuantumGroup.HadicWeightRep.pairing_neg_right, hp]
  constructor <;> [rw [kSeries, e, hp]; rw [kSeries, e', hn]] <;> congr 1 <;>
    ext m <;>
    simp only [expSeries, coeff_mk, smul_eq_mul, hadicPow, half, scaling, Units.val_mk0,
      coeff_rescale, coeff_exp, map_inv₀, map_natCast, eq_ratCast] <;>
    push_cast <;> ring

end Generic

/-- A representation of a Lie algebra on a finite-dimensional space extends to the formal series
with values in it. -/
theorem exists_constant_extension {L : Type*} [LieRing L] [LieAlgebra ℂ L] {V : Type}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (σ₀ : L →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ∃ (m : ℕ) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ⟦X⟧ (Fin m → ℂ⟦X⟧))
      (π : (Fin m → ℂ⟦X⟧) →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V)
      (c : V →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)] (Fin m → ℂ⟦X⟧)),
      Function.Surjective π ∧
        (∀ w, π w = 0 → ∃ w', w = (PowerSeries.X : ℂ⟦X⟧) • w') ∧
        (∀ a p, π (σ a p) = σ₀ a (π p)) ∧ (∀ a v, σ a (c v) = c (σ₀ a v)) ∧
        Submodule.span ℂ⟦X⟧ (Set.range c) = ⊤ := by
  classical
  let b := Module.finBasis ℂ V
  let Φ : Module.End ℂ V →+* Module.End ℂ⟦X⟧ (Fin (Module.finrank ℂ V) → ℂ⟦X⟧) :=
    (Matrix.toLinAlgEquiv' (R := ℂ⟦X⟧)).toRingEquiv.toRingHom.comp
      ((C (R := ℂ)).mapMatrix.comp (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom)
  have hΦ : ∀ A p, Φ A p = ((LinearMap.toMatrixAlgEquiv b A).map C).mulVec p := fun A p => rfl
  let σ : L →ₗ⁅ℂ⁆ Module.End ℂ⟦X⟧ (Fin (Module.finrank ℂ V) → ℂ⟦X⟧) :=
    { toFun := fun a => Φ (σ₀ a)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => LinearMap.ext fun p => by
        rw [RingHom.id_apply, map_smul, Canon.WeightRepresentation.endAlgebra_smul,
          LinearMap.smul_apply, hΦ, hΦ, map_smul]
        funext i
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      map_lie' := fun {x y} => by
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul,
          LieRing.of_associative_ring_bracket] }
  let π : (Fin (Module.finrank ℂ V) → ℂ⟦X⟧) →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V :=
    { toFun := fun p => b.equivFun.symm fun i => constantCoeff (p i)
      map_add' := fun p q => by rw [← map_add]; rfl
      map_smul' := fun r p => by rw [← map_smul]; congr 1; funext i; simp }
  let c : V →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)] (Fin (Module.finrank ℂ V) → ℂ⟦X⟧) :=
    { toFun := fun v i => C (b.equivFun v i)
      map_add' := fun v w => funext fun i => by simp
      map_smul' := fun r v => funext fun i => by simp }
  have hmat : ∀ A v, (LinearMap.toMatrixAlgEquiv b A).mulVec (b.equivFun v) = b.equivFun (A v) :=
    fun A v => by
      simpa [LinearMap.toMatrixAlgEquiv, Module.Basis.equivFun_apply] using
        LinearMap.toMatrix_mulVec_repr b b A v
  refine ⟨_, σ, π, c, fun v => ⟨c v, ?_⟩, fun w hw => ?_, fun a p => ?_, fun a v => ?_, ?_⟩
  · simp [π, c]
  · have h0 : ∀ i, constantCoeff (w i) = 0 := fun i => congrFun
      (b.equivFun.symm.injective (hw.trans (map_zero _).symm)) i
    choose u hu using fun i => PowerSeries.X_dvd_iff.2 (h0 i)
    exact ⟨u, funext hu⟩
  · change b.equivFun.symm _ = σ₀ a (b.equivFun.symm _)
    rw [LinearEquiv.symm_apply_eq, ← hmat, LinearEquiv.apply_symm_apply]
    funext i
    change constantCoeff (Φ (σ₀ a) p i) = _
    rw [hΦ, RingHom.map_mulVec, Matrix.map_map]
    simp [Function.comp_def]
  · funext i
    change Φ (σ₀ a) (c v) i = C (b.equivFun (σ₀ a v) i)
    rw [hΦ, ← hmat, RingHom.map_mulVec]
    rfl
  · rw [eq_top_iff, ← (Pi.basisFun ℂ⟦X⟧ _).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, funext fun j => by
      simp [c, Pi.basisFun_apply, Pi.single_apply, Finsupp.single_apply, eq_comm]⟩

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
  (τ : EnvelopingTrivialisation D (scaling B α))
  {P : Type} [AddCommGroup P] [Module ℂ⟦X⟧ P] [Module.Free ℂ⟦X⟧ P] [Module.Finite ℂ⟦X⟧ P]
  (σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ⟦X⟧ P)

variable (G T) in
/-- The action of the Lie algebra of the torus. -/
def torusAction : lieSubalgebra G T →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)] Module.End ℂ⟦X⟧ P where
  toFun x := σ (x : lieAlgebra G)
  map_add' x y := map_add σ (x : lieAlgebra G) y
  map_smul' c x :=
    (map_smul σ c (x : lieAlgebra G)).trans (Canon.WeightRepresentation.endAlgebra_smul _ _)

/-- The action of the enveloping algebra of Serre's Lie algebra. -/
def serreAction : UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ) →ₐ[ℂ] Module.End ℂ⟦X⟧ P :=
  UniversalEnvelopingAlgebra.lift ℂ (σ.comp Ψ)

/-- The action of the symbols through the isomorphism. -/
def deformSymbols : Free ι ℂ →ₐ[ℂ] Module.End ℂ⟦X⟧ P :=
  (adicEval (serreAction (Ψ := Ψ) σ)).comp τ.series

omit [Fintype ι] [Module.Free ℂ⟦X⟧ P] [Module.Finite ℂ⟦X⟧ P] in
/-- The generators act through the action of the Lie algebra of the group. -/
theorem serreAction_ι (a : D.lieAlgebra ℂ) :
    serreAction (Ψ := Ψ) σ (UniversalEnvelopingAlgebra.ι ℂ a) = σ (Ψ a) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ a

omit [Fintype ι] [Fact (∀ i, α i ∈ characterLattice G T)] in
/-- The relators act as zero. -/
theorem adicEval_deformSymbols_rel {r : PowerSeries (Free ι ℂ)}
    (hr : Rel (scaling B α) D.a r) : adicEval (deformSymbols (Ψ := Ψ) τ σ) r = 0 := by
  have e := AlgHom.congr_fun (adicEval_eq (deformSymbols (Ψ := Ψ) τ σ)
    ((adicEval (serreAction (Ψ := Ψ) σ)).comp (Canon.HAdic.extend τ.series))
    (fun x => by rw [AlgHom.comp_apply, Canon.HAdic.extend_apply_C]; rfl)
    (by rw [AlgHom.comp_apply, Canon.HAdic.extend_X, Canon.adicEval_X])) r
  rw [← e, AlgHom.comp_apply, τ.extend_series_rel hr, map_zero]

include h hB in
omit [Fintype ι] [Fact (∀ i, α i ∈ characterLattice G T)] in
/-- The symbol `H i` acts by the coroot. -/
theorem deformSymbols_H (i : ι) :
    deformSymbols (Ψ := Ψ) τ σ (freeH i) = torusAction G T σ (coroot B α i) := by
  rw [deformSymbols, AlgHom.comp_apply, τ.series_H, adicEval_C, serreAction_ι,
    coroot_eq_map_genH h hB]
  rfl

include h hroot in
omit [IsCartanForm B α] [Fact (∀ i, α i ∈ characterLattice G T)] [Fintype ι]
  [Module.Free ℂ⟦X⟧ P] [Module.Finite ℂ⟦X⟧ P] in
/-- An element of the torus killed by the roots commutes with the action of the enveloping
algebra. -/
theorem commute_torusAction_serreAction {x : lieSubalgebra G T} (hx : ∀ i, α i x = 0)
    (u : UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ)) :
    torusAction G T σ x ∘ₗ serreAction (Ψ := Ψ) σ u =
      serreAction (Ψ := Ψ) σ u ∘ₗ torusAction G T σ x := by
  have hI : Canon.WeightRepresentation.intertwiner (torusAction G T σ x)
      (serreAction (Ψ := Ψ) σ) (serreAction (Ψ := Ψ) σ) = ⊤ := by
    have key : ∀ a, ⁅(x : lieAlgebra G), Ψ a⁆ = 0 →
        torusAction G T σ x ∘ₗ serreAction (Ψ := Ψ) σ (UniversalEnvelopingAlgebra.ι ℂ a) =
          serreAction (Ψ := Ψ) σ (UniversalEnvelopingAlgebra.ι ℂ a) ∘ₗ torusAction G T σ x :=
      fun a ha => by
        have e := σ.map_lie (x : lieAlgebra G) (Ψ a)
        rw [ha, map_zero, LieRing.of_associative_ring_bracket] at e
        rw [serreAction_ι]
        exact sub_eq_zero.1 e.symm
    refine Classical.enveloping_eq_top _ (fun i => key _ ?_) fun i => key _ ?_
    · rw [show serreGen D ℂ (Generators.E i) = genE ℂ (Matrix.of D.a) i from rfl, h.lie_genE,
        AddSubgroup.coe_subtype, hroot, hx, zero_smul]
    · rw [show serreGen D ℂ (Generators.F i) = genF ℂ (Matrix.of D.a) i from rfl, h.lie_genF,
        AddSubgroup.coe_subtype, hroot, hx, zero_smul, neg_zero]
  exact (hI.symm ▸ Algebra.mem_top : u ∈ Canon.WeightRepresentation.intertwiner _ _ _)

include h hroot hB in
omit [Fact (∀ i, α i ∈ characterLattice G T)] in
/-- A symbol with the Cartan numbers as weight for the coroots has weight a multiple of the root
for the whole torus. -/
theorem lie_torusAction_deformSymbols (a : Free ι ℂ) (j : ι) (s : ℂ)
    (ha : ∀ i, torusAction G T σ (coroot B α i) * deformSymbols (Ψ := Ψ) τ σ a -
        deformSymbols (Ψ := Ψ) τ σ a * torusAction G T σ (coroot B α i) =
      C (s * (D.a i j : ℂ)) • deformSymbols (Ψ := Ψ) τ σ a) (x : lieSubalgebra G T) :
    torusAction G T σ x * deformSymbols (Ψ := Ψ) τ σ a -
        deformSymbols (Ψ := Ψ) τ σ a * torusAction G T σ x =
      C (s * α j x) • deformSymbols (Ψ := Ψ) τ σ a := by
  have hA := two_mul_form_root hroot hB
  obtain ⟨c, hc⟩ := exists_coroot_combination hA h.reductive.finiteType x
  have hj : α j x = ∑ i, c i * (D.a i j : ℂ) := by
    have e := hc j
    rw [map_sub, map_sum, sub_eq_zero] at e
    rw [e]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, root_apply_coroot hA, smul_eq_mul]
  have hcomm : torusAction G T σ (x - ∑ i, c i • coroot B α i) * deformSymbols (Ψ := Ψ) τ σ a =
      deformSymbols (Ψ := Ψ) τ σ a * torusAction G T σ (x - ∑ i, c i • coroot B α i) :=
    adicEval_intertwine _ _ _ (commute_torusAction_serreAction h hroot σ hc) (τ.series a)
  conv_lhs => rw [← sub_add_cancel x (∑ i, c i • coroot B α i)]
  rw [map_add, add_mul, mul_add, hcomm, add_sub_add_left_eq_sub, map_sum, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, hj, Finset.mul_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ, smul_mul_assoc, mul_smul_comm, ← smul_sub, ha, smul_smul, ← map_mul,
    mul_left_comm]

variable (hspan : ⨆ l : characterLattice G T, weightSpace (torusAction G T σ) l.1 = ⊤)

open scoped Classical in
/-- The operator `K` of the action. -/
def deformK (μ : Module.Dual ℂ (lieSubalgebra G T)) : Module.End ℂ⟦X⟧ P :=
  (DirectSum.toModule ℂ⟦X⟧ _ _ fun l =>
      (hadicPow (pairing B l μ) : ℂ⟦X⟧) • (weightSpace (torusAction G T σ) l).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace (torusAction G T σ)))
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
        ⟨iSupIndep_weightSpace _, eq_top_iff.2 (hspan.ge.trans
          (iSup_le fun l => le_iSup _ l.1))⟩)).symm.toLinearMap

open scoped Classical in
omit [IsCartanForm B α] [Fact (∀ i, α i ∈ characterLattice G T)] [Fintype ι] [DecidableEq ι]
  [Module.Free ℂ⟦X⟧ P] [Module.Finite ℂ⟦X⟧ P] in
/-- The value of `K` on a weight vector. -/
theorem deformK_apply (μ l : Module.Dual ℂ (lieSubalgebra G T)) (v : P)
    (hv : v ∈ weightSpace (torusAction G T σ) l) :
    deformK (B := B) σ hspan μ v = (hadicPow (pairing B l μ) : ℂ⟦X⟧) • v := by
  rw [deformK, LinearMap.comp_apply, LinearEquiv.coe_coe]
  refine (congrArg (DirectSum.toModule ℂ⟦X⟧ _ _ _) ((LinearEquiv.symm_apply_eq _).2
    (DirectSum.coeLinearMap_of (weightSpace (torusAction G T σ)) l ⟨v, hv⟩).symm)).trans ?_
  exact DirectSum.toModule_lof _ _ _

/-- **The weight representation of an action of the Lie algebra of the group.** -/
def deformRep : HadicWeightRep (characterLattice G T) B α where
  M := P
  H := torusAction G T σ
  E i := deformSymbols (Ψ := Ψ) τ σ (freeE i)
  F i := deformSymbols (Ψ := Ψ) τ σ (freeF i)
  K := deformK σ hspan
  iSup_weightSpace := eq_top_iff.2 (hspan.ge.trans (iSup_le fun l => le_iSup _ l.1))
  mem_of_weightSpace_ne_bot l hl := by
    by_contra hn
    refine hl (disjoint_self.1 ((iSupIndep_weightSpace _ l).mono_right ?_))
    refine le_top.trans (hspan.ge.trans (iSup_le fun μ => le_iSup₂_of_le μ.1 ?_ le_rfl))
    exact fun he => hn (he ▸ μ.2)
  K_apply := deformK_apply σ hspan
  lie_H_E x j := by
    refine (lie_torusAction_deformSymbols h hroot hB τ σ (freeE j) j 1 (fun i => ?_) x).trans
      (by rw [one_mul])
    have e := adicEval_deformSymbols_rel (Ψ := Ψ) τ σ (Rel.H_E i j)
    rw [adicEval_C, map_sub, map_sub, map_mul, map_mul, map_smul, deformSymbols_H h hB,
      Canon.WeightRepresentation.endAlgebra_smul, sub_eq_zero] at e
    rw [e, one_mul]
  lie_H_F x j := by
    refine (lie_torusAction_deformSymbols h hroot hB τ σ (freeF j) j (-1) (fun i => ?_) x).trans
      (by rw [neg_one_mul, map_neg, neg_smul])
    have e := adicEval_deformSymbols_rel (Ψ := Ψ) τ σ (Rel.H_F i j)
    rw [adicEval_C, map_add, map_sub, map_mul, map_mul, map_smul, deformSymbols_H h hB,
      Canon.WeightRepresentation.endAlgebra_smul, add_eq_zero_iff_eq_neg] at e
    rw [e, neg_one_mul, map_neg, neg_smul]
  lie_E_F i j := by
    have hq : ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) -
        (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) = qDiff (scaling B α) i := by
      rw [qDiff, q_scaling, QuantumGroup.hadicPow_neg]
    have e := adicEval_deformSymbols_rel (Ψ := Ψ) τ σ (Rel.E_F i j)
    rw [map_sub, adicEval_C, map_sub, map_mul, map_mul, sub_eq_zero] at e
    rw [hq, e]
    split_ifs with hij
    · subst hij
      have e' := congrArg (adicEval (deformSymbols (Ψ := Ψ) τ σ))
        (qDiff_mul_kRatio (A := Free ι ℂ) (scaling B α) i (freeH i))
      rw [map_mul, Canon.adicEval_scalarSeries, map_sub, smul_mul_assoc, one_mul] at e'
      rw [e']
      refine ext_of_iSup_weightSpace (H := torusAction G T σ)
        (eq_top_iff.2 (hspan.ge.trans (iSup_le fun l => le_iSup _ l.1))) fun l v hv => ?_
      have hk := adicEval_kSeries_eigenvector (deformSymbols (Ψ := Ψ) τ σ) i
        (l := l) (v := v) (by rw [deformSymbols_H h hB]; exact mem_weightSpace.1 hv _)
      rw [LinearMap.sub_apply, LinearMap.sub_apply, hk.1, hk.2, deformK_apply σ hspan _ l v hv,
        deformK_apply σ hspan _ l v hv]
    · rw [map_zero, smul_zero]
  serre_E i j hij N hN := by
    obtain rfl : N = (1 - D.a i j).toNat := Nat.cast_injective (R := ℂ) (hN.trans
      (adicEval_symbolAction_rel.serreExponent_eq (two_mul_form_root hroot hB) hij).symm)
    have e := adicEval_deformSymbols_rel (Ψ := Ψ) τ σ (Rel.serre_E i j hij)
    rw [← q_scaling, QuantumGroup.qSerre, ← e, serre, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [map_mul (adicEval (deformSymbols (Ψ := Ψ) τ σ)),
      map_pow (adicEval (deformSymbols (Ψ := Ψ) τ σ)), Canon.adicEval_scalarSeries, adicEval_C,
      smul_mul_assoc, one_mul, QuantumGroup.otherQBinom_eq]
  serre_F i j hij N hN := by
    obtain rfl : N = (1 - D.a i j).toNat := Nat.cast_injective (R := ℂ) (hN.trans
      (adicEval_symbolAction_rel.serreExponent_eq (two_mul_form_root hroot hB) hij).symm)
    have e := adicEval_deformSymbols_rel (Ψ := Ψ) τ σ (Rel.serre_F i j hij)
    rw [← q_scaling, QuantumGroup.qSerre, ← e, serre, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [map_mul (adicEval (deformSymbols (Ψ := Ψ) τ σ)),
      map_pow (adicEval (deformSymbols (Ψ := Ψ) τ σ)), Canon.adicEval_scalarSeries, adicEval_C,
      smul_mul_assoc, one_mul, QuantumGroup.otherQBinom_eq]

variable {e f : ι → lieAlgebra G}
  (hgen : ∀ i, Ψ (genE ℂ (Matrix.of D.a) i) = e i ∧ Ψ (genF ℂ (Matrix.of D.a) i) = f i)

include h hroot hB hgen in
omit [Module.Free ℂ⟦X⟧ P] [Module.Finite ℂ⟦X⟧ P] in
/-- **Every rational representation is a classical limit.** -/
theorem exists_isClassicalLimit_of_isRational (hG : IsReductive G)
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) (hT : IsMaximalTorus G T)
    (hef : (lieSubalgebra G T).IsChevalleyGenerators α e f)
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (ρ : Representation ℂ G V)
    (hρ : IsRational G ρ) :
    ∃ (M : HadicWeightRep (characterLattice G T) B α)
      (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V), M.IsClassicalLimit G T e f ρ π := by
  obtain ⟨τ, hτ⟩ := exists_trivialisation (two_mul_form_root hroot hB) h.reductive.finiteType
  obtain ⟨σ₀, hσ₀⟩ := hρ.exists_lieHom_isDifferential hG.1
  obtain ⟨m, σ, π, c, hsurj, hker, hπσ, hcσ, hc⟩ := exists_constant_extension σ₀
  obtain ⟨Q, hQ⟩ := hT.1.2.2
  have hdiag := hσ₀.iSup_iInf_eigenspace_characterLattice hρ hT.2.1 hT.1.1 hQ
  have hspan : ⨆ l : characterLattice G T, weightSpace (torusAction G T σ) l.1 = ⊤ := by
    rw [eq_top_iff, ← hc, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    have hv : v ∈ ⨆ l : characterLattice G T, ⨅ x : lieSubalgebra G T,
        Module.End.eigenspace (σ₀ x) ((l : Module.Dual ℂ (lieSubalgebra G T)) x) :=
      hdiag ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem l u hu =>
      rw [Submodule.mem_iInf] at hu
      exact Submodule.mem_iSup_of_mem l (mem_weightSpace.2 fun x =>
        (hcσ _ u).trans ((congrArg c (Module.End.mem_eigenspace_iff.1 (hu x))).trans
          (map_smulₛₗ c _ u)))
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  have hX : ∀ p, π ((PowerSeries.X : ℂ⟦X⟧) • p) = 0 := fun p => by
    rw [map_smulₛₗ, constantCoeff_X, zero_smul]
  refine ⟨deformRep h hroot hB τ σ hspan, π, isGroupData h hB hgen hG hconn hT hef,
      hsurj, hker, hρ, σ₀, hσ₀,
      fun x w => hπσ _ w,
    fun i w => ?_, fun i w => ?_⟩
  · obtain ⟨u, hu⟩ := exists_adicEval_apply_eq (serreAction (Ψ := Ψ) σ) (τ.series (freeE i)) w
    refine ((congrArg π hu).trans (map_add π _ _)).trans ?_
    rw [hτ, show Classical.mk D.a ℂ (freeE i) = Classical.E D.a ℂ i from rfl,
      Classical.envelopingEquiv_E, serreAction_ι, hX, add_zero,
      show serreGen D ℂ (Generators.E i) = genE ℂ (Matrix.of D.a) i from rfl, (hgen i).1]
    exact hπσ _ w
  · obtain ⟨u, hu⟩ := exists_adicEval_apply_eq (serreAction (Ψ := Ψ) σ) (τ.series (freeF i)) w
    refine ((congrArg π hu).trans (map_add π _ _)).trans ?_
    rw [hτ, show Classical.mk D.a ℂ (freeF i) = Classical.F D.a ℂ i from rfl,
      Classical.envelopingEquiv_F, serreAction_ι, hX, add_zero,
      show serreGen D ℂ (Generators.F i) = genF ℂ (Matrix.of D.a) i from rfl, (hgen i).2]
    exact hπσ _ w

end Bridge.FockRosly

end
