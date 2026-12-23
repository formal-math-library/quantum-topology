import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Subgroup
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The coordinates of each degree and the Lie algebra

For a positively graded Hopf algebra the generators of degree `x` are as many as the dimension
of the point derivations that see only the degree `x`. When the grading comes from conjugation by
a torus, these are the tangent vectors of weight `x` for the adjoint action, so the coordinates
of the unipotent radical of a Borel subgroup are counted by the positive roots.

## Main results

* `Generators.finrank_degreeDerivations`: the number of generators of each degree.
* `CharacterAction.mem_degreeDerivations_iff`: derivations of one degree are eigenvectors.
* `HopfAlgebra.pointConjugation_eq`: conjugation of functions, as a product of points.
* `CharacterAction.mem_degreeDerivations_conjugation_iff`: the adjoint weight spaces.
-/

noncomputable section

open scoped TensorProduct

universe u v w

namespace PositiveGradedBialgebra

open HopfAlgebra

section Count

variable {k : Type*} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {X : Type w} [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} (𝒜 : X → Submodule k H)

/-- The point derivations that vanish outside the degree `x`. -/
def degreeDerivations (x : X) : Submodule k (PointDerivation k H) where
  carrier := {ξ | ∀ y, y ≠ x → ∀ h ∈ 𝒜 y, PointDerivation.toForm k H ξ h = 0}
  add_mem' {ξ η} hξ hη y hy h hh := by
    rw [map_add, LinearMap.add_apply, hξ y hy h hh, hη y hy h hh, add_zero]
  zero_mem' y _ h _ := by rw [map_zero, LinearMap.zero_apply]
  smul_mem' c ξ hξ y hy h hh := by
    rw [map_smul, LinearMap.smul_apply, hξ y hy h hh, smul_zero]

variable {𝒜} [GradedAlgebra 𝒜] {I : Type*} (G : Generators (k := k) 𝒜 I)

/-- A derivation of one degree is determined by its values on the generators of that degree. -/
theorem Generators.derivation_ext (hA : IsPositiveGrading deg 𝒜) {x : X}
    {ξ : PointDerivation k H} (hξ : ξ ∈ degreeDerivations 𝒜 x)
    (h0 : ∀ i, G.degree i = x → PointDerivation.toForm k H ξ (G.elem i) = 0) : ξ = 0 := by
  refine PointDerivation.ext fun a => ?_
  rw [map_zero, LinearMap.zero_apply]
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [map_zero]
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | @homogeneous y a =>
    by_cases hy0 : y = 0
    · subst hy0
      obtain ⟨c, hc⟩ := Submodule.mem_one.mp (hA.zero_le a.2)
      rw [← hc, Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero]
    refine LinearMap.mem_ker.mp
      ((G.le_sup y hy0).trans (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)) a.2)
    · rintro _ ⟨p, q, -, hp, hq, b, hb, c, hc, rfl⟩
      simp [PointDerivation.toForm_mul, hA.counit_eq_zero hp hb, hA.counit_eq_zero hq hc]
    · rintro _ ⟨i, hi, rfl⟩
      by_cases hix : G.degree i = x
      · exact h0 i hix
      · exact hξ _ hix _ (G.elem_mem i)

/-- For each generator there is a derivation of its degree dual to it. -/
theorem Generators.exists_derivation_form (hA : IsPositiveGrading deg 𝒜) (i : I) :
    ∃ ξ ∈ degreeDerivations 𝒜 (G.degree i), PointDerivation.toForm k H ξ (G.elem i) = 1 ∧
      ∀ j, j ≠ i → PointDerivation.toForm k H ξ (G.elem j) = 0 := by
  obtain ⟨φ, hφne, hφdec, hφi, hφj⟩ := G.exists_form i
  have hφ1 : φ 1 = 0 := hφne 0 (G.degree_ne_zero i).symm 1 (SetLike.one_mem_graded 𝒜)
  have hder : ∀ a b : H, φ (a * b) =
      Coalgebra.counit a * φ b + φ a * Coalgebra.counit b := by
    intro a b
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, hp, hq]; ring
    | @homogeneous y a =>
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]; ring
      | @homogeneous z b =>
        by_cases hy : y = 0
        · subst hy
          obtain ⟨c, hc⟩ := Submodule.mem_one.mp (hA.zero_le a.2)
          simp [← hc, Algebra.algebraMap_eq_smul_one, hφ1]
        by_cases hz : z = 0
        · subst hz
          obtain ⟨c, hc⟩ := Submodule.mem_one.mp (hA.zero_le b.2)
          simp [← hc, Algebra.algebraMap_eq_smul_one, hφ1, mul_comm]
        have : φ ((a : H) * b) = 0 := by
          by_cases hi : y + z = G.degree i
          · exact hφdec _ (Submodule.subset_span ⟨y, z, hi, hy, hz, a, a.2, b, b.2, rfl⟩)
          · exact hφne _ hi _ (SetLike.mul_mem_graded a.2 b.2)
        simp [this, hA.counit_eq_zero hy a.2, hA.counit_eq_zero hz b.2]
  exact ⟨PointDerivation.mk φ hder, fun y hy h hh => hφne y hy h hh, hφi, hφj⟩

/-- The values on the generators of degree `x`. -/
def Generators.derivationValues (x : X) :
    degreeDerivations 𝒜 x →ₗ[k] ({i : I // G.degree i = x} → k) :=
  LinearMap.pi fun i => (LinearMap.applyₗ (G.elem i.1)) ∘ₗ PointDerivation.toForm k H ∘ₗ
    (degreeDerivations 𝒜 x).subtype

/-- The derivations of degree `x` are the families of values on its generators. -/
theorem Generators.derivationValues_bijective [Finite I] (hA : IsPositiveGrading deg 𝒜) (x : X) :
    Function.Bijective (G.derivationValues x) := by
  classical
  have : Fintype I := Fintype.ofFinite I
  constructor
  · rw [injective_iff_map_eq_zero]
    intro ξ hξ
    exact Subtype.ext (G.derivation_ext hA ξ.2 fun i hi => congrFun hξ ⟨i, hi⟩)
  · intro c
    choose ξ hξ hξi hξj using G.exists_derivation_form hA
    refine ⟨∑ i : {i : I // G.degree i = x},
      c i • (⟨ξ i.1, by have := hξ i.1; rwa [i.2] at this⟩ : degreeDerivations 𝒜 x), funext fun j => ?_⟩
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [Generators.derivationValues, hξi]
    · intro i _ hij
      simp [Generators.derivationValues,
        hξj i.1 j.1 fun e => hij (Subtype.ext e.symm)]
    · simp

include G in
/-- The number of generators of degree `x` is the dimension of the derivations of degree `x`. -/
theorem Generators.finrank_degreeDerivations [Finite I] (hA : IsPositiveGrading deg 𝒜) (x : X) :
    Module.finrank k (degreeDerivations 𝒜 x) = Nat.card {i : I // G.degree i = x} := by
  have : Fintype {i : I // G.degree i = x} := Fintype.ofFinite _
  rw [(LinearEquiv.ofBijective _ (G.derivationValues_bijective hA x)).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end Count

namespace CharacterAction

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (T : CharacterAction k H X)

/-- The automorphism of the functions given by a rational point of the torus. -/
def moveFunctions (s : Multiplicative X →* k) : H →ₐ[k] H :=
  pointHom (T.act ((algebraMap k H : k →* H).comp s) (universalPoint k H))

/-- A rational point of the torus multiplies the functions of degree `y` by its value. -/
theorem moveFunctions_of_mem (s : Multiplicative X →* k) {y : X} {h : H}
    (hh : h ∈ T.grading y) :
    T.moveFunctions s h = s (Multiplicative.ofAdd y) • h := by
  rw [moveFunctions, T.pointHom_act_apply, T.mem_grading.mp hh, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp), pointHom_universalPoint, Algebra.smul_def, mul_comm]
  rfl

variable [DecidableEq X]

/-- The derivations of degree `x` are the eigenvectors with eigenvalue `x`. -/
theorem mem_degreeDerivations_iff
    (hsep : ∀ x y : X, (∀ s : Multiplicative X →* k,
      s (Multiplicative.ofAdd x) = s (Multiplicative.ofAdd y)) → x = y)
    (x : X) (ξ : PointDerivation k H) :
    ξ ∈ degreeDerivations T.grading x ↔ ∀ (s : Multiplicative X →* k) (h : H),
      PointDerivation.toForm k H ξ (T.moveFunctions s h) =
        s (Multiplicative.ofAdd x) * PointDerivation.toForm k H ξ h := by
  constructor
  · intro hξ s h
    induction h using DirectSum.Decomposition.inductionOn T.grading with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb, mul_add]
    | @homogeneous y a =>
      rw [T.moveFunctions_of_mem s a.2, map_smul, smul_eq_mul]
      by_cases hy : y = x
      · exact congrArg (fun z => s (Multiplicative.ofAdd z) * PointDerivation.toForm k H ξ a) hy
      · rw [hξ y hy a a.2, mul_zero, mul_zero]
  · intro H' y hy h hh
    by_contra h0
    refine hy (hsep y x fun s => ?_)
    have := H' s h
    rw [T.moveFunctions_of_mem s hh, map_smul, smul_eq_mul] at this
    exact mul_right_cancel₀ h0 this

end CharacterAction

end PositiveGradedBialgebra

namespace HopfAlgebra

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The constant point of a rational point. -/
def constantPoint (R : Type*) [CommRing R] [Algebra k R] (g : H →ₐ[k] k) : Points k H R :=
  Points.ofAlgHom k H ((Algebra.ofId k R).comp g)

/-- Conjugation of functions by a rational point, as a product of points. -/
theorem pointConjugation_eq (g : H →ₐ[k] k) :
    pointConjugation g = PositiveGradedBialgebra.pointHom
      (constantPoint H g * universalPoint k H * (constantPoint H g)⁻¹) := by
  open PositiveGradedBialgebra in
  have hu : pointHom (universalPoint k H) = AlgHom.id k H := rfl
  have hc : ∀ g : H →ₐ[k] k, pointHom (constantPoint H g) = (Algebra.ofId k H).comp g :=
    fun g => rfl
  have hl : ∀ g : H →ₐ[k] k, leftShift g = pointHom (constantPoint H g * universalPoint k H) := by
    intro g
    refine AlgHom.ext fun a => ?_
    rw [pointHom_mul, hu, hc]
    simp only [leftShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
    | tmul x y => simp [Algebra.smul_def]
  have hr : ∀ g : H →ₐ[k] k, rightShift g = pointHom (universalPoint k H * constantPoint H g) := by
    intro g
    refine AlgHom.ext fun a => ?_
    rw [pointHom_mul, hu, hc]
    simp only [rightShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
    | tmul x y => simp [Algebra.smul_def, mul_comm]
  have hinv : constantPoint H (pointInv g) = (constantPoint H g)⁻¹ := by
    refine Units.ext (WithConv.ext ?_)
    rfl
  have hcomp : pointsMap k H (leftShift g) (universalPoint k H * constantPoint H (pointInv g)) =
      constantPoint H g * universalPoint k H * (constantPoint H g)⁻¹ := by
    rw [map_mul, hinv]
    congr 1
    · refine Units.ext (WithConv.ext ?_)
      exact (AlgHom.comp_id _).trans (hl g)
    · rw [map_inv]
      refine congrArg Inv.inv (Units.ext (WithConv.ext (AlgHom.ext fun a => ?_)))
      exact AlgHom.commutes (leftShift g) _
  rw [← hcomp, pointConjugation, hr]
  rfl

end HopfAlgebra

namespace PositiveGradedBialgebra.CharacterAction

open HopfAlgebra

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {torus : H →ₐc[k] AddMonoidAlgebra k X} {I : Ideal H} [I.IsHopfIdeal k]
  (hn : IsNormalised torus I)

/-- The automorphism of the functions of the subgroup is conjugation in the whole group. -/
theorem moveFunctions_conjugation (s : Multiplicative X →* k) (a : H) :
    (conjugation hn).moveFunctions s (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk I (pointConjugation
        ((AddMonoidAlgebra.lift k k X s).comp (torus : H →ₐ[k] AddMonoidAlgebra k X)) a) := by
  have h1 := subgroupPoints_act hn ((algebraMap k (H ⧸ I) : k →* H ⧸ I).comp s)
    (universalPoint k (H ⧸ I))
  have h2 : constantPoint (H ⧸ I)
      ((AddMonoidAlgebra.lift k k X s).comp (torus : H →ₐ[k] AddMonoidAlgebra k X)) =
      torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X)
        ((algebraMap k (H ⧸ I) : k →* H ⧸ I).comp s) := by
    rw [constantPoint, torusPoint, ← AlgHom.comp_assoc]
    congr 2
    exact algHom_ext_single fun x => by simp [Algebra.ofId_apply]
  have h3 : pointsMap k H (Ideal.Quotient.mkₐ k I) (constantPoint H
      ((AddMonoidAlgebra.lift k k X s).comp (torus : H →ₐ[k] AddMonoidAlgebra k X)) *
      universalPoint k H * (constantPoint H
      ((AddMonoidAlgebra.lift k k X s).comp (torus : H →ₐ[k] AddMonoidAlgebra k X)))⁻¹) =
      subgroupPoints I ((conjugation hn).act ((algebraMap k (H ⧸ I) : k →* H ⧸ I).comp s)
        (universalPoint k (H ⧸ I))) := by
    rw [h1, map_mul, map_mul, map_inv, ← h2]
    rfl
  rw [pointConjugation_eq]
  exact (DFunLike.congr_fun (congrArg (fun p => pointHom p) h3) a).symm

variable [DecidableEq X]

/-- The derivations of degree `x` of the subgroup are its tangent vectors of weight `x` for the
adjoint action of the torus. -/
theorem mem_degreeDerivations_conjugation_iff
    (hsep : ∀ x y : X, (∀ s : Multiplicative X →* k,
      s (Multiplicative.ofAdd x) = s (Multiplicative.ofAdd y)) → x = y)
    (x : X) (ξ : PointDerivation k (H ⧸ I)) :
    ξ ∈ degreeDerivations (conjugation hn).grading x ↔ ∀ (s : Multiplicative X →* k) (a : H),
      PointDerivation.toForm k (H ⧸ I) ξ (Ideal.Quotient.mk I (pointConjugation
        ((AddMonoidAlgebra.lift k k X s).comp (torus : H →ₐ[k] AddMonoidAlgebra k X)) a)) =
        s (Multiplicative.ofAdd x) *
          PointDerivation.toForm k (H ⧸ I) ξ (Ideal.Quotient.mk I a) := by
  rw [mem_degreeDerivations_iff _ hsep]
  refine forall_congr' fun s => ?_
  rw [Ideal.Quotient.mk_surjective.forall]
  refine forall_congr' fun a => ?_
  rw [moveFunctions_conjugation]

end PositiveGradedBialgebra.CharacterAction
