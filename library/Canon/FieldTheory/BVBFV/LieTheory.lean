/-
BF-like theories from Lie algebras.
-/
import Canon.FieldTheory.BVBFV.BFLikeTheory
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.MasterEquation
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# BF theory and split Chern–Simons theory

The two BF-like theories that come from Lie algebras.

## Main definitions

* `BVBFV.BFLikeTheory.bf`: non-abelian BF theory.
* `BVBFV.BFLikeTheory.splitChernSimons`: split Chern–Simons theory.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {ι : Type} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

open Classical in
/-- The sum over the components by which two fields may be contracted has at most one term. -/
theorem sum_contraction [Fintype ι] [DecidableEq ι] (y z : ι ⊕ ι) (R : Prop) [Decidable R]
    (X : ℝ) : (∑ i, if y = Sum.inl i ∧ z = Sum.inr i ∧ R then X else 0) =
      if (∃ i, y = Sum.inl i ∧ z = Sum.inr i) ∧ R then X else 0 := by
  split_ifs with h
  · obtain ⟨⟨i, hi⟩, hR⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun h => hj (Sum.inl_injective
      (h.1.symm.trans hi.1))) fun h => absurd (Finset.mem_univ i) h, if_pos ⟨hi.1, hi.2, hR⟩]
  · exact Finset.sum_eq_zero fun i _ => if_neg fun h' => h ⟨⟨i, h'.1, h'.2.1⟩, h'.2.2⟩

/-- The sign of the propagator for the shift one. -/
theorem negOnePow_fieldDegree {y : ι ⊕ ι} (h : ∃ i, y = Sum.inl i) :
    (((n : ℤ) + 1) * fieldDegree n y).negOnePow = (-1) ^ (n + 1) := by
  obtain ⟨i, rfl⟩ := h
  rw [show fieldDegree n (Sum.inl i) = 1 from rfl, mul_one]
  exact_mod_cast Int.negOnePow_def _

theorem shiftedDegree_one : shiftedDegree n (1 : ι → ℤ) = fieldDegree n := by
  funext z
  rcases z with i | i <;> rfl

/-- For shifts one the expression of the master equation is that of `Interaction.SatisfiesCME`. -/
theorem masterCoefficient_one [Fintype ι] [DecidableEq ι] (V : Interaction n M ι)
    (w : List (ι ⊕ ι)) (x : M) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    masterCoefficient (1 : ι → ℤ) V.arity V.field (fun t => V.coeffAt t x) w v =
      (-1) ^ (n + 1) * V.bracketCoefficient w x v := by
  unfold masterCoefficient Interaction.bracketCoefficient
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [sum_contraction, shiftedDegree_one]
  split_ifs with h
  · simp only [negOnePow_fieldDegree (h.1.imp fun _ h => h.1), Interaction.termList,
      Interaction.coeffAt]
    push_cast
    ring
  · rw [mul_zero]

namespace BFLikeTheory

variable [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- The interaction of a theory whose shifts are all one. -/
def toInteraction (V : BFLikeTheory n M (1 : ι → ℤ)) : Interaction n M ι where
  Monomial := V.Monomial
  arity := V.arity
  field := V.field
  coeffDegree := V.coeffDegree
  coeff := V.coeff
  degree_eq t := by
    have h : ∀ z, shiftedDegree n (1 : ι → ℤ) z = fieldDegree n z := by rintro (_ | _) <;> rfl
    simpa only [h] using V.degree_eq t
  isSmooth := V.isSmooth
  closed := V.closed

section

variable [Fintype ι] [DecidableEq ι] (V : BFLikeTheory n M (1 : ι → ℤ))

/-- The interaction of a BF-like theory satisfies the master equation. -/
theorem satisfiesCME_toInteraction : V.toInteraction.SatisfiesCME := fun w x q v =>
  (mul_eq_zero.1 ((masterCoefficient_one V.toInteraction w x v).symm.trans
    (V.masterEquation w x q v))).resolve_left (pow_ne_zero _ (by norm_num))

/-- The contraction of a short loop in terms of the interaction. -/
theorem loopCoefficient_toInteraction (w : List (ι ⊕ ι)) (x : M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    V.loopCoefficient w x v = (-1) ^ (n + 1) * V.toInteraction.loopCoefficient w x v := by
  unfold loopCoefficient Interaction.loopCoefficient
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [sum_contraction, shiftedDegree_one]
  by_cases h : (∃ i, V.field t a = Sum.inl i ∧ V.field t b = Sum.inr i) ∧ Function.Bijective σ ∧
      ∀ p, w.get (σ p) = V.field t p.1
  · refine (if_pos h).trans (Eq.trans ?_ (congrArg (_ * ·) (if_pos h).symm))
    rw [negOnePow_fieldDegree (h.1.imp fun _ h => h.1)]
    push_cast
    exact mul_assoc _ _ _
  · exact (if_neg h).trans ((mul_zero _).symm.trans (congrArg (_ * ·) (if_neg h).symm))

/-- A theory is unimodular if its interaction is. -/
theorem isUnimodular_toInteraction : V.toInteraction.IsUnimodular ↔ V.IsUnimodular :=
  forall₄_congr fun w x q v => by
    rw [loopCoefficient_toInteraction, mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num))]

end

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]

variable (n M) in
/-- **Non-abelian BF theory** of the Lie algebra `𝔤`, with `V = ½ ⟨B, [A, A]⟩`, written in a basis
`b`: the sum of `½ f^a_{jk} B_a A^j A^k` with `[b_j, b_k] = f^a_{jk} b_a`.

See more: cmr-perturbative-quantum-gauge p.48
See more: cmr-perturbative-quantum-gauge p.67 -/
def bf (b : Module.Basis ι ℝ 𝔤) : BFLikeTheory n M (1 : ι → ℤ) where
  Monomial := ι × ι × ι
  fintypeMonomial := inferInstance
  arity _ := 3
  field t := ![Sum.inr t.1, Sum.inl t.2.1, Sum.inl t.2.2]
  coeffDegree _ := 0
  coeff t := constantForm (2⁻¹ * b.repr ⁅b t.2.1, b t.2.2⁆ t.1)
  degree_eq t := by simp [Fin.sum_univ_three, shiftedDegree]
  isSmooth _ := isSmoothForm_constantForm _
  closed _ := extDeriv_constantForm _
  masterEquation w x q v := by
    classical
    exact (masterCoefficient_one (Interaction.bf n M b) w x v).trans
      (by rw [satisfiesCME_bf b w x q v, mul_zero])

variable (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M] (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis (ι ⊕ ι) ℝ 𝔤)

/-- **Split Chern–Simons theory** in dimension three, with `V = ⅙ (a, [a, a])` for
`a = ∑ e (inl i) A^i + ∑ e (inr i) B_i`: the Lie algebra `𝔤` has the invariant pairing `B`, and `e` is
a basis adapted to a splitting of `𝔤` into two isotropic subspaces that are dual by `B`.

See more: cmr-perturbative-quantum-gauge p.48 -/
def splitChernSimons [DecidableEq ι] (hB : B.lieInvariant 𝔤)
    (he : LinearMap.BilinForm.toMatrix e B = Matrix.fromBlocks 0 1 1 0) :
    BFLikeTheory 2 M (1 : ι → ℤ) where
  Monomial := (ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι)
  fintypeMonomial := inferInstance
  arity _ := 3
  field t := ![t.1, t.2.1, t.2.2]
  coeffDegree _ := 0
  coeff t := constantForm (6⁻¹ * B (e t.1) ⁅e t.2.1, e t.2.2⁆)
  degree_eq t := by
    have h : ∀ a : ι ⊕ ι, shiftedDegree 2 (1 : ι → ℤ) a = 1 := by rintro (_ | _) <;> rfl
    simp [h]
  isSmooth _ := isSmoothForm_constantForm _
  closed _ := extDeriv_constantForm _
  masterEquation w x q v := by
    have he' : ∀ i j, B (e i) (e j) = Matrix.fromBlocks (0 : Matrix ι ι ℝ) 1 1 0 i j :=
      fun i j => by rw [← he, LinearMap.BilinForm.toMatrix_apply]
    have hsymm : ∀ x y, B x y = B y x := LinearMap.BilinForm.isSymm_def.1
      ((LinearMap.BilinForm.isSymm_iff_basis e).2 fun i j => by
        rw [he', he']
        rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply, eq_comm])
    exact (masterCoefficient_one (Interaction.splitChernSimons M B e) w x v).trans
      (by rw [satisfiesCME_splitChernSimons B e hsymm
        (fun x y z => by rw [← lie_skew, map_neg, LinearMap.neg_apply, hB, neg_neg])
        (fun i j => by simp [he']) (fun i j => by simp [he'])
        (fun i j => by simp [he', Matrix.one_apply]) w x q v, mul_zero])

end BFLikeTheory

end BVBFV
