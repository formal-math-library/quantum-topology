import Canon.Jacobi.GaussianIntegral
import Canon.Lemmas.Jacobi.Forest.Deframe
import Canon.Lemmas.Jacobi.StrutComponents
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# A series on which the removal of struts acts by scalars is Gaussian

Removing a strut is a derivation of the algebra of coloured open diagrams. On `exp (½ ∑ Λ x y
s_{xy})` it acts by lowering the degree and multiplying by an entry of `Λ`. When it acts in the
same way on a series `G`, it kills the perturbation `exp (-½ ∑ Λ x y s_{xy}) ⊔ G`, which then has
no strut components.

## Main results

* `Aarhus.isGaussian_of_removeChord`: such a series is Gaussian.
-/

noncomputable section

namespace Aarhus

open Jacobi TangleSpace TangleDiagram SmallDiagram colouredOpenAlgebra

variable {K : Type*} [Field K] [CharZero K] {p : ℕ}

/-- The multiple by which the removal of a strut with colours `a`, `b` acts on the exponential of
the quadratic with matrix `A`: half the entry on the diagonal, the entry elsewhere. -/
def strutScalar (A : Matrix (Colour p) (Colour p) K) (a b : Colour p) : K :=
  if a = b then 2⁻¹ * A a a else A a b

omit [CharZero K] in
/-- The strut scalar of the negated matrix is the negated strut scalar. -/
theorem strutScalar_neg (A : Matrix (Colour p) (Colour p) K) (a b : Colour p) :
    strutScalar (-A) a b = -strutScalar A a b := by
  unfold strutScalar
  split_ifs <;> simp

variable (K) in
omit [CharZero K] in
/-- Removing a strut from a strut. -/
theorem removeChord_colouredStrut (a b x y : Colour p) :
    removeChord (colourKinds_ne_circledAsterisk p) a b (colouredStrut K x y) =
      if chordFeet x y = chordFeet a b then 1 else 0 := by
  have h0 : (TangleDiagram.empty (Colour p)).numLegs ≠ chordFeet a b := fun e => by
    have h := congrArg (fun n : Colour p → ℕ => ∑ s, n s) e
    simp [sum_chordFeet, TangleDiagram.numLegs, TangleDiagram.empty] at h
  rw [colouredStrut, removeChord_of, splitSum_of_connected _ _
      (TangleSpace.connected_strandChord x y),
    LinearMap.comp_apply, LinearMap.lsmul_apply, LinearMap.comp_apply, LinearMap.lsmul_apply,
    chordCount_of, chordCount_of (D := TangleDiagram.empty (Colour p)),
    if_neg (c := _ ∧ (TangleDiagram.empty (Colour p)).numLegs = _) (fun h => h0 h.2), zero_smul,
    add_zero,
    numLegs_strandChord_eq, ite_smul, zero_smul, one_smul]
  exact if_congr ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩ rfl rfl

/-- Removing a strut from the quadratic. -/
theorem removeChord_quadratic {A : Matrix (Colour p) (Colour p) K} (hA : A.IsSymm)
    (a b : Colour p) :
    removeChord (colourKinds_ne_circledAsterisk p) a b
        ((2 : K)⁻¹ • ∑ x, ∑ y, A x y • colouredStrut K x y) =
      strutScalar A a b • (1 : TangleSpace K (colourKinds p)) := by
  classical
  have hfeet : ∀ x y : Colour p, chordFeet x y = chordFeet a b ↔
      (x, y) ∈ ({(a, b), (b, a)} : Finset (Colour p × Colour p)) := fun x y => by
    have hcomm : ∀ u v : Colour p, chordFeet u v = chordFeet v u := fun u v =>
      funext fun s => Nat.add_comm _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun h => ?_, ?_⟩
    · rcases le_total a b with hab | hab <;> rcases le_total x y with hxy | hxy
      · exact Or.inl ((chordFeet_injective hab hxy h).imp Eq.symm Eq.symm)
      · obtain ⟨h1, h2⟩ := chordFeet_injective hab hxy ((hcomm y x).trans h)
        exact Or.inr ⟨h2.symm, h1.symm⟩
      · obtain ⟨h1, h2⟩ := chordFeet_injective hab hxy (h.trans (hcomm a b))
        exact Or.inr ⟨h1.symm, h2.symm⟩
      · obtain ⟨h1, h2⟩ := chordFeet_injective hab hxy
          (((hcomm y x).trans h).trans (hcomm a b))
        exact Or.inl ⟨h2.symm, h1.symm⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact hcomm _ _
  simp only [map_smul, map_sum, removeChord_colouredStrut, hfeet, smul_ite, smul_zero]
  rw [← Finset.sum_product', ← Finset.sum_filter, Finset.univ_product_univ,
    Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_smul, smul_smul]
  congr 1
  unfold strutScalar
  split_ifs with h
  · subst h
    simp
  · rw [Finset.sum_pair fun e => h (congrArg Prod.fst e), hA.apply a b]
    ring

omit [CharZero K] in
/-- Removing a strut is a derivation of the algebra of coloured open diagrams. -/
theorem removeChord_mul (a b : Colour p) (x y : TangleSpace K (colourKinds p)) :
    removeChord (colourKinds_ne_circledAsterisk p) a b (x * y) =
      removeChord (colourKinds_ne_circledAsterisk p) a b x * y +
        x * removeChord (colourKinds_ne_circledAsterisk p) a b y :=
  removeChord_stack (colourKinds_free p) _ a b x y

omit [CharZero K] in
/-- Removing a strut from an element of degree `0` gives zero. -/
theorem removeChord_of_degree_zero (a b : Colour p) {x : TangleSpace K (colourKinds p)}
    (hx : x ∈ degreePart K (colourKinds p) 0) :
    removeChord (colourKinds_ne_circledAsterisk p) a b x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [of_iso (iso_empty_of_degree_eq_zero D hD), removeChord_of_empty]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- Removing a strut from a term of the exponential of a quadratic. -/
theorem removeChord_component_quadraticExp {A : Matrix (Colour p) (Colour p) K} (hA : A.IsSymm)
    (a b : Colour p) (d : ℕ) :
    removeChord (colourKinds_ne_circledAsterisk p) a b
        (GradedCompletion.component _ (d + 1) (quadraticExp A)) =
      strutScalar A a b • GradedCompletion.component _ d (quadraticExp A) := by
  obtain ⟨q, hq⟩ : ∃ q, q = (2 : K)⁻¹ • ∑ x, ∑ y, A x y • colouredStrut K x y := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = strutScalar A a b := ⟨_, rfl⟩
  have h1 : removeChord (colourKinds_ne_circledAsterisk p) a b q = c • 1 := by
    rw [hq, hc, removeChord_quadratic hA]
  have hpow : ∀ n : ℕ, removeChord (colourKinds_ne_circledAsterisk p) a b (q ^ (n + 1)) =
      ((n + 1 : ℕ) : K) • c • q ^ n := by
    intro n
    induction n with
    | zero => rw [pow_one, h1, Nat.cast_one, one_smul, pow_zero]
    | succ n ih =>
      rw [pow_succ, removeChord_mul, ih, h1, smul_mul_assoc, smul_mul_assoc, ← pow_succ,
        mul_smul_comm, mul_one, Nat.cast_succ (n + 1), add_smul, one_smul]
  have hcomp : ∀ e, GradedCompletion.component _ e (quadraticExp A) =
      algebraMap ℚ K ((e.factorial : ℚ)⁻¹) • q ^ e := fun e =>
    hq ▸ GradedCompletion.component_exp_ofHomogeneous_one _ e
  rw [hcomp, hcomp, map_smul, hpow, ← hc, smul_smul, smul_comm c, smul_smul, smul_smul]
  congr 1
  have h : ((d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.succ_ne_zero
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, map_mul, map_inv₀, map_natCast,
    mul_right_comm ((((d + 1 : ℕ)) : K))⁻¹, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr d.succ_ne_zero),
    one_mul]

/-- **A series on which removing struts acts as on `exp (½ ∑ Λ x y s_{xy})` is Gaussian.** -/
theorem isGaussian_of_removeChord {Λ : Matrix (Colour p) (Colour p) K}
    {G : GradedCompletion (degreePart K (colourKinds p))} (hΛ : Λ.IsSymm)
    (hG : ∀ a b d, removeChord (colourKinds_ne_circledAsterisk p) a b
        (GradedCompletion.component _ (d + 1) G) =
      strutScalar Λ a b • GradedCompletion.component _ d G) :
    IsGaussian Λ G := by
  refine ⟨hΛ, fun d => mem_span_legsOnVertices_of_removeChord_eq_zero fun a b => ?_⟩
  cases d with
  | zero => exact removeChord_of_degree_zero a b (GradedCompletion.component_mem _ _)
  | succ d =>
    rw [gaussianPerturbation, GradedCompletion.component_mul, map_sum]
    simp only [removeChord_mul]
    rw [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ']
    have h0 : ∀ z : GradedCompletion (degreePart K (colourKinds p)),
        removeChord (colourKinds_ne_circledAsterisk p) a b (GradedCompletion.component _ 0 z) = 0 :=
      fun z => removeChord_of_degree_zero a b (GradedCompletion.component_mem 0 z)
    simp only [removeChord_component_quadraticExp hΛ.neg, hG, strutScalar_neg, h0, zero_mul,
      mul_zero, zero_add, neg_mul, smul_mul_assoc, mul_smul_comm, neg_smul, Finset.sum_neg_distrib,
      neg_add_cancel]

end Aarhus
