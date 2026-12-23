/-
Two characters of the Hecke algebra and Wenzl's operators of the diagrams with two boxes.
-/
import Canon.Lemmas.Hecke.PermBraid
import Canon.Skein.Hecke.MarkovTrace
import Mathlib.RingTheory.Idempotents

/-!
# Two strands

The Hecke algebra has two characters: one is `0` and the other is `1` at the idempotents.  On two
strands Wenzl's operator is `0` for the row of two boxes and `1` for the column.

## Main definitions and results

* `ComplementaryLemmas.LevelDecomposition.twoCharacters`: the map of the Hecke algebra to `k × k`.
* `ComplementaryLemmas.LevelDecomposition.twoCharacters_idempotent`: it takes the idempotents to `(1, 0)`.
* `ComplementaryLemmas.LevelDecomposition.wenzlGenerator_column`,
  `ComplementaryLemmas.LevelDecomposition.wenzlGenerator_row`: Wenzl's operators.
-/

open Finset YoungDiagram HeckeAlgebra

noncomputable section

namespace ComplementaryLemmas.LevelDecomposition

section Character

variable {k : Type*} [Field k] (x : kˣ) (N n : ℕ)

/-- A character of the braid group: all generators go to `y`. -/
def braidCharacter (y : kˣ) : BraidGroup n →* kˣ :=
  PresentedGroup.toGroup (f := fun _ : Fin (n - 1) => y)
    (BraidGroup.lift_braidRelation_eq_one _ (fun _ _ _ => rfl) fun _ _ _ => rfl)

theorem braidCharacter_sigma (y : kˣ) (i : Fin (n - 1)) :
    braidCharacter n y (BraidGroup.sigma i) = y :=
  PresentedGroup.toGroup.of _

/-- A character of the Hecke algebra: all generators go to a root `y` of the quadratic relation. -/
def character (y : kˣ)
    (hy : (x : k) * y - (x : k)⁻¹ * (y : k)⁻¹ = (x : k) ^ N - ((x : k) ^ N)⁻¹) :
    SlNParam x N n →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨MonoidAlgebra.lift k _ (BraidGroup n)
    ((Units.coeHom _).comp (braidCharacter n y)), by
      rintro _ _ ⟨i⟩
      simp only [map_sub, map_smul, MonoidAlgebra.lift_of, MonoidHom.coe_comp, Function.comp_apply,
        Units.coeHom_apply, map_inv, braidCharacter_sigma, AlgHom.commutes, smul_eq_mul, inv_inv,
        Units.val_inv_eq_inv_val, hy]
      simp⟩

theorem character_generator (y : kˣ) (hy) (i : Fin (n - 1)) :
    character x N n y hy (generator x N n i) = y := by
  show character x N n y hy (RingQuot.mkAlgHom k _ (MonoidAlgebra.single (BraidGroup.sigma i) 1)) =
    (y : k)
  refine (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans ?_
  simp [MonoidAlgebra.lift_single, braidCharacter_sigma]

/-- The character with value `x ^ (N - 1)` on the generators. -/
def symmetric : SlNParam x N n →ₐ[k] k :=
  character x N n (x ^ N * x⁻¹) (by
    have hx : (x : k) ≠ 0 := x.ne_zero
    have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hx
    push_cast
    field_simp)

/-- The character with value `-x ^ (-N - 1)` on the generators. -/
def antisymmetric : SlNParam x N n →ₐ[k] k :=
  character x N n (-(x ^ N * x)⁻¹) (by
    have hx : (x : k) ≠ 0 := x.ne_zero
    have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hx
    push_cast
    field_simp
    ring)

/-- The symmetric character vanishes at the idempotents. -/
theorem symmetric_idempotent (i : Fin (n - 1)) : symmetric x N n (idempotent x N n i) = 0 := by
  have hx : (x : k) ≠ 0 := x.ne_zero
  rw [idempotent, map_smul, map_sub, map_smul, map_smul, map_one, symmetric, character_generator]
  push_cast
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, sub_eq_zero.2, mul_zero]
  field_simp
  ring

/-- The antisymmetric character is `1` at the idempotents. -/
theorem antisymmetric_idempotent (hx : (x : k) ^ (2 * N) + 1 ≠ 0) (i : Fin (n - 1)) :
    antisymmetric x N n (idempotent x N n i) = 1 := by
  have hx0 : (x : k) ≠ 0 := x.ne_zero
  have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hx0
  rw [idempotent, map_smul, map_sub, map_smul, map_smul, map_one, antisymmetric,
    character_generator]
  push_cast
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, inv_mul_eq_one₀ hx]
  field_simp
  ring

/-- The map of the Hecke algebra to `k × k` whose components are the two characters. -/
def twoCharacters : SlNParam x N n →ₐ[k] k × k :=
  (antisymmetric x N n).prod (symmetric x N n)

/-- The idempotents go to `(1, 0)`. -/
theorem twoCharacters_idempotent (hx : (x : k) ^ (2 * N) + 1 ≠ 0) (i : Fin (n - 1)) :
    twoCharacters x N n (idempotent x N n i) = (1, 0) :=
  Prod.ext (antisymmetric_idempotent x N n hx i) (symmetric_idempotent x N n i)

/-- A map of algebras from `k × k` to an algebra that is not zero does not take both `(1, 0)` and
`(0, 1)` to `1`. -/
theorem map_ne_one_of_map_eq_one {A : Type*} [Semiring A] [Nontrivial A] [Algebra k A]
    (Φ : k × k →ₐ[k] A) (h : Φ (1, 0) = 1) : Φ (0, 1) ≠ 1 := fun h2 => by
  have h3 : Φ ((1, 0) * (0, 1)) = 1 := by rw [map_mul, h, h2, mul_one]
  rw [Prod.mk_mul_mk, mul_zero, zero_mul] at h3
  exact zero_ne_one ((map_zero Φ).symm.trans h3)

end Character

section Pair

variable {ι : Type*} {a b : ι} (h : ∀ i, i = a ∨ i = b)
include h

/-- Two idempotents with product `0` are an orthogonal family. -/
theorem orthogonalIdempotents_of_pair {R : Type*} [Semiring R] {z : ι → R}
    (ha : IsIdempotentElem (z a)) (hb : IsIdempotentElem (z b)) (hab : z a * z b = 0)
    (hba : z b * z a = 0) : OrthogonalIdempotents z := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rcases h i with rfl | rfl <;> assumption
  · rcases h i with rfl | rfl <;> rcases h j with rfl | rfl <;>
      first | exact absurd rfl hij | assumption

/-- The sum of a family with two members. -/
theorem finsum_of_pair {M : Type*} [AddCommMonoid M] (hab : a ≠ b) (z : ι → M) :
    ∑ᶠ i, z i = z a + z b := by
  classical
  rw [finsum_eq_sum_of_support_subset z (s := {a, b}) fun i _ => by simpa using h i,
    sum_pair hab]

end Pair

/-- The diagrams of a tableau with two boxes are the empty one, a single box and the last one. -/
theorem cells_one {N K : ℕ} {μ : YoungDiagram} (t : WenzlTableau N K μ 2) :
    (t.1 1).cells = {(0, 0)} := by
  have h1 : (t.1 1).cells.card = 1 := by
    have h := (t.2.2.2.1 0).2
    rw [Fin.castSucc_zero, t.2.1, cells_bot, card_empty, zero_add] at h
    exact h
  obtain ⟨c, hc⟩ := card_eq_one.1 h1
  have h2 : (0, 0) ∈ t.1 1 := (t.1 1).up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2)
    (by rw [← mem_cells, hc]; exact mem_singleton_self c)
  rw [← mem_cells, hc, mem_singleton] at h2
  rw [hc, h2]

/-- The difference of the contents of the second and of the first box, for a diagram that consists
of the first box and the box `c`. -/
theorem content_sub {N K : ℕ} {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ≠ (0, 0))
    (hμ : μ.cells = {(0, 0), c}) (t : WenzlTableau N K μ 2) (i : Fin (2 - 1)) :
    t.content ⟨i + 1, by omega⟩ - t.content ⟨i, by omega⟩ = (c.2 : ℤ) - c.1 := by
  obtain rfl : i = ⟨0, by omega⟩ := Fin.ext (by omega)
  have h0 : (t.1 0).cells = ∅ := by rw [t.2.1, cells_bot]
  have h2 : (t.1 (Fin.last 2)).cells = {(0, 0), c} := by rw [t.2.2.1, hμ]
  change ∑ d ∈ (t.1 (Fin.last 2)).cells \ (t.1 1).cells, ((d.2 : ℤ) - d.1) -
    ∑ d ∈ (t.1 1).cells \ (t.1 0).cells, ((d.2 : ℤ) - d.1) = _
  have e : ({(0, 0), c} : Finset (ℕ × ℕ)) \ {(0, 0)} = {c} := by
    ext d
    simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, h ▸ hc⟩⟩
  rw [h2, cells_one t, h0, e, sdiff_empty, sum_singleton, sum_singleton]
  simp

/-- Wenzl's operator for a row of two boxes is `0`. -/
theorem wenzlGenerator_row (N K : ℕ) {μ : YoungDiagram} (hμ : μ.cells = {(0, 0), (0, 1)})
    (i : Fin (2 - 1)) : wenzlGenerator N K μ 2 i = 0 := by
  refine Finsupp.lhom_ext fun t c => ?_
  have h : t.content ⟨i + 1, by omega⟩ - t.content ⟨i, by omega⟩ = 1 :=
    (content_sub (by simp) hμ t i).trans (by simp)
  simp only [wenzlGenerator, Finsupp.linearCombination_single, LinearMap.zero_apply, h]
  simp

/-- Wenzl's operator for a column of two boxes is the identity, when the quantum integer `[2]` is
not `0`. -/
theorem wenzlGenerator_column {N K : ℕ} (h1 : (andersenUenoParameter N K : ℂ) ^ (4 * N) ≠ 1)
    {μ : YoungDiagram} (hμ : μ.cells = {(0, 0), (1, 0)}) (i : Fin (2 - 1)) :
    wenzlGenerator N K μ 2 i = 1 := by
  refine Finsupp.lhom_ext fun t c => ?_
  have h : t.content ⟨i + 1, by omega⟩ - t.content ⟨i, by omega⟩ = -1 :=
    (content_sub (by simp) hμ t i).trans (by simp)
  simp only [wenzlGenerator, Finsupp.linearCombination_single, h]
  generalize andersenUenoParameter N K = x at h1
  have e1 : (x : ℂ) ^ ((N : ℤ) * 2) = ((x : ℂ) ^ N) ^ 2 := by
    rw [zpow_mul, zpow_natCast, zpow_ofNat]
  rw [mul_comm, pow_mul] at h1
  have hx : (x : ℂ) ^ N ≠ 0 := pow_ne_zero _ x.ne_zero
  simp only [Int.reduceNeg, Int.reduceSub, mul_neg, zpow_neg, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val, e1, neg_neg, Units.val_pow_eq_pow_val, zpow_natCast, mul_one,
    Finsupp.smul_single, smul_eq_mul, ne_eq, Nat.reduceAdd, Nat.add_one_sub_one, Fin.val_eq_zero,
    zero_add, Fin.isValue, Fin.reduceLast, neg_add_cancel, mul_zero, zpow_ofNat, pow_zero,
    Units.val_one, neg_zero, sub_self, zero_div, one_div, inv_eq_zero, OfNat.ofNat_ne_zero,
    not_false_eq_true, Complex.zero_cpow, abs_neg, abs_one, zero_smul, dite_eq_ite, ite_self,
    add_zero, Module.End.one_apply]
  generalize (x : ℂ) ^ N = a at h1 hx
  have h2 : a - a⁻¹ ≠ 0 := fun h2 => h1 (by
    have h3 : a * a = 1 := by rw [← mul_inv_cancel₀ hx, ← sub_eq_zero, ← mul_sub, h2, mul_zero]
    linear_combination (a * a + 1) * h3)
  have h4 : a ^ 2 - (a ^ 2)⁻¹ ≠ 0 := fun h4 => h1 (by
    have h3 : a ^ 2 * a ^ 2 = 1 := by
      rw [← mul_inv_cancel₀ (pow_ne_zero 2 hx), ← sub_eq_zero, ← mul_sub, h4, mul_zero]
    linear_combination h3)
  have h5 : ((a ^ 2)⁻¹ - a ^ 2) / (a - a⁻¹) /
      ((a ^ 2 - (a ^ 2)⁻¹) / (a - a⁻¹) * ((a⁻¹ - a) / (a - a⁻¹))) = 1 := by
    rw [← neg_sub (a ^ 2), ← neg_sub a, neg_div_self h2, mul_neg_one, neg_div, neg_div_neg_eq,
      div_self (div_ne_zero h4 h2)]
  rw [h5, mul_one]

/-- The parameter of `SU(2)` at level `2` is a sixteenth root of unity. -/
theorem andersenUenoParameter_two_two : (andersenUenoParameter 2 2 : ℂ) ^ 8 = -1 := by
  rw [andersenUenoParameter, Units.val_mk0, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

end ComplementaryLemmas.LevelDecomposition
