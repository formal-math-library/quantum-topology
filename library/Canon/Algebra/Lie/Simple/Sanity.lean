/-
Tests for simple Lie algebras.
-/
import Canon.Algebra.Lie.Simple
import Canon.Lemmas.Lie.Sl2Chevalley
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `IsSimpleLieAlgebra`

* The notion is Mathlib's `LieAlgebra.IsSimple`.
* Examples: `sl₂` over a field of characteristic zero, in particular `sl₂(ℂ)`.
* Non-examples: abelian Lie algebras, among them the zero algebra and the Lie algebra of
  dimension one, which has no ideals besides zero and itself; the Lie algebra `gl₂` of all
  `2 × 2` matrices, which is not abelian but has the scalar matrices as an ideal; `sl₂` over
  the field with two elements.
* Properties: a simple Lie algebra is not zero, its centre is zero, it equals its derived
  algebra, and every homomorphism from it is injective or zero.
-/

namespace IsSimpleLieAlgebra.Sanity

open LieAlgebra

section General

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The notion agrees with Mathlib's `LieAlgebra.IsSimple`. -/
theorem iff_isSimple : IsSimpleLieAlgebra R L ↔ LieAlgebra.IsSimple R L :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.non_abelian, h.eq_bot_or_eq_top⟩⟩

/-- An abelian Lie algebra is not simple. -/
theorem not_of_isLieAbelian [IsLieAbelian L] : ¬ IsSimpleLieAlgebra R L :=
  fun h => h.1 inferInstance

/-- The zero Lie algebra is not simple. -/
theorem not_of_subsingleton [Subsingleton L] : ¬ IsSimpleLieAlgebra R L :=
  fun h => h.1 inferInstance

variable {R L}

/-- A simple Lie algebra is not zero. -/
theorem nontrivial (h : IsSimpleLieAlgebra R L) : Nontrivial L := by
  by_contra hn
  have : Subsingleton L := not_nontrivial_iff_subsingleton.1 hn
  exact not_of_subsingleton R L h

/-- The centre of a simple Lie algebra is zero. -/
theorem center_eq_bot (h : IsSimpleLieAlgebra R L) : LieAlgebra.center R L = ⊥ :=
  (h.2 (LieAlgebra.center R L)).resolve_right fun ht =>
    h.1 ((LieAlgebra.isLieAbelian_iff_center_eq_top R L).2 ht)

/-- A simple Lie algebra is perfect: it equals its derived algebra `[L, L]`. -/
theorem lie_top_top_eq_top (h : IsSimpleLieAlgebra R L) :
    ⁅(⊤ : LieIdeal R L), (⊤ : LieIdeal R L)⁆ = ⊤ := by
  refine (h.2 _).resolve_left fun hb => h.1 ?_
  have h1 : IsLieAbelian (⊤ : LieIdeal R L) :=
    (LieSubmodule.lie_abelian_iff_lie_self_eq_bot ⊤).2 hb
  exact (lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv).1 h1

/-- A homomorphism from a simple Lie algebra is injective or zero: its kernel is an ideal. -/
theorem injective_or_eq_zero (h : IsSimpleLieAlgebra R L) {L' : Type*} [LieRing L']
    [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') : Function.Injective f ∨ f = 0 := by
  rcases h.2 f.ker with hk | hk
  · exact Or.inl (f.ker_eq_bot.1 hk)
  · refine Or.inr ?_
    ext x
    have hx : x ∈ f.ker := hk ▸ LieSubmodule.mem_top x
    simpa using hx

end General

section Examples

open SpecialLinear

attribute [local instance] LieRing.ofAssociativeRing

/-- The Lie algebra `sl₂` of matrices of trace zero over a field of characteristic zero is
simple. -/
theorem sl_two (K : Type*) [Field K] [CharZero K] : IsSimpleLieAlgebra K (sl (Fin 2) K) :=
  ⟨(Sl2Chevalley.isSimple K).non_abelian, (Sl2Chevalley.isSimple K).eq_bot_or_eq_top⟩

/-- The complex Lie algebra `sl₂(ℂ)`, of dimension three, is simple. -/
theorem sl_two_complex : IsSimpleLieAlgebra ℂ (sl (Fin 2) ℂ) :=
  sl_two ℂ

/-- A field, as a Lie algebra of dimension one over itself with the commutator bracket, is
abelian. -/
theorem isLieAbelian_field (K : Type*) [Field K] : IsLieAbelian K :=
  ⟨fun x y => by rw [Ring.lie_def, mul_comm, sub_self]⟩

/-- The Lie algebra of dimension one has no Lie ideals besides zero and itself. -/
theorem eq_bot_or_eq_top_field (K : Type*) [Field K] (I : LieIdeal K K) : I = ⊥ ∨ I = ⊤ := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · refine Or.inr ?_
    obtain ⟨x, hx, hx0⟩ : ∃ x, x ∈ I ∧ x ≠ 0 := by
      by_contra hcon
      exact hI ((LieSubmodule.eq_bot_iff I).2 fun m hm => by_contra fun hm0 => hcon ⟨m, hm, hm0⟩)
    rw [eq_top_iff]
    intro y _
    have : y = (y / x) • x := by rw [smul_eq_mul, div_mul_cancel₀ y hx0]
    rw [this]
    exact I.smul_mem _ hx

/-- The Lie algebra of dimension one is not simple, although it has no proper ideals: it is
abelian. -/
theorem not_field (K : Type*) [Field K] : ¬ IsSimpleLieAlgebra K K :=
  fun h => h.1 (isLieAbelian_field K)

/-- The complex Lie algebra of dimension one is not simple. -/
theorem not_complex : ¬ IsSimpleLieAlgebra ℂ ℂ :=
  not_field ℂ

/-- The Lie algebra `gl₂` of all `2 × 2` matrices is not abelian. -/
theorem not_isLieAbelian_matrix_two (K : Type*) [Field K] :
    ¬ IsLieAbelian (Matrix (Fin 2) (Fin 2) K) := by
  intro hab
  have h1 : ⁅(Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) K),
      (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) K)⁆ = 0 := hab.trivial _ _
  have h2 := congrFun (congrFun h1 0) 0
  simp [Ring.lie_def] at h2

/-- The Lie algebra `gl₂` of all `2 × 2` matrices, which is not abelian, is not simple: the
scalar matrices lie in its centre. -/
theorem not_matrix_two (K : Type*) [Field K] :
    ¬ IsSimpleLieAlgebra K (Matrix (Fin 2) (Fin 2) K) := by
  intro h
  have hc := center_eq_bot h
  have h1 : (1 : Matrix (Fin 2) (Fin 2) K) ∈ LieAlgebra.center K (Matrix (Fin 2) (Fin 2) K) := by
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
    intro x
    rw [Ring.lie_def, mul_one, one_mul, sub_self]
  rw [hc, LieSubmodule.mem_bot] at h1
  exact one_ne_zero h1

/-- Over the field with two elements `sl₂` is not simple: there the matrix `h` is the identity
matrix, which lies in the centre. -/
theorem not_sl_two_zmod_two : ¬ IsSimpleLieAlgebra (ZMod 2) (sl (Fin 2) (ZMod 2)) := by
  intro hs
  have hc := center_eq_bot hs
  have h1 : Sl2Chevalley.h (ZMod 2) ∈ LieAlgebra.center (ZMod 2) (sl (Fin 2) (ZMod 2)) := by
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
    intro x
    rw [Sl2Chevalley.decomp (ZMod 2) x, add_lie, add_lie, smul_lie, smul_lie, smul_lie,
      lie_self, ← lie_skew, Sl2Chevalley.lie_h_f, ← lie_skew (Sl2Chevalley.e (ZMod 2)),
      Sl2Chevalley.lie_h_e]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  rw [hc, LieSubmodule.mem_bot] at h1
  have h2 := congrArg (fun z : sl (Fin 2) (ZMod 2) => z.val 0 0) h1
  simp [Sl2Chevalley.h, val_singleSubSingle] at h2

end Examples

end IsSimpleLieAlgebra.Sanity
