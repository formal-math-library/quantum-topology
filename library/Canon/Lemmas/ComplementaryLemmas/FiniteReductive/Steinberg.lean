import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.Constituents
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The Steinberg representation of `SL₂` over the field with two elements

The group `SL₂(𝔽₂)` permutes the three nonzero vectors of the plane. Its Steinberg representation is
the space of the functions on these vectors modulo the constant functions.
-/

noncomputable section

open Matrix

namespace ComplementaryLemmas

/-- The action of `SL₂(𝔽₂)` on the lattice of the integral functions on the three nonzero vectors
modulo the constant functions. -/
def steinbergMatrix : SpecialLinearGroup (Fin 2) (ZMod 2) →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun g := of fun i j ↦ if g.1 0 j = 1 ∧ g.1 1 j = 1 then -1 else if g.1 i j = 1 then 1 else 0
  map_one' := by decide
  map_mul' := by decide

variable {Γ : Type*} [Group Γ]

open scoped Classical in
/-- The function on a group with the value `a` at the unit, `b` at the elements of order two and `c`
at the other elements. -/
def valuesByOrder {M : Type*} (a b c : M) (γ : Γ) : M :=
  if γ = 1 then a else if γ * γ = 1 then b else c

variable (e : SpecialLinearGroup (Fin 2) (ZMod 2) ≃* Γ)

theorem valuesByOrder_apply {M : Type*} (a b c : M) (g : SpecialLinearGroup (Fin 2) (ZMod 2)) :
    valuesByOrder a b c (e g) = if g = 1 then a else if g * g = 1 then b else c := by
  simp only [valuesByOrder, ← map_mul, EmbeddingLike.map_eq_one_iff]

variable (K : Type*) [Field K]

/-- The Steinberg representation of a group isomorphic to `SL₂(𝔽₂)`. -/
def steinberg : Representation K Γ (Fin 2 → K) :=
  (toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) K ≃ₐ[K] _).toRingEquiv.toMonoidHom.comp
    ((Int.castRingHom K).mapMatrix.toMonoidHom.comp (steinbergMatrix.comp e.symm.toMonoidHom))

theorem steinberg_apply (g : SpecialLinearGroup (Fin 2) (ZMod 2)) (v : Fin 2 → K) :
    steinberg e K (e g) v = ((steinbergMatrix g).map (Int.castRingHom K)).mulVec v := by
  change ((steinbergMatrix (e.symm (e g))).map (Int.castRingHom K)).mulVec v = _
  rw [e.symm_apply_apply]

/-- The values of the Steinberg character are `2` at the unit, `0` at the elements of order two and
`-1` at those of order three. -/
theorem character_steinberg : (steinberg e K).character = valuesByOrder 2 0 (-1) := by
  have h : ∀ g, (steinbergMatrix g).trace = if g = 1 then 2 else if g * g = 1 then 0 else -1 := by
    decide
  funext γ
  obtain ⟨g, rfl⟩ := e.surjective γ
  have h1 : (steinberg e K).character (e g) =
      ((steinbergMatrix g).map (Int.castRingHom K)).trace := by
    refine (trace_toLin'_eq _).trans ?_
    simp
  rw [h1, valuesByOrder_apply]
  refine (AddMonoidHom.map_trace (Int.castRingHom K) _).symm.trans ?_
  rw [h]
  split_ifs <;> simp

instance isIrreducible_steinberg [CharZero K] : (steinberg e K).IsIrreducible := by
  refine isIrreducible_of_forall _ fun W hW v hv hv0 ↦ ?_
  have h (g) : ((steinbergMatrix g).map (Int.castRingHom K)).mulVec v ∈ W := by
    rw [← steinberg_apply e K]
    exact hW _ v hv
  have hs : steinbergMatrix ⟨!![0, 1; 1, 0], by decide⟩ = !![0, 1; 1, 0] := by decide
  have hr : steinbergMatrix ⟨!![0, 1; 1, 1], by decide⟩ = !![0, -1; 1, -1] := by decide
  have h1 := h ⟨!![0, 1; 1, 0], by decide⟩
  have h2 := h ⟨!![0, 1; 1, 1], by decide⟩
  rw [hs] at h1
  rw [hr] at h2
  refine Submodule.eq_top_iff'.2 fun w ↦ ?_
  by_cases hd : v 0 ^ 2 - v 1 ^ 2 = 0
  · obtain ⟨d, hd'⟩ : ∃ d, d = v 0 ^ 2 - v 0 * v 1 + v 1 ^ 2 := ⟨_, rfl⟩
    have hd0 : d ≠ 0 := by
      rintro rfl
      have h0 : v 0 = 0 := pow_eq_zero_iff four_ne_zero |>.1 (by grind)
      have h1 : v 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination v 0 * h0 - hd)
      exact hv0 (funext fun i ↦ by fin_cases i <;> assumption)
    have e1 : w = ((w 0 * (v 0 - v 1) + w 1 * v 1) / d) • v + ((v 0 * w 1 - v 1 * w 0) / d) •
        (((!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom K)).mulVec v) := by
      funext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> rw [hd'] <;>
        ring
    rw [e1]
    exact W.add_mem (W.smul_mem _ hv) (W.smul_mem _ h2)
  · obtain ⟨d, hd'⟩ : ∃ d, d = v 0 ^ 2 - v 1 ^ 2 := ⟨_, rfl⟩
    rw [← hd'] at hd
    have e1 : w = ((w 0 * v 0 - w 1 * v 1) / d) • v + ((w 1 * v 0 - w 0 * v 1) / d) •
        (((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom K)).mulVec v) := by
      funext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> rw [hd'] <;>
        ring
    rw [e1]
    exact W.add_mem (W.smul_mem _ hv) (W.smul_mem _ h1)

end ComplementaryLemmas
