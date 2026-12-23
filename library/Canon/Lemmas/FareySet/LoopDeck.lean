/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FareySet.LiftEnds

/-!
# The deck transformation of a closed curve

A closed curve, read as a periodic path, lifts to the universal cover, and one period moves the
lift by a deck transformation.  It is defined up to conjugation, does not change when the curve is
moved through closed curves, and becomes its inverse when the curve is run backwards.

## Main definitions

* `FareySet.IsLoopDeck`: the deck transformation of a lift of a closed curve.

## Main results

* `FareySet.IdealTriangulation.exists_isLoopDeck`, `FareySet.IsLoopDeck.exists_eq_conj`: existence
  and uniqueness up to conjugation.
* `FareySet.IsLoopDeck.comp`: changes of parameter.
* `FareySet.IdealTriangulation.exists_isLoopDeck_homotopy`: invariance under homotopy.
-/

open Filter Topology Set

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} [Group G] {E : Type*} [TopologicalSpace E]
  [MulAction G E]

/-- The deck transformation `g` moves some lift of the periodic path `f` by one period. -/
def IsLoopDeck (p : E → S) (f : ℝ → S) (g : G) : Prop :=
  ∃ K : ℝ → E, Continuous K ∧ (∀ t, p (K t) = f t) ∧ ∀ t, K (t + 1) = g • K t

variable {p : E → S} {f : ℝ → S} {g g' : G}

omit [TopologicalSpace S] in
/-- A period of a changed parameter moves the lift by the same transformation or its inverse. -/
theorem IsLoopDeck.comp (h : IsLoopDeck p f g) {φ : ℝ → ℝ} (hφ : Continuous φ) {d : ℝ}
    (hd : d = 1 ∨ d = -1) (hstep : ∀ t, φ (t + 1) = φ t + d) :
    IsLoopDeck p (f ∘ φ) g ∨ IsLoopDeck p (f ∘ φ) g⁻¹ := by
  obtain ⟨K, hK, hKp, hKg⟩ := h
  rcases hd with rfl | rfl
  · exact Or.inl ⟨K ∘ φ, hK.comp hφ, fun t => hKp _, fun t => by
      simp only [Function.comp_apply, hstep, hKg]⟩
  · refine Or.inr ⟨K ∘ φ, hK.comp hφ, fun t => hKp _, fun t => ?_⟩
    simp only [Function.comp_apply, hstep]
    rw [eq_inv_smul_iff, ← hKg, neg_add_cancel_right]

namespace IdealTriangulation

variable {C : Type*} [CircularOrder C] [MulAction G C] {ι : Type*} [SimplyConnectedSpace E]
  {cusp : C → Filter E} (T : IdealTriangulation G p cusp ι)

include T in
/-- A periodic path has a deck transformation. -/
theorem exists_isLoopDeck (hf : Continuous f) (hper : Function.Periodic f 1) :
    ∃ g : G, IsLoopDeck p f g := by
  obtain ⟨K, hK, hKp⟩ := T.exists_lift hf
  obtain ⟨g, hg⟩ := T.exists_smul_eq_lift hK (hK.comp (continuous_id.add continuous_const))
    (fun t => by rw [hKp, Function.comp_apply, hKp]; exact (hper t).symm)
  exact ⟨g, K, hK, hKp, fun t => (hg t).symm⟩

include T in
/-- The deck transformation of a path is unique up to conjugation. -/
theorem exists_eq_conj (h : IsLoopDeck p f g) (h' : IsLoopDeck p f g') :
    ∃ k : G, g' = k * g * k⁻¹ := by
  obtain ⟨K, hK, hKp, hKg⟩ := h
  obtain ⟨K', hK', hKp', hKg'⟩ := h'
  obtain ⟨k, hk⟩ := T.exists_smul_eq_lift hK hK' fun t => by rw [hKp, hKp']
  have := T.isQuotientCoveringMap.isCancelSMul
  refine ⟨k, eq_mul_inv_iff_mul_eq.2 (IsCancelSMul.right_cancel _ _ (K 0) ?_)⟩
  rw [mul_smul, mul_smul, hk 0, ← hKg' 0, ← hKg 0, ← hk]

include T in
/-- **Homotopic closed paths share a deck transformation.** -/
theorem exists_isLoopDeck_homotopy {H : ℝ × ℝ → S} (hH : Continuous H)
    (hper : ∀ t s, H (t + 1, s) = H (t, s)) :
    ∃ g : G, ∀ s, IsLoopDeck p (fun t => H (t, s)) g := by
  obtain ⟨K, hK, hKp⟩ := T.exists_lift hH
  obtain ⟨g, hg⟩ := T.exists_smul_eq_lift hK
    (hK.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
    (fun q => by
      rw [Function.comp_apply, hKp, hKp]
      exact (hper q.1 q.2).symm)
  exact ⟨g, fun s => ⟨fun t => K (t, s), by fun_prop, fun t => hKp _,
    fun t => (hg (t, s)).symm⟩⟩

end IdealTriangulation

end FareySet
