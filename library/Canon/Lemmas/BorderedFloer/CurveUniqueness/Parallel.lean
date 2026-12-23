/-
Parallel closed curves in the punctured torus.
-/
import Canon.Lemmas.BorderedFloer.PuncturedTorus.TorusChange

/-!
# Parallel curves

Two closed curves are parallel when one is freely homotopic to the other or to its reversal.
Being parallel is an equivalence that preserves being a proper power, and reduced words with parallel
curves differ by a rotation, after a reversal if the curves run oppositely.

## Main definitions

* `BorderedFloer.CurveUniqueness.IsParallel`: freely homotopic up to reversal.

## Main statements

* `BorderedFloer.CurveUniqueness.IsParallel.isProperPower_iff`: parallel curves are proper powers together.
* `BorderedFloer.CurveUniqueness.exists_pos_of_parallel`: reduced words with parallel curves.
-/

open scoped ContDiff

namespace BorderedFloer.CurveUniqueness

open PuncturedTorus

variable {γ γ' γ'' : ℝ → ℝ × ℝ}

/-- The closed curves are freely homotopic once one of them may be reversed. -/
def IsParallel (γ γ' : ℝ → ℝ × ℝ) : Prop :=
  IsFreelyHomotopic γ γ' ∨ IsFreelyHomotopic γ fun t => γ' (-t)

/-- A closed curve is parallel to itself. -/
theorem isParallel_refl (h : IsClosedCurve γ) : IsParallel γ γ :=
  Or.inl (isFreelyHomotopic_refl h)

/-- Parallelism is symmetric. -/
theorem IsParallel.symm (h : IsParallel γ γ') : IsParallel γ' γ := by
  rcases h with h | h
  · exact Or.inl (isFreelyHomotopic_symm h)
  · exact Or.inr (by simpa using isFreelyHomotopic_reverse (isFreelyHomotopic_symm h))

/-- Parallelism is transitive. -/
theorem IsParallel.trans (h : IsParallel γ γ') (h' : IsParallel γ' γ'') : IsParallel γ γ'' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (isFreelyHomotopic_trans h h')
  · exact Or.inr (isFreelyHomotopic_trans h h')
  · exact Or.inr (isFreelyHomotopic_trans h (isFreelyHomotopic_reverse h'))
  · exact Or.inl (isFreelyHomotopic_trans h (by simpa using isFreelyHomotopic_reverse h'))

/-- Regularly homotopic curves are freely homotopic. -/
theorem isFreelyHomotopic_of_isRegularlyHomotopic (h : IsRegularlyHomotopic γ γ') :
    IsFreelyHomotopic γ γ' := by
  obtain ⟨F, p, hF, -, hc, h0, h1⟩ := h
  exact ⟨F, p, hF, fun u hu => (hc u hu).1.2, h0, h1⟩

/-- An immersed curve run backwards is immersed. -/
theorem isImmersedCurve_reverse (h : IsImmersedCurve γ) : IsImmersedCurve fun t => γ (-t) :=
  ⟨isClosedCurve_reverse h.1, h.2.1.comp contDiff_neg, fun t => by
    rw [deriv_comp_neg]
    exact neg_ne_zero.2 (h.2.2 _)⟩

/-- The free homotopy class of a periodic curve is a proper power. -/
theorem isProperPower_of_isPeriodic {c : DecoratedCurve} (h : c.IsPeriodic) : c.IsProperPower := by
  obtain ⟨δ, n, hn, hδ, hr⟩ := h
  exact ⟨δ, n, hn, hδ, isFreelyHomotopic_of_isRegularlyHomotopic hr⟩

/-- A curve parallel to a proper power is one. -/
theorem IsParallel.isProperPower {c c' : DecoratedCurve} (h : IsParallel c.curve c'.curve)
    (hc : c.IsProperPower) : c'.IsProperPower := by
  obtain ⟨δ, n, hn, hδ, hcδ⟩ := hc
  rcases h.symm with h | h
  · exact ⟨δ, n, hn, hδ, isFreelyHomotopic_trans h hcδ⟩
  · refine ⟨_, n, hn, isImmersedCurve_reverse hδ, isFreelyHomotopic_trans h ?_⟩
    simpa [mul_neg] using isFreelyHomotopic_reverse hcδ

/-- Parallel curves are proper powers together. -/
theorem IsParallel.isProperPower_iff {c c' : DecoratedCurve} (h : IsParallel c.curve c'.curve) :
    c.IsProperPower ↔ c'.IsProperPower :=
  ⟨h.isProperPower, h.symm.isProperPower⟩

/-- A curve whose class is no proper power is not null-homotopic. -/
theorem not_isFreelyHomotopic_const {c : DecoratedCurve} (hc : ¬ c.IsProperPower) (x : ℝ × ℝ) :
    ¬ IsFreelyHomotopic c.curve fun _ => x := fun h =>
  hc ((PuncturedTorus.isProperPower_iff c).2
    ⟨1, 2, le_rfl, by rw [(isNullHomotopic_iff c.isImmersed.1).1 ⟨x, h⟩, one_pow]⟩)

/-- A reduced word read backwards with every step turned round is reduced. -/
theorem isReducedWord_rev {k : ℕ} {w : Fin (k + 1) → ZMod 4} (hw : IsReducedWord w) :
    IsReducedWord fun i => w (Fin.rev i) + 2 := fun i e => by
  have key : ∀ a b : ZMod 4, a + 2 = b + 2 + 2 → b = a + 2 := by decide
  refine hw (Fin.rev (i + 1)) ?_
  rw [← key _ _ e]
  congr 1
  rw [← Fin.last_sub, ← Fin.last_sub]
  abel

/-- Reduced words with parallel curves: the letters of one are those of the other, rotated, and
turned round in the opposite order when the curves run oppositely. -/
theorem exists_pos_of_parallel {k k' : ℕ} {w : Fin (k + 1) → ZMod 4} {w' : Fin (k' + 1) → ZMod 4}
    (hw : IsReducedWord w) (hw' : IsReducedWord w') (d : Bool)
    (h : if d then IsFreelyHomotopic (wordCurve w) (wordCurve w')
      else IsFreelyHomotopic (wordCurve w) fun t => wordCurve w' (-t)) :
    ∃ pos : Fin (k + 1) ≃ Fin (k' + 1), (∀ i, w' (pos i) = if d then w i else w i + 2) ∧
      ∀ i, pos (i + 1) = if d then pos i + 1 else pos i - 1 := by
  cases d
  · simp only [Bool.false_eq_true, if_false] at h ⊢
    obtain ⟨rfl, s, hs⟩ := exists_rotation_of_isFreelyHomotopic hw (isReducedWord_rev hw')
      (isFreelyHomotopic_trans h (isFreelyHomotopic_wordCurve_reverse w'))
    refine ⟨(Equiv.subRight s).trans Fin.revPerm, fun i => ?_, fun i => ?_⟩
    · have key : ∀ a b : ZMod 4, a + 2 = b → a = b + 2 := by decide
      exact key _ _ (by simpa using hs (i - s))
    · simp only [Equiv.trans_apply, Equiv.subRight_apply, Fin.revPerm_apply, ← Fin.last_sub]
      abel
  · simp only [if_true] at h ⊢
    obtain ⟨rfl, s, hs⟩ := exists_rotation_of_isFreelyHomotopic hw hw' h
    refine ⟨Equiv.subRight s, fun i => by simpa using hs (i - s), fun i => ?_⟩
    simp only [Equiv.subRight_apply]
    abel

end BorderedFloer.CurveUniqueness
