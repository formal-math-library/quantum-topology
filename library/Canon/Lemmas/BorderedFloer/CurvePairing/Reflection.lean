/-
The type D structure of curves carried by the reflection that glues two solid boundaries.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.Positions
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Winding

/-!
# Reflected collections

The map `w ↦ (-w).swap` of the punctured torus carries the step in the direction `d` to the one in
the direction `3 - d`, so the curve of a word to the curve of the word `3 - d`.  So if each curve
of a collection is a position of the image of a curve under a map `H (-w).swap`, its type D
structure is the one of the words `3 - d` of the first collection read through `H` moved across the
reflection, with the same local systems.

## Main statements

* `BorderedFloer.CurvePairing.negSwap_wordCurve`: the reflected word.
* `BorderedFloer.CurvePairing.isTypeDOfCurves_reflected_words`: reflected collections.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open PuncturedTorus CurveUniqueness

/-- The reflection of a point and a lattice point. -/
theorem negSwap_add_latticePoint (x : ℝ × ℝ) (p : ℤ × ℤ) :
    (-(x + latticePoint p)).swap = (-x).swap + latticePoint (-p.2, -p.1) := by
  ext <;> simp [latticePoint, add_comm]

/-- The reflection of a closed curve is closed. -/
theorem isClosedCurve_negSwap {γ : ℝ → ℝ × ℝ} (h : IsClosedCurve γ) :
    IsClosedCurve fun t => (-γ t).swap := by
  obtain ⟨hc, ⟨p, hp⟩, ha⟩ := h
  refine ⟨continuous_swap.comp hc.neg, ⟨(-p.2, -p.1), fun t => ?_⟩, fun t q e => ?_⟩
  · simp only [hp, negSwap_add_latticePoint]
  · refine ha t (-q.2, -q.1) ?_
    have := congrArg (fun x : ℝ × ℝ => (-x).swap) e
    simpa [latticePoint, Prod.ext_iff] using this

/-- The reflection keeps free homotopy. -/
theorem isFreelyHomotopic_negSwap {γ γ' : ℝ → ℝ × ℝ} (h : IsFreelyHomotopic γ γ') :
    IsFreelyHomotopic (fun t => (-γ t).swap) fun t => (-γ' t).swap := by
  obtain ⟨F, p, hF, hc, h0, h1⟩ := h
  refine ⟨fun u t => (-F u t).swap, (-p.2, -p.1), continuous_swap.comp hF.neg, fun u hu => ?_,
    by simp [h0], fun t => by simp only [h1, negSwap_add_latticePoint]⟩
  exact (isClosedCurve_negSwap ⟨hF.comp (continuous_const.prodMk continuous_id), hc u hu⟩).2

/-- The reflected word is reduced. -/
theorem isReducedWord_three_sub {k : ℕ} {w : Fin (k + 1) → ZMod 4} (hw : IsReducedWord w) :
    IsReducedWord fun i => 3 - w i := fun i e => by
  have key : ∀ a b : ZMod 4, 3 - b = 3 - a + 2 → b = a + 2 := by decide
  exact hw i (key _ _ e)

/-- The reflection of the curve of a word is the curve of the reflected word, one square away. -/
theorem negSwap_wordCurve {k : ℕ} (w : Fin (k + 1) → ZMod 4) (t : ℝ) :
    (-wordCurve w t).swap = wordCurve (fun i => 3 - w i) t + latticePoint (-1, -1) := by
  let J : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := -(LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap
  have hJ : ∀ x : ℝ × ℝ, J x = (-x).swap := fun x => by ext <;> simp [J]
  have hstep : ∀ d : ZMod 4, J (stepVector d) = stepVector (3 - d) := fun d => by
    have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by revert d; decide
    rw [hJ]
    rcases hd with rfl | rfl | rfl | rfl <;> simp +decide [stepVector]
  have hhalf : J (1 / 2, 1 / 2) = (1 / 2, 1 / 2) + latticePoint (-1, -1) := by
    rw [hJ]
    ext <;> simp [latticePoint] <;> norm_num
  rw [← hJ]
  simp only [wordCurve, wordVertex, map_add, map_smul, map_sum, hstep, hhalf]
  abel

/-- Positions of the images of a collection under `H (-w).swap` have the type D structure of the
reflected words of the collection read through `T`, if `T` is `H` seen across the reflection. -/
theorem isTypeDOfCurves_reflected_words {r : ℕ} {C D : Fin r → DecoratedCurve}
    {H : ℝ × ℝ → ℝ × ℝ} {T : ℝ × ℝ ≃ₜ ℝ × ℝ} (hT : ∀ x, H (-x).swap = (-T.symm x).swap)
    (hCD : ∀ c, (C c).IsImage (fun x => H (-x).swap) (D c)) {k : Fin r → ℕ}
    {w : ∀ c, Fin (k c + 1) → ZMod 4} (hw : ∀ c, IsReducedWord (w c))
    (hword : ∀ c, IsFreelyHomotopic (fun t => T.symm ((C c).curve t)) (wordCurve (w c))) :
    IsTypeDOfCurves (wordTypeD (fun c i => 3 - w c i) (fun c => isReducedWord_three_sub (hw c))
      fun c => (C c).monodromy) D (Homeomorph.refl (ℝ × ℝ)) := by
  refine isTypeDOfCurves_of_parallel (k := k) (rk := fun c => (C c).rank)
    (w := fun c i => 3 - w c i) (Φ := fun c => (C c).monodromy)
    (fun c => isReducedWord_three_sub (hw c))
    ⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => by simp⟩
    (wordTypeD (fun c i => 3 - w c i) (fun c => isReducedWord_three_sub (hw c))
      fun c => (C c).monodromy)
    (fun _ => rfl) rfl (CurveExistence.isHomotopyEquivalent_refl _) fun c => ?_
  have key : IsFreelyHomotopic (fun t => H (-(C c).curve t).swap)
      (wordCurve fun i => 3 - w c i) := by
    simp only [hT]
    have h := isFreelyHomotopic_negSwap (hword c)
    simp only [negSwap_wordCurve] at h
    exact isFreelyHomotopic_trans h (isFreelyHomotopic_symm
      (isFreelyHomotopic_add (isClosedCurve_wordCurve fun i => 3 - w c i) (-1, -1)))
  obtain ⟨-, -, e, ⟨h, he⟩ | ⟨h, he⟩⟩ := hCD c
  · exact ⟨e, Or.inl ⟨isFreelyHomotopic_trans (isFreelyHomotopic_symm h) key, he⟩⟩
  · have hback := isFreelyHomotopic_reverse (isFreelyHomotopic_trans (isFreelyHomotopic_symm h) key)
    simp only [neg_neg] at hback
    exact ⟨e, Or.inr ⟨hback, he⟩⟩

end BorderedFloer.CurvePairing
