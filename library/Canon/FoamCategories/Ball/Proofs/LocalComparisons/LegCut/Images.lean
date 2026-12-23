/-
Images of webs inside a disc and motions run backwards.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Webs
import Canon.Lemmas.FloerLinks.SmallMove.InsideMove

/-!
# Images of webs inside a disc

A homeomorphism that fixes what is off the interior of a disc keeps the segments of a web that
leave the disc and moves those inside.  An isotopy run backwards from its end moves as a fan what
it moves as a fan.

## Main definitions

* `FloerLinks.InnerMoves.reverseIsotopy`: an isotopy run backwards from its end.

## Main results

* `FloerLinks.InnerMoves.innerSegments_imageWeb`,
  `FloerLinks.InnerMoves.outerSegments_imageWeb`,
  `FloerLinks.InnerMoves.isClearOutside_imageWeb`: the segments of an image.
* `FloerLinks.InnerMoves.movesAsFan_reverseIsotopy`: fans run backwards.
-/

noncomputable section

open Set AffineMap GlFoam FoamCat

namespace FloerLinks.InnerMoves

open SmallMove

variable {U : Set (ℝ × ℝ)} {Γ : PlaneWeb} {φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  {hφ : ∀ e, φ '' segment ℝ (Γ.tail e) (Γ.head e) = segment ℝ (φ (Γ.tail e)) (φ (Γ.head e))}

/-- The segments inside an image are the images of those inside. -/
theorem innerSegments_imageWeb (hfix : ∀ x ∉ interior U, φ x = x) :
    innerSegments U (imageWeb Γ φ hφ) =
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) × ℕ => (φ q.1, φ q.2.1, q.2.2)) '' innerSegments U Γ := by
  have hmem := mem_iff_of_fixes φ.injective hfix
  ext q
  constructor
  · rintro ⟨e, ht, hh, rfl⟩
    exact ⟨_, ⟨e, (hmem _).1 ht, (hmem _).1 hh, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨e, ht, hh, rfl⟩, rfl⟩
    exact ⟨e, (hmem _).2 ht, (hmem _).2 hh, rfl⟩

/-- A segment that leaves the disc stands still. -/
theorem ends_eq_of_clearOutside (hfix : ∀ x ∉ interior U, φ x = x) (hΓ : IsClearOutside U Γ)
    {e : Fin Γ.numEdges} (he : Γ.tail e ∉ U ∨ Γ.head e ∉ U) :
    φ (Γ.tail e) = Γ.tail e ∧ φ (Γ.head e) = Γ.head e := by
  obtain ⟨hemp, -⟩ := (hΓ e).resolve_left fun h => he.elim (· h.1) (· h.2)
  exact ⟨hfix _ fun h => eq_empty_iff_forall_notMem.1 hemp _ ⟨left_mem_segment ℝ _ _, h⟩,
    hfix _ fun h => eq_empty_iff_forall_notMem.1 hemp _ ⟨right_mem_segment ℝ _ _, h⟩⟩

/-- The segments that leave the disc are those of the web. -/
theorem outerSegments_imageWeb (hfix : ∀ x ∉ interior U, φ x = x) (hΓ : IsClearOutside U Γ) :
    outerSegments U (imageWeb Γ φ hφ) = outerSegments U Γ := by
  have hmem := mem_iff_of_fixes φ.injective hfix
  ext q
  constructor
  · rintro ⟨e, he, rfl⟩
    have he' : Γ.tail e ∉ U ∨ Γ.head e ∉ U := he.imp (mt (hmem _).2) (mt (hmem _).2)
    obtain ⟨ht, hh⟩ := ends_eq_of_clearOutside hfix hΓ he'
    exact ⟨e, he', Prod.ext ht hh⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨ht, hh⟩ := ends_eq_of_clearOutside hfix hΓ he
    exact ⟨e, he.imp (mt (hmem _).1) (mt (hmem _).1), Prod.ext ht.symm hh.symm⟩

/-- The image is clear outside. -/
theorem isClearOutside_imageWeb (hfix : ∀ x ∉ interior U, φ x = x) (hΓ : IsClearOutside U Γ) :
    IsClearOutside U (imageWeb Γ φ hφ) := by
  have hmem := mem_iff_of_fixes φ.injective hfix
  intro e
  show (φ (Γ.tail e) ∈ U ∧ φ (Γ.head e) ∈ U) ∨ _
  by_cases he : Γ.tail e ∈ U ∧ Γ.head e ∈ U
  · exact .inl ⟨(hmem _).2 he.1, (hmem _).2 he.2⟩
  · obtain ⟨ht, hh⟩ := ends_eq_of_clearOutside hfix hΓ (not_and_or.1 he)
    right
    show segment ℝ (φ (Γ.tail e)) (φ (Γ.head e)) ∩ _ = ∅ ∧
      ((1 / 2 : ℝ) • (φ (Γ.tail e) + φ (Γ.head e)) ∉ U ∨ φ (Γ.tail e) ∉ U ∧ φ (Γ.head e) ∉ U)
    rw [ht, hh]
    exact (hΓ e).resolve_left he

/-- An isotopy run backwards from its end. -/
def reverseIsotopy (ψ : PlaneIsotopy) : PlaneIsotopy :=
  ⟨fun z => (ψ.toFun 1).symm.trans (ψ.toFun (1 - z)), by
    refine ⟨?_, fun x => ?_⟩
    · exact ψ.2.1.comp (f := fun p : ℝ × (ℝ × ℝ) => (1 - p.1, (ψ.toFun 1).symm p.2))
        ((continuous_const.sub continuous_fst).prodMk
          ((ψ.toFun 1).symm.continuous.comp continuous_snd))
    · show ψ.toFun (1 - 0) ((ψ.toFun 1).symm x) = x
      rw [sub_zero, Homeomorph.apply_symm_apply]⟩

/-- Its times. -/
theorem reverseIsotopy_apply (ψ : PlaneIsotopy) (z : ℝ) (x : ℝ × ℝ) :
    (reverseIsotopy ψ).toFun z x = ψ.toFun (1 - z) ((ψ.toFun 1).symm x) := rfl

/-- At the end it undoes the isotopy. -/
theorem reverseIsotopy_one (ψ : PlaneIsotopy) :
    (reverseIsotopy ψ).toFun 1 = (ψ.toFun 1).symm :=
  Homeomorph.ext fun x => by
    rw [reverseIsotopy_apply, sub_self]
    exact ψ.2.2 _

/-- What stands still stands still backwards. -/
theorem reverseIsotopy_fix {ψ : PlaneIsotopy} {x : ℝ × ℝ} (h : ∀ z, ψ.toFun z x = x) (z : ℝ) :
    (reverseIsotopy ψ).toFun z x = x := by
  rw [reverseIsotopy_apply, (Homeomorph.symm_apply_eq _).2 (h 1).symm, h]

/-- The shares made forwards and backwards make up the share. -/
theorem fanHat_add_fanHat (τ P : ℝ) : fanHat (1 - τ) P + fanHat τ P = P := by
  unfold fanHat
  rcases le_total P τ with h₁ | h₁ <;> rcases le_total (1 - P) τ with h₂ | h₂
  · rw [max_eq_left (a := 0) (b := 1 - τ - 1 + P) (by linarith),
      max_eq_left (a := 0) (b := 1 - τ - P) (by linarith),
      max_eq_right (a := 0) (b := τ - 1 + P) (by linarith),
      max_eq_right (a := 0) (b := τ - P) (by linarith)]
    ring
  · rw [max_eq_left (a := 0) (b := 1 - τ - 1 + P) (by linarith),
      max_eq_right (a := 0) (b := 1 - τ - P) (by linarith),
      max_eq_left (a := 0) (b := τ - 1 + P) (by linarith),
      max_eq_right (a := 0) (b := τ - P) (by linarith)]
    ring
  · rw [max_eq_right (a := 0) (b := 1 - τ - 1 + P) (by linarith),
      max_eq_left (a := 0) (b := 1 - τ - P) (by linarith),
      max_eq_right (a := 0) (b := τ - 1 + P) (by linarith),
      max_eq_left (a := 0) (b := τ - P) (by linarith)]
    ring
  · rw [max_eq_right (a := 0) (b := 1 - τ - 1 + P) (by linarith),
      max_eq_right (a := 0) (b := 1 - τ - P) (by linarith),
      max_eq_left (a := 0) (b := τ - 1 + P) (by linarith),
      max_eq_left (a := 0) (b := τ - P) (by linarith)]
    ring

/-- The clock backwards. -/
theorem fanTime_one_sub (z : ℝ) : fanTime (1 - z) = 1 - fanTime z := by
  rcases le_total z (1 / 3) with h | h
  · rw [fanTime_of_le h, fanTime_of_ge (by linarith)]
    ring
  rcases le_total (2 / 3) z with h' | h'
  · rw [fanTime_of_ge h', fanTime_of_le (by linarith)]
    ring
  rw [fanTime_of_mem ⟨h, h'⟩, fanTime_of_mem ⟨by linarith, by linarith⟩]
  ring

/-- **Fans run backwards are fans.** -/
theorem movesAsFan_reverseIsotopy {ψ : PlaneIsotopy} {a b a' b' : ℝ × ℝ}
    (h : MovesAsFan ψ a b a' b') : MovesAsFan (reverseIsotopy ψ) a' b' a b := by
  intro z s hs
  rw [reverseIsotopy_apply, (Homeomorph.symm_apply_eq _).2 (h.apply_one hs).symm, h _ s hs,
    fanTime_one_sub]
  have e₁ := fanHat_add_fanHat (fanTime z) (1 - s)
  have e₂ := fanHat_add_fanHat (fanTime z) s
  rw [show fanHat (1 - fanTime z) (1 - s) = (1 - s) - fanHat (fanTime z) (1 - s) by linarith,
    show fanHat (1 - fanTime z) s = s - fanHat (fanTime z) s by linarith]
  simp only [lineMap_apply_module]
  module

end FloerLinks.InnerMoves

end
