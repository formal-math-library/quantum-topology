/-
Exchanging neighbouring vertical parts of a picture costs at most one move more than there are
rows.
-/
import Canon.Diagram.MoveBound.Proofs.GridPassing
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Exchange
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Passing.Bend

/-!
# The moves exchanging two neighbouring vertical parts

* `LowDimensionalTopology.GridPicture.IsAdjacent.simplifiesWithin_exchange`: pictures of corner data and of
  the data with two neighbouring vertical parts exchanged differ by at most `n + 1` steps, when
  the levels keep the two parts apart.
-/

open Real Set Grid.RoundStair Diagram Diagram.PlaneDiagram

noncomputable section

namespace LowDimensionalTopology.GridPicture

/-- **Exchanging two neighbouring vertical parts.**  Let every vertical level differ from every
horizontal one, the levels of the two parts differ, and, if an end of one part lies between the
ends of the other, the level of the other be beyond the levels near that part.  Then pictures of
the data and of the exchanged data differ by at most `n + 1` steps, through no more crossings than
the two have. -/
theorem IsAdjacent.simplifiesWithin_exchange {n : ℕ} {K : ℝ} {a b lev : ℤ → ℝ} {q₀ q₁ : ℤ}
    {D D' : PlaneDiagram 1} (h : IsAdjacent n K a b q₀ q₁)
    (hper : ∀ m, lev (m + 2 * n) = lev m) (hvh : ∀ q p, lev (2 * q) ≠ lev (2 * p + 1))
    (hmid : lev (2 * q₀) ≠ lev (2 * q₁))
    (hends : ∀ i j, (i = q₁ ∧ j = q₀ ∨ i = q₀ ∧ j = q₁) →
      (Strictly (b j) (b i) (b (i + 1)) ∨ Strictly (b (j + 1)) (b i) (b (i + 1))) →
      (∀ k ∈ Finset.Icc (-3 : ℤ) 3, lev (2 * j + k) < lev (2 * i)) ∨
        ∀ k ∈ Finset.Icc (-3 : ℤ) 3, lev (2 * i) < lev (2 * j + k))
    (hD : IsPicture n a b lev D) (hD' : IsPicture n (exchange n a q₀ q₁) b lev D') {B : ℕ}
    (hB : D.crossingNumber ≤ B) (hB' : D'.crossingNumber ≤ B) :
    SimplifiesWithin (n + 1) B D D' := by
  have hn : 0 < n := hD.choose_spec.choose_spec.choose_spec.1
  have hP := h.isPassing
  have hS : ∀ x u v : ℝ, Strictly (8 * x) (8 * u) (8 * v) ↔ Strictly x u v := fun x u v => by
    constructor <;> rintro (⟨e, f⟩ | ⟨e, f⟩) <;>
      first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr ⟨by linarith, by linarith⟩
  have hl : IsHeightApart n (spread n a q₀ q₁) (fun q => 8 * b q) lev q₀ q₁ :=
    ⟨hper, fun _ _ q p _ => hvh q p, hmid, fun i j hij hs => hends i j hij (hs.imp
      (hS _ _ _).1 (hS _ _ _).1)⟩
  obtain ⟨g, hg⟩ := hP.exists_isBend hn fun q q' hq => h.corners.sep_snd q q' (by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at hq
    linarith [abs_nonneg (b q - b q')])
  have hK : 0 ≤ K := (abs_nonneg _).trans (h.corners.step_fst 0).2
  have hex : ∀ {d : ℝ}, |d| = 3 / 2 → ∃ E, IsPicture n (pass n (spread n a q₀ q₁) q₀ d)
      (fun q => 8 * b q) lev E := fun hd =>
    exists_isPicture (isLoose_of_isCorners (h.isCorners_pass hd))
      ⟨hper, fun q p _ => hvh q p⟩ hn
  obtain ⟨E, hE⟩ := hex (d := -(3 / 2)) (by norm_num)
  obtain ⟨E', hE'⟩ := hex (d := 3 / 2) (by norm_num)
  have hrows : ∀ q q', b q < b q' ↔ (8 : ℝ) * b q < 8 * b q' := fun q q' =>
    (mul_lt_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 8)).symm
  have hpos : ∀ q p, 0 < (lev (2 * q) - lev (2 * p + 1)) * (lev (2 * q) - lev (2 * p + 1)) :=
    fun q p => mul_self_pos.2 (sub_ne_zero.2 (hvh q p))
  have up : ∀ {f g : ℤ → ℝ} {L : ℝ}, IsCorners n L f g → L ≤ 8 * K + 12 →
      IsCorners n (8 * K + 12) f g := fun hf hL =>
    ⟨hf.periodic_fst, hf.periodic_snd, fun q => ⟨(hf.step_fst q).1, (hf.step_fst q).2.trans hL⟩,
      fun q => ⟨(hf.step_snd q).1, (hf.step_snd q).2.trans hL⟩, hf.sep_fst, hf.sep_snd⟩
  have i₀ : D.PlaneIsotopic E := planeIsotopic_of_isDeformable hD hE
    (isDeformable_of_sameOrder (up h.corners (by linarith)) (h.isCorners_pass (by norm_num))
      h.pass_lt_iff hrows) fun q p _ _ => hpos q p
  have i₁ : D'.PlaneIsotopic E' := planeIsotopic_of_isDeformable hD' hE'
    (isDeformable_of_sameOrder (up h.isCorners_exchange (by linarith))
      (h.isCorners_pass (by norm_num)) h.exchange_lt_iff hrows) fun q p _ _ => hpos q p
  have hc := i₀.crossingNumber_eq
  have hc' := i₁.crossingNumber_eq
  simpa only [zero_add, add_zero] using
    ((SimplifiesWithin.of_planeIsotopic (m := 0) i₀ hB).trans
      (hP.simplifiesWithin hg hl hn hE hE' (B := B) (by omega) (by omega))).trans
      (SimplifiesWithin.of_planeIsotopic (m := 0) i₁.symm (show E'.crossingNumber ≤ B by omega))

end LowDimensionalTopology.GridPicture
