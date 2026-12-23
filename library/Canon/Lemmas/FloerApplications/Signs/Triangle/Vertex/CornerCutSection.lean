/-
Cut sections of a triangle and a disc moved apart and added at the middle vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerWindow
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomCutSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerMoved
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.TurnedInverse
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotation
import Canon.Lemmas.FloerAnalysis.TRI.VertexPieces

/-!
# Sections moved apart and added at the middle vertex

The turn of the punctured strip carries the middle vertex to the first one.  A cut section of a
triangle and a cut section of a disc read at the coordinates of the strip turned to the middle
vertex, moved by `2 T`, add up to a good unknown.  It is the turn of the sum at the first vertex,
for the neck `2 T - log 2 / π`, of a section near the disc and the triangle turned back, so it is
near the turned spliced section, with one constant for all necks.

## Main definitions

* `FarFloer.Signs.turnedFrame`: the glued sections read in the frame of the triangle and turned.
* `FarFloer.Signs.turnedForth`, `FarFloer.Signs.turnedBack`: the turn between the two pieces.

## Main results

* `FarFloer.Signs.turned_pair_eq`: the turned pair at a point of the triangle.
* `FarFloer.Signs.mem_triangleSections_corner_sum`: the sum is a good unknown.
* `FarFloer.Signs.exists_corner_cut_sections`: the sums, bounded and near the spliced section.
-/

open scoped ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory HeegaardFloer
open FloerAnalysis FloerAnalysis.Punctured
open FarFloer.ContactIndependence (triangleSections cornerPoint cornerCoordinate)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Far from the levels of the disc the moved coordinates are late. -/
theorem le_abs_snd_stripPointAtCorner {q : ℝ × ℝ} (hq : q ∈ FloerAnalysis.triangleStrip)
    (hlev : (cornerCoord q).2 < -1) {T N : ℝ}
    (h : N + 2 ≤ |(cornerCoord q).2 + (2 * T - Real.log 2 / π)|) :
    stripPointAtCorner T q ∈ strip ∧ N ≤ |(stripPointAtCorner T q).2| := by
  obtain ⟨-, hmem, -, -, -, hle, hge, -⟩ := deep_facts hq (.inl hlev)
  have hl0 : 0 ≤ Real.log 2 / π := div_nonneg (Real.log_nonneg one_le_two) Real.pi_pos.le
  have hl1 : Real.log 2 / π ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith [Real.log_two_lt_d9, Real.pi_gt_three]
  refine ⟨⟨hmem.1, mem_univ _⟩, ?_⟩
  show N ≤ |(cornerCoordinate q).2 + 2 * T|
  rw [le_abs] at h ⊢
  rcases h with h | h
  · left; linarith
  · right; linarith

/-- A section of the punctured piece turned, as one of the triangle. -/
def turnedForth : PuncturedSections d (isSpaced_vertexPunctures (!true)) p →L[ℝ]
    PuncturedSections d isSpaced_zero p :=
  (turnSections (d := d) (p := p) :
    PuncturedSections d isSpaced_singleton p →L[ℝ] PuncturedSections d isSpaced_singleton p)

/-- The sections on the glued strip read in the frame of the punctured piece and turned. -/
def turnedFrame {T : ℝ} (hL : IsLongNeck (fun k => vertexPunctures (!k)) T) :
    PuncturedSections d (hL.isSpaced fun k => isSpaced_vertexPunctures (!k)) p →L[ℝ]
      PuncturedSections d isSpaced_zero p :=
  turnedForth.comp (frameSections (j := true) (fun k => isSpaced_vertexPunctures (!k))
        (show vertexPunctures (!false) = ∅ from rfl) hL)

/-- The representative at a point is the one in the frame at the coordinate at the puncture. -/
theorem rep_turnedFrame {T : ℝ} (hL : IsLongNeck (fun k => vertexPunctures (!k)) T)
    (v : PuncturedSections d (hL.isSpaced fun k => isSpaced_vertexPunctures (!k)) p) {q : ℝ × ℝ}
    (hq : q ∈ FloerAnalysis.triangleStrip) :
    rep (turnedFrame hL v) q = rep (frameSections (j := true)
      (fun k => isSpaced_vertexPunctures (!k)) (show vertexPunctures (!false) = ∅ from rfl) hL v)
        (cornerCoord q) := by
  rw [← puncturedStrip_zero] at hq
  exact rep_turnSections _ hq

/-- A section of the triangle turned back, as one of the punctured piece. -/
def turnedBack : PuncturedSections d isSpaced_zero p →L[ℝ]
    PuncturedSections d (isSpaced_vertexPunctures (!true)) p :=
  ((turnSections (d := d) (p := p)).symm :
    PuncturedSections d isSpaced_singleton p →L[ℝ] PuncturedSections d isSpaced_singleton p)

/-- Its representative at the coordinate at the puncture is the given one. -/
theorem rep_turnedBack (η : PuncturedSections d isSpaced_zero p) {q : ℝ × ℝ}
    (hq : q ∈ FloerAnalysis.triangleStrip) : rep (turnedBack η) (cornerCoord q) = rep η q := by
  rw [← puncturedStrip_zero] at hq
  exact (rep_symm_turnSections η hq).symm

/-- The turned pair of a moved disc and a triangle turned back, at a point of the triangle. -/
theorem turned_pair_eq {T N : ℝ}
    (hL : IsLongNeck (fun k => vertexPunctures (!k)) T) (hT : N + 4 ≤ T)
    {f : ℝ × ℝ → Fin d → ℂ} (ζ : PuncturedSections d (isSpaced_vertexPunctures (!false)) p)
    (hζ : EqOn (rep ζ) f strip) (hf : ∀ x ∈ strip, N + 1 ≤ |x.2| → f x = 0)
    (η : PuncturedSections d isSpaced_zero p)
    (hη : ∀ q ∈ FloerAnalysis.triangleStrip,
      (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → rep η q = 0)
    {q : ℝ × ℝ} (hq : q ∈ FloerAnalysis.triangleStrip) :
    rep (turnedFrame hL
        (shiftPair (hC := fun k => isSpaced_vertexPunctures (!k)) hL ζ
          (turnedBack η))) q =
      f (cornerCoord q + (0, 2 * T)) + rep η q := by
  have hmaps := turn_mapsTo_puncturedStrip (x := q) (by rwa [puncturedStrip_zero])
  rw [puncturedStrip_zero] at hmaps
  set x := cornerCoord q
  have hx : x ∈ FloerAnalysis.triangleStrip := hmaps
  have hback : rep (turnedBack η) x = rep η q := rep_turnedBack η hq
  refine (rep_turnedFrame hL _ hq).trans ?_
  refine (rep_frame_shiftPair (hC := fun k => isSpaced_vertexPunctures (!k))
    (show vertexPunctures (!false) = ∅ from rfl) (show vertexPunctures (!true) = {0} from rfl) hL ζ
    (turnedBack η) hx).trans ?_
  simp only [GLUA.preSection]
  rw [show x + (0, T) + (0, T) = x + (0, 2 * T) by ext <;> simp; ring,
    show x + (0, T) + (0, -T) = x by ext <;> simp]
  have hxs : x + (0, 2 * T) ∈ strip := ⟨by simpa using hx.1.1, mem_univ _⟩
  rw [hζ hxs, hback]
  congr 1
  · by_cases hle : N + 1 ≤ |(x + (0, 2 * T)).2|
    · rw [hf _ hxs hle, smul_zero]
    · rw [GLUA.leftCutoff_eq_one (by
        have := (abs_lt.1 (not_le.1 hle)).2
        simp only [Prod.snd_add] at this ⊢; linarith), one_smul]
  · by_cases hle : x.2 ≤ -N
    · rw [hη q hq (.inr hle), smul_zero]
    · rw [GLUA.rightCutoff_eq_one (by
        simp only [Prod.snd_add]; linarith [not_le.1 hle]), one_smul]

/-- The sum of a good unknown of the triangle and a moved smooth section of the disc, both
vanishing late, is good. -/
theorem mem_triangleSections_corner_sum {T N : ℝ} (hN : 1 ≤ N) (hT : N + 4 ≤ T)
    {f g : ℝ × ℝ → Fin d → ℂ} {ξ : PuncturedSections d isSpaced_zero p}
    (hf : ∀ x ∈ strip, N + 1 ≤ |x.2| → f x = 0) (hfs : ContDiffOn ℝ ∞ f strip)
    (hg : g ∈ triangleSections d)
    (hgz : ∀ q ∈ FloerAnalysis.triangleStrip, (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → g q = 0)
    (hsum : ∀ q ∈ FloerAnalysis.triangleStrip, rep ξ q = f (cornerCoord q + (0, 2 * T)) + g q) :
    rep ξ ∈ triangleSections d := by
  have hsh : ∀ q ∈ FloerAnalysis.triangleStrip, cornerCoord q + (0, 2 * T) ∈ strip := fun q hq =>
    ⟨by simpa using cornerCoord_fst_mem hq, mem_univ _⟩
  have hlate : ∀ q ∈ FloerAnalysis.triangleStrip, 1 / 4 ≤ |q.2| →
      f (cornerCoord q + (0, 2 * T)) = 0 := fun q hq h => by
    refine hf _ (hsh q hq) ?_
    have := not_lt.1 fun hlt => (not_lt.2 h) (abs_snd_lt_of_cornerCoord_lt (p := q) hlt)
    rw [le_abs]
    left
    simp only [Prod.snd_add]
    linarith
  refine ⟨⟨fun q hq => rep_of_notMem _ fun h => hq ?_, ?_,
    ContactIndependence.convergesAtEnd_zero_of_eventually (R := N) fun q hq hR => ?_,
    ContactIndependence.convergesAtEnd_zero_of_eventually (R := N) fun q hq hR => ?_,
    ContactIndependence.convergesAtEnd_zero_of_eventually (R := 2 * T + N + 2) fun q hq hR => ?_⟩,
    fun t => ?_⟩
  · rwa [puncturedStrip_zero] at h
  · refine ((ContDiffOn.add ((hfs.comp (f := fun q : ℝ × ℝ => cornerCoord q + (0, 2 * T))
      (contDiffOn_cornerCoord.add contDiffOn_const) fun q hq => hsh q hq)) hg.1.2.1)).congr
        fun q hq => ?_
    exact hsum q hq
  · simp at hR
    have hqT : q ∈ FloerAnalysis.triangleStrip := ⟨hq, fun h => by
      rw [mem_singleton_iff.1 h] at hR; simp at hR; linarith⟩
    rw [hsum q hqT, hgz q hqT (.inl (by linarith [neg_le_abs q.2])),
      hlate q hqT (by linarith [neg_le_abs q.2]), add_zero]
  · simp at hR
    have hqT : q ∈ FloerAnalysis.triangleStrip := ⟨hq, fun h => by
      rw [mem_singleton_iff.1 h] at hR; simp at hR; linarith⟩
    rw [hsum q hqT, hgz q hqT (.inl (by linarith [le_abs_self q.2])),
      hlate q hqT (by linarith [le_abs_self q.2]), add_zero]
  · simp at hR
    obtain ⟨hmem, hle⟩ := cornerCoord_cornerPoint_le hq (show q.2 ≤ -1 by linarith)
    show rep ξ (cornerPoint q) = 0
    rw [hsum _ hmem, hgz _ hmem (.inr (by linarith)), hf _ (hsh _ hmem) (by
      rw [le_abs]; right; simp only [Prod.snd_add]; linarith), add_zero]
  · exact ⟨fun k => (rep_mem_edge _ (.inl rfl) : _ ∈ CR.realSubspace d) k,
      fun k => (rep_mem_edge _ (.inr rfl) : _ ∈ CR.realSubspace d) k⟩

variable {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  (P : ∀ k, PuncturedPiece (CR.realSubspace d) (isSpaced_vertexPunctures (!k)) p (G k))

/-- Reading in the frame and turning is bounded independently of the neck. -/
theorem exists_norm_turnedFrame_le :
    ∃ A ≥ (0 : ℝ), ∀ (T : ℝ) (hL : IsLongNeck (fun k => vertexPunctures (!k)) T)
      (v : PuncturedSections d (hL.isSpaced fun k => isSpaced_vertexPunctures (!k)) p),
      ‖turnedFrame hL v‖ ≤ A * ‖v‖ := by
  obtain ⟨K, hK, hKle⟩ := exists_norm_frameSections_le (d := d) (p := p)
    (C := fun k => vertexPunctures (!k)) (hC := fun k => isSpaced_vertexPunctures (!k))
    (j := true) (show vertexPunctures (!false) = ∅ from rfl)
  obtain ⟨U, hU, hUle⟩ := (turnedForth (d := d) (p := p)).bound
  exact ⟨U * K, mul_nonneg hU.le hK, fun T hL v => (hUle (frameSections (j := true)
      (fun k => isSpaced_vertexPunctures (!k)) (show vertexPunctures (!false) = ∅ from rfl)
      hL v)).trans
    ((mul_le_mul_of_nonneg_left (hKle T hL v).1 hU.le).trans_eq (mul_assoc _ _ _).symm)⟩

/-- Turned pairs are bounded and near the turned spliced section, with one constant. -/
theorem exists_norm_turned_pair_le :
    ∃ A ≥ (0 : ℝ), ∀ T ≥ (1 : ℝ), ∀ (hL : IsLongNeck (fun k => vertexPunctures (!k)) T)
      (ζ : PuncturedSections d (isSpaced_vertexPunctures (!false)) p)
      (η : PuncturedSections d (isSpaced_vertexPunctures (!true)) p),
      ‖turnedFrame hL (shiftPair (hC := fun k => isSpaced_vertexPunctures (!k)) hL ζ η)‖ ≤
        A * (‖ζ‖ + ‖η‖) ∧
      ‖turnedFrame hL (shiftPair (hC := fun k => isSpaced_vertexPunctures (!k)) hL ζ η) -
          turnedFrame hL (gluedSection P hL)‖ ≤
        A * (‖ζ - (P false).sol‖ + ‖η - (P true).sol‖) := by
  obtain ⟨B, hB, hBle⟩ := exists_norm_turnedFrame_le (d := d) (p := p)
  obtain ⟨c, hc1, hc⟩ := exists_glue_norm_le p (CR.realSubspace d)
    (C := fun k => vertexPunctures (!k)) (fun k => isSpaced_vertexPunctures (!k))
  obtain ⟨A, hA1, hA⟩ := exists_norm_shiftPair_sub_le (C := fun k => vertexPunctures (!k))
    (hC := fun k => isSpaced_vertexPunctures (!k)) P
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  refine ⟨B * (c + A), mul_nonneg hB (add_nonneg hc0 (zero_le_one.trans hA1)),
    fun T hT hL ζ η => ?_⟩
  constructor
  · refine (hBle T hL _).trans ?_
    rw [mul_assoc B]
    refine mul_le_mul_of_nonneg_left ?_ hB
    refine ((norm_add_le_of_le
      (ContinuousLinearMap.le_of_opNorm_le _ (hc T hT hL false).2.2.1 ζ)
      (ContinuousLinearMap.le_of_opNorm_le _ (hc T hT hL true).2.2.1 η)).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hA1))
      (add_nonneg (norm_nonneg ζ) (norm_nonneg η))
  · rw [← map_sub]
    refine (hBle T hL _).trans ?_
    rw [mul_assoc B]
    exact mul_le_mul_of_nonneg_left ((hA T hT hL ζ η).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc0)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))) hB

/-- **The cut sums at the middle vertex.**  There is a constant so that for cut sections of the
disc and the triangle, for late necks, the sum of the triangle and the moved disc is a good
unknown, bounded by the two and as near the turned spliced section of the neck `2 T - log 2 / π`
as the two are near the zeros, up to any `m`. -/
theorem exists_corner_cut_sections (hp' : p ≠ ⊤) :
    ∃ A ≥ (0 : ℝ), ∀ {N : ℝ}, 1 ≤ N →
      ∀ (η₂ : PuncturedSections d (isSpaced_vertexPunctures (!false)) p)
        (η₁ : PuncturedSections d isSpaced_zero p) {f₂ : ℝ × ℝ → Fin d → ℂ},
      EqOn (rep η₂) f₂ strip → ContDiffOn ℝ ∞ f₂ strip →
      (∀ q ∈ strip, N ≤ |q.2| → f₂ q = 0) →
      rep η₁ ∈ triangleSections d →
      (∀ q ∈ FloerAnalysis.triangleStrip,
        (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → rep η₁ q = 0) →
      ∀ m > 0, ∃ T₁ : ℝ, ∀ T > T₁, ∃ g : PuncturedSections d isSpaced_zero p,
        rep g ∈ triangleSections d ∧
        (∀ q ∈ FloerAnalysis.triangleStrip,
          (cornerCoord q).2 < -1 → rep g q = rep η₁ q + f₂ (stripPointAtCorner T q)) ∧
        (∀ q ∈ FloerAnalysis.triangleStrip, -T ≤ (cornerCoord q).2 → rep g q = rep η₁ q) ∧
        ‖g‖ ≤ A * (‖η₂‖ + ‖turnedBack η₁‖ + m) ∧
        ∀ hL : IsLongNeck (fun k => vertexPunctures (!k)) (T - Real.log 2 / (2 * π)),
          ‖g - turnedFrame hL (gluedSection P hL)‖ ≤
            A * (‖η₂ - (P false).sol‖ + ‖turnedBack η₁ - (P true).sol‖ + m) := by
  obtain ⟨A, hA, hpair⟩ := exists_norm_turned_pair_le P
  refine ⟨A, hA, fun {N} hN η₂ η₁ f₂ hη₂ hs₂ h₂ hs₁ h₁ m hm => ?_⟩
  have hedge : ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → f₂ q ∈ CR.realSubspace d := fun q hq he =>
    hη₂ hq ▸ rep_mem_edge η₂ he
  obtain ⟨s₁, hs₁0, hmov⟩ := exists_tendsto_movedDisc hs₂ h₂ hedge hp'
    (show vertexPunctures (!false) = ∅ from rfl) hη₂ hm
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (eventually_isLongNeck (fun k => vertexPunctures (!k)))
  refine ⟨max (max T₂ (N + 6)) (1 - Real.log s₁ / π) + 1, fun T hT => ?_⟩
  have hl0 : 0 ≤ Real.log 2 / π := div_nonneg (Real.log_nonneg one_le_two) Real.pi_pos.le
  have hl1 : Real.log 2 / π ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith [Real.log_two_lt_d9, Real.pi_gt_three]
  have hT' : T - Real.log 2 / (2 * π) = T - Real.log 2 / π / 2 := by ring
  have hTa : T₂ + 1 < T ∧ N + 7 < T ∧ 2 - Real.log s₁ / π < T := by
    obtain ⟨h, h₃⟩ := max_lt_iff.1 (lt_sub_iff_add_lt.2 hT)
    obtain ⟨h₁, h₂⟩ := max_lt_iff.1 h
    exact ⟨by linarith, by linarith, by linarith⟩
  set T' := T - Real.log 2 / (2 * π) with hT'd
  have h2T : 2 * T' = 2 * T - Real.log 2 / π := by rw [hT']; ring
  have hL : IsLongNeck (fun k => vertexPunctures (!k)) T' := hT₂ T' (by linarith [hTa.1])
  set s := Real.exp (-(π * (2 * T'))) with hs
  have hsle : s ≤ s₁ := by
    rw [← Real.exp_log hs₁0, hs]
    refine Real.exp_le_exp.2 (neg_le.1 ?_)
    rw [mul_comm π, ← div_le_iff₀ Real.pi_pos, neg_div, h2T]
    linarith [hTa.2.1, hTa.2.2]
  obtain ⟨ζ, hζ, hmsm, hmz, hζm⟩ := hmov s ⟨Real.exp_pos _, hsle⟩
  obtain ⟨g, hg⟩ : ∃ g, g = turnedFrame hL
      (shiftPair (hC := fun k => isSpaced_vertexPunctures (!k)) hL ζ (turnedBack η₁)) := ⟨_, rfl⟩
  have hsum : ∀ q ∈ FloerAnalysis.triangleStrip, rep g q =
      movedDisc f₂ (N + 2) s (cornerCoord q + (0, 2 * T')) + rep η₁ q := fun q hq => by
    rw [hg]
    exact turned_pair_eq hL (by linarith [hTa.2.1]) ζ hζ hmz η₁ h₁ hq
  have hdisc : ∀ q ∈ FloerAnalysis.triangleStrip, (cornerCoord q).2 < -1 →
      movedDisc f₂ (N + 2) s (cornerCoord q + (0, 2 * T')) = f₂ (stripPointAtCorner T q) := by
    intro q hq hlev
    have hxs : cornerCoord q + (0, 2 * T') ∈ strip :=
      ⟨by simpa using cornerCoord_fst_mem hq, mem_univ _⟩
    have hxl : cornerCoord q + (0, 2 * T') - (0, 2 * T - Real.log 2 / π) = cornerCoord q := by
      rw [← h2T, add_sub_cancel_right]
    rw [movedDisc]
    split_ifs with hlt
    · have hdeep : (cornerCoord q + (0, 2 * T')).2 - (2 * T - Real.log 2 / π) < -1 := by
        simp only [Prod.snd_add]
        linarith
      obtain ⟨-, hpt⟩ := stripPointAtCorner_cornerInv hxs hdeep
      rw [hxl, cornerInv_cornerCoord hq, ← h2T] at hpt
      rw [hpt]
    · obtain ⟨hmem, hle⟩ := le_abs_snd_stripPointAtCorner hq hlev (T := T) (N := N) (by
        rw [← h2T]
        simpa using not_lt.1 hlt)
      rw [h₂ _ hmem hle]
  refine ⟨g, mem_triangleSections_corner_sum hN (by linarith [hTa.2.1]) hmz hmsm hs₁ h₁ hsum,
    fun q hq hlev => ?_, fun q hq hlev => ?_, ?_, fun hL' => ?_⟩
  · rw [hsum q hq, add_comm, hdisc q hq hlev]
  · rw [hsum q hq, hmz _ ⟨by simpa using cornerCoord_fst_mem hq, mem_univ _⟩ (by
      rw [le_abs]; left; simp only [Prod.snd_add]; linarith [hTa.2.1]), zero_add]
  · have hn : ‖ζ‖ ≤ ‖η₂‖ + m := (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl hζm)
    rw [hg]
    exact ((hpair T' (by linarith [hTa.2.1]) hL ζ (turnedBack η₁)).1).trans
      (mul_le_mul_of_nonneg_left (by linarith) hA)
  · have hn : ‖ζ - (P false).sol‖ ≤ ‖η₂ - (P false).sol‖ + m :=
      (norm_sub_le_norm_sub_add_norm_sub ζ η₂ _).trans (by linarith [hζm])
    rw [hg]
    exact ((hpair T' (by linarith [hTa.2.1]) hL ζ (turnedBack η₁)).2).trans
      (mul_le_mul_of_nonneg_left (by linarith) hA)

end FarFloer.Signs

end
