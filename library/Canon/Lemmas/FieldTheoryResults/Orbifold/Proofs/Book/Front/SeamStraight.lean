/-
The reading of the seam in straight coordinates, and thin members moved along the time.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.SlabShift
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.MarkedBlock
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Thinning

/-!
# The seam in straight coordinates

Over the safe rows of the page the gauges of the straight coordinates are the identity.  So next
to the seam the chart at the seam, followed by the surgery map, is the straight coordinates of the
same point of the page at the time of its normal coordinate, and a slab shift carries the thin
members at the seam to given times, affinely in the normal coordinate.

## Main results

* `FieldTheoryResults.Orbifold.exists_compact_seamPages`: the rows lie in one compact set of straight points.
* `FieldTheoryResults.Orbifold.bookChart_seamPage`: the chart at the seam in straight coordinates.
* `FieldTheoryResults.Orbifold.exists_slabShift_seamChart`: **the shift of what is at the seam**.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (bookChart straightPoint straightDomain pagePoint)

universe w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

/-- The strands begin at the slots. -/
theorem centres_zero (W : List (Fin (n - 1) × Bool)) :
    Model.centres W 0 = fun k : Fin n => ((k : ℕ) : ℂ) :=
  funext fun k => Braid.strand_zero W k

/-- The scaling of the height keeps the point of the page. -/
theorem seamPage_scaleNormal (a : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    seamPage a (scaleNormal s x) = seamPage a x := by
  simp [seamPage, scaleNormal]

/-- **The rows of the page lie in one compact set of straight points**, on which the gauges are
the identity. -/
theorem exists_compact_seamPages (n : ℕ) :
    ∃ Z : Set ℂ, IsCompact Z ∧ Z ⊆ straightDomain (fun k : Fin n => ((k : ℕ) : ℂ)) ∧
      (∀ z ∈ Z, Cell.bookPoint (fun k : Fin n => ((k : ℕ) : ℂ)) z = z) ∧
      ∀ {a g : ℕ}, a + g ≤ n → ∀ x ∈ holedRect g, seamPage a x ∈ Z := by
  refine ⟨Icc (-1 / 2 : ℝ) ((n : ℝ) - 1 / 2) ×ℂ Icc (-1 / 2) (1 / 2) ∩
    {z | ∀ k : Fin n, 1 / 10 ≤ ‖z - (k : ℕ)‖}, ?_, ?_, ?_, fun {a g} ha x hx => ?_⟩
  · refine (isCompact_Icc.reProdIm isCompact_Icc).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const
      (continuous_id.sub continuous_const).norm
  · rintro z ⟨⟨⟨h0, h0'⟩, h2, h2'⟩, hk⟩
    have hp := Model.one_lt_peak n
    have hre : |z.re - Model.mid n| ≤ (n : ℝ) / 2 := by
      rw [abs_le]; constructor <;> simp only [Model.mid] <;> linarith
    have him : |z.im| ≤ 1 / 2 := abs_le.2 ⟨by linarith, h2'⟩
    refine ⟨max_lt_iff.2 ⟨?_, ?_⟩, fun k hseg => ?_⟩
    · rw [div_lt_one (Model.halfWide_pos n)]
      simp only [Complex.sub_re, Complex.ofReal_re, Model.halfWide]
      linarith
    · simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      have hq : 0 < 1 - 1 / Model.peak n := sub_pos.2 ((div_lt_one (by linarith)).2 hp)
      have h3 : |z.re - Model.mid n| * ((1 - 1 / Model.peak n) / Model.halfWide n) ≤
          1 - 1 / Model.peak n := by
        rw [mul_div_assoc', div_le_iff₀ (Model.halfWide_pos n)]
        nlinarith [show |z.re - Model.mid n| ≤ Model.halfWide n by
          simp only [Model.halfWide]; linarith]
      have h4 : |z.im| / Model.peak n ≤ (1 / 2) / Model.peak n :=
        div_le_div_of_nonneg_right him (by linarith)
      have h5 : (1 / 2 : ℝ) / Model.peak n < 1 / Model.peak n :=
        div_lt_div_of_pos_right (by norm_num) (by linarith)
      linarith
    · have h := (convex_closedBall ((k : ℕ) : ℂ) (1 / 20)).segment_subset ?_ ?_ hseg
      · rw [Metric.mem_closedBall, dist_eq_norm] at h
        linarith [hk k]
      all_goals
        simp [Model.position, Model.norm_slitDir]
  · rintro z ⟨⟨⟨h0, h0'⟩, h2, h2'⟩, hk⟩
    have hn : (0 : ℝ) < (n : ℝ) / 2 + 1 / 4 := by positivity
    rw [Cell.bookPoint, Model.push_of_far _ hk, Model.straighten_of_rect]
    refine max_le ?_ ?_
    · rw [div_le_one hn, abs_le]
      simp only [Complex.sub_re, Complex.ofReal_re, Model.mid]
      constructor <;> linarith
    · rw [div_le_one (by norm_num), abs_le]
      simp only [Complex.sub_im, Complex.ofReal_im]
      constructor <;> linarith
  · obtain ⟨-, hk⟩ := seamPage_safe (n := n) ha hx
    obtain ⟨-, ⟨h0, h0'⟩, h2, -⟩ := hx
    have hn : (a : ℝ) + g ≤ n := by exact_mod_cast ha
    have ha0 : (0 : ℝ) ≤ a := a.cast_nonneg
    exact ⟨⟨⟨by simp only [seamPage]; linarith, by simp only [seamPage]; linarith⟩, h2⟩, hk⟩

variable {W : List (Fin (n - 1) × Bool)}
  {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {f : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  (P : Presentation φ w t d V.orientation f) (hW : ∀ z, monodromy W z = monodromy w z)
  {tm : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (h₀ : ∀ t ≤ δ, tm t = 0)
  (h₁ : ∀ t, 1 - δ ≤ t → tm t = W.length)
include hW hδ h₀ h₁

/-- **The chart at the seam in straight coordinates.** -/
theorem bookChart_seamPage (hδ' : δ ≤ 1 / 4) {a g : ℕ} (ha : a + g ≤ n)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : scaleNormal 0 x ∈ holedRect g) (ht : x 1 ∈ Ioo (-δ) δ) :
    bookChart P.quot W tm ((seamPage a x).re, (seamPage a x).im, x 1) =
      P.surgery (Knot.stereoInv (seamChart w a x)) := by
  obtain ⟨Z, -, hZd, hZi, hZ⟩ := exists_compact_seamPages n
  have hzZ : seamPage a x ∈ Z := seamPage_scaleNormal a 0 x ▸ hZ ha _ hx
  set z := seamPage a x with hz
  have hz0 : z ∈ straightDomain (Model.centres W 0) := (centres_zero W).symm ▸ hZd hzZ
  have hpg : pagePoint W 0 z = z := by
    rw [pagePoint, turnInv_of_nonpos W le_rfl, centres_zero, hZi z hzZ]
  show bookChart P.quot W tm (Cell.toSpace z (x 1)) = _
  rcases le_or_gt 0 (x 1) with h | h
  · have htm : tm (x 1) = 0 := h₀ _ ht.2.le
    have hmem := Cell.pagePoint_mem hz0
    rw [Cell.bookChart_toSpace (Cell.quot_one P hW) (h₀ 0 hδ.le) (h₁ 1 (by linarith))
      (t := ⟨x 1, h, by linarith [ht.2]⟩) (by rwa [htm]),
      P.quot_eq_book _ (by simp only [htm]; exact hmem.2)]
    simp only [htm]
    rw [book_eq_seamBook (pageInterior_subset_page n hmem) hmem.1 h, hpg]
    rfl
  · have htm : tm (x 1 + 1) = W.length := h₁ _ (by linarith [ht.1])
    have hz1 : z ∈ straightDomain (Model.centres W (W.length : ℝ)) := by
      rwa [Cell.centres_length, Cell.straightDomain_comp]
    have hmem := Cell.pagePoint_mem hz1
    have hmon : monodromy w (pagePoint W (W.length : ℝ) z) = z := by
      rw [← hW, pagePoint, monodromy, turn_turnInv, Cell.centres_length, Cell.bookPoint_comp,
        centres_zero, hZi z hzZ]
    rw [← Cell.bookChart_add_int P.quot z (x 1) 1, Int.cast_one,
      Cell.bookChart_toSpace (Cell.quot_one P hW) (h₀ 0 hδ.le) (h₁ 1 (by linarith))
        (t := ⟨x 1 + 1, by linarith [ht.1], by linarith⟩) (by rwa [htm]),
      P.quot_eq_book _ (by simp only [htm]; exact hmem.2)]
    simp only [htm]
    rw [book_eq_seamBook_prev (pageInterior_subset_page n hmem) hmem.1 h.le, hmon]
    rfl

/-- **The shift of what is at the seam.**  The points at the seam over the rows with normal
coordinate in `[α, β]` go by one oriented diffeomorphism to their straight points of the page at
the times of `[c, d']`, affinely in the normal coordinate. -/
theorem exists_slabShift_seamChart (htm : ContDiff ℝ ∞ tm) (hδ' : δ ≤ 1 / 4) {α β c d' : ℝ}
    (hα : -δ < α) (hαβ : α < β) (hβ : β < δ) (hc : -δ < c) (hcd : c < d') (hd : d' < δ) :
    ∃ Ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier,
      V.orientation.Preserves V.orientation Ψ ∧
      ∀ {a g : ℕ}, a + g ≤ n → ∀ x : EuclideanSpace ℝ (Fin 3), scaleNormal 0 x ∈ holedRect g →
        x 1 ∈ Icc α β → Ψ (P.surgery (Knot.stereoInv (seamChart w a x))) =
          bookChart P.quot W tm ((seamPage a x).re, (seamPage a x).im,
            c + (d' - c) / (β - α) * (x 1 - α)) := by
  obtain ⟨Z, hZ, hZd, -, hmem⟩ := exists_compact_seamPages n
  have hD : IsOpen (straightDomain (Model.centres W 0)) := isOpen_iff_eventually.2 fun z hz =>
    Cell.eventually_mem_straightDomain (c := fun _ => Model.centres W 0) continuousAt_const
      continuousAt_id hz
  obtain ⟨Ψ, hΨ, hshift, -⟩ := exists_slabShift P hW hδ h₀ h₁ htm hδ' hD subset_rfl hZ
    ((centres_zero W).symm ▸ hZd) hα hαβ hβ hc hcd hd
  refine ⟨Ψ, hΨ, fun {a g} ha x hx ht => ?_⟩
  rw [← bookChart_seamPage P hW hδ h₀ h₁ hδ' ha hx
    ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  exact (eventually_nhdsSet_iff_forall.1 hshift ((seamPage a x).re, (seamPage a x).im, x 1)
    ⟨(seamPage_scaleNormal a 0 x).symm ▸ hmem ha _ hx, ht⟩).self_of_nhds

end FieldTheoryResults.Orbifold

end
