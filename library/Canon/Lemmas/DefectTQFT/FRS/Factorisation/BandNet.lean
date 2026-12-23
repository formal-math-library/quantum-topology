/-
Trivalent decompositions of a world sheet which cross a band in one arc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.BlowUp
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandArc
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandPoles
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Circle

/-!
# Decompositions through a band

A trivalent decomposition of the sheet cut along a circle, round at the poles, is pulled back to
the sheet by the squeeze of the outside of the band: the circles at the poles become the edges of
the band, and the arc across it completes the decomposition.

## Main definitions

* `DefectTQFT.FRS.CircleCut.newChart`, `DefectTQFT.FRS.CircleCut.newGerm`: charts and germs at
  the insertions of a cut sheet from those of the sheet and coordinates at the poles.

## Main results

* `DefectTQFT.FRS.IsCircleCollar.exists_bandNet`: the decompositions.
-/

open CategoryTheory Set Filter Metric Real

open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc IsStar TrivalentNet)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}

namespace CircleCut

variable (Y : CircleCut X f ε i j i' j' φ φ') (hf : IsCircleCollar X f ε)
  (e : Bool → OpenPartialHomeomorph Y.sheet.carrier (EuclideanHalfSpace 2))

/-- The charts at the insertions of the cut sheet: those of the sheet carried, and `e` at the
poles. -/
def newChart : Y.sheet.carrier → OpenPartialHomeomorph Y.sheet.carrier (EuclideanHalfSpace 2) :=
  Function.extend Y.sheet.bulkPt (fun b => Sum.elim
      (fun p => (Y.restPart hf).symm ≫ₕ chartAt (EuclideanHalfSpace 2) (X.bulkPt p)) e
      (Y.bulkEquiv.symm b))
    (chartAt (EuclideanHalfSpace 2))

/-- The germs at the insertions in these charts: those of the sheet, and upwards at the poles. -/
def newGerm : Y.sheet.carrier → Plane :=
  Function.extend Y.sheet.bulkPt (fun b => Sum.elim
      (fun p => (X.bulkVec p : Plane)) (fun _ => Net.dir (π / 2)) (Y.bulkEquiv.symm b)) 0

theorem newChart_apply (z : X.Bulk ⊕ Bool) : Y.newChart hf e (Y.sheet.bulkPt (Y.bulkEquiv z)) =
    Sum.elim (fun p => (Y.restPart hf).symm ≫ₕ chartAt (EuclideanHalfSpace 2) (X.bulkPt p))
      e z := by
  rw [newChart, Y.sheet.bulkPt_injective.extend_apply, Y.bulkEquiv.symm_apply_apply]

theorem newGerm_apply (z : X.Bulk ⊕ Bool) : Y.newGerm (Y.sheet.bulkPt (Y.bulkEquiv z)) =
    Sum.elim (fun p => (X.bulkVec p : Plane)) (fun _ => Net.dir (π / 2)) z := by
  rw [newGerm, Y.sheet.bulkPt_injective.extend_apply, Y.bulkEquiv.symm_apply_apply]

end CircleCut

namespace IsCircleCollar

/-- **A decomposition through a band**: round the band its two edges, across it one arc. -/
theorem exists_bandNet (hf : IsCircleCollar X f ε) :
    ∃ r, 0 < r ∧ r * 3 < 2 * ε ∧ (∀ b, X.bulkPt b ∉ bandSet f r 3) ∧
    ∃ (germ : X.carrier → Plane)
      (chart : X.carrier → OpenPartialHomeomorph X.carrier (EuclideanHalfSpace 2))
      (T : TrivalentNet (range X.bulkPt) (range X.bdryPt) germ chart),
      (∀ p, (chart (X.bulkPt p)).extend (𝓡∂ 2) =ᶠ[𝓝 (X.bulkPt p)]
        (chartAt (EuclideanHalfSpace 2) (X.bulkPt p)).extend (𝓡∂ 2)) ∧
      (∀ p, germ (X.bulkPt p) = (X.bulkVec p : Plane)) ∧
      (∀ p, Disjoint (T.disc p).carrier (bandSet f r 1)) ∧
      (∀ q : ℝ × ℝ, |q.2| ≤ 1 →
        (bandMap f r q ∈ T.carrier ↔ |q.2| = 1 ∨ bandMap f r q ∈ bandArc f r)) ∧
      arcPoint f r 1 ∈ T.junctions ∧ arcPoint f r (-1) ∈ T.junctions ∧
      ∀ q : ℝ × ℝ, |q.2| < 1 → bandMap f r q ∉ T.junctions ∪ T.feet := by
  classical
  obtain ⟨r, hr, hr3, hbulk⟩ := hf.exists_bandWidth (show (0 : ℝ) < 3 by norm_num)
  refine ⟨r, hr, hr3, hbulk, ?_⟩
  obtain ⟨Y⟩ := nonempty_circleCut hf (0 : bulkFields k A A A) (0 : bulkFields k A A A)
  have hε := hf.width.1
  choose e he hesrc hecoord using
    fun b => Y.exists_capChart hε b (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  -- the decomposition of the cut sheet
  have hchart : ∀ p ∈ range Y.sheet.bulkPt,
      Y.newChart hf e p ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ Y.sheet.carrier ∧
        p ∈ (Y.newChart hf e p).source := by
    rintro _ ⟨b', rfl⟩
    obtain ⟨z, rfl⟩ := Y.bulkEquiv.surjective b'
    rw [Y.newChart_apply hf e]
    cases z with
    | inl b =>
      refine ⟨(Y.isSmoothPart_restPart hf).trans_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas _), ?_⟩
      have hb := (Y.sheetPart hf).bulk_source b
      rw [show Y.sheet.bulkPt (Y.bulkEquiv (Sum.inl b)) = Y.restPart hf (X.bulkPt b) from
        (Y.sheetPart hf).bulk_pt b]
      exact ⟨(Y.restPart hf).map_source hb, show (Y.restPart hf).symm (Y.restPart hf (X.bulkPt b)) ∈
        (chartAt (EuclideanHalfSpace 2) (X.bulkPt b)).source by
          rw [(Y.restPart hf).left_inv hb]; exact mem_chart_source _ _⟩
    | inr b =>
      refine ⟨he b, ?_⟩
      rw [(Y.bulk_new b).1, ← Y.capDisc_zero b]
      exact (hesrc b).symm ▸ mem_image_of_mem _ (mem_ball_self (by norm_num))
  obtain ⟨T₀⟩ := Net.exists_trivalentNet (P := range Y.sheet.bulkPt) (Q := range Y.sheet.bdryPt)
    (finite_range _) (finite_range _) (by
      rintro _ ⟨p, rfl⟩ hb
      exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (Y.sheet.bulkPt_interior p) hb)
    (range_subset_iff.2 Y.sheet.bdryPt_boundary) (germ := Y.newGerm) (by
      rintro _ ⟨p, rfl⟩
      obtain ⟨z, rfl⟩ := Y.bulkEquiv.surjective p
      rw [Y.newGerm_apply]
      cases z with
      | inl b => exact X.bulkVec_ne_zero b
      | inr b =>
        intro h
        simpa [Net.dir] using congrArg (fun v : Plane => v 1)
          (show Net.dir (π / 2) = 0 from h)) hchart
  let at₀ : X.Bulk ⊕ Bool → ↥(range Y.sheet.bulkPt) := fun z =>
    ⟨Y.sheet.bulkPt (Y.bulkEquiv z), mem_range_self _⟩
  have hat : ∀ z z', z ≠ z' → at₀ z ≠ at₀ z' := fun z z' h e' =>
    h (Y.bulkEquiv.injective (Y.sheet.bulkPt_injective (congrArg Subtype.val e')))
  set D₀ : Bool → Disc Y.sheet.carrier := fun b => T₀.disc (at₀ (Sum.inr b)) with hD₀
  set ρ : Bool → ℝ := fun b => T₀.rad (at₀ (Sum.inr b)) with hρdef
  -- the discs at the poles in the coordinates of the caps
  set cc : Plane := EuclideanSpace.single 0 2 with hcc
  have hD₀chart : ∀ b, (D₀ b).chart = e b := fun b =>
    (T₀.disc_chart _).trans (Y.newChart_apply hf e (Sum.inr b))
  have hD₀coord : ∀ b (w : Plane), ‖w‖ < 1 / 2 → (D₀ b).coord (Y.capDisc b w) = w + cc := by
    intro b w hw
    show ((D₀ b).chart.extend (𝓡∂ 2)) (Y.capDisc b w) = _
    rw [hD₀chart]
    exact hecoord b w (mem_ball_zero_iff.2 hw)
  have hD₀centre : ∀ b, (D₀ b).centre = cc := fun b => by
    rw [← (D₀ b).coord_centrePt, hD₀, T₀.disc_centre, show ((at₀ (Sum.inr b)) : Y.sheet.carrier) =
      Y.capDisc b 0 from (Y.bulk_new b).1.trans (Y.capDisc_zero b).symm]
    simpa using hD₀coord b 0 (by simp)
  have hD₀pt : ∀ b, ∀ y ∈ (D₀ b).carrier,
      ∃ w : Plane, ‖w‖ < 1 / 2 ∧ y = Y.capDisc b w ∧ ‖w‖ ≤ (D₀ b).radius := by
    intro b y hy
    obtain ⟨w, hw, hwy⟩ := (hesrc b ▸ hD₀chart b ▸ hy.1 : y ∈ Y.capDisc b '' ball 0 (1 / 2))
    rw [mem_ball_zero_iff] at hw
    refine ⟨w, hw, hwy.symm, ?_⟩
    have h := hy.2
    rw [mem_preimage, ← hwy, hD₀coord b w hw, hD₀centre] at h
    simpa [mem_closedBall, dist_eq_norm] using h
  have hD₀rad : ∀ b, (D₀ b).radius < 1 / 2 := fun b => by
    set z : Plane := cc + (D₀ b).radius • Net.dir (π / 2) with hz
    have hR := (D₀ b).radius_pos
    have hz1 : z ∈ closedBall (D₀ b).centre (D₀ b).radius := by
      rw [mem_closedBall, hD₀centre, dist_eq_norm, hz, add_sub_cancel_left,
        norm_smul_dir hR.le]
    have hz0 : z ∈ Net.upper := show (0 : ℝ) ≤ z 0 by simp [hz, hcc, Net.dir]
    have ht := (D₀ b).mem_target hz1 hz0
    have hm : (D₀ b).coord.symm z ∈ (D₀ b).carrier := by
      rw [(D₀ b).carrier_eq_image]
      exact mem_image_of_mem _ ⟨hz1, hz0⟩
    obtain ⟨w, hw, hwz, -⟩ := hD₀pt b _ hm
    have h := (D₀ b).coord.right_inv ht
    rw [hwz, hD₀coord b w hw, hz, add_comm cc, add_left_inj] at h
    rw [h, norm_smul_dir hR.le] at hw
    exact hw
  have hρ0 : ∀ b, 0 < ρ b := fun b => T₀.rad_pos _
  have hρ3 : ∀ b, 3 * ρ b < (D₀ b).radius := fun b => T₀.rad_lt _
  have hρ : ∀ b, ρ b ∈ Ioc 0 (1 / 2) := fun b =>
    ⟨hρ0 b, by linarith [hρ0 b, hρ3 b, hD₀rad b]⟩
  have hwD : ∀ b (w : Plane), ‖w‖ ≤ (D₀ b).radius → Y.capDisc b w ∈ (D₀ b).carrier := by
    intro b w hw
    have hw' : ‖w‖ < 1 / 2 := lt_of_le_of_lt hw (hD₀rad b)
    refine ⟨hD₀chart b ▸ hesrc b ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 hw'), ?_⟩
    rw [mem_preimage, hD₀coord b w hw', hD₀centre]
    simpa [mem_closedBall, dist_eq_norm] using hw
  have hdist : ∀ b (w : Plane), ‖w‖ ≤ (D₀ b).radius →
      dist ((D₀ b).coord (Y.capDisc b w)) (D₀ b).centre = ‖w‖ := fun b w hw => by
    rw [hD₀coord b w (lt_of_le_of_lt hw (hD₀rad b)), hD₀centre, dist_eq_norm, add_sub_cancel_right]
  have hwρ : ∀ b (w : Plane), ‖w‖ ≤ ρ b → ‖w‖ ≤ (D₀ b).radius := fun b w hw => by
    linarith [hρ0 b, hρ3 b]
  have hball : ∀ b (w : Plane), ‖w‖ < ρ b → Y.capDisc b w ∉ T₀.carrier := fun b w hw hG => by
    have hw' := hwρ b w hw.le
    rcases T₀.around (at₀ (Sum.inr b)) _ (hwD b w hw') hG with h | ⟨h, -⟩
    · exact hw.ne ((hdist b w hw').symm.trans h)
    · exact hw.not_ge (h.trans_eq (hdist b w hw'))
  have hcirc : ∀ b (w : Plane), ‖w‖ = ρ b → Y.capDisc b w ∈ T₀.carrier := fun b w hw =>
    T₀.circle_subset (at₀ (Sum.inr b)) _ (hwD b w (hwρ b w hw.le))
      ((hdist b w (hwρ b w hw.le)).trans hw)
  -- the squeeze
  obtain ⟨ψ, hψ, hψs, hψrest, hψband, hψtgt⟩ := Y.exists_bandSqueeze hf hr hr3 hρ
  have hψ' : Net.IsSmoothPart ψ.symm := ⟨hψ.smooth_symm, hψ.smooth⟩
  have heq0 : ∀ {x}, x ∉ bandSet f r 2 → x ∉ f '' equator := fun hx he' =>
    hx (IsCircleCollar.equator_subset_bandSet (by norm_num) he')
  have hsplit : ∀ x ∈ ψ.source, x ∉ bandSet f r 2 ∨
      ∃ q : ℝ × ℝ, 1 / 2 < |q.2| ∧ |q.2| ≤ 2 ∧ bandMap f r q = x := by
    intro x hx
    by_cases h : x ∈ bandSet f r 2
    · obtain ⟨q, ⟨-, hq⟩, rfl⟩ := h
      refine Or.inr ⟨q, not_le.1 fun hle => ?_, hq, rfl⟩
      rw [hψs] at hx
      exact hx (bandMap_mem_bandSet f r hle)
    · exact Or.inl h
  have hψbdry : ∀ x ∈ ψ.source,
      ψ x ∈ (𝓡∂ 2).boundary Y.sheet.carrier ↔ x ∈ (𝓡∂ 2).boundary X.carrier := by
    intro x hx
    rcases hsplit x hx with h | ⟨q, hq1, hq2, rfl⟩
    · rw [hψrest x h]
      exact (Y.rest_smooth x (heq0 h)).2.2
    · refine iff_of_false (fun hb => ?_) fun hb =>
        disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
          (hf.bandMap_mem_interior hr (mul_abs_lt hr hr3 (by linarith))) hb
      rw [hψband q hq1 (by linarith)] at hb
      exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
        (Y.cap_positive _ _ (CircleCut.squeezeMap_mem hf hr hr3 hρ hq1 (by linarith))).1 hb
  have hinball : ∀ q : ℝ × ℝ, 1 / 2 < |q.2| → |q.2| < 1 →
      ∃ b w, ψ (bandMap f r q) = Y.capDisc b w ∧ ‖w‖ < ρ b := fun q hq1 hq2 => by
    obtain ⟨w, hw, -, hle, hiff⟩ := Y.exists_capDisc_squeezeMap hf hr hr3 hρ hq1 hq2.le
    exact ⟨_, w, (hψband q hq1 (by linarith)).trans hw, hle.lt_of_ne fun h => hq2.ne (hiff.1 h)⟩
  have hband_src : ∀ q : ℝ × ℝ, 1 / 2 < |q.2| → |q.2| ≤ 3 → bandMap f r q ∈ ψ.source := by
    intro q hq1 hq2
    rw [hψs]
    rintro ⟨q', ⟨-, hq'⟩, e'⟩
    have h := ((hf.bandMap_eq_iff hr (mul_abs_lt hr hr3 (le_trans hq' (by norm_num)))
      (mul_abs_lt hr hr3 hq2)).1 e').1
    rw [h] at hq'
    linarith
  have houtball : ∀ x ∈ ψ.source, (∀ q : ℝ × ℝ, |q.2| < 1 → bandMap f r q ≠ x) →
      ∀ b (w : Plane), ‖w‖ < ρ b → ψ x ≠ Y.capDisc b w := by
    intro x hx hno b w hw
    rcases hsplit x hx with h | ⟨q, hq1, hq2, rfl⟩
    · rw [hψrest x h]
      exact Y.rest_ne_capDisc hf (heq0 h) (by linarith [(hρ b).2])
    · rw [hψband q hq1 (by linarith)]
      exact Y.squeezeMap_ne_capDisc hf hr hr3 hρ (le_of_not_gt fun hq => hno q hq rfl)
        (by linarith) hw
  have hT₀tgt : T₀.carrier ⊆ ψ.target := fun y hy => hψtgt y fun b ⟨w, hw, e'⟩ =>
    hball b w (mem_ball_zero_iff.1 hw) (e' ▸ hy)
  have hdisc₀ : ∀ p : X.Bulk, (T₀.disc (at₀ (Sum.inl p))).carrier ⊆ ψ.target := fun p y hy =>
    hψtgt y fun b ⟨w, hw, e'⟩ => (T₀.disc_apart _ _ (hat _ _ (Sum.inl_ne_inr (a := p) (b := b)))
      ).notMem_of_mem_left hy (e' ▸ hwD b w (hwρ b w (mem_ball_zero_iff.1 hw).le))
  -- the decomposition
  set arc := bandArc f r with harc
  set G₁ : Set X.carrier := ψ.symm '' T₀.carrier with hG₁
  have hG₁mem : ∀ x ∈ ψ.source, x ∈ G₁ ↔ ψ x ∈ T₀.carrier := fun x hx => by
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [ψ.right_inv (hT₀tgt hy)]
    · exact fun h => ⟨ψ x, h, ψ.left_inv hx⟩
  have hG₁src : G₁ ⊆ ψ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact ψ.map_target (hT₀tgt hy)
  have hG₁c : IsClosed G₁ :=
    (T₀.net.isClosed.isCompact.image_of_continuousOn (ψ.symm.continuousOn.mono hT₀tgt)).isClosed
  have hG₁in : ∀ q : ℝ × ℝ, |q.2| < 1 → bandMap f r q ∉ G₁ := by
    intro q hq h
    have hs := hG₁src h
    have hq1 : 1 / 2 < |q.2| := not_le.1 fun hle => by
      rw [hψs] at hs
      exact hs (bandMap_mem_bandSet f r hle)
    obtain ⟨b, w, hw, hwb⟩ := hinball q hq1 hq
    exact hball b w hwb (hw ▸ (hG₁mem _ hs).1 h)
  have hG₁edge : ∀ q : ℝ × ℝ, |q.2| = 1 → bandMap f r q ∈ G₁ := by
    intro q hq
    obtain ⟨w, hw, -, -, hiff⟩ := Y.exists_capDisc_squeezeMap hf hr hr3 hρ
      (by rw [hq]; norm_num) hq.le
    refine (hG₁mem _ (hband_src q (by rw [hq]; norm_num) (by rw [hq]; norm_num))).2 ?_
    rw [hψband q (by rw [hq]; norm_num) (by rw [hq]; norm_num), hw]
    exact hcirc _ w (hiff.2 hq)
  set G : Set X.carrier := G₁ ∪ arc with hG
  have harcc : IsClosed arc := (hf.isCompact_bandArc hr hr3).isClosed
  have hGc : IsClosed G := hG₁c.union harcc
  have hGband : ∀ q : ℝ × ℝ, |q.2| ≤ 1 →
      (bandMap f r q ∈ G ↔ |q.2| = 1 ∨ bandMap f r q ∈ arc) := by
    intro q hq
    refine ⟨fun h => h.elim (fun h => Or.inl (hq.antisymm (not_lt.1 fun hlt => hG₁in q hlt h)))
      Or.inr, fun h => h.elim (fun h => Or.inl (hG₁edge q h)) Or.inr⟩
  -- the edge near the ends of the arc
  have honcirc : ∀ b (w : Plane), ‖w‖ = ρ b → ∃ q : ℝ × ℝ,
      |q.2| = 1 ∧ ψ (bandMap f r q) = Y.capDisc b w := by
    intro b w hw
    obtain ⟨t, ht⟩ := Net.exists_polar_eq 0 w
    set s : ℝ := if b then -1 else 1 with hs
    have hs1 : |s| = 1 := by cases b <;> simp [hs]
    have hsb : decide (s < 0) = b := by cases b <;> simp [hs]
    obtain ⟨w', hw', hd', -, hiff⟩ := Y.exists_capDisc_squeezeMap hf hr hr3 hρ (q := (t, s))
      (by simp only [hs1]; norm_num) hs1.le
    refine ⟨(t, s), hs1, ?_⟩
    rw [hψband _ (by simp only [hs1]; norm_num) (by simp only [hs1]; norm_num), hw']
    simp only [hsb] at hiff ⊢
    rw [hd', hiff.2 hs1, ← hw]
    simp [Net.polar] at ht
    rw [ht]
  have hend : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ᶠ y in 𝓝 (arcPoint f r s),
      y ∈ G ↔ y ∈ arc ∨ y ∈ bandMap f r '' {q | q.2 = s} := by
    intro s hs
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    have hg : |cos (crossingAngle s)| = 1 := by
      rcases hs with rfl | rfl
      · rw [crossingAngle_of_ge (by norm_num)]; simp
      · rw [crossingAngle_of_le (by norm_num)]; simp
    set q₀ : ℝ × ℝ := (crossingAngle s, s) with hq₀
    obtain ⟨w₀, hw₀, hd₀, -, hiff₀⟩ := Y.exists_capDisc_squeezeMap hf hr hr3 hρ (q := q₀)
      (by simp only [hq₀, hs1]; norm_num) hs1.le
    set b₀ := decide (q₀.2 < 0)
    have hn₀ : ‖w₀‖ = ρ b₀ := hiff₀.2 hs1
    have hPs : arcPoint f r s ∈ ψ.source :=
      hband_src q₀ (by simp only [hq₀, hs1]; norm_num) (by simp only [hq₀, hs1]; norm_num)
    set O : Set (ℝ × ℝ) := {q | |q.2 - s| < 1 / 4} with hO
    set O' : Set Plane := {w | ‖w‖ < (D₀ b₀).radius ∧ ‖w‖ / 4 < |w 0|} with hO'
    have h₁ : bandMap f r '' O ∈ 𝓝 (arcPoint f r s) :=
      Manifold.image_mem_nhds_of_isLocalDiffeomorphAt (hf.isLocalDiffeomorphAt_bandMap hr (q := q₀)
        (mul_abs_lt hr hr3 (by simp only [hq₀, hs1]; norm_num)))
        ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
          (show |q₀.2 - s| < 1 / 4 by simp [hq₀]))
    have h₂ : ψ ⁻¹' (Y.capDisc b₀ '' O') ∈ 𝓝 (arcPoint f r s) := by
      refine (ψ.continuousAt hPs).preimage_mem_nhds ?_
      rw [show ψ (arcPoint f r s) = Y.capDisc b₀ w₀ from
        (hψband q₀ (by simp only [hq₀, hs1]; norm_num) (by simp only [hq₀, hs1]; norm_num)).trans
          hw₀]
      refine Manifold.image_mem_nhds_of_isLocalDiffeomorphAt
        (Y.isLocalDiffeomorphAt_capDisc hε b₀ (mem_ball_zero_iff.2 ?_))
        (((isOpen_lt continuous_norm continuous_const).inter
          (isOpen_lt (f := fun w : Plane => ‖w‖ / 4) (g := fun w => |w 0|) (by fun_prop)
            (by fun_prop))).mem_nhds ⟨?_, ?_⟩)
      · linarith [(hρ b₀).2]
      · show ‖w₀‖ < (D₀ b₀).radius
        linarith [hρ3 b₀, hρ0 b₀]
      · show ‖w₀‖ / 4 < |w₀ 0|
        have h := congrArg (fun v : Plane => v 0) hd₀
        simp [Net.dir, hq₀] at h
        rw [h, abs_mul, hg, abs_norm, mul_one]
        linarith [hρ0 b₀]
    filter_upwards [h₁, h₂, ψ.open_source.mem_nhds hPs] with y hy₁ ⟨w, ⟨hwR, hwc⟩, hyw⟩ hys
    obtain ⟨q, hq, rfl⟩ := hy₁
    constructor
    · rintro (h | h)
      · have h' := (hG₁mem _ hys).1 h
        rw [← hyw] at h'
        rcases T₀.around (at₀ (Sum.inr b₀)) _ (hwD b₀ w hwR.le) h' with h'' | ⟨-, h''⟩
        · obtain ⟨q', hq', e'⟩ := honcirc b₀ w ((hdist b₀ w hwR.le).symm.trans h'')
          have ee : bandMap f r q' = bandMap f r q := ψ.injOn
            (hband_src q' (by rw [hq']; norm_num) (by rw [hq']; norm_num)) hys (e'.trans hyw)
          refine Or.inr ⟨q', ?_, ee⟩
          have hqs := abs_lt.1 (show |q.2 - s| < 1 / 4 from hq)
          have h2 := ((hf.bandMap_eq_iff hr (mul_abs_lt hr hr3 (by rw [hq']; norm_num))
            (mul_abs_lt hr hr3 (by
              rw [abs_le]
              rcases hs with rfl | rfl <;> constructor <;> linarith))).1 ee).1
          show q'.2 = s
          rcases hs with rfl | rfl <;> rcases (abs_eq zero_le_one).1 hq' with e'' | e'' <;>
            linarith
        · exfalso
          obtain ⟨a, ha, hag⟩ := T₀.germ_eq (at₀ (Sum.inr b₀))
          rw [show Y.newGerm (at₀ (Sum.inr b₀)) = Net.dir (π / 2) from
            Y.newGerm_apply (Sum.inr b₀)] at hag
          have ha1 : a = 1 := by
            have := congrArg norm hag
            rw [norm_smul_dir ha.le, ← one_smul ℝ (Net.dir (π / 2)), norm_smul_dir zero_le_one]
              at this
            exact this.symm
          rw [ha1, one_smul] at hag
          have hperp : Net.dir (T₀.angle (at₀ (Sum.inr b₀)) + π / 2) =
              !₂[-1, 0] := by
            have h0 := congrArg (fun v : Plane => v 0) hag
            have h1 := congrArg (fun v : Plane => v 1) hag
            simp [Net.dir] at h0 h1
            ext l
            fin_cases l <;> simp [Net.dir, cos_add_pi_div_two, sin_add_pi_div_two, ← h0, ← h1]
          rw [hdist b₀ w hwR.le, hperp, hD₀coord b₀ w (lt_trans hwR (hD₀rad b₀)), hD₀centre,
            add_sub_cancel_right] at h''
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h''
          linarith
      · exact Or.inl h
    · rintro (h | ⟨q', hq', e'⟩)
      · exact Or.inr h
      · exact Or.inl (e' ▸ hG₁edge q' (by rw [show q'.2 = s from hq', hs1]))
  -- away from the band
  have hξ : ∀ x ∈ G₁, x ∉ arc → ∀ᶠ y in 𝓝 x, y ∈ G ↔ y ∈ G₁ := fun x _ hxa => by
    filter_upwards [harcc.isOpen_compl.mem_nhds hxa] with y hy
    exact ⟨fun h => h.resolve_right hy, Or.inl⟩
  have hstarback : ∀ x ∈ G₁, x ∉ arc → ∀ {n} {W₀ : Disc Y.sheet.carrier} {θ : Fin n → ℝ → ℝ},
      W₀.centrePt = ψ x → IsStar T₀.carrier W₀ θ →
      ∃ W : Disc X.carrier, W.centrePt = x ∧ IsStar G W θ := by
    intro x hx hxa n W₀ θ hc hst
    have hxs := hG₁src hx
    obtain ⟨r₀, hr₀, hr₀le, hsub⟩ := W₀.exists_shrink_subset
      (U := ψ.target ∩ ψ.symm ⁻¹' {y | y ∈ G ↔ y ∈ G₁}) (by
        rw [hc]
        refine inter_mem (ψ.open_target.mem_nhds (ψ.map_source hxs))
          ((ψ.continuousAt_symm (ψ.map_source hxs)).preimage_mem_nhds ?_)
        rw [ψ.left_inv hxs]
        exact hξ x hx hxa)
    have hsub' := hsub r₀ hr₀ hr₀le le_rfl
    have hW : (W₀.shrink r₀ hr₀ hr₀le).carrier ⊆ ψ.symm.source := hsub'.trans inter_subset_left
    refine ⟨(W₀.shrink r₀ hr₀ hr₀le).map hψ' hW, ?_, (hst.shrink hr₀ hr₀le).map hψ' hW
      fun y hy => (hsub' hy).2.trans ?_⟩
    · show ψ.symm W₀.centrePt = x
      rw [hc, ψ.left_inv hxs]
    · rw [hG₁mem _ (ψ.map_target (hsub' hy).1), ψ.right_inv (hsub' hy).1]
  have harcmem : ∀ {x}, x ∈ arc → ∃ a, |a| ≤ 1 ∧ x = arcPoint f r a := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, abs_le.2 ha, rfl⟩
  have harcedge : ∀ {x}, x ∈ arc → x ∈ G₁ → x = arcPoint f r 1 ∨ x = arcPoint f r (-1) := by
    intro x hx hx₁
    obtain ⟨a, ha, rfl⟩ := harcmem hx
    rcases ha.lt_or_eq with h | h
    · exact absurd hx₁ (hG₁in (crossingAngle a, a) h)
    · rcases (abs_eq zero_le_one).1 h with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
  have hP₁ : ∀ {s : ℝ}, s = 1 ∨ s = -1 → arcPoint f r s ∈ G₁ := fun {s} hs =>
    hG₁edge (crossingAngle s, s) (by rcases hs with rfl | rfl <;> simp)
  set J : Set X.carrier := ψ.symm '' T₀.junctions ∪ {arcPoint f r 1, arcPoint f r (-1)} with hJ
  set F : Set X.carrier := ψ.symm '' T₀.feet with hF
  have hfeet_sub : T₀.feet ⊆ T₀.carrier := T₀.feet_boundary.trans T₀.net.boundary_subset
  have hFb : F ⊆ (𝓡∂ 2).boundary X.carrier := by
    rintro _ ⟨y, hy, rfl⟩
    have ht := hT₀tgt (hfeet_sub hy)
    refine (hψbdry _ (ψ.map_target ht)).1 ?_
    rw [ψ.right_inv ht]
    exact T₀.feet_boundary hy
  have hPi : ∀ s : ℝ, s = 1 ∨ s = -1 → arcPoint f r s ∈ (𝓡∂ 2).interior X.carrier := fun s hs =>
    hf.bandMap_mem_interior hr
      (mul_abs_lt hr hr3 (by rcases hs with rfl | rfl <;> norm_num))
  have htriv : ∀ x ∈ J ∪ F,
      ∃ (W : Disc X.carrier) (θ : Fin 3 → ℝ → ℝ), W.centrePt = x ∧ IsStar G W θ := by
    intro x hx
    by_cases hxa : x ∈ arc
    · have hx₁ : x = arcPoint f r 1 ∨ x = arcPoint f r (-1) := by
        refine harcedge hxa ?_
        rcases hx with (⟨y, hy, rfl⟩ | rfl | hx) | ⟨y, hy, rfl⟩
        · exact mem_image_of_mem _ (T₀.junctions_subset hy)
        · exact hP₁ (Or.inl rfl)
        · exact (mem_singleton_iff.1 hx) ▸ hP₁ (Or.inr rfl)
        · exact mem_image_of_mem _ (hfeet_sub hy)
      rcases hx₁ with rfl | rfl
      · exact hf.exists_star_bandArc_end hr hr3 (Or.inl rfl) (hend 1 (Or.inl rfl))
      · exact hf.exists_star_bandArc_end hr hr3 (Or.inr rfl) (hend (-1) (Or.inr rfl))
    · obtain ⟨y, hy, hyT, rfl⟩ : ∃ y ∈ T₀.junctions ∪ T₀.feet, y ∈ T₀.carrier ∧ ψ.symm y = x := by
        rcases hx with (⟨y, hy, rfl⟩ | rfl | hx) | ⟨y, hy, rfl⟩
        · exact ⟨y, Or.inl hy, T₀.junctions_subset hy, rfl⟩
        · exact absurd (mem_image_of_mem _ (by norm_num)) hxa
        · exact absurd ((mem_singleton_iff.1 hx).symm ▸ mem_image_of_mem _ (by norm_num)) hxa
        · exact ⟨y, Or.inr hy, hfeet_sub hy, rfl⟩
      obtain ⟨W₀, θ, hc, hst⟩ := T₀.trivalent y hy
      obtain ⟨W, h1, h2⟩ := hstarback _ (mem_image_of_mem _ hyT) hxa
        (hc.trans (ψ.right_inv (hT₀tgt hyT)).symm) hst
      exact ⟨W, θ, h1, h2⟩
  have hstraight : ∀ x ∈ G \ (J ∪ F), ∃ (W : Disc X.carrier) (t : ℝ),
      W.centrePt = x ∧ IsStar G W ![fun _ => t, fun _ => t + π] := by
    rintro x ⟨hx, hxJF⟩
    by_cases hxa : x ∈ arc
    · obtain ⟨a, ha, rfl⟩ := harcmem hxa
      have ha' : |a| < 1 := ha.lt_of_ne fun h => hxJF (Or.inl (Or.inr (by
        rcases (abs_eq zero_le_one).1 h with rfl | rfl <;> simp)))
      refine hf.exists_straight_bandArc hr hr3 ha' ?_
      filter_upwards [hG₁c.isOpen_compl.mem_nhds (hG₁in (crossingAngle a, a) ha')] with y hy
      exact ⟨fun h => h.resolve_left hy, Or.inr⟩
    · obtain ⟨y, hy, rfl⟩ := hx.resolve_right hxa
      obtain ⟨W₀, t, hc, hst⟩ := T₀.straight y ⟨hy, fun h => hxJF (h.imp
        (fun h => Or.inl (mem_image_of_mem _ h)) (mem_image_of_mem _))⟩
      obtain ⟨W, h1, h2⟩ := hstarback _ (mem_image_of_mem _ hy) hxa
        (hc.trans (ψ.right_inv (hT₀tgt hy)).symm) hst
      exact ⟨W, t, h1, h2⟩
  have hbdG : (𝓡∂ 2).boundary X.carrier ⊆ G := fun x hx => by
    have hxs : x ∈ ψ.source := by
      rw [hψs]
      exact fun h => disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
        (hf.bandSet_subset_interior hr (by linarith) h) hx
    exact Or.inl ((hG₁mem x hxs).2 (T₀.net.boundary_subset ((hψbdry x hxs).2 hx)))
  have hnet : Net.IsNet G := ⟨hGc, hbdG, fun x hx => by
    by_cases h : x ∈ J ∪ F
    · obtain ⟨W, θ, h1, h2⟩ := htriv x h
      exact ⟨W, 3, θ, h1, h2⟩
    · obtain ⟨W, t, h1, h2⟩ := hstraight x ⟨hx, h⟩
      exact ⟨W, 2, _, h1, h2⟩⟩
  -- the faces
  have : LocallyConnectedSpace Y.sheet.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  have hfaces : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ) := by
    intro x hx
    by_cases hband : ∃ q : ℝ × ℝ, |q.2| < 1 ∧ bandMap f r q = x
    · obtain ⟨q, hq, rfl⟩ := hband
      refine hf.nonempty_homeomorph_bandFace hr hr3 (fun q' hq' => ⟨fun h => ?_, Or.inr⟩)
        (fun q' hq' => Or.inl (hG₁edge q' hq')) hq hx
      exact h.resolve_left (hG₁in q' hq')
    push Not at hband
    have hxs : x ∈ ψ.source := by
      rw [hψs]
      rintro ⟨q, ⟨-, hq⟩, e'⟩
      exact hband q (by linarith) e'
    have hy : ψ x ∉ T₀.carrier := fun h => hx (Or.inl ((hG₁mem x hxs).2 h))
    set C₀ := connectedComponentIn T₀.carrierᶜ (ψ x) with hC₀
    have hρle : ∀ b, ρ b ≤ (D₀ b).radius := fun b => by linarith [hρ0 b, hρ3 b]
    have hC₀ball : ∀ b, ∀ w : Plane, ‖w‖ < ρ b → Y.capDisc b w ∉ C₀ := by
      intro b w hw hwC
      set Dr := (D₀ b).shrink (ρ b) (hρ0 b) (hρle b)
      have hopen : Y.capDisc b w ∈ Dr.openPart := by
        have hw' := hwρ b w hw.le
        exact ⟨(hwD b w hw').1, show dist _ _ < ρ b from (hdist b w hw').symm ▸ hw⟩
      have hsub : C₀ ⊆ Dr.openPart := by
        refine isPreconnected_connectedComponentIn.subset_left_of_subset_union Dr.isOpen_openPart
          Dr.isClosed_carrier.isOpen_compl
          (disjoint_left.2 fun z hz hz' => hz' (Dr.openPart_subset_carrier hz)) (fun z hz => ?_)
          ⟨_, hwC, hopen⟩
        by_cases hzc : z ∈ Dr.carrier
        · rw [← Dr.openPart_union_rim] at hzc
          refine hzc.imp id fun hrim => absurd ?_ (connectedComponentIn_subset _ _ hz)
          exact T₀.circle_subset (at₀ (Sum.inr b)) z
            ((D₀ b).carrier_shrink_subset _ _ (Dr.rim_subset_carrier hrim))
            (mem_sphere.1 hrim.2)
        · exact Or.inr hzc
      have hmem := hsub (mem_connectedComponentIn hy)
      obtain ⟨w', -, hw', hR⟩ := hD₀pt b _
        ((D₀ b).carrier_shrink_subset _ _ (Dr.openPart_subset_carrier hmem))
      have hd : dist ((D₀ b).coord (ψ x)) (D₀ b).centre < ρ b := hmem.2
      rw [hw'] at hd
      exact houtball x hxs hband b w' ((hdist b w' hR).symm ▸ hd) hw'
    have hcl : closure C₀ ⊆ ψ.target := fun y hy' => hψtgt y fun b hyb => by
      have ho : IsOpen (Y.capDisc b '' ball 0 (ρ b)) := isOpen_iff_mem_nhds.2 (by
        rintro _ ⟨w, hw, rfl⟩
        refine Manifold.image_mem_nhds_of_isLocalDiffeomorphAt
          (Y.isLocalDiffeomorphAt_capDisc hε b (ball_subset_ball (by linarith [(hρ b).2]) hw))
          (isOpen_ball.mem_nhds hw))
      obtain ⟨z, hz, hzC⟩ := _root_.mem_closure_iff.1 hy' _ ho hyb
      obtain ⟨w, hw, rfl⟩ := hz
      exact hC₀ball b w (mem_ball_zero_iff.1 hw) hzC
    obtain ⟨hcomp, ⟨e₁⟩⟩ := Net.connectedComponentIn_map (φ := ψ.symm) (G' := G₁)
      T₀.net.isClosed hy isClosed_closure.isCompact hcl fun y hy' => by
        rw [hG₁mem _ (ψ.map_target hy'), ψ.right_inv hy']
    rw [ψ.left_inv hxs] at hcomp e₁
    have hC₀t : C₀ ⊆ ψ.target := subset_closure.trans hcl
    have heqC : connectedComponentIn Gᶜ x = connectedComponentIn G₁ᶜ x := by
      refine Subset.antisymm (connectedComponentIn_mono _ (compl_subset_compl.2 subset_union_left))
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn fun h => hx (Or.inl h)) fun z hz hzG => ?_)
      rcases hzG with h | h
      · exact connectedComponentIn_subset _ _ hz h
      obtain ⟨y, hyC, rfl⟩ := hcomp.subset hz
      obtain ⟨a, ha, hea⟩ := harcmem h
      rcases ha.lt_or_eq with ha' | ha'
      · have hys := ψ.map_target (hC₀t hyC)
        have ha1 : 1 / 2 < |a| := not_le.1 fun hle => by
          rw [hψs] at hys
          exact hys (hea ▸ bandMap_mem_bandSet f r (q := (crossingAngle a, a)) hle)
        obtain ⟨b, w, hw, hwb⟩ := hinball (crossingAngle a, a) ha1 ha'
        rw [show bandMap f r (crossingAngle a, a) = ψ.symm y from hea.symm,
          ψ.right_inv (hC₀t hyC)] at hw
        exact hC₀ball b w hwb (hw ▸ hyC)
      · exact connectedComponentIn_subset _ _ hz (hea ▸ hG₁edge (crossingAngle a, a) ha')
    obtain ⟨e₂⟩ := T₀.faces (ψ x) hy
    exact ⟨((Homeomorph.setCongr heqC).trans e₁).trans e₂⟩
  -- meeting the vertices
  have harcconn : IsPreconnected arc := isPreconnected_Icc.image _ fun a ha =>
    (hf.contMDiffAt_arcPoint hr hr3 ((abs_le.2 ha).trans (by norm_num))
      ).continuousAt.continuousWithinAt
  have hmeets : ∀ x ∈ G, (connectedComponentIn G x ∩ (J ∪ F)).Nonempty := by
    rintro x (⟨y, hy, rfl⟩ | hx)
    · obtain ⟨v, hv, hvJ⟩ := T₀.meets y hy
      refine ⟨ψ.symm v, (isPreconnected_connectedComponentIn.image _ (ψ.symm.continuousOn.mono
        ((connectedComponentIn_subset _ _).trans hT₀tgt))).subset_connectedComponentIn
          (mem_image_of_mem _ (mem_connectedComponentIn hy))
          ((image_mono (connectedComponentIn_subset _ _)).trans subset_union_left)
          (mem_image_of_mem _ hv), ?_⟩
      exact hvJ.imp (fun h => Or.inl (mem_image_of_mem _ h)) (mem_image_of_mem _)
    · exact ⟨arcPoint f r 1, harcconn.subset_connectedComponentIn hx subset_union_right
        (mem_image_of_mem _ (by norm_num)), Or.inl (Or.inr (Or.inl rfl))⟩
  -- the marks
  let idx : ↥(range X.bulkPt) → X.Bulk := fun p => p.2.choose
  have hidx : ∀ p, X.bulkPt (idx p) = p := fun p => p.2.choose_spec
  let disc : ↥(range X.bulkPt) → Disc X.carrier := fun p =>
    (T₀.disc (at₀ (Sum.inl (idx p)))).map hψ' (hdisc₀ _)
  have hbulk₂ : ∀ b, X.bulkPt b ∉ bandSet f r 2 := fun b ⟨q, hq, e'⟩ =>
    hbulk b (e' ▸ bandMap_mem_bandSet f r (le_trans hq.2 (by norm_num)))
  have hbs : ∀ b, X.bulkPt b ∈ ψ.source := fun b => by
    rw [hψs]
    exact fun ⟨q, hq, e'⟩ => hbulk₂ b (e' ▸ bandMap_mem_bandSet f r (le_trans hq.2 (by norm_num)))
  have hψpt : ∀ b, ψ (X.bulkPt b) = Y.sheet.bulkPt (Y.bulkEquiv (Sum.inl b)) := fun b =>
    (hψrest _ (hbulk₂ b)).trans (Y.bulk_old b).1.symm
  set chart : X.carrier → OpenPartialHomeomorph X.carrier (EuclideanHalfSpace 2) :=
    fun x => ψ ≫ₕ Y.newChart hf e (ψ x) with hchartX
  set germ : X.carrier → Plane := fun x => Y.newGerm (ψ x) with hgermX
  have hgerm : ∀ p, germ (X.bulkPt p) = (X.bulkVec p : Plane) := fun p => by
    show Y.newGerm _ = _
    rw [hψpt]
    exact Y.newGerm_apply (Sum.inl p)
  have hmemD : ∀ p, ∀ y ∈ (disc p).carrier, y ∈ ψ.source ∧
      ψ y ∈ (T₀.disc (at₀ (Sum.inl (idx p)))).carrier ∧
      (disc p).coord y = (T₀.disc (at₀ (Sum.inl (idx p)))).coord (ψ y) := by
    intro p y hy
    obtain ⟨z, hz, rfl⟩ := (Disc.map_carrier _ hψ' (hdisc₀ _)).subset hy
    rw [ψ.right_inv (hdisc₀ _ hz)]
    exact ⟨ψ.map_target (hdisc₀ _ hz), hz, Disc.map_coord _ hψ' (hdisc₀ _) hz⟩
  have hdiscband : ∀ p, ∀ q : ℝ × ℝ, |q.2| ≤ 1 → bandMap f r q ∉ (disc p).carrier := by
    intro p q hq h
    obtain ⟨hs, hz, -⟩ := hmemD p _ h
    have hq1 : 1 / 2 < |q.2| := not_le.1 fun hle => by
      rw [hψs] at hs
      exact hs (bandMap_mem_bandSet f r hle)
    obtain ⟨w, hw, -, hle, -⟩ := Y.exists_capDisc_squeezeMap hf hr hr3 hρ hq1 hq
    rw [hψband q hq1 (by linarith), hw] at hz
    exact (T₀.disc_apart _ _ (hat _ _ Sum.inl_ne_inr)).notMem_of_mem_left hz
      (hwD _ w (hwρ _ w hle))
  have hGdisc : ∀ p, ∀ y ∈ (disc p).carrier, y ∈ G → ψ y ∈ T₀.carrier := by
    intro p y hy hyG
    refine (hG₁mem y (hmemD p y hy).1).1 (hyG.resolve_right fun h => ?_)
    obtain ⟨a, ha, rfl⟩ := harcmem h
    exact hdiscband p (crossingAngle a, a) ha hy
  let T : TrivalentNet (range X.bulkPt) (range X.bdryPt) germ chart :=
    { carrier := G
      net := hnet
      faces := hfaces
      junctions := J
      junctions_finite := (T₀.junctions_finite.image _).union (by simp)
      junctions_subset := union_subset
        ((image_mono T₀.junctions_subset).trans subset_union_left) (by
          rintro _ (rfl | rfl)
          exacts [Or.inr (mem_image_of_mem _ (by norm_num)),
            Or.inr (mem_image_of_mem _ (by norm_num))])
      junctions_interior := by
        rintro _ (⟨y, hy, rfl⟩ | rfl | rfl) hb
        · have ht := hT₀tgt (T₀.junctions_subset hy)
          have h := (hψbdry _ (ψ.map_target ht)).2 hb
          rw [ψ.right_inv ht] at h
          exact T₀.junctions_interior y hy h
        · exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hPi 1 (Or.inl rfl)) hb
        · exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hPi (-1) (Or.inr rfl)) hb
      feet := F
      feet_finite := T₀.feet_finite.image _
      feet_boundary := hFb
      feet_marks := disjoint_left.2 fun x hx ⟨b, hb⟩ => by
        obtain ⟨y, hy, rfl⟩ := hx
        have ht := hT₀tgt (hfeet_sub hy)
        have h2 : ψ.symm y ∉ bandSet f r 2 := fun h =>
          disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
            (hf.bandSet_subset_interior hr (by linarith) h) (hFb (mem_image_of_mem _ hy))
        refine disjoint_left.1 T₀.feet_marks hy ⟨Y.bdryEquiv b, ?_⟩
        rw [(Y.bdry_old b).1, hb, ← hψrest _ h2, ψ.right_inv ht]
      trivalent := htriv
      straight := hstraight
      meets := hmeets
      disc := disc
      angle := fun p => T₀.angle (at₀ (Sum.inl (idx p)))
      rad := fun p => T₀.rad (at₀ (Sum.inl (idx p)))
      rad_pos := fun p => T₀.rad_pos _
      rad_lt := fun p => T₀.rad_lt _
      disc_chart := fun p => by
        show ψ ≫ₕ (T₀.disc _).chart = ψ ≫ₕ Y.newChart hf e (ψ p)
        rw [T₀.disc_chart, ← hidx p, hψpt]
      disc_centre := fun p => by
        show ψ.symm (T₀.disc _).centrePt = _
        rw [T₀.disc_centre]
        show ψ.symm (Y.sheet.bulkPt (Y.bulkEquiv (Sum.inl (idx p)))) = _
        rw [← hψpt, ψ.left_inv (hbs _), hidx]
      disc_off := fun p => T₀.disc_off _
      disc_apart := fun p p' h => by
        refine disjoint_left.2 fun y hy hy' => ?_
        exact (T₀.disc_apart _ _ (hat _ _ fun e' => h (Subtype.ext (by
          rw [← hidx p, ← hidx p', Sum.inl_injective e'])))).notMem_of_mem_left
            (hmemD p y hy).2.1 (hmemD p' y hy').2.1
      germ_eq := fun p => by
        obtain ⟨a, ha, hag⟩ := T₀.germ_eq (at₀ (Sum.inl (idx p)))
        refine ⟨a, ha, ?_⟩
        rw [← hag, ← hidx p, hgerm]
        exact (Y.newGerm_apply (Sum.inl (idx p))).symm
      circle_subset := fun p y hy hd => by
        obtain ⟨hys, hyD, hco⟩ := hmemD p y hy
        exact Or.inl ((hG₁mem y hys).2 (T₀.circle_subset _ _ hyD (hco ▸ hd)))
      around := fun p y hy hyG => by
        obtain ⟨-, hyD, hco⟩ := hmemD p y hy
        have h := T₀.around _ _ hyD (hGdisc p y hy hyG)
        rw [hco]
        exact h
      junctions_around := fun p y hy hyJ => by
        obtain ⟨hys, hyD, hco⟩ := hmemD p y hy
        rw [hco]
        refine T₀.junctions_around _ _ hyD ?_
        rcases hyJ with ⟨z, hz, rfl⟩ | rfl | rfl
        · rwa [ψ.right_inv (hT₀tgt (T₀.junctions_subset hz))]
        · exact absurd hy (hdiscband p (crossingAngle 1, 1) (by norm_num))
        · exact absurd hy (hdiscband p (crossingAngle (-1), -1) (by norm_num)) }
  refine ⟨germ, chart, T, fun p => ?_, hgerm, fun p => ?_, hGband, Or.inr (Or.inl rfl),
    Or.inr (Or.inr rfl), fun q hq h => ?_⟩
  · have hnh : (bandSet f r 2)ᶜ ∈ 𝓝 (X.bulkPt p) :=
      (hf.isCompact_bandSet hr (by linarith)).isClosed.isOpen_compl.mem_nhds (hbulk₂ p)
    filter_upwards [hnh] with x hx
    show (𝓡∂ 2) (Y.newChart hf e (ψ (X.bulkPt p)) (ψ x)) = _
    rw [hψpt, Y.newChart_apply hf e, hψrest x hx]
    show (𝓡∂ 2) (chartAt (EuclideanHalfSpace 2) (X.bulkPt p) ((Y.restPart hf).symm (Y.rest x))) = _
    rw [← Y.coe_restPart hf, (Y.restPart hf).left_inv (by
      rw [Y.restPart_source]; exact heq0 hx)]
    rfl
  · refine disjoint_left.2 fun y hy hyb => ?_
    obtain ⟨q, hq, rfl⟩ := hyb
    exact hdiscband p q hq.2 hy
  · rcases h with (⟨z, hz, e'⟩ | e' | e') | h
    · exact hG₁in q hq (e' ▸ mem_image_of_mem _ (T₀.junctions_subset hz))
    · exact hG₁in q hq (e' ▸ hP₁ (Or.inl rfl))
    · exact hG₁in q hq (mem_singleton_iff.1 e' ▸ hP₁ (Or.inr rfl))
    · exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
        (hf.bandMap_mem_interior hr (mul_abs_lt hr hr3 (by linarith))) (hFb h)

end IsCircleCollar

end DefectTQFT.FRS

end
