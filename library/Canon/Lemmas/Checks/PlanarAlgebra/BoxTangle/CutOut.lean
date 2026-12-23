import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Existence
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Image
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Pictures
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Shown
import Canon.Lemmas.Checks.PlanarAlgebra.LabelledTangle

/-!
# Tangles cut out of drawings

Turned boxes are put into the discs of a drawing in the standard box, and the strings inside the
boxes are erased. What is left is a labelled tangle.

## Main definitions

* `Checks.BoxTangle.IsCutOut`: a labelled tangle is cut out of a drawing.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open Checks.LabelledTangle (colour)
open ShadedPlanar (Slice)
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

universe u

variable {L : ℕ → Type u} {k : ℕ} {T T' : LabelledBoxTangle L k} {ι : Type} {f : ι → Sigma L}
  {J : ℕ → ℂ ≃ₜ ℂ} {c c' : ι → ℂ ≃ₜ ℂ} {A A' S S' : Set ℂ} {v v' : ι → ℂ}
  {ρ ρ' : ι → ℝ}

/-- The parts of a tangle in other charts of its boxes. -/
theorem ConsistsOf.congr (h : ConsistsOf T f c A)
    (hc : ∀ i, c' i '' standardBox (f i).1 = c i '' standardBox (f i).1)
    (hm : ∀ i j, c' i (standardBoxMark (f i).1 j) = c i (standardBoxMark (f i).1 j)) :
    ConsistsOf T f c' A := by
  obtain ⟨hA, τ, hτ⟩ := h
  refine ⟨hA, τ, fun i => ⟨(hτ i).1, ?_, fun j j' hj => ?_⟩⟩
  · rw [(hτ i).2.1, hc]
  · rw [(hτ i).2.2 j j' hj, hm]

/-- An isotopy carries a tangle onto an isotopic one. -/
theorem ConsistsOf.exists_isotopic (h : ConsistsOf T f c A) {Φ : ℝ → ℂ ≃ₜ ℂ}
    (hΦ : IsBoxIsotopy k Φ) : ∃ T' : LabelledBoxTangle L k, T.Isotopic T' ∧
      ConsistsOf T' f (fun i => (c i).trans (Φ 1)) (Φ 1 '' A) := by
  obtain ⟨T', hT'⟩ := h.exists_image (hΦ.diffeo 1) (hΦ.boundary 1)
  exact ⟨T', h.isotopic hT' hΦ rfl (fun i => (image_comp _ _ _).symm) fun i j => rfl, hT'⟩

/-- The labelled tangle `T` is cut out of the drawing `S`: the box `i`, with the label `f i`, is a
turned standard box in the disc of radius `ρ i` about the vertex `v i`, and the strings are the part
of `S` outside the boxes. -/
def IsCutOut (J : ℕ → ℂ ≃ₜ ℂ) (T : LabelledBoxTangle L k) (f : ι → Sigma L) (v : ι → ℂ) (ρ : ι → ℝ)
    (S : Set ℂ) : Prop :=
  ∃ c : ι → ℂ ≃ₜ ℂ, IsPlaced J (fun i => (f i).1) v ρ c ∧
    ConsistsOf T f c {z ∈ S ∩ standardBox k | ∀ i, z ∉ c i '' interior (standardBox (f i).1)}

/-- A diffeomorphism of the open box that turns the boxes of a tangle and carries its strings into a
drawing shows that the tangle is isotopic to one that is cut out of the drawing. -/
theorem ConsistsOf.exists_isCutOut (h : ConsistsOf T f c A) (hJ : ∀ m, ∃ s, IsTurn m s (J m))
    (hρ : ∀ i, 0 < ρ i) {ψ : ℂ ≃ₜ ℂ} (hψ : IsOrientedDiffeo ψ) (hk : IsInside k ψ)
    (hc : ∀ i, ∀ z ∈ standardBox (f i).1, ψ (c i z) = v i + ρ i * J (f i).1 z)
    (hA : ∀ z, z ∈ A ↔ ψ z ∈ S ∧ z ∈ standardBox k ∧
      ∀ i, z ∉ c i '' interior (standardBox (f i).1)) :
    ∃ T' : LabelledBoxTangle L k, T.Isotopic T' ∧ IsCutOut J T' f v ρ S := by
  obtain ⟨Φ, hΦ, hΦψ⟩ := exists_isBoxIsotopy hψ hk
  obtain rfl : Φ 1 = ψ := Homeomorph.ext hΦψ
  obtain ⟨T', hT, hT'⟩ := h.exists_isotopic hΦ
  obtain ⟨d, hd⟩ := exists_isPlaced hJ (fun i => (f i).1) v hρ
  have hdc : ∀ i, ∀ z ∈ standardBox (f i).1, d i z = Φ 1 (c i z) := fun i z hz =>
    (hd.apply_eq i z).trans (hc i z hz).symm
  refine ⟨T', hT, d, hd, ?_⟩
  convert hT'.congr (c' := d) (fun i => image_congr (hdc i))
    fun i j => hdc i _ (standardBoxMark_mem j) using 1
  ext z
  obtain ⟨z, rfl⟩ := (Φ 1).surjective z
  have hi : ∀ i, d i '' interior (standardBox (f i).1) =
      Φ 1 '' (c i '' interior (standardBox (f i).1)) := fun i => by
    rw [image_congr fun z hz => hdc i z (interior_subset hz), image_image]
  simp only [hi, (Φ 1).injective.mem_set_image, hA, mem_ofPred_eq, mem_inter_iff, and_assoc,
    hk.mem_standardBox_iff]

/-- The points of the disc of a box. -/
theorem IsShownBy.exists_eq {m : ι → ℕ} {Θ : ℂ ≃ₜ ℂ} (h : IsShownBy k J A m c v ρ S Θ)
    (hρ : ∀ i, 0 < ρ i) {i : ι} {z : ℂ} (hz : Θ z ∈ ball (v i) (ρ i)) :
    ∃ w, ‖J (m i) w‖ < 1 ∧ c i w = z := by
  obtain ⟨w, hw⟩ := (J (m i)).surjective ((Θ z - v i) / ρ i)
  have h1 : (ρ i : ℂ) * J (m i) w = Θ z - v i := by
    rw [hw, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hρ i).ne')]
  have h2 : ‖J (m i) w‖ < 1 := by
    rw [mem_ball_iff_norm, ← h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le] at hz
    exact lt_of_mul_lt_mul_left (by rwa [mul_one]) (hρ i).le
  exact ⟨w, h2, Θ.injective (by rw [h.inner i w h2.le, h1, add_sub_cancel])⟩

/-- A tangle in normal position is isotopic to one that is cut out of a drawing that shows it. -/
theorem IsShownBy.exists_isCutOut {Θ : ℂ ≃ₜ ℂ} {u : List (Slice ι)}
    (h : IsShownBy k J A (fun i => (f i).1) c v ρ S Θ) (hJ : ∀ m, ∃ s, IsTurn m s (J m))
    (hT : ConsistsOf T f c A) (hA : IsNormal k J A (fun i => (f i).1) c)
    (hS : IsBoxDrawing (colour f) k u v ρ S) :
    ∃ T' : LabelledBoxTangle L k, T.Isotopic T' ∧ IsCutOut J T' f v ρ S := by
  have hbox : ∀ i, ∀ z ∈ standardBox (f i).1, ‖J (f i).1 z‖ < 1 := fun i z hz =>
    let ⟨_, hs⟩ := hJ (f i).1
    mem_ball_zero_iff.1 (hs.subset (mem_image_of_mem _ hz))
  refine hT.exists_isCutOut hJ hS.pos h.diffeo h.isInside
    (fun i z hz => h.inner i z (hbox i z hz).le) fun z => ?_
  by_cases hz : ∃ i, Θ z ∈ ball (v i) (ρ i)
  · obtain ⟨i, hi⟩ := hz
    obtain ⟨w, hw, rfl⟩ := h.exists_eq hS.pos hi
    have hw3 : ‖J (f i).1 w‖ ≤ 3 := by linarith
    have h1 : (∀ j, c i w ∉ c j '' interior (standardBox (f j).1)) ↔
        w ∉ interior (standardBox (f i).1) := by
      refine ⟨fun h h' => h i (mem_image_of_mem _ h'), fun h' j hj => ?_⟩
      obtain ⟨w', hw', he⟩ := hj
      obtain rfl | hij := eq_or_ne i j
      · exact h' ((c i).injective he ▸ hw')
      · exact disjoint_left.1 (hA.disjoint hij) (mem_image_of_mem _ hw3)
          (he ▸ mem_image_of_mem _ ((hbox j w' (interior_subset hw')).le.trans (by norm_num)))
    rw [hA.inner i w hw3, h1, hS.mem_iff i _ (closedBall_subset_closedBall (by linarith [hS.pos i])
      (ball_subset_closedBall hi)), h.inner i w hw.le, add_sub_cancel_left,
      mul_mem_cone_iff (hS.pos i), and_iff_right (interior_subset (hA.inside i w hw3))]
    obtain ⟨s, hs⟩ := hJ (f i).1
    exact and_congr_left fun h2 => (hs.apply_mem_cone_iff h2).symm
  · push Not at hz
    have h1 : ∀ i, z ∉ c i '' interior (standardBox (f i).1) := by
      rintro i ⟨w, hw, rfl⟩
      have h2 := hbox i w (interior_subset hw)
      refine hz i ?_
      rw [h.inner i w h2.le, mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hS.pos i).le]
      exact mul_lt_of_lt_one_right (hS.pos i) h2
    have h2 : z ∈ A → z ∈ standardBox k := fun h => (hT.1 ▸ h : z ∈ T.strings).2
    rw [and_iff_left h1, and_comm, ← and_iff_right_of_imp h2]
    exact and_congr_right fun h3 => h.mem_iff z h3 hz

/-- The boxes of a tangle that is cut out of a drawing may be made smaller. -/
theorem IsCutOut.exists_shrink [Finite ι] (hT : IsCutOut J T f v ρ S) {X : ι → ShadedPlanar.Colour}
    {u : List (Slice ι)} (hS : IsBoxDrawing X k u v ρ S) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hrρ : ∀ i, r i < 2 * ρ i) :
    ∃ T' : LabelledBoxTangle L k, T.Isotopic T' ∧ IsCutOut J T' f v r S := by
  obtain ⟨c, hc, hT⟩ := hT
  obtain ⟨F, hF, hFk, hFS, hFv⟩ :=
    BoxTangle.exists_shrink hS.pos hS.subset hS.disjoint hS.mem_iff hr hrρ
  refine hT.exists_isCutOut hc.isTurn hr hF hFk (fun i z hz => ?_) fun z => by
    rw [hFS, mem_ofPred_eq, mem_inter_iff, and_assoc]
  obtain ⟨s, hs⟩ := hc.isTurn (f i).1
  rw [hc.apply_eq, hFv i _ (mem_ball_zero_iff.1 (hs.subset (mem_image_of_mem _ hz))).le]

/-- **A tangle that is cut out of a drawing is in normal position**, if its boxes are small. -/
theorem IsBoxDrawing.isNormal [Finite ι] {X : ι → ShadedPlanar.Colour}
    {u : List (Slice ι)} (hS : IsBoxDrawing X k u v ρ S) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hrρ : ∀ i, 3 * r i ≤ 2 * ρ i)
    (hc : IsPlaced J (fun i => (X i).2) v r c) :
    IsNormal k J {z ∈ S ∩ standardBox k | ∀ i, z ∉ c i '' interior (standardBox (X i).2)}
      (fun i => (X i).2) c := by
  obtain ⟨δ, hδ, hD⟩ := hS.exists_height
  have hJ : ∀ m, ∃ s, IsTurn m s (J m) := hc.isTurn
  have hbig : ∀ i z, ‖J (X i).2 z‖ ≤ 3 → c i z ∈ closedBall (v i) (2 * ρ i) := fun i z hz => by
    rw [hc.apply_eq, mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hr i).le]
    nlinarith [hr i, hrρ i]
  have hbox : ∀ i, c i '' standardBox (X i).2 ⊆ closedBall (v i) (2 * ρ i) := fun i =>
    (hc.box_subset (hr i)).trans (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith [hr i, hrρ i])))
  have hdisj : ∀ i j, i ≠ j → ∀ z ∈ closedBall (v i) (2 * ρ i), z ∉ c j '' standardBox (X j).2 :=
    fun i j hij z hz hz' => disjoint_left.1 (hS.disjoint hij) hz (hbox j hz')
  obtain ⟨ε, hε, hεS⟩ := exists_margin (k := k) (isCompact_iUnion fun i =>
    isCompact_closedBall (v i) (2 * ρ i)) (iUnion_subset hS.subset)
  have hout : ∀ z, (∀ i, z ∉ c i '' interior (standardBox (X i).2)) ↔
      z ∈ ⋂ i, (c i '' interior (standardBox (X i).2))ᶜ := fun z => by
    simp only [mem_iInter, mem_compl_iff]
  exact
  { isClosed := by
      refine IsClosed.inter ?_ (isCompact_convex_standardBox k).1.isClosed
      simp only [hout]
      exact (hD.isClosed.inter (isCompact_convex_standardBox k).1.isClosed).inter
        (isClosed_iInter fun i => ((c i).isOpenMap _ isOpen_interior).isClosed_compl)
    re_pos := fun z hz => hS.re_mem hz.1.1.1
    vertical := by
      refine ⟨min δ ε, lt_min hδ.1 hε.1, fun z hz h => ?_⟩
      have h1 : ∀ i, z ∉ c i '' interior (standardBox (X i).2) := fun i hi => by
        have h2 := hεS z (mem_iUnion_of_mem i (hbox i (image_mono interior_subset hi)))
        rcases h with h | h
        · exact h2.1.not_ge (h.trans (min_le_right _ _))
        · linarith [h2.2, min_le_right δ ε]
      have h3 : z ∈ S ↔ z.re ∈ abscissas k :=
        h.elim (fun h => hD.below z (h.trans (min_le_left _ _)))
          fun h => hD.above z (by linarith [min_le_left δ ε])
      rw [mem_ofPred_eq, and_iff_left h1, mem_inter_iff, and_iff_left hz, h3]
      rfl
    chart := hc.isOrientedDiffeo
    inside := fun i z hz => hS.subset i (hbig i z hz)
    disjoint := fun i j hij => disjoint_left.2 fun z ⟨w, hw, hwz⟩ ⟨w', hw', hwz'⟩ =>
      disjoint_left.1 (hS.disjoint hij) (hwz ▸ hbig i w hw) (hwz' ▸ hbig j w' hw')
    inner := fun i z hz => by
      obtain ⟨s, hs⟩ := hJ (X i).2
      have h1 : (∀ j, c i z ∉ c j '' interior (standardBox (X j).2)) ↔
          z ∉ interior (standardBox (X i).2) := by
        refine ⟨fun h h' => h i (mem_image_of_mem _ h'), fun h' j hj => ?_⟩
        obtain rfl | hij := eq_or_ne i j
        · exact h' ((c i).injective.mem_set_image.1 hj)
        · exact hdisj i j hij _ (hbig i z hz) (image_mono interior_subset hj)
      have h3 : c i z ∈ standardBox k := interior_subset (hS.subset i (hbig i z hz))
      rw [mem_ofPred_eq, h1, mem_inter_iff, and_iff_left h3, hS.mem_iff i _ (hbig i z hz),
        hc.apply_eq, add_sub_cancel_left, mul_mem_cone_iff (hr i)]
      exact and_congr_left fun h2 => hs.apply_mem_cone_iff h2
    curve := fun z hz hz' => by
      refine (IsDrawing.isCurveAt hD hz.1.1.1 fun i h => hz' i ⟨centre _, ?_,
        (hc.apply_centre i).trans h⟩).congr ?_
      · exact interior_subset (ball_centre_subset _ (mem_ball_self one_half_pos))
      · have h1 : IsClosed (⋃ i, c i '' standardBox (X i).2) := isClosed_iUnion_of_finite fun i =>
          (c i).isClosedMap _ (isCompact_convex_standardBox _).1.isClosed
        filter_upwards [isOpen_interior.mem_nhds hz.2,
          h1.isOpen_compl.mem_nhds fun h => let ⟨i, hi⟩ := mem_iUnion.1 h; hz' i hi] with a ha ha'
        exact ⟨fun h => h.1.1, fun h => ⟨⟨h, interior_subset ha⟩, fun i hi =>
          ha' (mem_iUnion_of_mem i (image_mono interior_subset hi))⟩⟩ }

/-- Two tangles that are cut out of one drawing are isotopic. -/
theorem IsCutOut.isotopic (h : IsCutOut J T f v ρ S) (h' : IsCutOut J T' f v ρ S) :
    T.Isotopic T' := by
  obtain ⟨c, hc, hT⟩ := h
  obtain ⟨c', hc', hT'⟩ := h'
  obtain rfl : c = c' := funext fun i => Homeomorph.ext fun z => by
    rw [hc.apply_eq, hc'.apply_eq]
  have hΦ : IsBoxIsotopy k fun _ => .refl ℂ :=
    ⟨contDiff_snd, fun _ => isOrientedDiffeo_iff.2 .refl, fun _ => rfl, fun _ _ _ => rfl⟩
  exact hT.isotopic hT' hΦ (image_id _) (fun i => image_id _) fun i j => rfl

/-- A tangle that is cut out of a drawing is isotopic to one that is drawn by it. -/
theorem IsCutOut.exists_isDrawnBy [Finite ι] (hT : IsCutOut J T f v ρ S) {u : List (Slice ι)}
    (hS : IsBoxDrawing (colour f) k u v ρ S) :
    ∃ (T' : LabelledBoxTangle L k) (c : ι → ℂ ≃ₜ ℂ) (A : Set ℂ) (r : ι → ℝ) (θ : ℂ ≃ₜ ℂ),
      T.Isotopic T' ∧ ConsistsOf T' f c A ∧ (∀ i, IsOrientedDiffeo (c i)) ∧
        IsBoxDrawing (colour f) k u v r S ∧ IsDrawnBy k J A (fun i => (f i).1) c v r S θ := by
  have hr : ∀ i, 0 < ρ i / 2 := fun i => half_pos (hS.pos i)
  obtain ⟨T', h1, c, hc, hT'⟩ := hT.exists_shrink hS hr fun i => by linarith [hS.pos i]
  have hsub : ∀ i, closedBall (v i) (2 * (ρ i / 2)) ⊆ closedBall (v i) (2 * ρ i) := fun i =>
    closedBall_subset_closedBall (by linarith [hS.pos i])
  have hS' : IsBoxDrawing (colour f) k u v (fun i => ρ i / 2) S :=
    ⟨hS.isDrawing, hr, fun i => (hsub i).trans (hS.subset i), fun i j hij =>
      (hS.disjoint hij).mono (hsub i) (hsub j), fun i z hz => hS.mem_iff i z (hsub i hz)⟩
  choose s hs using hc.isTurn
  have hN := hS.isNormal hr (fun i => by linarith [hS.pos i]) hc
  obtain ⟨θ, hθ⟩ := BoxTangle.exists_isDrawnBy hs hN hS' (hc.isShownBy hr)
  exact ⟨T', c, _, _, θ, h1, hT', hc.isOrientedDiffeo, hS', hθ⟩

end Checks.BoxTangle

end
