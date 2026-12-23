/-
An unnested planar tree with its filled petals is squeezable.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Attach
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Petal

/-!
# The filled tree

The body of a planar spine is the union of the squares of the vertices that are no vertices of
loops, of the sticks and the discs of the loops, and of the middles of the edges that are no
loops.  For an unnested tree it is squeezable in each of its neighbourhoods: it grows from one
vertex by rectangles attached along whole edges and by discs attached along arcs.

## Main results

* `Standardisation.PlanarSpine.IsUnnested.isSqueezable_body`.
-/

noncomputable section

open Set Filter Complex Metric
open scoped Topology ContDiff Manifold

namespace Standardisation

/-- The stick of the square of the vertex of a loop, below the flat part of the outer curve. -/
def stickPiece : Set ℂ := Icc (-(3 / 20) : ℝ) (3 / 20) ×ℂ Icc (-1 : ℝ) (-(4 / 5))

/-- The affine chart with the middle `p` and the half edges `u` and `v`. -/
def frame (p u v z : ℂ) : ℂ := p + z.re • u + z.im • v

/-- The stick is in the square. -/
theorem stickPiece_subset : stickPiece ⊆ stdSquare := by
  intro z hz
  rw [stickPiece, mem_reProdIm] at hz
  rw [stdSquare, mem_reProdIm]
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2.1, by linarith [hz.2.2]⟩

/-- Below the flat part the outer gauge is more than `1`. -/
theorem one_lt_outerGauge {z : ℂ} (hx : |z.re| ≤ 1 / 2) (hy : z.im < -(4 / 5)) :
    1 < outerGauge z := by
  have hz : z ≠ 0 := fun h => by subst h; simp at hy; linarith
  have hn : ‖z‖ ≤ 2 * -z.im := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_neg (show z.im < 0 by linarith)]
    linarith
  have hside : sideWeight z = 0 := sideWeight_eq_zero hz (by linarith)
  obtain ⟨hf0, hf1⟩ := flatWeight_mem z
  have him := Complex.abs_im_le_norm z
  rw [abs_of_neg (show z.im < 0 by linarith)] at him
  simp only [outerGauge, uGauge, hside, zero_mul, zero_add, sub_zero, one_mul]
  rw [one_lt_div (by norm_num)]
  nlinarith

variable {nV nE g : ℕ}

/-- The image of the square under an axis-parallel frame. -/
theorem frame_image (p : ℂ) {a d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) :
    frame p ⟨a, 0⟩ ⟨0, d⟩ '' stdSquare = {y | |y.re - p.re| ≤ |a| ∧ |y.im - p.im| ≤ |d|} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [stdSquare, mem_reProdIm] at hz
    simp only [frame, mem_ofPred_eq]
    simp [abs_mul]
    exact ⟨mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 hz.1),
      mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 hz.2)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨(y.re - p.re) / a, (y.im - p.im) / d⟩, ?_, ?_⟩
    · rw [stdSquare, mem_reProdIm]
      refine ⟨abs_le.1 ?_, abs_le.1 ?_⟩
      · rwa [abs_div, div_le_one (abs_pos.2 ha)]
      · rwa [abs_div, div_le_one (abs_pos.2 hd)]
    · apply Complex.ext <;> simp [frame, ha, hd]

/-- The image of the square under a turned axis-parallel frame. -/
theorem frame_image_turned (p : ℂ) {a d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) :
    frame p ⟨0, a⟩ ⟨d, 0⟩ '' stdSquare = {y | |y.re - p.re| ≤ |d| ∧ |y.im - p.im| ≤ |a|} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [stdSquare, mem_reProdIm] at hz
    simp only [frame, mem_ofPred_eq]
    simp [abs_mul]
    exact ⟨mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 hz.2),
      mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 hz.1)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨(y.im - p.im) / a, (y.re - p.re) / d⟩, ?_, ?_⟩
    · rw [stdSquare, mem_reProdIm]
      refine ⟨abs_le.1 ?_, abs_le.1 ?_⟩
      · rwa [abs_div, div_le_one (abs_pos.2 ha)]
      · rwa [abs_div, div_le_one (abs_pos.2 hd)]
    · apply Complex.ext <;> simp [frame, ha, hd]

/-- **Attaching a framed rectangle.**  A rectangle in a chart, given by a frame, is attached to a
compact squeezable set along its bottom edge. -/
theorem IsSqueezable.attach_frame {N M : Set ℂ} (hM : IsSqueezable N M) (hMc : IsCompact M)
    (hN : IsOpen N) {O : Set ℂ} (hO : IsOpen O) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f O)
    (hfi : InjOn f O) (hfd : ∀ z ∈ O, (fderiv ℝ f z).det ≠ 0) {p u v : ℂ}
    (huv : u.re * v.im - u.im * v.re ≠ 0) (hQ : frame p u v '' stdSquare ⊆ O)
    (hfN : f '' (frame p u v '' stdSquare) ⊆ N)
    (hbot : ∀ x ∈ Icc (-1 : ℝ) 1, f (frame p u v ⟨x, -1⟩) ∈ M)
    (hmeet : ∀ z ∈ stdSquare, f (frame p u v z) ∈ M →
      ∀ᶠ y in 𝓝 z, f (frame p u v y) ∈ M → y.im ≤ -1) :
    IsSqueezable N (M ∪ f '' (frame p u v '' stdSquare)) := by
  set L : ℂ →L[ℝ] ℂ := reCLM.smulRight u + imCLM.smulRight v
  have hA : ∀ z, HasFDerivAt (frame p u v) L z := fun z =>
    (L.hasFDerivAt.const_add p).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [frame, L, add_assoc])
  have hAs : ContDiff ℝ ∞ (frame p u v) :=
    (contDiff_const.add (reCLM.contDiff.smul contDiff_const)).add
      (imCLM.contDiff.smul contDiff_const)
  have hL : L.det ≠ 0 := by
    rw [Canon.det_clm_complex]
    simpa [L, mul_comm] using huv
  have hAi : Function.Injective (frame p u v) := fun a b h => by
    refine ((L.toContinuousLinearEquivOfDetNeZero hL).injective ?_)
    simpa [frame, L, add_assoc] using h
  have hO' : IsOpen (frame p u v ⁻¹' O) := hO.preimage hAs.continuous
  rw [image_image]
  refine hM.attach_square_of_isCompact hMc hN hO' (fun z hz => hQ ⟨z, hz, rfl⟩)
    (hf.comp hAs.contDiffOn fun z hz => hz)
    (fun a ha b hb h => hAi (hfi ha hb h)) (fun z hz => ?_)
    (by rintro _ ⟨z, hz, rfl⟩; exact hfN ⟨_, ⟨z, hz, rfl⟩, rfl⟩) (fun x hx => ?_) hmeet
  · have h := ((hf.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z
      (hA z)
    rw [show (fun y => f (frame p u v y)) = f ∘ frame p u v from rfl, h.fderiv,
      Canon.det_clm_comp]
    exact mul_ne_zero (hfd _ hz) hL
  · have : (x : ℂ) + ((-1 : ℝ) : ℂ) * I = ⟨x, -1⟩ := by apply Complex.ext <;> simp
    rw [this]
    exact hbot x hx

namespace PlanarSpine

variable (S : PlanarSpine nV nE g)

/-- The part of the body at a vertex: the square, or the stick and the disc of a loop. -/
def piece (v : Fin nV) : Set ℂ :=
  open Classical in
  S.chart v '' (if v ∈ range S.leaf then stickPiece else stdSquare) ∪
    ⋃ i, ⋃ (_ : S.leaf i = v), S.disc i

/-- The part of the body over some vertices and edges. -/
def subBody (W : Finset (Fin nV)) (F : Finset (Fin nE)) : Set ℂ :=
  (⋃ v ∈ W, S.piece v) ∪ ⋃ e ∈ F, S.band e '' bandMiddle

/-- The body of a spine. -/
def body : Set ℂ :=
  (⋃ v, S.piece v) ∪ ⋃ e ∈ (range S.loop)ᶜ, S.band e '' bandMiddle

variable {S}

/-- The piece of the vertex of a loop. -/
theorem piece_leaf (i : Fin g) :
    S.piece (S.leaf i) = S.chart (S.leaf i) '' stickPiece ∪ S.disc i := by
  classical
  rw [piece, if_pos (mem_range_self i)]
  congr 1
  ext x
  simp only [mem_iUnion, exists_prop]
  exact ⟨fun ⟨j, hj, hx⟩ => S.leaf_injective hj ▸ hx, fun hx => ⟨i, rfl, hx⟩⟩

/-- The piece of another vertex. -/
theorem piece_of_notMem {v : Fin nV} (hv : v ∉ range S.leaf) :
    S.piece v = S.chart v '' stdSquare := by
  classical
  rw [piece, if_neg hv]
  refine union_eq_self_of_subset_right ?_
  simp only [iUnion_subset_iff]
  exact fun i hi => (hv ⟨i, hi⟩).elim

/-- A piece is in its square and its disc. -/
theorem piece_subset {v : Fin nV} {x : ℂ} (hx : x ∈ S.piece v) :
    x ∈ S.chart v '' stdSquare ∨ ∃ i, S.leaf i = v ∧ x ∈ S.disc i := by
  classical
  rcases hx with h | h
  · refine Or.inl (image_mono ?_ h)
    split_ifs
    · exact stickPiece_subset
    · exact subset_rfl
  · simp only [mem_iUnion, exists_prop] at h
    exact Or.inr h

/-- A piece is compact. -/
theorem isCompact_piece (v : Fin nV) : IsCompact (S.piece v) := by
  classical
  refine IsCompact.union (IsCompact.image ?_ (S.chart v).continuous) ?_
  · split_ifs
    · exact isCompact_Icc.reProdIm isCompact_Icc
    · exact isCompact_Icc.reProdIm isCompact_Icc
  · refine isCompact_iUnion fun i => isCompact_iUnion fun _ => ?_
    obtain ⟨c, hl, hr⟩ := S.exists_isLoop_outerCurve i
    obtain ⟨D, hD⟩ := exists_disc_param hl
    rw [disc, ← hr, closure_inside_range_of_param hD]
    exact (isCompact_closedBall _ _).image D.continuous

/-- The middle of a band is compact. -/
theorem isCompact_bandMiddle (e : Fin nE) : IsCompact (S.band e '' bandMiddle) := by
  obtain ⟨O, -, hRO, hb, -, -⟩ := S.band_embedded e
  exact (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
    (hb.continuousOn.mono (bandMiddle_subset.trans hRO))

/-- A part of the body is compact. -/
theorem isCompact_subBody (W : Finset (Fin nV)) (F : Finset (Fin nE)) :
    IsCompact (S.subBody W F) :=
  (W.isCompact_biUnion fun v _ => isCompact_piece v).union
    (F.isCompact_biUnion fun e _ => isCompact_bandMiddle e)

namespace IsUnnested

variable (hS : S.IsUnnested)

include hS

/-- A band that is no loop meets a piece only at its ends there. -/
theorem band_mem_piece {e : Fin nE} (he : e ∉ range S.loop) {v : Fin nV} {z : ℂ}
    (hz : z ∈ bandRect) (h : S.band e z ∈ S.piece v) :
    ∃ b, S.ends e b = v ∧ z.re = if b then 1 else 0 := by
  rcases piece_subset h with h | ⟨i, -, hi⟩
  · exact S.band_inter_square e v z hz h
  · exact (disjoint_left.1 (hS.band_disjoint_disc fun h' => he ⟨i, h'.symm⟩)
      ⟨z, hz, rfl⟩ hi).elim

omit hS in
/-- The window of a band that is no loop is in the piece at that end. -/
theorem window_mem_piece {e : Fin nE} (he : e ∉ range S.loop) {b : Bool} {z : ℂ}
    (hz : z ∈ bandMiddle) (hb : z.re = if b then 1 else 0) :
    S.band e z ∈ S.piece (S.ends e b) := by
  classical
  rw [(S.band_eq e b z (bandMiddle_subset hz) hb).eq_of_nhds]
  obtain ⟨-, h2⟩ := mem_reProdIm.1 hz
  refine Or.inl ⟨_, ?_, rfl⟩
  split_ifs with hv
  · obtain ⟨i, hi⟩ := hv
    rw [S.slot_eq_zero_of_ends_leaf hi.symm fun h => he ⟨i, h.symm⟩, stickPiece, mem_reProdIm]
    cases b <;> simp [arm, slotX, slotSign, hb] <;>
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith [h2.1, h2.2]
  · rw [stdSquare, mem_reProdIm]
    generalize S.slot e b = k
    fin_cases k <;> cases b <;> simp [arm, slotX, slotSign, hb] <;>
      constructor <;> linarith [h2.1, h2.2]

/-- Different pieces are disjoint. -/
theorem piece_disjoint {v w : Fin nV} (h : v ≠ w) : Disjoint (S.piece v) (S.piece w) := by
  rw [disjoint_left]
  intro x hx hx'
  rcases piece_subset hx with h1 | ⟨i, hi, h1⟩ <;> rcases piece_subset hx' with h2 | ⟨j, hj, h2⟩
  · exact disjoint_left.1 (S.disjoint_square v w h) h1 h2
  · exact disjoint_left.1 (hS.square_disjoint_disc (hj ▸ h)) h1 h2
  · exact disjoint_left.1 (hS.square_disjoint_disc (hi ▸ h.symm)) h2 h1
  · exact disjoint_left.1 (hS.disc_disjoint fun h' => h (by rw [← hi, h', hj])) h1 h2

/-- The square of a vertex outside does not meet the part of the body over other vertices. -/
theorem square_notMem_subBody {W : Finset (Fin nV)} {F : Finset (Fin nE)}
    (hF : ∀ e ∈ F, e ∉ range S.loop ∧ ∀ b, S.ends e b ∈ W) {w : Fin nV} (hw : w ∉ W) :
    Disjoint (S.chart w '' stdSquare) (S.subBody W F) := by
  rw [disjoint_left]
  intro x hx hx'
  rcases hx' with h | h
  · simp only [mem_iUnion, exists_prop] at h
    obtain ⟨v, hv, h⟩ := h
    have hvw : w ≠ v := fun h' => hw (h' ▸ hv)
    rcases piece_subset h with h1 | ⟨i, hi, h1⟩
    · exact disjoint_left.1 (S.disjoint_square w v hvw) hx h1
    · exact disjoint_left.1 (hS.square_disjoint_disc (hi ▸ hvw)) hx h1
  · simp only [mem_iUnion, exists_prop] at h
    obtain ⟨e, he, z, hz, rfl⟩ := h
    obtain ⟨b, hb, -⟩ := S.band_inter_square e w z (bandMiddle_subset hz) hx
    exact hw (hb ▸ (hF e he).2 b)

/-- The band from an old vertex to a new one is attached. -/
theorem attach_band {N : Set ℂ} (hN : IsOpen N) {W : Finset (Fin nV)} {F : Finset (Fin nE)}
    (hF : ∀ e ∈ F, e ∉ range S.loop ∧ ∀ b, S.ends e b ∈ W) {e : Fin nE} (he : e ∉ range S.loop)
    {b : Bool} (hu : S.ends e b ∈ W) (hw : S.ends e (!b) ∉ W)
    (heN : S.band e '' bandMiddle ⊆ N) (hM : IsSqueezable N (S.subBody W F)) :
    IsSqueezable N (S.subBody W F ∪ S.band e '' bandMiddle) := by
  obtain ⟨O, hO, hRO, hb, hbi, hbd⟩ := S.band_embedded e
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = if b then -1 else 1 := ⟨_, rfl⟩
  have hσ0 : σ ≠ 0 := by cases b <;> simp [hσ]
  have himg : frame ⟨1 / 2, 0⟩ ⟨0, 3 / 2⟩ ⟨σ / 2, 0⟩ '' stdSquare = bandMiddle := by
    rw [frame_image_turned _ (by norm_num) (by simp [hσ0])]
    ext y
    simp only [bandMiddle, mem_reProdIm, mem_ofPred_eq, mem_Icc, abs_le]
    cases b <;> norm_num [hσ, abs_div]
  rw [← himg] at heN ⊢
  refine hM.attach_frame (isCompact_subBody W F) hN hO hb hbi (fun z hz => (hbd z hz).ne')
    (by simp [hσ0]) (himg ▸ bandMiddle_subset.trans hRO) heN (fun x hx => ?_) fun z hz hzM => ?_
  · have hmem : frame ⟨1 / 2, 0⟩ ⟨0, 3 / 2⟩ ⟨σ / 2, 0⟩ ⟨x, -1⟩ ∈ bandMiddle := himg ▸
      mem_image_of_mem _ (mem_reProdIm.2 ⟨hx, by norm_num⟩)
    refine Or.inl (mem_iUnion₂.2 ⟨_, hu, window_mem_piece he hmem ?_⟩)
    cases b <;> simp [frame, hσ] <;> norm_num
  -- near the bottom edge the band has left the body
  have hbot : ∀ y : ℂ, frame ⟨1 / 2, 0⟩ ⟨0, 3 / 2⟩ ⟨σ / 2, 0⟩ y ∈ bandRect →
      S.band e (frame ⟨1 / 2, 0⟩ ⟨0, 3 / 2⟩ ⟨σ / 2, 0⟩ y) ∈ S.subBody W F → y.im = -1 := by
    intro y hy hyM
    rcases hyM with h | h
    · simp only [mem_iUnion, exists_prop] at h
      obtain ⟨v, hv, h⟩ := h
      obtain ⟨c, hc, hre⟩ := hS.band_mem_piece he hy h
      have hcb : c = b := by
        by_contra hne
        rw [Bool.eq_not.2 hne] at hc
        exact hw (hc ▸ hv)
      subst hcb
      cases c <;> simp [frame, hσ] at hre <;> linarith
    · simp only [mem_iUnion, exists_prop] at h
      obtain ⟨e', he', z', hz', heq⟩ := h
      have hne : e ≠ e' := fun h => hw (h ▸ (hF e' he').2 (!b))
      exact (disjoint_left.1 (S.disjoint_band e e' hne) ⟨_, hy, rfl⟩
        ⟨z', bandMiddle_subset hz', heq⟩).elim
  have hz1 : z.im = -1 := hbot z (bandMiddle_subset (himg ▸ mem_image_of_mem _ hz)) hzM
  rw [stdSquare, mem_reProdIm] at hz
  filter_upwards [(isOpen_lt continuous_re.abs continuous_const).mem_nhds
      (show |z.re| < 4 / 3 by rw [abs_lt]; constructor <;> linarith [hz.1.1, hz.1.2]),
    (isOpen_lt continuous_im continuous_const).mem_nhds (show z.im < 1 by linarith)] with y hy1 hy2
    hy
  by_contra hlt
  rw [not_le] at hlt
  refine hlt.ne' (hbot y ?_ hy)
  rw [bandRect, mem_reProdIm]
  rw [abs_lt] at hy1
  cases b <;> simp [frame, hσ] <;> constructor <;> constructor <;> linarith [hy1.1, hy1.2]

/-- Near its square the body grown by the band is on the far side of the window. -/
theorem near_square {W : Finset (Fin nV)} {F : Finset (Fin nE)}
    (hF : ∀ e ∈ F, e ∉ range S.loop ∧ ∀ b, S.ends e b ∈ W) {e : Fin nE}
    {b : Bool} (hu : S.ends e (!b) ∈ W) (hw : S.ends e b ∉ W) {p : ℂ} (hp : p ∈ stdSquare) :
    ∀ᶠ y in 𝓝 p, S.chart (S.ends e b) y ∈ S.subBody W F ∪ S.band e '' bandMiddle →
      |y.re - slotX (S.slot e b)| ≤ 3 / 20 ∧ 1 ≤ slotSign (S.slot e b) * y.im := by
  set w := S.ends e b
  set k := S.slot e b
  have hold : ∀ᶠ y in 𝓝 p, S.chart w y ∉ S.subBody W F :=
    (((isCompact_subBody W F).isClosed.preimage (S.chart w).continuous).isOpen_compl.mem_nhds
      (disjoint_left.1 (hS.square_notMem_subBody hF hw) ⟨p, hp, rfl⟩))
  have hband : ∀ᶠ y in 𝓝 p, S.chart w y ∈ S.band e '' bandMiddle →
      |y.re - slotX k| ≤ 3 / 20 ∧ 1 ≤ slotSign k * y.im := by
    -- the part of the band away from its straight end
    obtain ⟨O, hO, hO'⟩ : ∃ O, IsOpen O ∧ ∀ z, z ∈ O ↔
        ∀ᶠ y in 𝓝 z, S.band e y = S.chart w (arm k b y) :=
      ⟨_, isOpen_setOfPred_eventually_nhds, fun z => Iff.rfl⟩
    obtain ⟨Ob, -, hRO, hb, -, -⟩ := S.band_embedded e
    set C := S.band e '' (bandMiddle \ O)
    have hC : IsCompact C := ((isCompact_Icc.reProdIm isCompact_Icc).diff hO).image_of_continuousOn
      (hb.continuousOn.mono ((sdiff_subset.trans bandMiddle_subset).trans hRO))
    have hpC : S.chart w p ∉ C := by
      rintro ⟨z, ⟨hz, hzO⟩, he⟩
      obtain ⟨c, hc, hre⟩ := S.band_inter_square e w z (bandMiddle_subset hz) ⟨p, hp, he.symm⟩
      have hcb : c = b := by
        by_contra hne
        rw [Bool.eq_not.2 hne] at hc
        exact hw (hc ▸ hu)
      subst hcb
      exact hzO ((hO' z).2 (S.band_eq e c z (bandMiddle_subset hz) hre))
    filter_upwards [(hC.isClosed.preimage (S.chart w).continuous).isOpen_compl.mem_nhds hpC] with
      y hy ⟨z, hz, he⟩
    have hzO : z ∈ O := by
      by_contra h
      exact hy ⟨z, ⟨hz, h⟩, he⟩
    have hy' : arm k b z = y := by
      exact (S.chart w).injective ((((hO' z).1 hzO).self_of_nhds).symm.trans he)
    obtain ⟨h1, h2⟩ := mem_reProdIm.1 hz
    rw [← hy']
    generalize k = j
    fin_cases j <;> cases b <;> simp [arm, slotX, slotSign, abs_le] <;>
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  filter_upwards [hold, hband] with y h1 h2 h3
  exact h2 (h3.resolve_left h1)

/-- The square of a new vertex that is no vertex of a loop is attached in three columns. -/
theorem attach_vertex {N : Set ℂ} (hN : IsOpen N) {W : Finset (Fin nV)} {F : Finset (Fin nE)}
    (hF : ∀ e ∈ F, e ∉ range S.loop ∧ ∀ b, S.ends e b ∈ W) {e : Fin nE}
    {b : Bool} (hu : S.ends e (!b) ∈ W) (hw : S.ends e b ∉ W)
    (hwN : S.chart (S.ends e b) '' stdSquare ⊆ N)
    (hM : IsSqueezable N (S.subBody W F ∪ S.band e '' bandMiddle)) :
    IsSqueezable N
      (S.subBody W F ∪ S.band e '' bandMiddle ∪ S.chart (S.ends e b) '' stdSquare) := by
  set w := S.ends e b
  set k := S.slot e b
  set M := S.subBody W F ∪ S.band e '' bandMiddle
  have hMc : IsCompact M := (isCompact_subBody W F).union (isCompact_bandMiddle e)
  have hnear := fun p hp => hS.near_square hF hu hw (p := p) hp
  have hchart : ContDiffOn ℝ ∞ (S.chart w) univ := (S.chart w).contDiff.contDiffOn
  have hd : ∀ z ∈ (univ : Set ℂ), (fderiv ℝ (S.chart w) z).det ≠ 0 := fun z _ =>
    (S.det_chart w z).ne'
  have hin : ∀ {R : Set ℂ}, R ⊆ stdSquare → S.chart w '' R ⊆ N := fun h =>
    (image_mono h).trans hwN
  have hk : slotSign k * slotSign k = 1 := slotSign_mul_self k
  have hkabs : |slotSign k| = 1 := by
    generalize k = j
    fin_cases j <;> simp [slotSign]
  have hxk : |slotX k| ≤ 1 / 2 := by
    generalize k = j
    fin_cases j <;> simp [slotX]
  rw [abs_le] at hxk
  obtain ⟨a, ha⟩ : ∃ a, a = slotX k + 3 / 20 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = slotX k - 3 / 20 := ⟨_, rfl⟩
  -- the column of the window
  set A₁ := frame ⟨slotX k, 0⟩ ⟨3 / 20, 0⟩ ⟨0, -slotSign k⟩
  have hcol : A₁ '' stdSquare = {y | |y.re - slotX k| ≤ 3 / 20 ∧ |y.im| ≤ 1} := by
    rw [frame_image _ (by norm_num) (by
      intro h; rw [neg_eq_zero] at h; rw [h] at hk; norm_num at hk)]
    norm_num [hkabs]
  have hcol' : A₁ '' stdSquare ⊆ stdSquare := by
    rw [hcol]
    intro y hy
    rw [stdSquare, mem_reProdIm]
    have := abs_le.1 hy.1
    exact ⟨⟨by linarith, by linarith⟩, abs_le.1 hy.2⟩
  have h₁ : IsSqueezable N (M ∪ S.chart w '' (A₁ '' stdSquare)) := by
    refine hM.attach_frame hMc hN isOpen_univ hchart (S.chart w).injective.injOn hd
      (by simp; intro h; rw [h] at hk; norm_num at hk) (subset_univ _) (hin hcol')
      (fun x hx => ?_) fun z hz _ => ?_
    · right
      refine ⟨⟨if b then 1 else 0, (if b then 1 else -1) * slotSign k * (3 / 2) * x⟩, ?_, ?_⟩
      · rw [bandMiddle, mem_reProdIm]
        generalize k = j
        fin_cases j <;> cases b <;> simp [slotSign] <;> constructor <;> linarith [hx.1, hx.2]
      · rw [(S.band_eq e b _ (mem_reProdIm.2 ⟨?_, ?_⟩) rfl).eq_of_nhds]
        · congr 1
          apply Complex.ext
          · cases b <;> simp [frame, arm, k] <;> linear_combination
              ((3 / 20) * x) * hk
          · cases b <;> simp [frame, arm, k]
        · cases b <;> norm_num
        · generalize k = j
          fin_cases j <;> cases b <;> simp [slotSign] <;> constructor <;> linarith [hx.1, hx.2]
    · have hA : Continuous A₁ := by unfold A₁ frame; fun_prop
      filter_upwards [hA.continuousAt.eventually (hnear _ (hcol' (mem_image_of_mem _ hz)))] with
        y hy hyM
      obtain ⟨-, h2⟩ := hy hyM
      simp [A₁, frame] at h2
      nlinarith
  -- everything so far is over the interval of the column near the square
  have hnear' : ∀ p ∈ stdSquare, ∀ᶠ y in 𝓝 p,
      S.chart w y ∈ M ∪ S.chart w '' (A₁ '' stdSquare) → y.re ∈ Icc c a := fun p hp => by
    filter_upwards [hnear p hp] with y hy hyM
    rcases hyM with h | ⟨q, hq, he⟩
    · have := abs_le.1 (hy h).1
      constructor <;> linarith
    · rw [(S.chart w).injective he, hcol] at hq
      have := abs_le.1 hq.1
      constructor <;> linarith
  -- the part to the right
  set A₂ := frame ⟨(a + 1) / 2, 0⟩ ⟨0, 1⟩ ⟨(1 - a) / 2, 0⟩
  have hr : A₂ '' stdSquare = {y | |y.re - (a + 1) / 2| ≤ (1 - a) / 2 ∧ |y.im| ≤ 1} := by
    rw [frame_image_turned _ one_ne_zero (by intro h; linarith)]
    simp [abs_of_nonneg (show 0 ≤ (1 - a) / 2 by linarith)]
  have hr' : A₂ '' stdSquare ⊆ stdSquare := by
    rw [hr]
    intro y hy
    rw [stdSquare, mem_reProdIm]
    have := abs_le.1 hy.1
    exact ⟨⟨by linarith, by linarith⟩, abs_le.1 hy.2⟩
  have hside : ∀ y ∈ stdSquare, y.re ∈ Icc c a → y ∈ A₁ '' stdSquare := fun y hy hyc => by
    rw [hcol]
    exact ⟨abs_le.2 ⟨by linarith [hyc.1], by linarith [hyc.2]⟩, abs_le.2 (mem_reProdIm.1 hy).2⟩
  have h₂ : IsSqueezable N
      (M ∪ S.chart w '' (A₁ '' stdSquare) ∪ S.chart w '' (A₂ '' stdSquare)) := by
    refine h₁.attach_frame (hMc.union (((isCompact_Icc.reProdIm isCompact_Icc).image
      (by unfold A₁ frame; fun_prop)).image (S.chart w).continuous)) hN isOpen_univ hchart
      (S.chart w).injective.injOn hd (by simp; intro h; linarith) (subset_univ _) (hin hr')
      (fun x hx => ?_) fun z hz _ => ?_
    · refine Or.inr (mem_image_of_mem _ (hside _ (hr' ?_) ?_))
      · exact mem_image_of_mem _ (mem_reProdIm.2 ⟨hx, by norm_num⟩)
      · simp [frame]
        constructor <;> linarith
    · have hA : Continuous A₂ := by unfold A₂ frame; fun_prop
      filter_upwards [hA.continuousAt.eventually (hnear' _ (hr' (mem_image_of_mem _ hz)))] with
        y hy hyM
      obtain ⟨-, h2⟩ := hy hyM
      simp [A₂, frame] at h2
      nlinarith
  -- the part to the left
  set A₃ := frame ⟨(c - 1) / 2, 0⟩ ⟨0, 1⟩ ⟨-((c + 1) / 2), 0⟩
  have hl : A₃ '' stdSquare = {y | |y.re - (c - 1) / 2| ≤ (c + 1) / 2 ∧ |y.im| ≤ 1} := by
    rw [frame_image_turned _ one_ne_zero (by intro h; linarith)]
    simp [abs_of_nonneg (show 0 ≤ (c + 1) / 2 by linarith)]
  have hl' : A₃ '' stdSquare ⊆ stdSquare := by
    rw [hl]
    intro y hy
    rw [stdSquare, mem_reProdIm]
    have := abs_le.1 hy.1
    exact ⟨⟨by linarith, by linarith⟩, abs_le.1 hy.2⟩
  have h₃ : IsSqueezable N (M ∪ S.chart w '' (A₁ '' stdSquare) ∪ S.chart w '' (A₂ '' stdSquare) ∪
      S.chart w '' (A₃ '' stdSquare)) := by
    refine h₂.attach_frame ((hMc.union (((isCompact_Icc.reProdIm isCompact_Icc).image
      (by unfold A₁ frame; fun_prop)).image (S.chart w).continuous)).union
        (((isCompact_Icc.reProdIm isCompact_Icc).image (by unfold A₂ frame; fun_prop)).image
          (S.chart w).continuous)) hN isOpen_univ hchart (S.chart w).injective.injOn hd
      (by simp; intro h; linarith) (subset_univ _) (hin hl') (fun x hx => ?_) fun z hz _ => ?_
    · refine Or.inl (Or.inr (mem_image_of_mem _ (hside _ (hl' ?_) ?_)))
      · exact mem_image_of_mem _ (mem_reProdIm.2 ⟨hx, by norm_num⟩)
      · simp [frame]
        constructor <;> linarith
    · have hA : Continuous A₃ := by unfold A₃ frame; fun_prop
      filter_upwards [hA.continuousAt.eventually (hnear' _ (hl' (mem_image_of_mem _ hz)))] with
        y hy hyM
      have h2 : c ≤ (A₃ y).re := by
        rcases hyM with h | ⟨q, hq, he⟩
        · exact (hy h).1
        · rw [(S.chart w).injective he, hr] at hq
          linarith [(abs_le.1 hq.1).1]
      simp [A₃, frame] at h2
      nlinarith
  refine h₃.mono (union_subset (by intro x hx; exact Or.inl (Or.inl (Or.inl hx))) ?_)
  rintro _ ⟨y, hy, rfl⟩
  have hy' := mem_reProdIm.1 hy
  rcases le_or_gt y.re a with h | h
  · rcases le_or_gt c y.re with h' | h'
    · exact Or.inl (Or.inl (Or.inr (mem_image_of_mem _ (hside y hy ⟨h', h⟩))))
    · refine Or.inr (mem_image_of_mem _ ?_)
      rw [hl]
      exact ⟨abs_le.2 ⟨by linarith [hy'.1.1], by linarith⟩, abs_le.2 hy'.2⟩
  · refine Or.inl (Or.inr (mem_image_of_mem _ ?_))
    rw [hr]
    exact ⟨abs_le.2 ⟨by linarith, by linarith [hy'.1.2]⟩, abs_le.2 hy'.2⟩

/-- The stick and the disc of a new vertex of a loop are attached. -/
theorem attach_leaf {N : Set ℂ} (hN : IsOpen N) {W : Finset (Fin nV)} {F : Finset (Fin nE)}
    (hF : ∀ e ∈ F, e ∉ range S.loop ∧ ∀ b, S.ends e b ∈ W) {e : Fin nE} (he : e ∉ range S.loop)
    {b : Bool} (hu : S.ends e (!b) ∈ W) (hw : S.ends e b ∉ W) {i : Fin g}
    (hi : S.ends e b = S.leaf i) (hwN : S.piece (S.leaf i) ⊆ N)
    (hM : IsSqueezable N (S.subBody W F ∪ S.band e '' bandMiddle)) :
    IsSqueezable N (S.subBody W F ∪ S.band e '' bandMiddle ∪ S.piece (S.leaf i)) := by
  rw [piece_leaf] at hwN ⊢
  set M := S.subBody W F ∪ S.band e '' bandMiddle
  have hMc : IsCompact M := (isCompact_subBody W F).union (isCompact_bandMiddle e)
  have hk : S.slot e b = 0 := S.slot_eq_zero_of_ends_leaf hi fun h => he ⟨i, h.symm⟩
  set A := frame ⟨0, -(9 / 10)⟩ ⟨3 / 20, 0⟩ ⟨0, 1 / 10⟩
  have hA' : A '' stdSquare = stickPiece := by
    rw [frame_image _ (by norm_num) (by norm_num)]
    ext y
    simp only [stickPiece, mem_reProdIm, mem_Icc, mem_ofPred_eq, abs_le]
    norm_num
    intros
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  have hnear : ∀ p ∈ stdSquare, ∀ᶠ y in 𝓝 p, S.chart (S.leaf i) y ∈ M →
      |y.re| ≤ 3 / 20 ∧ y.im ≤ -1 := fun p hp => by
    have h := hS.near_square hF hu hw (p := p) hp
    rw [hi, hk] at h
    filter_upwards [h] with y hy hyM
    obtain ⟨h1, h2⟩ := hy hyM
    simp [slotX, slotSign] at h1 h2
    exact ⟨h1, by linarith⟩
  have h₁ : IsSqueezable N (M ∪ S.chart (S.leaf i) '' stickPiece) := by
    rw [← hA']
    refine hM.attach_frame hMc hN isOpen_univ (S.chart _).contDiff.contDiffOn
      (S.chart _).injective.injOn (fun z _ => (S.det_chart _ z).ne') (by norm_num) (subset_univ _)
      (by rw [hA']; exact subset_union_left.trans hwN) (fun x hx => ?_) fun z hz _ => ?_
    · right
      refine ⟨⟨if b then 1 else 0, (if b then -1 else 1) * (3 / 2) * x⟩, ?_, ?_⟩
      · rw [bandMiddle, mem_reProdIm]
        cases b <;> simp <;> constructor <;> linarith [hx.1, hx.2]
      · rw [(S.band_eq e b _ (mem_reProdIm.2 ⟨?_, ?_⟩) rfl).eq_of_nhds, hi, hk]
        · congr 1
          apply Complex.ext <;> cases b <;> simp [frame, arm, slotX, slotSign] <;> ring
        · cases b <;> norm_num
        · cases b <;> simp <;> constructor <;> linarith [hx.1, hx.2]
    · have hA : Continuous A := by unfold A frame; fun_prop
      have hm : A z ∈ stdSquare := stickPiece_subset (hA' ▸ mem_image_of_mem _ hz)
      filter_upwards [hA.continuousAt.eventually (hnear _ hm)] with y hy hyM
      obtain ⟨-, h2⟩ := hy hyM
      simp [A, frame] at h2
      linarith
  -- the disc meets this in the flat segment
  set K := S.chart (S.leaf i) '' (Icc (-(3 / 20) : ℝ) (3 / 20) ×ℂ {-(4 / 5 : ℝ)})
  obtain ⟨c, hl, hr⟩ := S.exists_isLoop_outerCurve i
  have hKc : IsClosed K :=
    ((isCompact_Icc.reProdIm isCompact_singleton).image (S.chart _).continuous).isClosed
  have hKsub : ∀ x ∈ K, x ∈ S.outerCurve i ∧ x ∈ S.chart (S.leaf i) '' stickPiece := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_reProdIm, mem_singleton_iff] at hy
    have hys : y ∈ stickPiece :=
      mem_reProdIm.2 ⟨hy.1, by rw [hy.2]; norm_num⟩
    refine ⟨(S.chart_mem_outerCurve i (stickPiece_subset hys)).2 ?_, y, hys, rfl⟩
    rw [outerGauge_stick (by rw [hy.2]; norm_num) (by
      rw [hy.2]; exact (abs_le.2 hy.1).trans (by norm_num)), hy.2]
    norm_num
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, c t₀ ∉ K := by
    have hp : (⟨1 / 2, S.side i⟩ : ℂ) ∈ bandRect := by
      rw [bandRect, mem_reProdIm]
      rcases S.side_cases i with h | h <;> rw [h] <;> norm_num
    obtain ⟨t, ht⟩ : S.band (S.loop i) ⟨1 / 2, S.side i⟩ ∈ range c :=
      hr ▸ (S.band_mem_outerCurve i hp).2 rfl
    refine ⟨t, fun h => ?_⟩
    obtain ⟨y, hy, hye⟩ := (hKsub _ h).2
    obtain ⟨b', -, hb'⟩ := S.band_inter_square _ _ _ hp
      ⟨y, stickPiece_subset hy, hye.trans ht⟩
    cases b' <;> norm_num at hb'
  obtain ⟨D, hDs, hDb, hDK⟩ := exists_disc_lower_half hl hKc ht₀
  have hdisc : D '' closedBall 0 1 = S.disc i := by rw [hDb, disc, hr]
  have hmeet : S.disc i ∩ (M ∪ S.chart (S.leaf i) '' stickPiece) = K := by
    refine Subset.antisymm ?_ fun x hx => ⟨?_, Or.inr (hKsub x hx).2⟩
    · rintro x ⟨hx, (h | h) | ⟨y, hy, rfl⟩⟩
      · exfalso
        rcases h with h | h
        · simp only [mem_iUnion, exists_prop] at h
          obtain ⟨v, hv, h⟩ := h
          refine disjoint_left.1 (hS.piece_disjoint fun h' => hw ?_) h
            (show x ∈ S.piece (S.leaf i) by rw [piece_leaf]; exact Or.inr hx)
          rw [hi, ← h']
          exact hv
        · simp only [mem_iUnion, exists_prop] at h
          obtain ⟨e', he', z, hz, rfl⟩ := h
          exact disjoint_left.1 (hS.band_disjoint_disc fun h' => (hF e' he').1 ⟨i, h'.symm⟩)
            ⟨z, bandMiddle_subset hz, rfl⟩ hx
      · obtain ⟨z, hz, rfl⟩ := h
        exact (disjoint_left.1 (hS.band_disjoint_disc fun h' => he ⟨i, h'.symm⟩)
          ⟨z, bandMiddle_subset hz, rfl⟩ hx).elim
      · refine ⟨y, ?_, rfl⟩
        rw [stickPiece, mem_reProdIm] at hy
        refine mem_reProdIm.2 ⟨hy.1, ?_⟩
        by_contra hne
        exact chart_notMem_disc (hS.centre_mem i) (stickPiece_subset (mem_reProdIm.2 hy))
          (one_lt_outerGauge ((abs_le.2 hy.1).trans (by norm_num))
            (lt_of_le_of_ne hy.2.2 hne)) hx
    · rw [disc, ← hr, closure_inside_range hl, hr]
      exact Or.inr (hKsub x hx).1
  have hKimg : closedBall (0 : ℂ) 1 ∩ D ⁻¹' (M ∪ S.chart (S.leaf i) '' stickPiece) =
      D.symm '' K := by
    rw [← hmeet, ← hdisc]
    ext z
    constructor
    · exact fun hz => ⟨D z, ⟨⟨z, hz.1, rfl⟩, hz.2⟩, D.symm_apply_apply z⟩
    · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hyM⟩, rfl⟩
      rw [D.symm_apply_apply]
      exact ⟨hy, hyM⟩
  have h₂ := h₁.attach_disc (hMc.union ((isCompact_Icc.reProdIm isCompact_Icc).image
      (S.chart _).continuous)) hN D (by rw [hdisc]; exact subset_union_right.trans hwN)
    (fun z hz hzM => ?_)
    (by
      rw [hKimg]
      exact (((convex_Icc _ _).linear_preimage Complex.reLm).inter
        ((convex_singleton _).linear_preimage Complex.imLm)).isPreconnected.image _
          (S.chart _).continuous.continuousOn |>.image _ D.symm.continuous.continuousOn)
    (by
      rw [hKimg]
      refine Nonempty.image _ (Nonempty.image _ ⟨⟨0, -(4 / 5)⟩, ?_⟩)
      rw [mem_reProdIm]
      norm_num)
  · rw [hdisc] at h₂
    rwa [← union_assoc]
  · have hK : D z ∈ K := hmeet ▸ ⟨hdisc ▸ mem_image_of_mem D hz, hzM⟩
    have hs : z ∈ sphere (0 : ℂ) 1 := by
      obtain ⟨y, hy, hye⟩ : D z ∈ D '' sphere 0 1 := by
        rw [hDs, hr]
        exact (hKsub _ hK).1
      rwa [← D.injective hye]
    exact ⟨mem_sphere_zero_iff_norm.1 hs, hDK z hs hK⟩

/-- One vertex alone is squeezable. -/
theorem isSqueezable_piece {N : Set ℂ} (hN : IsOpen N) (v : Fin nV) (hv : S.piece v ⊆ N) :
    IsSqueezable N (S.piece v) := by
  by_cases hl : v ∈ range S.leaf
  · obtain ⟨i, rfl⟩ := hl
    rw [piece_leaf] at hv ⊢
    obtain ⟨c, hl, hr⟩ := S.exists_isLoop_outerCurve i
    obtain ⟨D, hD⟩ := exists_disc_param hl
    have hdisc : D '' closedBall 0 1 = S.disc i := by
      rw [disc, ← hr, closure_inside_range_of_param hD]
    have h₁ : IsSqueezable N (S.disc i) :=
      hdisc ▸ isSqueezable_disc hN D (hdisc ▸ subset_union_right.trans hv)
    set A := frame ⟨0, -(9 / 10)⟩ ⟨3 / 20, 0⟩ ⟨0, -(1 / 10)⟩
    have hA' : A '' stdSquare = stickPiece := by
      rw [frame_image _ (by norm_num) (by norm_num)]
      ext y
      simp only [stickPiece, mem_reProdIm, mem_Icc, mem_ofPred_eq, abs_le]
      norm_num
      intros
      constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
    rw [union_comm, ← hA']
    refine h₁.attach_frame (hdisc ▸ (isCompact_closedBall _ _).image D.continuous) hN
      isOpen_univ (S.chart _).contDiff.contDiffOn
      (S.chart _).injective.injOn (fun z _ => (S.det_chart _ z).ne') (by norm_num) (subset_univ _)
      (by rw [hA']; exact subset_union_left.trans hv) (fun x hx => ?_) fun z hz hzM => ?_
    · rw [disc, ← hr, closure_inside_range hl, hr]
      refine Or.inr ((S.chart_mem_outerCurve i ?_).2 ?_)
      · exact stickPiece_subset (hA' ▸ mem_image_of_mem A (mem_reProdIm.2 ⟨hx, by norm_num⟩))
      · rw [outerGauge_stick (by simp [frame]; norm_num) (by
          simp [frame, abs_mul]
          norm_num
          linarith [abs_le.2 hx])]
        simp [frame]
        norm_num
    · -- only the top of the stick is in the disc
      have hkey : ∀ y : ℂ, |y.re| ≤ 2 → y.im ∈ Icc (-2 : ℝ) 1 →
          S.chart (S.leaf i) (A y) ∈ S.disc i → y.im ≤ -1 := by
        intro y h1 h2 hy
        by_contra hlt
        rw [not_le] at hlt
        rw [abs_le] at h1
        refine chart_notMem_disc (hS.centre_mem i) ?_ (one_lt_outerGauge ?_ ?_) hy
        · rw [stdSquare, mem_reProdIm]
          simp [A, frame]
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h2.1, h2.2]
        · simp [A, frame, abs_mul]
          norm_num
          linarith [abs_le.2 h1]
        · simp [A, frame]
          linarith
      rw [stdSquare, mem_reProdIm] at hz
      have hz1 : z.im ≤ -1 :=
        hkey z ((abs_le.2 hz.1).trans (by norm_num)) ⟨by linarith [hz.2.1], hz.2.2⟩ hzM
      filter_upwards [(isOpen_lt continuous_re.abs continuous_const).mem_nhds
          (show |z.re| < 2 by linarith [abs_le.2 hz.1]),
        (isOpen_Ioo.preimage continuous_im).mem_nhds
          (show z.im ∈ Ioo (-2 : ℝ) 1 from ⟨by linarith [hz.2.1], by linarith⟩)] with y h1 h2 hy
      exact hkey y h1.le ⟨h2.1.le, h2.2.le⟩ hy
  · rw [piece_of_notMem hl] at hv ⊢
    exact isSqueezable_square hN (by norm_num) (by norm_num) (hN.preimage (S.chart v).continuous)
      (fun z hz => hv (mem_image_of_mem _ hz)) (S.chart v).contDiff.contDiffOn
      (S.chart v).injective.injOn (fun z _ => (S.det_chart v z).ne') (image_preimage_subset _ _)

/-- **The body of an unnested tree is squeezable.** -/
theorem isSqueezable_body (hT : S.IsTree) {N : Set ℂ} (hN : IsOpen N) (hsub : S.body ⊆ N) :
    IsSqueezable N S.body := by
  classical
  obtain ⟨hconn, hcard⟩ := hT
  rw [Fintype.card_subtype] at hcard
  have hpiece : ∀ v, S.piece v ⊆ N := fun v x hx => hsub (Or.inl (mem_iUnion.2 ⟨v, hx⟩))
  have key : ∀ k, 1 ≤ k → k ≤ nV → ∃ (W : Finset (Fin nV)) (F : Finset (Fin nE)),
      W.card = k ∧ F.card + 1 = k ∧ (∀ e ∈ F, e ∉ range S.loop ∧ ∀ b, S.ends e b ∈ W) ∧
        IsSqueezable N (S.subBody W F) := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro hn
      refine ⟨{⟨0, hn⟩}, ∅, Finset.card_singleton _, rfl, by simp, ?_⟩
      simpa [subBody] using hS.isSqueezable_piece hN ⟨0, hn⟩ (hpiece _)
    | succ k hk ih =>
      intro hn
      obtain ⟨W, F, hWc, hFc, hF, hsq⟩ := ih (by omega)
      obtain ⟨v, hv⟩ : W.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨w₀, hw₀⟩ : ∃ w, w ∉ W := by
        by_contra hall
        simp only [not_exists, not_not] at hall
        have h := Finset.card_le_card (show Finset.univ ⊆ W from fun x _ => hall x)
        rw [Finset.card_fin] at h
        omega
      -- an edge that leaves the part so far
      obtain ⟨e, b, he, hu, hw⟩ : ∃ e b, e ∉ range S.loop ∧ S.ends e (!b) ∈ W ∧
          S.ends e b ∉ W := by
        by_contra hno
        simp only [not_exists, not_and, not_not] at hno
        refine hw₀ ?_
        clear hw₀
        have hstep := hconn v w₀
        induction hstep with
        | refl => exact hv
        | tail _ hxy ih' =>
          obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hxy
          · exact h2 ▸ hno e true he (h1.symm ▸ ih')
          · exact h1 ▸ hno e false he (h2.symm ▸ ih')
      have heN : S.band e '' bandMiddle ⊆ N := fun x hx =>
        hsub (Or.inr (mem_iUnion₂.2 ⟨e, he, hx⟩))
      have h₁ := hS.attach_band hN hF he (b := !b) hu (by simpa using hw) heN hsq
      have h₂ : IsSqueezable N
          (S.subBody W F ∪ S.band e '' bandMiddle ∪ S.piece (S.ends e b)) := by
        by_cases hl : S.ends e b ∈ range S.leaf
        · obtain ⟨i, hi⟩ := hl
          rw [← hi]
          exact hS.attach_leaf hN hF he hu hw hi.symm (hpiece _) h₁
        · rw [piece_of_notMem hl]
          exact hS.attach_vertex hN hF hu hw (piece_of_notMem hl ▸ hpiece _) h₁
      have heF : e ∉ F := fun h => hw ((hF e h).2 b)
      refine ⟨insert (S.ends e b) W, insert e F, by rw [Finset.card_insert_of_notMem hw, hWc],
        by rw [Finset.card_insert_of_notMem heF]; omega, fun e' he' => ?_, ?_⟩
      · rcases Finset.mem_insert.1 he' with rfl | he'
        · refine ⟨he, fun b' => ?_⟩
          cases b <;> cases b' <;>
            first
              | exact Finset.mem_insert_self _ _
              | exact Finset.mem_insert_of_mem hu
        · exact ⟨(hF e' he').1, fun b' => Finset.mem_insert_of_mem ((hF e' he').2 b')⟩
      · refine h₂.mono ?_
        intro x hx
        simp only [subBody, mem_union, mem_iUnion, Finset.mem_insert, exists_prop] at hx ⊢
        rcases hx with ⟨u, rfl | hu', hx⟩ | ⟨f, rfl | hf, hx⟩
        · exact Or.inr hx
        · exact Or.inl (Or.inl (Or.inl ⟨u, hu', hx⟩))
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl (Or.inr ⟨f, hf, hx⟩))
  obtain ⟨W, F, hWc, hFc, hF, hsq⟩ := key nV (by omega) le_rfl
  have hW : W = Finset.univ := W.eq_univ_of_card (by rw [hWc, Fintype.card_fin])
  have hF' : F = Finset.univ.filter fun e => e ∉ range S.loop :=
    Finset.eq_of_subset_of_card_le (fun e he => by simpa using (hF e he).1) (by omega)
  refine hsq.mono ?_
  intro x hx
  simp only [body, subBody, mem_union, mem_iUnion, exists_prop, hW, hF', Finset.mem_univ,
    Finset.mem_filter, true_and, mem_compl_iff] at hx ⊢
  exact hx

end IsUnnested

end PlanarSpine

end Standardisation
