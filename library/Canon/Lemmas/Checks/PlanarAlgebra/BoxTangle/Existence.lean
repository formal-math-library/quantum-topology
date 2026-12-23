/-
Drawings in the standard box are closed.
-/
import Canon.Lemmas.AnnularIsotopy.AnnulusMarks
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Network
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Parts
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.SliceMoves

/-!
# Labelled tangles from drawings in the standard box

Curves outside the standard box join the upper and the lower ends of a drawing in this box on its
right. They complete the drawing to one without ends, so that the box cuts a labelled tangle out of
a planar network.

## Main results

* `Checks.BoxTangle.IsBoxDrawing.exists_isClosedDrawing`: the drawing without ends.
* `Checks.BoxTangle.IsBoxDrawing.exists_consistsOf`: the labelled tangle.
* `Checks.BoxTangle.IsPlaced.isShownBy`: the drawing shows this tangle.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open ShadedPlanar (discs shade Valid mins maxes)
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

variable {ι : Type} {X : ι → ShadedPlanar.Colour} {m : ι → ℕ} {k : ℕ}
  {u w : List (ShadedPlanar.Slice ι)} {v : ι → ℂ} {ρ : ι → ℝ} {S D : Set ℂ} {J : ℕ → ℂ ≃ₜ ℂ}
  {c : ι → ℂ ≃ₜ ℂ}

/-- The abscissas of the marked points of the standard `k`-box. -/
def abscissas (k : ℕ) : Set ℝ :=
  {x | ∃ j < k, x = (j : ℝ) + 1}

/-- The marked points of the standard box by their coordinates. -/
theorem mem_range_standardBoxMark {z : ℂ} :
    z ∈ range (standardBoxMark k) ↔ z.re ∈ abscissas k ∧ (z.im = 0 ∨ z.im = 1) := by
  rw [ComparisonTheorems.AnnularIsotopy.mem_range_standardBoxMark]
  refine and_congr_left fun _ => ⟨fun ⟨i, h1, h2, h3⟩ => ⟨i - 1, by omega, ?_⟩, fun ⟨j, hj, h⟩ =>
    ⟨j + 1, by omega, hj, by rw [h]; simp⟩⟩
  rw [h3, ← Nat.cast_add_one, Nat.sub_add_cancel h1]

/-- A drawing in the standard box in the usual coordinates. -/
theorem IsBoxDrawing.exists_height (h : IsBoxDrawing X k u v ρ S) : ∃ δ ∈ Ioo (0 : ℝ) (1 / 2),
    IsDrawing X v δ (1 - δ) (k + 1) (abscissas k) u (abscissas k) S := by
  obtain ⟨δ, hδ, hD⟩ := h.isDrawing
  refine ⟨δ, hδ, ?_⟩
  have h1 := hD.affine one_pos ((((k : ℝ) + 1) / 2 : ℝ) : ℂ)
  have h2 : (fun x => ((((k : ℝ) + 1) / 2 : ℝ) : ℂ).re + 1 * x) '' places k = abscissas k := by
    ext x
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, ⟨j, hj, rfl⟩, by simp⟩
  rw [h2, ← image_comp] at h1
  convert h1 using 1
  · funext i
    simp
  · simp
  · simp
  · rw [Complex.ofReal_re, abs_of_pos (by positivity)]
    ring
  · simp

/-- The strings of a drawing in the standard box stay in the strip over the box. -/
theorem IsBoxDrawing.re_mem (h : IsBoxDrawing X k u v ρ S) {z : ℂ} (hz : z ∈ S) :
    z.re ∈ Ioo 0 ((k : ℝ) + 1) := by
  obtain ⟨δ, hδ, hD⟩ := h.isDrawing
  have h1 := abs_lt.1 (hD.abs_re_lt _ ⟨z, hz, rfl⟩)
  simp only [Complex.sub_re, Complex.ofReal_re] at h1
  constructor <;> linarith

/-- **A drawing in the standard box is part of one without ends.** -/
theorem IsBoxDrawing.exists_isClosedDrawing (h : IsBoxDrawing (fun i => (false, m i)) k u v ρ S)
    (hu : Valid (fun i => (false, m i)) false k u k) (hm : ∀ i, i ∈ discs u) :
    ∃ w D, IsClosedDrawing m w v ρ D ∧
      ∀ z : ℂ, z.im ∈ Ioo (-1 / 2) (3 / 2) → z.re ≤ k + 1 → (z ∈ D ↔ z ∈ S) := by
  obtain ⟨δ, hδ, hD⟩ := h.exists_height
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  -- vertical lines on the right
  obtain ⟨V, hV, hVf, hVk⟩ :=
    (Ioo_infinite (show (k : ℝ) + 1 < k + 2 by linarith)).exists_subset_ncard_eq k
  have h1 := ((hD.union_lines (r' := k + 2) hVf (by linarith) (fun x hx => abs_lt.2
    ⟨by linarith [(hV hx).1], (hV hx).2⟩) (isBeside_zero (c := k + 1)
      (fun z hz => (h.re_mem hz).2) fun x hx => (hV hx).1)).mono (s' := -1 / 2) (t' := 3 / 2)
        (by linarith [hδ.1]) (by linarith [hδ.1]) le_rfl)
  set A := abscissas k ∪ V
  have hA : A.Finite := h1.finite_bottom
  have hAk : A.ncard = 2 * k := by
    have h2 : (abscissas k).ncard = k := by
      have h3 : abscissas k = (fun j : ℕ => (j : ℝ) + 1) '' Iio k := by
        ext x
        exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, hx.symm⟩, fun ⟨j, hj, hx⟩ => ⟨j, hj, hx.symm⟩⟩
      rw [h3, ncard_image_of_injective _ fun i j hij => by simpa using hij, ← Finset.coe_Iio,
        ncard_coe_finset, Nat.card_Iio]
    rw [ncard_union_eq (disjoint_left.2 ?_) (hA.subset subset_union_left) hVf, h2, hVk, two_mul]
    rintro _ ⟨j, hj, rfl⟩ hx
    have h3 : (j : ℝ) < k := by exact_mod_cast hj
    linarith [(hV hx).1]
  -- minima below and maxima above
  obtain ⟨v₀, S₀, h₀⟩ := exists_isDrawing (X := fun i => (false, m i)) (σ := false) (w := mins 0 k)
    (s := -1) (t := -1 / 2) (r := k + 2) (A := ∅) (B := A) (a := 0) (b := 2 * k)
    (valid_iff.2 ⟨by simpa using runs_mins (Nat.le_refl 0) k, isShaded_mins _ _ _ _⟩)
    (by simp [discs_mins]) (by norm_num) (by linarith) finite_empty (by simp) (by simp) hA
    (fun x hx => h1.abs_lt_of_mem_bottom hx) hAk
  obtain ⟨v₁, S₁, h₂⟩ := exists_isDrawing (X := fun i => (false, m i)) (σ := false)
    (w := maxes 0 k) (s := 3 / 2) (t := 2) (r := k + 2) (A := A) (B := ∅) (a := 2 * k) (b := 0)
    (valid_iff.2 ⟨by simpa using runs_maxes (Nat.le_refl 0) k, isShaded_maxes _ _ _ _⟩)
    (by simp [discs_maxes]) (by norm_num) (by linarith) hA (fun x hx => h1.abs_lt_of_mem_top hx)
    hAk finite_empty (by simp) (by simp)
  have h3 := (h₀.congr_vertex (v' := v) (by simp [discs_mins])).stack
    (h1.stack (h₂.congr_vertex (v' := v) (by simp [discs_maxes])) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have h4 : ∀ z : ℂ, z.im ∈ Ioo (-1 / 2) (3 / 2) → z.re ≤ k + 1 →
      (z ∈ stack (-1 / 2) S₀ (stack (3 / 2) (S ∪ lines V) S₁) ↔ z ∈ S) := fun z hz hz' => by
    rw [mem_stack_of_gt hz.1, mem_stack_of_lt hz.2]
    exact or_iff_left fun h5 => (hV h5).1.not_ge hz'
  refine ⟨_, _, ⟨⟨_, _, _, h3⟩, ?_, fun i => ?_, h.pos, h.disjoint, fun i z hz => ?_⟩, h4⟩
  · have h5 : u.map (ShadedPlanar.Slice.shift 0) = u := sh_zero u
    rw [isShaded_append, isShaded_append, h5]
    exact ⟨isShaded_mins _ _ _ _, (valid_iff.1 hu).2, isShaded_maxes _ _ _ _⟩
  · rw [ShadedPlanar.discs_append, ShadedPlanar.discs_append, discs_shift]
    exact List.mem_append_right _ (List.mem_append_left _ (hm i))
  · obtain ⟨h5, h6⟩ := mem_interior_standardBox.1 (h.subset i hz)
    rw [h4 z ⟨by linarith [h6.1], by linarith [h6.2]⟩ h5.2.le]
    exact h.mem_iff i z hz

/-! ### The tangle in the box -/

section Tangle

variable {L : ℕ → Type*} {f : ι → Sigma L} {N : LabelledPlanarNetwork L} {e : ι ≃ Fin N.b}

/-- The boxes of a network that is cut out of a drawing. -/
theorem IsNetworkOf.boxUnion_eq (hN : IsNetworkOf f c D N e) :
    boxUnion N.size N.chart = ⋃ i, c i '' standardBox (f i).1 := by
  rw [boxUnion, ← e.surjective.iUnion_comp]
  exact iUnion_congr fun i => by rw [hN.chart, hN.size]

/-- The boxes lie in the open standard box. -/
theorem IsBoxDrawing.boxUnion_subset (h : IsBoxDrawing X k u v ρ S)
    (hc : IsPlaced J (fun i => (f i).1) v ρ c) (hN : IsNetworkOf f c D N e) :
    boxUnion N.size N.chart ⊆ interior (standardBox k) := by
  rw [hN.boxUnion_eq]
  exact iUnion_subset fun i => (hc.box_subset (h.pos i)).trans (ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith [h.pos i])).trans (h.subset i)))

variable (h : IsBoxDrawing (fun i => (false, (f i).1)) k u v ρ S)
  (hw : IsClosedDrawing (fun i => (f i).1) w v ρ D)
  (hDS : ∀ z : ℂ, z.im ∈ Ioo (-1 / 2) (3 / 2) → z.re ≤ k + 1 → (z ∈ D ↔ z ∈ S))
  (hc : IsPlaced J (fun i => (f i).1) v ρ c) (hN : IsNetworkOf f c D N e)
include h hw hDS hc hN

/-- The network of a completed drawing cuts a tangle out of the standard box. -/
theorem IsBoxDrawing.isPlanarTangle :
    N.IsPlanarTangle k (N.carrier ∩ standardBox k) := by
  have hbox := h.boxUnion_subset hc hN
  obtain ⟨δ, hδ, hD⟩ := h.exists_height
  have hin : ∀ z ∉ interior (standardBox k), z ∉ ⋃ i, c i '' interior (standardBox (f i).1) :=
    fun z hz h1 => hz (hbox (hN.boxUnion_eq ▸ iUnion_mono (fun i => image_mono interior_subset) h1))
  -- the drawing on the edges of the box
  have hedge : ∀ z : ℂ, z.im ∈ Ioo (-1 / 2) (3 / 2) → z.im ≤ δ ∨ 1 - δ ≤ z.im → z.re ≤ k + 1 →
      (z ∈ D ↔ z.re ∈ abscissas k) := fun z h1 h2 h3 => by
    rw [hDS z h1 h3]
    exact h2.elim (hD.below z) (hD.above z)
  have hsub : N.curves.support ⊆ D := hN.support.trans_subset sdiff_subset
  have hmark : ∀ z ∈ range (standardBoxMark k), z ∈ frontier (standardBox k) ∧ z ∈ D := by
    intro z hz
    obtain ⟨⟨j, hj, h1⟩, h2⟩ := mem_range_standardBoxMark.1 hz
    have h3 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have h4 : (0 : ℝ) ≤ j := j.cast_nonneg
    refine ⟨(mem_frontier_standardBox' rfl).2 ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, .inr (.inr h2)⟩,
      (hedge z ?_ ?_ (by linarith)).2 ⟨j, hj, h1⟩⟩
    · rcases h2 with h2 | h2 <;> rw [h2] <;> norm_num
    · rcases h2 with h2 | h2 <;> rw [h2] <;> norm_num
    · rcases h2 with h2 | h2 <;> rw [h2]
      exacts [.inl hδ.1.le, .inr (by linarith [hδ.1])]
  refine ⟨rfl, ?_, fun z hz => ?_, fun s t ht hst => ?_, _, hN.coherent, ?_⟩
  · ext z
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun hz => ⟨(hmark z hz).1, .inl ?_⟩⟩
    · have hzD : z ∈ D := hsub (h2.resolve_right fun h3 => h1.2 (hbox h3))
      obtain ⟨⟨h3, h4⟩, h5⟩ := (mem_frontier_standardBox' rfl).1 h1
      have h6 : z.im ∈ Ioo (-1 / 2) (3 / 2) := ⟨by linarith [h4.1], by linarith [h4.2]⟩
      have h7 := h.re_mem ((hDS z h6 h3.2).1 hzD)
      have h8 : z.im = 0 ∨ z.im = 1 := (h5.resolve_left h7.1.ne').resolve_left h7.2.ne
      refine mem_range_standardBoxMark.2 ⟨(hedge z h6 ?_ h3.2).1 hzD, h8⟩
      rcases h8 with h8 | h8 <;> rw [h8]
      exacts [.inl hδ.1.le, .inr (by linarith [hδ.1])]
    · rw [hN.support]
      exact ⟨(hmark z hz).2, hin z (hmark z hz).1.2⟩
  · refine ⟨hN.support ▸ ⟨(hmark z hz).2, hin z (hmark z hz).1.2⟩, fun h1 => (hmark z hz).1.2 ?_⟩
    rw [hN.endpoint] at h1
    obtain ⟨i, j, rfl⟩ := h1
    exact hbox (hN.boxUnion_eq ▸ mem_iUnion.2 ⟨i, _, standardBoxMark_mem j, rfl⟩)
  · have hγ : ∀ t ∈ Icc (0 : ℝ) 1, N.curves.curve s t ∈ N.curves.support := fun t ht =>
      mem_iUnion.2 ⟨s, t, ht, rfl⟩
    obtain ⟨g, hg, hg₀, hgD⟩ := hw.exists_hasSide hc (hN.support ▸ hγ t ht)
    obtain ⟨a, ha, h1⟩ := exists_deriv_eq_smul (N.curves.smooth s) (N.curves.regular s t) ht
      (fun t ht => hsub (hγ t ht)) (hg.differentiable (by simp) _) hg₀ (hgD.mono fun q hq => hq.1)
      Complex.I_ne_zero (by
        obtain ⟨h1, h2⟩ := mem_range_standardBoxMark.1 hst
        have h3 := (hmark _ hst).1.1
        filter_upwards [Icc_mem_nhds (neg_neg_of_pos hδ.1) hδ.1] with x hx
        have hre : (N.curves.curve s t + x • Complex.I).re = (N.curves.curve s t).re := by simp
        have him : (N.curves.curve s t + x • Complex.I).im = (N.curves.curve s t).im + x := by simp
        refine (hedge _ ?_ ?_ ?_).2 (hre ▸ h1)
        · rw [him]
          rcases h2 with h2 | h2 <;> rw [h2] <;> constructor <;> linarith [hx.1, hx.2, hδ.2]
        · rw [him]
          rcases h2 with h2 | h2 <;> rw [h2]
          exacts [.inl (by linarith [hx.2]), .inr (by linarith [hx.1])]
        · rw [hre]
          exact (frontier_standardBox_subset k (hmark _ hst).1).1.2)
    rw [h1, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one]
    exact ha
  · have h0 : (0 : ℂ) ∉ interior (standardBox k) := fun h1 => by
      simpa using (mem_interior_standardBox.1 h1).1.1
    refine ⟨fun h1 => h1.elim (fun h1 => ?_) fun h1 => h0 (hbox h1), fun h1 => ?_⟩
    · exact ((h.re_mem ((hDS 0 (by norm_num) (by simp; positivity)).1 (hsub h1))).1.ne rfl)
    · obtain ⟨y, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT (show (0 : ℂ).im < 1 from one_pos))).exists
      have h4 : leftCount D ⟨(0 : ℂ).re, y⟩ = 0 := by
        rw [leftCount, eq_empty_of_forall_notMem (s := {p ∈ D | _}) ?_, ncard_empty]
        rintro q ⟨hq, hqy, hq0⟩
        have h5 : q.im = y := hqy
        have h6 : q.re < 0 := hq0
        have h7 : (0 : ℝ) < y := h3.1
        have h8 : y < 1 := h3.2
        exact (h.re_mem ((hDS q ⟨by linarith, by linarith⟩ (by linarith [k.cast_nonneg (α := ℝ)])).1
          hq)).1.not_gt h6
      rw [h4] at h2
      exact Bool.false_ne_true h2

omit h hw hDS hc hN in
/-- **Every drawing in the standard box is the drawing of a labelled tangle.** -/
theorem IsBoxDrawing.exists_consistsOf (h : IsBoxDrawing (fun i => (false, (f i).1)) k u v ρ S)
    (hu : Valid (fun i => (false, (f i).1)) false k u k) (hm : ∀ i, i ∈ discs u)
    (hc : IsPlaced J (fun i => (f i).1) v ρ c) : ∃ T : LabelledBoxTangle L k, ConsistsOf T f c
      {z ∈ S ∩ standardBox k | ∀ i, z ∉ c i '' interior (standardBox (f i).1)} := by
  obtain ⟨w, D, hw, hDS⟩ := h.exists_isClosedDrawing hu hm
  obtain ⟨N, e, hN⟩ := hw.exists_network hc
  have hin : ∀ i, N.chart i '' standardBox (N.size i) ⊆ standardBox k := fun i =>
    (subset_iUnion (fun i => N.chart i '' standardBox (N.size i)) i).trans
      ((h.boxUnion_subset hc hN).trans interior_subset)
  refine ⟨⟨N, h.isPlanarTangle hw hDS hc hN, fun i _ => ?_⟩, ?_,
    e.trans (Equiv.subtypeUnivEquiv hin).symm, fun i => ⟨hN.label i _, ?_, fun j j' hj => ?_⟩⟩
  · obtain ⟨i, rfl⟩ := e.surjective i
    rw [hN.size]
    exact ⟨(f i).2⟩
  · ext z
    show z ∈ N.curves.support ∧ z ∈ standardBox k ↔ (z ∈ S ∧ z ∈ standardBox k) ∧ _
    rw [and_right_comm, hN.support, rest, Set.mem_sdiff, mem_iUnion, not_exists]
    refine and_congr_left fun hz => and_congr_left fun _ => ?_
    exact hDS z ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩ hz.1.2
  · show N.chart (e i) '' standardBox (N.size (e i)) = _
    rw [hN.chart, hN.size]
  · have h1 : ∀ n (_ : n = (f i).1) (j' : Fin (2 * n)), (j : ℕ) = j' →
        standardBoxMark n j' = standardBoxMark (f i).1 j := by
      rintro _ rfl j' hj
      rw [Fin.ext hj]
    exact (congrFun (congrArg _ (hN.chart i)) _).trans (congrArg _ (h1 _ (hN.size i) j' hj))

omit h hw hDS hc hN in
/-- The drawing shows the tangle that it gives. -/
theorem IsPlaced.isShownBy (hc : IsPlaced J m v ρ c) (hρ : ∀ i, 0 < ρ i) :
    IsShownBy k J {z ∈ S ∩ standardBox k | ∀ i, z ∉ c i '' interior (standardBox (m i))} m c v ρ S
      (.refl ℂ) where
  diffeo := isOrientedDiffeo_iff.2 .refl
  isInside := .refl k
  inner i z _ := hc.apply_eq i z
  mem_iff _ hz h := ⟨fun h1 => h1.1.1, fun h1 => ⟨⟨h1, hz⟩, fun i hi =>
    h i (hc.box_subset (hρ i) (image_mono interior_subset hi))⟩⟩

end Tangle

end Checks.BoxTangle
