/-
An immersed Whitney disc in general position to two families of surfaces.
-/
import Canon.Lemmas.DiscEmbedding.Dual.FingerPath
import Canon.Lemmas.DiscEmbedding.Proofs.WhitneyMove

/-!
# Immersed Whitney discs in general position

A local diffeomorphism `q` of a neighbourhood of the model Whitney disc is in Whitney position
to two sets `F` and `G` when the bottom edge lies in `F` with `F` there just the first sheet, the
top edge lies in `G` with `G` there just the second sheet, the edge is embedded and meets the
disc nowhere else, and inside only finitely many points are double or lie over `F` or `G`, no
point in two of these ways.

## Main definitions and results

* `DiscEmbedding.IsWhitneyPosition q N F G`: the position.
* `DiscEmbedding.IsWhitneyPosition.exists_fingerPath_bottom`,
  `DiscEmbedding.exists_fingerPath_top`: finger paths to the two edges.
-/

open Set Function Filter Metric Manifold HandleCalculus.Wall
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The bottom edge of the Whitney disc. -/
def bottomEdge : Set ℂ := {w | w ∈ whitneyDisc ∧ w.im = 0}

/-- The top edge of the Whitney disc. -/
def topEdge : Set ℂ := {w | w ∈ whitneyDisc ∧ w.im = 1 - w.re ^ 2}

/-- The Whitney disc in `ℂ × ℂ`. -/
def whitneyPlate : Set (ℂ × ℂ) := whitneyDisc ×ˢ ({0} : Set ℂ)

/-- The Whitney disc is convex. -/
theorem convex_whitneyDisc : Convex ℝ whitneyDisc := by
  intro x hx y hy a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  simp only [whitneyDisc, mem_ofPred_eq, Complex.add_im, Complex.add_re, Complex.real_smul,
    Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    sub_zero] at hx hy ⊢
  refine ⟨by nlinarith [hx.1, hy.1], ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb,
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.re - y.re))]

/-- A point of the disc off both edges is interior. -/
theorem mem_interior_whitneyDisc {w : ℂ} (hw : w ∈ whitneyDisc) (hb : w ∉ bottomEdge)
    (ht : w ∉ topEdge) : w ∈ interior whitneyDisc := by
  refine mem_interior.2 ⟨{w | 0 < w.im ∧ w.im < 1 - w.re ^ 2}, fun u hu => ⟨hu.1.le, hu.2.le⟩,
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im (continuous_const.sub (Complex.continuous_re.pow 2))),
    hw.1.lt_of_ne fun h => hb ⟨hw, h.symm⟩, hw.2.lt_of_ne fun h => ht ⟨hw, h⟩⟩

/-- Edge points are not interior. -/
theorem notMem_interior_of_mem_edge {w : ℂ} (hw : w ∈ bottomEdge ∪ topEdge) :
    w ∉ interior whitneyDisc := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h)
  rcases hw with ⟨-, hw⟩ | ⟨-, hw⟩
  · have h' := (hball (show w - (ε / 2 : ℝ) * Complex.I ∈ ball w ε by simp [abs_of_pos hε, hε])).1
    simp [hw] at h'
    linarith
  · have h' := (hball (show w + (ε / 2 : ℝ) * Complex.I ∈ ball w ε by simp [abs_of_pos hε, hε])).2
    simp [hw] at h'
    linarith

/-- Away from the corners the bottom edge is infinite and on the edge. -/
theorem infinite_bottomEdge_diff : (bottomEdge \ topEdge).Infinite := by
  refine Infinite.mono (s := Complex.ofReal '' Ioo (-1 : ℝ) 1) ?_
    ((Ioo_infinite (by norm_num)).image Complex.ofReal_injective.injOn)
  rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩
  have : a ^ 2 < 1 := by nlinarith
  exact ⟨⟨⟨by simp, by simp [this.le]⟩, by simp⟩, fun h => by
    have := h.2; simp at this; linarith⟩

/-- Away from the corners the top edge is infinite. -/
theorem infinite_topEdge_diff : (topEdge \ bottomEdge).Infinite := by
  refine Infinite.mono (s := (fun a : ℝ => (⟨a, 1 - a ^ 2⟩ : ℂ)) '' Ioo (-1 : ℝ) 1) ?_
    ((Ioo_infinite (by norm_num)).image (fun a _ b _ h => congrArg Complex.re h))
  rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩
  have : a ^ 2 < 1 := by nlinarith
  exact ⟨⟨⟨by simpa using this.le, le_rfl⟩, rfl⟩, fun h => by
    have := h.2; simp at this; linarith⟩

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- `q` is an immersed Whitney disc in general position to `F`, which holds the bottom edge, and
`G`, which holds the top edge. -/
structure IsWhitneyPosition (I : ModelWithCorners ℝ EM HM) (q : ℂ × ℂ → M) (N : Set (ℂ × ℂ))
    (F G : Set M) : Prop where
  /-- The neighbourhood is open. -/
  isOpen : IsOpen N
  /-- The map is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ p ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) I ∞ q p
  /-- The neighbourhood holds the disc. -/
  plate_subset : whitneyPlate ⊆ N
  /-- The bottom edge lies in `F`. -/
  bottom_mem : ∀ w ∈ bottomEdge, q (w, 0) ∈ F
  /-- Near the bottom edge `F` is the first sheet. -/
  bottom_sheet : ∀ w ∈ bottomEdge, ∀ᶠ p in 𝓝 ((w, 0) : ℂ × ℂ), q p ∈ F → p ∈ sheet
  /-- The bottom edge meets `G` only in the corners. -/
  bottom_corner : ∀ w ∈ bottomEdge, q (w, 0) ∈ G → w ∈ topEdge
  /-- The top edge lies in `G`. -/
  top_mem : ∀ w ∈ topEdge, q (w, 0) ∈ G
  /-- Near the top edge `G` is the second sheet. -/
  top_sheet : ∀ w ∈ topEdge, ∀ᶠ p in 𝓝 ((w, 0) : ℂ × ℂ), q p ∈ G → p ∈ sheet'
  /-- The top edge meets `F` only in the corners. -/
  top_corner : ∀ w ∈ topEdge, q (w, 0) ∈ F → w ∈ bottomEdge
  /-- The edge is embedded and meets the disc nowhere else. -/
  edge_single : ∀ w ∈ bottomEdge ∪ topEdge, ∀ d ∈ whitneyPlate, q d = q (w, 0) → d = (w, 0)
  /-- Finitely many interior points lie over `F`. -/
  finite_left : {w | w ∈ interior whitneyDisc ∧ q (w, 0) ∈ F}.Finite
  /-- Finitely many interior points lie over `G`. -/
  finite_right : {w | w ∈ interior whitneyDisc ∧ q (w, 0) ∈ G}.Finite
  /-- Finitely many interior points are double. -/
  finite_double :
    {w | w ∈ interior whitneyDisc ∧ ∃ d ∈ whitneyPlate, q d = q (w, 0) ∧ d ≠ (w, 0)}.Finite
  /-- No interior point lies over both sets. -/
  notMem_both : ∀ w ∈ interior whitneyDisc, q (w, 0) ∈ F → q (w, 0) ∉ G
  /-- No interior point over one of the sets is double. -/
  single : ∀ w ∈ interior whitneyDisc, q (w, 0) ∈ F ∪ G →
    ∀ d ∈ whitneyPlate, q d = q (w, 0) → d = (w, 0)

variable {I : ModelWithCorners ℝ EM HM} [T2Space M] {q : ℂ × ℂ → M} {N : Set (ℂ × ℂ)} {F G : Set M}

/-- An interior point over `F` has a finger path to below the bottom edge which misses `G`. -/
theorem IsWhitneyPosition.exists_fingerPath_bottom (h : IsWhitneyPosition I q N F G)
    (hG : IsClosed G) {w : ℂ} (hw : w ∈ interior whitneyDisc) (hwF : q (w, 0) ∈ F) :
    ∃ v, IsFingerPath q N whitneyPlate G w v := by
  refine exists_isFingerPath h.isOpen h.isLocalDiffeomorphAt convex_whitneyDisc
    isCompact_whitneyDisc h.plate_subset hG hw (h.finite_right.union h.finite_double)
    (fun hP => hP.elim (fun hP => h.notMem_both w hw hwF hP.2)
      fun ⟨_, d, hd, hqd, hne⟩ => hne (h.single w hw (Or.inl hwF) d hd hqd))
    infinite_bottomEdge_diff
    (fun u hu => ⟨hu.1.1, notMem_interior_of_mem_edge (Or.inl hu.1)⟩) fun u hu huP => ?_
  rcases hu with hu | hu
  · exact ⟨fun hg => huP (Or.inl ⟨hu, hg⟩),
      fun d hd hqd => by_contra fun hne => huP (Or.inr ⟨hu, d, hd, hqd, hne⟩)⟩
  · exact ⟨fun hg => hu.2 (h.bottom_corner u hu.1 hg), h.edge_single u (Or.inl hu.1)⟩

/-- An interior point over `G` has a finger path to above the top edge which misses any closed
set `F'` lying over the bottom edge only. -/
theorem exists_fingerPath_top (h : IsWhitneyPosition I q N F G) {F' : Set M} (hF' : IsClosed F')
    (honly : ∀ u ∈ whitneyDisc, q (u, 0) ∈ F' → u ∈ bottomEdge) {w : ℂ}
    (hw : w ∈ interior whitneyDisc) (hwG : q (w, 0) ∈ G) :
    ∃ v, IsFingerPath q N whitneyPlate F' w v := by
  refine exists_isFingerPath h.isOpen h.isLocalDiffeomorphAt convex_whitneyDisc
    isCompact_whitneyDisc h.plate_subset hF' hw h.finite_double
    (fun ⟨_, d, hd, hqd, hne⟩ => hne (h.single w hw (Or.inr hwG) d hd hqd))
    infinite_topEdge_diff
    (fun u hu => ⟨hu.1.1, notMem_interior_of_mem_edge (Or.inr hu.1)⟩) fun u hu huP => ?_
  rcases hu with hu | hu
  · exact ⟨fun hf => notMem_interior_of_mem_edge (Or.inl (honly u (interior_subset hu) hf)) hu,
      fun d hd hqd => by_contra fun hne => huP ⟨hu, d, hd, hqd, hne⟩⟩
  · exact ⟨fun hf => hu.2 (honly u hu.1.1 hf), h.edge_single u (Or.inr hu.1)⟩

end DiscEmbedding
