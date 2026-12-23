/-
Functions on the strands of a smoothing.
-/
import Canon.Lemmas.BarNatan.DiskCob3.AddDisc
import Canon.Lemmas.BarNatan.DiskCob3l.StrandCover

/-!
# Functions on the strands of a smoothing

A function on the points of a smoothing may be constant in every window with one strand.  Then it
is constant on the connected parts of the smoothing.  If moreover it takes the same value on two
strands as soon as one small disc lies beside both of them, then it is constant.

## Main results

* `BarNatan.DiskCob3.eq_of_isPreconnected`
* `BarNatan.DiskCob3.eq_of_isStrand`
-/

open Set Metric Topology

namespace BarNatan.DiskCob3

variable {B O : Set ℂ} {S : DiskCob3 B} {z : ℂ}

/-- A small disc about a point off the smoothing may be added. -/
theorem exists_addsDisc_nhds (hO : O ∈ 𝓝 z) (hz : z ∈ ball (0 : ℂ) 1) (hzS : z ∉ S.curve) :
    ∃ (T : DiskCob3 B) (D : Set ℂ) (_ : AddsDisc S T D), D ⊆ O ∧ D ∈ 𝓝 z := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem hO
    (Filter.inter_mem (isOpen_ball.mem_nhds hz) (S.isCompact.isClosed.isOpen_compl.mem_nhds hzS)))
  let n : ℂ ≃ₜ ℂ := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft z)
  have hn : n '' closedBall 0 1 = closedBall z r :=
    (image_image (z + ·) (r • ·) _).symm.trans (affinity_unitClosedBall hr.le z)
  obtain ⟨T, hT⟩ := exists_addsDisc S n (hn.trans_subset fun w hw => (h hw).2.1)
    (disjoint_left.2 fun w hw hw' => (h (hn.subset hw')).2.2 hw)
  rw [hn] at hT
  exact ⟨T, _, hT, fun w hw => (h hw).1, closedBall_mem_nhds z hr⟩

theorem image_ball_mem_nhds (g : ℂ ≃ₜ ℂ) (hz : z ∈ g '' ball 0 1) : g '' ball 0 1 ∈ 𝓝 z :=
  (g.isOpenMap _ isOpen_ball).mem_nhds hz

/-- Every window with a strand has room for a disc beside the strand. -/
theorem IsStrand.exists_addsDisc {g : ℂ ≃ₜ ℂ} (hg : IsStrand S g) :
    ∃ (T : DiskCob3 B) (D : Set ℂ) (_ : AddsDisc S T D), D ⊆ g '' ball 0 1 := by
  have h1 : Complex.I / 2 ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have h2 : g (Complex.I / 2) ∉ S.curve := fun h => by
    have := (hg.mem_iff _ (ball_subset_closedBall h1)).1 h
    norm_num at this
  obtain ⟨T, D, h, hD, -⟩ := exists_addsDisc_nhds (image_ball_mem_nhds g (mem_image_of_mem g h1))
    (hg.image_subset (mem_image_of_mem g (ball_subset_closedBall h1))) h2
  exact ⟨T, D, h, hD⟩

theorem image_smul_closedBall {r : ℝ} (hr : 0 ≤ r) (f : ℂ → ℂ) :
    (fun w => f (r • w)) '' closedBall 0 1 = f '' closedBall 0 r := by
  rw [← smul_unitClosedBall_of_nonneg hr]
  exact image_comp f (r • ·) _

/-- A disc off the smoothing lies in a window with one strand. -/
theorem AddsDisc.exists_isStrand {T : DiskCob3 B} {D : Set ℂ} (h : AddsDisc S T D)
    (hS : (S.curve ∩ ball 0 1).Nonempty) : ∃ g, IsStrand S g ∧ D ⊆ g '' ball 0 1 := by
  obtain ⟨n, rfl⟩ := h.isDisc
  obtain ⟨g, hg, -, hzg⟩ := DiskCob3.exists_isStrand isOpen_ball (convex_ball 0 1).isPreconnected
    Subset.rfl hS (h.subset (mem_image_of_mem n (mem_closedBall_self zero_le_one)))
  obtain ⟨r, hr, hrg⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
    (n.continuous.continuousAt.preimage_mem_nhds (image_ball_mem_nhds g hzg))
    (ball_mem_nhds (0 : ℂ) one_pos))
  have h1 := image_smul_closedBall hr.le n
  obtain ⟨k, hk, e⟩ := (Jordan.movesIn_of_subset (U := ball 0 1 \ S.curve) (γ := n)
    (γ' := fun w => n (r • w)) (isOpen_ball.sdiff S.isCompact.isClosed) n.continuous.continuousOn
    n.injective.injOn (fun x hx => ⟨h.subset hx, disjoint_right.1 h.disjoint hx⟩) (by fun_prop)
    (n.injective.comp (smul_right_injective ℂ hr.ne')).injOn
    (h1.trans_subset (image_mono fun x hx => (hrg hx).2))).symm
  refine ⟨g.trans k, hg.trans hk, ?_⟩
  rw [← e, h1]
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  obtain ⟨v, hv, h2⟩ := (hrg hw).1
  exact ⟨v, hv, congrArg k h2⟩

variable {α : Type*} {κ : ℂ → α}

/-- A function that is constant in every window with one strand is constant on the connected parts
of the smoothing. -/
theorem eq_of_isPreconnected
    (h : ∀ g, IsStrand S g → ∀ w ∈ ball (0 : ℂ) 1, w.im = 0 → κ (g w) = κ (g 0)) {A : Set ℂ}
    (hA : IsPreconnected A) (hAS : A ⊆ S.curve ∩ ball 0 1) {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) :
    κ x = κ y := by
  let : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  refine hA.constant (fun z hz => ?_) hx hy
  obtain ⟨g, hg0, hg, -, hgS⟩ := exists_window S (hAS hz).2 Filter.univ_mem
  have hg' : IsStrand S g := ⟨hg.trans inter_subset_right, hgS (hAS hz).1⟩
  refine (continuousWithinAt_const (b := κ z)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (image_ball_mem_nhds g ⟨0, mem_ball_self one_pos, hg0⟩)]
  rintro _ hw ⟨w, hw', rfl⟩
  rw [h g hg' w hw' ((hg'.mem_iff w (ball_subset_closedBall hw')).1 (hAS hw).1), hg0]

/-- A function that is constant in every window with one strand, and takes the same value on two
strands seen from one disc, is constant. -/
theorem eq_of_isStrand (hO : IsOpen O) (hOc : IsPreconnected O) (hO1 : O ⊆ ball 0 1)
    (h1 : ∀ g, IsStrand S g → g '' closedBall 0 1 ⊆ O → ∀ w ∈ ball (0 : ℂ) 1, w.im = 0 →
      κ (g w) = κ (g 0))
    (h2 : ∀ g g', IsStrand S g → IsStrand S g' → g '' closedBall 0 1 ⊆ O →
      g' '' closedBall 0 1 ⊆ O → ∀ (T : DiskCob3 B) (D : Set ℂ), AddsDisc S T D →
        D ⊆ g '' ball 0 1 → D ⊆ g' '' ball 0 1 → κ (g 0) = κ (g' 0))
    {x y : ℂ} (hx : x ∈ S.curve) (hxO : x ∈ O) (hy : y ∈ S.curve) (hyO : y ∈ O) : κ x = κ y := by
  have key : ∀ g g', IsStrand S g → IsStrand S g' → g '' closedBall 0 1 ⊆ O →
      g' '' closedBall 0 1 ⊆ O → ∀ z ∈ g '' ball 0 1, z ∈ g' '' ball 0 1 → κ (g 0) = κ (g' 0) := by
    intro g g' hg hg' hgO hgO' z hz hz'
    by_cases hzS : z ∈ S.curve
    · have h3 : ∀ g, IsStrand S g → g '' closedBall 0 1 ⊆ O → z ∈ g '' ball 0 1 →
          κ z = κ (g 0) := by
        rintro g hg hgO ⟨w, hw, rfl⟩
        exact h1 g hg hgO w hw ((hg.mem_iff w (ball_subset_closedBall hw)).1 hzS)
      rw [← h3 g hg hgO hz, h3 g' hg' hgO' hz']
    · obtain ⟨T, D, h, hD, -⟩ := exists_addsDisc_nhds (S := S)
        (Filter.inter_mem (image_ball_mem_nhds g hz) (image_ball_mem_nhds g' hz'))
        (hO1 (hgO (image_mono ball_subset_closedBall hz))) hzS
      exact h2 g g' hg hg' hgO hgO' T D h (fun w hw => (hD hw).1) fun w hw => (hD hw).2
  choose! G hG hGO hz using fun z (hz : z ∈ O) => exists_isStrand hO hOc hO1 ⟨x, hx, hxO⟩ hz
  let : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  have h3 : κ (G x 0) = κ (G y 0) := by
    refine hOc.constant (f := fun z => κ (G z 0)) (fun z hzO => ?_) hxO hyO
    refine (continuousWithinAt_const (b := κ (G z 0))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (image_ball_mem_nhds (G z) (hz z hzO))] with w hwO hw
    exact key _ _ (hG w hwO) (hG z hzO) (hGO w hwO) (hGO z hzO) w (hz w hwO) hw
  have h4 : ∀ z ∈ S.curve, z ∈ O → κ z = κ (G z 0) := fun z hzS hzO => by
    obtain ⟨w, hw, e⟩ := hz z hzO
    have h5 := h1 _ (hG z hzO) (hGO z hzO) w hw
      (((hG z hzO).mem_iff w (ball_subset_closedBall hw)).1 (e.symm ▸ hzS))
    rwa [e] at h5
  rw [h4 x hx hxO, h4 y hy hyO, h3]

end BarNatan.DiskCob3
