/-
The network of a picture of a planar arc diagram.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Regions
import Canon.Lemmas.BarNatan.ArcDrawing.Unique.LoopWindow
import Canon.Lemmas.BarNatan.ArcDrawing.Unique.Network
import Canon.Lemmas.BarNatan.ArcDrawing.Unique.RegionArc
import Canon.Lemmas.BarNatan.ArcDrawing.Unique.StrandArc

/-!
# The network of a picture

The strands of a picture of a planar arc diagram are disjoint arcs between the marked points, and
closed strands. Around a point of each closed strand one puts a disc, its window, which the strand
crosses along the real axis. The holes and the windows are the discs of a network, and the rest of
the strands are its strands. Its bridges are arcs in the regions, which join chosen points of the
rims.

## Main definitions

* `RefinedNotions.IsWindowed`: windows on the closed strands.

## Main results

* `RefinedNotions.IsWindowed.exists_isNetwork`.
-/

open Set Metric Jordan BarNatan

noncomputable section

namespace RefinedNotions

variable {d k n : ℕ} {ks : Fin d → ℕ} {p : Fin k → ℂ} {P : ArcPicture ks p}
  {D : ArcDiagram (Fin d) ks k} {C : Fin n → Set ℂ} {L : Fin D.loops → Set ℂ}
  {v : Fin D.loops → ℂ ≃ₜ ℂ} {r : Fin D.loops → Bool → Fin n}

namespace ArcPicture

variable (P) in
/-- The holes, as discs of the plane, and further discs. -/
def discs {Λ : Type*} (v : Λ → ℂ ≃ₜ ℂ) : Fin d ⊕ Λ → ℂ ≃ₜ ℂ :=
  Sum.elim (fun i => (Homeomorph.mulLeft₀ (P.axis i * 2)
    (mul_ne_zero (P.axis_ne_zero i) two_ne_zero)).trans (Homeomorph.addLeft (P.center i))) v

theorem discs_inl {Λ : Type*} (v : Λ → ℂ ≃ₜ ℂ) (i : Fin d) (w : ℂ) :
    P.discs v (Sum.inl i) w = P.hole i (2 * w) := by
  simp [discs, hole, mul_assoc]

end ArcPicture

/-- The coordinates of a marked point. -/
def markRim (p : Fin k → ℂ) (Λ : Type*) (x : ArcEnd (Fin d) ks k) : Option (Fin d ⊕ Λ) × ℂ :=
  x.elim (fun j => (none, p j)) fun y => (some (Sum.inl y.1), markedPoint (ks y.1) y.2)

theorem rimPoint_markRim {Λ : Type*} (v : Λ → ℂ ≃ₜ ℂ) (x : ArcEnd (Fin d) ks k) :
    rimPoint (P.discs v) (markRim p Λ x) = P.point x := by
  rcases x with j | ⟨i, j⟩
  · rfl
  · exact P.discs_inl v i _

theorem isRim_markRim (P : ArcPicture ks p) (Λ : Type*) (x : ArcEnd (Fin d) ks k) :
    IsRim (sphere 0 1) univ (markRim p Λ x) := by
  rcases x with j | ⟨i, j⟩
  · exact Or.inl ⟨rfl, mem_sphere_zero_iff_norm.2 (P.norm_mark j)⟩
  · exact Or.inr ⟨_, mem_univ _, rfl, norm_markedPoint j⟩

/-- The picture `P` has the strands of `D`, the regions `C r` and the closed strands `L l`, and each
closed strand is the real axis of a window `v l`, with given regions above and below it. -/
structure IsWindowed (P : ArcPicture ks p) (D : ArcDiagram (Fin d) ks k) (C : Fin n → Set ℂ)
    (L : Fin D.loops → Set ℂ) (v : Fin D.loops → ℂ ≃ₜ ℂ) (r : Fin D.loops → Bool → Fin n) :
    Prop where
  isPictureOf : P.IsPictureOf D
  range_region : range C = connectedComponentIn P.field '' P.field
  injective : L.Injective
  range_loop :
    range L = {K ∈ connectedComponentIn P.strands '' P.strands | ∀ x, P.point x ∉ K}
  mem_ball : ∀ l w, ‖w‖ ≤ 2 → ‖v l w‖ < 1 ∧ ∀ i, 3 < ‖P.coord i (v l w)‖
  disjoint : Pairwise fun l m => Disjoint (v l '' closedBall 0 2) (v m '' closedBall 0 2)
  mem_loop_iff : ∀ l w, ‖w‖ ≤ 2 → (v l w ∈ L l ↔ w.im = 0)
  mem_above : ∀ l w, ‖w‖ ≤ 2 → 0 < w.im → v l w ∈ C (r l true)
  mem_below : ∀ l w, ‖w‖ ≤ 2 → w.im < 0 → v l w ∈ C (r l false)

namespace IsWindowed

variable (h : IsWindowed P D C L v r)
include h

/-- The regions avoid the strands. -/
theorem region_subset (a : Fin n) : C a ⊆ P.field := by
  obtain ⟨z, -, hz⟩ := h.range_region.subset (mem_range_self a)
  exact hz ▸ connectedComponentIn_subset _ _

/-- The points of the strands in a window are those of the real axis. -/
theorem mem_strands_iff (l : Fin D.loops) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    v l w ∈ P.strands ↔ w.im = 0 := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · by_contra h2
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · exact (h.region_subset _ (h.mem_below l w hw h3)).2 (Or.inl h1)
    · exact (h.region_subset _ (h.mem_above l w hw h3)).2 (Or.inl h1)
  · obtain ⟨⟨z, -, hz⟩, -⟩ := h.range_loop.subset (mem_range_self l)
    exact connectedComponentIn_subset _ _ (hz ▸ (h.mem_loop_iff l w hw).2 h1)

/-- The discs lie in the open unit disc. -/
theorem image_subset (i : Fin d ⊕ Fin D.loops) :
    P.discs v i '' closedBall 0 (3 / 2) ⊆ ball 0 1 := by
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_closedBall_zero_iff] at hw
  rw [mem_ball_zero_iff]
  rcases i with i | l
  · rw [P.discs_inl]
    exact P.norm_hole_lt_one i (by rw [norm_mul, Complex.norm_two]; linarith)
  · exact (h.mem_ball l w (by linarith)).1

/-- The discs are disjoint. -/
theorem disjoint_image : Pairwise fun i j => Disjoint (P.discs v i '' closedBall 0 (3 / 2))
    (P.discs v j '' closedBall 0 (3 / 2)) := by
  have h1 : ∀ i l, Disjoint (P.discs v (Sum.inl i) '' closedBall 0 (3 / 2))
      (P.discs v (Sum.inr l) '' closedBall 0 (3 / 2)) := fun i l => disjoint_left.2 <| by
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
    rw [mem_closedBall_zero_iff] at hw hw'
    have h2 := (h.mem_ball l w' (by linarith)).2 i
    rw [show v l w' = _ from he, P.discs_inl, P.coord_hole, norm_mul, Complex.norm_two] at h2
    linarith
  rintro (i | l) (j | m) hij
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
    rw [mem_closedBall_zero_iff] at hw hw'
    rw [P.discs_inl, P.discs_inl] at he
    exact hij (congrArg Sum.inl (P.eq_of_hole_eq (by rw [norm_mul, Complex.norm_two]; linarith)
      (by rw [norm_mul, Complex.norm_two]; linarith) he.symm))
  · exact h1 i m
  · exact (h1 j l).symm
  · exact (h.disjoint fun h2 => hij (congrArg Sum.inr h2)).mono
      (image_mono (closedBall_subset_closedBall (by norm_num)))
      (image_mono (closedBall_subset_closedBall (by norm_num)))

/-- A closed strand is the real axis of its window and an arc outside it. -/
theorem exists_isArc (l : Fin D.loops) : ∃ A, IsArc A (v l 1) (v l (-1)) ∧
    L l = A ∪ v l '' {w | ‖w‖ ≤ 1 ∧ w.im = 0} ∧
    A ∩ v l '' closedBall 0 1 ⊆ {v l 1, v l (-1)} := by
  obtain ⟨hL, hLx⟩ := h.range_loop.subset (mem_range_self l)
  have hseg : {w : ℂ | ‖w‖ ≤ 1 ∧ w.im = 0} = (fun t : ℝ => (t : ℂ)) '' Icc (-1) 1 := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : w = (w.re : ℂ) := Complex.ext rfl h2
      rw [h3, Complex.norm_real, Real.norm_eq_abs, abs_le] at h1
      exact ⟨w.re, h1, h3.symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by rwa [Complex.norm_real, Real.norm_eq_abs, abs_le], Complex.ofReal_im t⟩
  have hA : IsArc (v l '' {w | ‖w‖ ≤ 1 ∧ w.im = 0}) (v l 1) (v l (-1)) := by
    rw [hseg, ← image_comp]
    have := IsArc.of_Icc (γ := v l ∘ fun t : ℝ => (t : ℂ)) (a := -1) (b := 1) (by norm_num)
      (by fun_prop) (fun s _ t _ hst => Complex.ofReal_injective ((v l).injective hst))
    simpa using this.symm
  obtain ⟨A, hA', hun, hint⟩ :=
    (P.isJordanCurve_of_forall_point_notMem hL hLx).1.exists_arc_compl hA (by
      rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩
      exact (h.mem_loop_iff l w (by linarith)).2 h2)
  refine ⟨A, hA', by rw [union_comm, hun], ?_⟩
  rintro _ ⟨h1, w, h2, rfl⟩
  rw [mem_closedBall_zero_iff] at h2
  exact hint.subset ⟨⟨w, ⟨h2, (h.mem_loop_iff l w (by linarith)).1 (hun.subset (Or.inr h1))⟩, rfl⟩,
    h1⟩

/-- Near the discs the strands are rays. -/
theorem isRadial (i : Fin d ⊕ Fin D.loops) (w : ℂ) (hw : ‖w‖ ≤ 3 / 2)
    (hi : i ∈ range Sum.inl → 1 ≤ ‖w‖) (hwT : P.discs v i w ∉ P.strands) :
    w ≠ 0 ∧ ∀ t : ℝ, 1 ≤ t → ‖t * w‖ ≤ 3 / 2 → P.discs v i (t * w) ∉ P.strands := by
  rcases i with i | l
  · have h1 := hi (mem_range_self i)
    refine ⟨norm_pos_iff.1 (by linarith), fun t ht htw h2 => hwT ?_⟩
    rw [P.discs_inl] at h2 ⊢
    have h3 : ∀ {z : ℂ}, ‖z‖ ≤ 3 / 2 → ‖2 * z‖ ≤ 3 := fun hz => by
      rw [norm_mul, Complex.norm_two]
      linarith
    obtain ⟨j, s, hs, hj⟩ := (P.hole_mem_strands_iff i (h3 htw)).1 h2
    refine (P.hole_mem_strands_iff i (h3 hw)).2 ⟨j, s / t, ?_, ?_⟩
    · have h4 : ‖2 * (t * w)‖ = s := by
        rw [hj, norm_mul, norm_markedPoint, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)] at h4
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    · have h4 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      rw [Complex.ofReal_div, div_mul_eq_mul_div, ← hj]
      field_simp
  · have h1 : w.im ≠ 0 := fun h2 => hwT ((h.mem_strands_iff l (by linarith)).2 h2)
    refine ⟨fun h2 => h1 (by simp [h2]), fun t ht htw h2 => h1 ?_⟩
    have h3 := (h.mem_strands_iff l (by linarith)).1 h2
    rw [Complex.im_ofReal_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left (by linarith)

/-- A closed strand is a component of the strands without marked points. -/
theorem disjoint_loop {K : Set ℂ} (hK : K ∈ connectedComponentIn P.strands '' P.strands)
    {l : Fin D.loops} (hKl : K ≠ L l) : Disjoint K (L l) := by
  refine disjoint_left.2 fun z hz hzl => hKl ?_
  obtain ⟨⟨y, -, hy⟩, -⟩ := h.range_loop.subset (mem_range_self l)
  obtain ⟨x, -, rfl⟩ := hK
  rw [← hy] at hzl ⊢
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hzl]

/-- A point of the strands lies off all discs, or it is a marked point, or it lies on the axis of a
window. -/
theorem mem_of_mem_strands {z : ℂ} (hz : z ∈ P.strands) :
    z ∈ ball 0 1 \ (⋃ i ∈ univ, P.discs v i '' closedBall 0 1) ∨ (∃ x, P.point x = z) ∨
      ∃ l w, ‖w‖ ≤ 1 ∧ w.im = 0 ∧ v l w = z := by
  refine or_iff_not_imp_left.2 fun h1 => ?_
  rw [mem_sdiff, not_and_or, not_not] at h1
  rcases h1 with h1 | h1
  · obtain ⟨j, hj⟩ := P.strands_inter_sphere.subset ⟨hz, mem_sphere_zero_iff_norm.2
      ((mem_closedBall_zero_iff.1 (P.strands_subset hz)).antisymm
        (not_lt.1 fun h2 => h1 (mem_ball_zero_iff.2 h2)))⟩
    exact Or.inl ⟨Sum.inl j, hj⟩
  · obtain ⟨i | l, -, w, hw, rfl⟩ := mem_iUnion₂.1 h1
    · rw [mem_closedBall_zero_iff] at hw
      rw [P.discs_inl] at hz ⊢
      have h2 : ‖2 * w‖ = 2 * ‖w‖ := by rw [norm_mul, Complex.norm_two]
      obtain ⟨j, t, ht, hj⟩ := (P.hole_mem_strands_iff i (by linarith)).1 hz
      have h3 : ‖2 * w‖ = t := by
        rw [hj, norm_mul, norm_markedPoint, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      obtain rfl : t = 2 := by linarith
      exact Or.inl ⟨Sum.inr ⟨i, j⟩, by rw [hj]; rfl⟩
    · rw [mem_closedBall_zero_iff] at hw
      exact Or.inr ⟨l, w, hw, (h.mem_strands_iff l (by linarith)).1 hz, rfl⟩

end IsWindowed

/-- The points with given coordinates are different. -/
theorem IsWindowed.eq_of_rimPoint_eq (h : IsWindowed P D C L v r)
    {x y : Option (Fin d ⊕ Fin D.loops) × ℂ} (hx : IsRim (sphere 0 1) univ x)
    (hy : IsRim (sphere 0 1) univ y) (hxy : rimPoint (P.discs v) x = rimPoint (P.discs v) y) :
    x = y := by
  have hD : ∀ i (w : ℂ), ‖w‖ = 1 → P.discs v i w ∈ P.discs v i '' closedBall 0 (3 / 2) :=
    fun i w hw => ⟨w, mem_closedBall_zero_iff.2 (by linarith), rfl⟩
  have hS : ∀ i (w z : ℂ), ‖w‖ = 1 → z ∈ sphere (0 : ℂ) 1 → z ≠ P.discs v i w := by
    rintro i w _ hw hz rfl
    exact (mem_ball_zero_iff.1 (h.image_subset i (hD i w hw))).ne (mem_sphere_zero_iff_norm.1 hz)
  obtain ⟨o, w⟩ := x
  obtain ⟨o', w'⟩ := y
  rcases hx with ⟨rfl, hw⟩ | ⟨i, -, rfl, hw⟩ <;> rcases hy with ⟨rfl, hw'⟩ | ⟨j, -, rfl, hw'⟩
  · exact congrArg (Prod.mk none) hxy
  · exact (hS j w' w hw' hw hxy).elim
  · exact (hS i w w' hw hw' hxy.symm).elim
  · have hxy' : P.discs v i w = P.discs v j w' := hxy
    obtain rfl : i = j := by_contra fun hij =>
      (h.disjoint_image hij).le_bot ⟨hD i w hw, hxy' ▸ hD j w' hw'⟩
    exact Prod.ext rfl ((P.discs v i).injective hxy')

/-- **The network of a picture.** Its discs are the holes and the windows of the closed strands, its
strands are the strands of the picture, and its bridges join given points of the rims that lie in
the same region. -/
theorem IsWindowed.exists_isNetwork (h : IsWindowed P D C L v r) {R : Set (ArcEnd (Fin d) ks k)}
    (hR : ∀ x ∈ R, D.pair x ∉ R) {β : Type*} {e : Bool → β → Option (Fin d ⊕ Fin D.loops) × ℂ}
    (he : ∀ c t, IsRim (sphere 0 1) univ (e c t))
    (hi : Function.Injective fun t : Bool × β => e t.1 t.2)
    (hr : ∀ t, ∃ a, ∀ c, rimPoint (P.discs v) (e c t) ∈ C a) :
    ∃ A : (ArcEnd (Fin d) ks k ⊕ Fin D.loops) ⊕ β → Set ℂ,
      (∀ x, A (Sum.inl (Sum.inl x)) = connectedComponentIn P.strands (P.point x)) ∧
      (∀ l, L l = A (Sum.inl (Sum.inr l)) ∪ v l '' {w | ‖w‖ ≤ 1 ∧ w.im = 0}) ∧
      IsNetwork (sphere 0 1) univ (Sum.inl '' (Sum.inl '' R ∪ range Sum.inr)) (range Sum.inr)
        (Sum.elim (Sum.elim (markRim p _) fun l => (some (Sum.inr l), 1)) (e true))
        (Sum.elim (Sum.elim (markRim p _ ∘ D.pair) fun l => (some (Sum.inr l), -1)) (e false))
        (P.discs v) A := by
  have hin : inside (sphere (0 : ℂ) 1) = ball 0 1 := inside_sphere one_pos
  choose A hA hAL hAv using h.exists_isArc
  have hbr : ∀ t, ∃ M,
      IsArc M (rimPoint (P.discs v) (e true t)) (rimPoint (P.discs v) (e false t)) ∧
      M ⊆ ball 0 1 \ (P.strands ∪ ⋃ i, P.discs v i '' closedBall 0 1) ∪
        {rimPoint (P.discs v) (e true t), rimPoint (P.discs v) (e false t)} := by
    intro t
    obtain ⟨a, ha⟩ := hr t
    obtain ⟨z, -, hz⟩ := h.range_region.subset (mem_range_self a)
    have hrim : ∀ c, rimPoint (P.discs v) (e c t) ∈
        sphere 0 1 ∪ ⋃ i, P.discs v i '' sphere 0 1 := fun c => by
      rcases he c t with ⟨h1, h2⟩ | ⟨i, -, h1, h2⟩
      · exact Or.inl (by rwa [rimPoint, h1])
      · exact Or.inr (mem_iUnion.2 ⟨i, _, mem_sphere_zero_iff_norm.2 h2, by rw [rimPoint, h1]; rfl⟩)
    refine exists_isArc_off_holes P.isClosed_strands (range Sum.inl) _ h.image_subset
      h.disjoint_image h.isRadial (fun h1 => ?_) (hrim true) (hrim false) ?_
    · simpa using hi (a₁ := (true, t)) (a₂ := (false, t)) (h.eq_of_rimPoint_eq (he _ t) (he _ t) h1)
    · have h1 : ⋃ i ∈ range Sum.inl, P.discs v i '' ball 0 1 = ⋃ i, P.hole i '' ball 0 2 := by
        rw [biUnion_range]
        refine iUnion_congr fun i => ?_
        ext y
        constructor
        · rintro ⟨w, hw, rfl⟩
          rw [mem_ball_zero_iff] at hw
          exact ⟨2 * w, mem_ball_zero_iff.2 (by rw [norm_mul, Complex.norm_two]; linarith),
            (P.discs_inl v i w).symm⟩
        · rintro ⟨w, hw, rfl⟩
          rw [mem_ball_zero_iff] at hw
          refine ⟨w / 2, mem_ball_zero_iff.2 (by rw [norm_div, Complex.norm_two]; linarith), ?_⟩
          rw [P.discs_inl, mul_div_cancel₀ _ two_ne_zero]
      rw [h1]
      show _ ∈ connectedComponentIn P.field _
      have h2 := ha true
      have h3 := ha false
      rw [← hz] at h2 h3
      rwa [← connectedComponentIn_eq h2]
  choose M hM hM' using hbr
  have hcl : ∀ x l, Disjoint (connectedComponentIn P.strands (P.point x)) (L l) := fun x l =>
    h.disjoint_loop ⟨_, P.point_mem x, rfl⟩ fun h1 =>
      (h.range_loop.subset (mem_range_self l)).2 x (h1 ▸ mem_connectedComponentIn (P.point_mem x))
  have hll : ∀ l m, l ≠ m → Disjoint (L l) (L m) := fun l m hlm =>
    h.disjoint_loop (h.range_loop.subset (mem_range_self l)).1 fun h1 => hlm (h.injective h1)
  have hAl : ∀ l, A l ⊆ L l := fun l => (hAL l).symm ▸ subset_union_left
  have hLS : ∀ l, L l ⊆ P.strands := fun l => by
    obtain ⟨⟨z, -, hz⟩, -⟩ := h.range_loop.subset (mem_range_self l)
    exact hz ▸ connectedComponentIn_subset _ _
  refine ⟨Sum.elim (Sum.elim (fun x => connectedComponentIn P.strands (P.point x)) A) M,
    fun x => rfl, hAL, fun i _ => ?_, fun i _ j _ hij => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hin]
    exact (image_mono (closedBall_subset_closedBall (by norm_num))).trans (h.image_subset i)
  · exact (h.disjoint_image hij).mono (image_mono (closedBall_subset_closedBall (by norm_num)))
      (image_mono (closedBall_subset_closedBall (by norm_num)))
  · rintro _ (⟨_, ⟨x, -, rfl⟩ | ⟨l, rfl⟩, rfl⟩ | ⟨t, rfl⟩)
    · show IsArc _ (rimPoint _ (markRim p _ x)) (rimPoint _ (markRim p _ (D.pair x)))
      rw [rimPoint_markRim, rimPoint_markRim]
      exact h.isPictureOf.isArc_strand x
    · exact hA l
    · exact hM t
  · rw [hin]
    rintro _ (⟨_, ⟨x, -, rfl⟩ | ⟨l, rfl⟩, rfl⟩ | ⟨t, rfl⟩) z hz
    · show z ∈ _ ∪ {rimPoint _ (markRim p _ x), rimPoint _ (markRim p _ (D.pair x))}
      rw [rimPoint_markRim, rimPoint_markRim]
      refine (h.mem_of_mem_strands (connectedComponentIn_subset _ _ hz)).imp_right ?_
      rintro (⟨y, rfl⟩ | ⟨l, w, hw, hw', rfl⟩)
      · rcases (h.isPictureOf.mem_iff x y).1 hz with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
      · exact ((hcl x l).le_bot ⟨hz, (h.mem_loop_iff l w (by linarith)).2 hw'⟩).elim
    · refine (h.mem_of_mem_strands (hLS l (hAl l hz))).imp_right ?_
      rintro (⟨y, rfl⟩ | ⟨m, w, hw, hw', rfl⟩)
      · exact ((h.range_loop.subset (mem_range_self l)).2 y (hAl l hz)).elim
      · obtain rfl : m = l := by_contra fun h1 => (hll m l h1).le_bot
          ⟨(h.mem_loop_iff m w (by linarith)).2 hw', hAl l hz⟩
        exact hAv m ⟨hz, w, mem_closedBall_zero_iff.2 hw, rfl⟩
    · exact (hM' t hz).imp_left fun h1 => ⟨h1.1, fun h2 => h1.2 (Or.inr (by simpa using h2))⟩
  · have hMS : ∀ t, Disjoint P.strands (M t) := fun t => disjoint_right.2 fun z hz hzS => by
      obtain ⟨a, ha⟩ := hr t
      rcases hM' t hz with h1 | rfl | h1
      · exact h1.2 (Or.inl hzS)
      · exact (h.region_subset a (ha true)).2 (Or.inl hzS)
      · exact (h.region_subset a (ha false)).2 (Or.inl (mem_singleton_iff.1 h1 ▸ hzS))
    rintro _ ⟨_, ⟨x, hx, rfl⟩ | ⟨l, rfl⟩, rfl⟩ _ (⟨_, ⟨y, hy, rfl⟩ | ⟨m, rfl⟩, rfl⟩ | ⟨t, rfl⟩) hst
    · refine disjoint_left.2 fun z hz hz' => hst ?_
      have h1 : P.point y ∈ connectedComponentIn P.strands (P.point x) := by
        have h2 : connectedComponentIn P.strands (P.point x) =
          connectedComponentIn P.strands (P.point y) :=
          (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm
        exact h2 ▸ mem_connectedComponentIn (P.point_mem y)
      rcases (h.isPictureOf.mem_iff x y).1 h1 with rfl | rfl
      exacts [rfl, (hR x hx hy).elim]
    · exact (hcl x m).mono_right (hAl m)
    · exact (hMS t).mono_left (connectedComponentIn_subset _ _)
    · exact ((hcl y l).mono_right (hAl l)).symm
    · exact (hll l m fun h1 => hst (by rw [h1])).mono (hAl l) (hAl m)
    · exact (hMS t).mono_left ((hAl l).trans (hLS l))
  · rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩ htt
    have key : ∀ c, rimPoint (P.discs v) (e c t) ∉ M t' := fun c h1 => by
      have h3 : ∀ c', rimPoint (P.discs v) (e c t) ≠ rimPoint (P.discs v) (e c' t') := fun c' h2 =>
        htt (congrArg Sum.inr (congrArg Prod.snd (hi (a₁ := (c, t)) (a₂ := (c', t'))
          (h.eq_of_rimPoint_eq (he c t) (he c' t') h2))))
      rcases hM' t' h1 with h2 | h2 | h2
      · rcases he c t with ⟨h4, h5⟩ | ⟨i, -, h4, h5⟩
        · refine (mem_ball_zero_iff.1 h2.1).ne (mem_sphere_zero_iff_norm.1 ?_)
          rwa [rimPoint, h4]
        · exact h2.2 (Or.inr (mem_iUnion.2 ⟨i, _, mem_closedBall_zero_iff.2 h5.le, by
            rw [rimPoint, h4]; rfl⟩))
      · exact h3 true h2
      · exact h3 false h2
    exact ⟨key true, key false⟩

end RefinedNotions
