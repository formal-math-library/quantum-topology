/-
Pushing the complement of a star-shaped part of a closed set out of a coordinate cube.
-/
import Canon.Lemmas.SingularCohomology.Chains
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Pushing out of a coordinate cube

Let `β` embed a neighbourhood `N` of the closed cube `[0, 1]³` openly in a Hausdorff space `M`,
let `S` be a closed set and `R` a part of the cube which contains the centre, such that a ray
from the centre which passes a point of the cube outside `R` and off `S` does not meet `S`
afterwards in the cube.  Then the complement of `S ∪ β(R)` is deformed, in the complement of `S`,
into the complement of `S` and of the image of the cube: each point is moved away from the centre
along its ray, a little beyond the boundary of the cube.

## Main definitions and results

* `CGP.pushCentre`: the centre of the cube.
* `CGP.mem_Icc_iff_norm_le`: the cube is a ball of the sup norm.
* `CGP.pushRadius`, `CGP.pushTarget`: the motion along the rays.
* `CGP.exists_outside_push`: the deformation.
-/

open Set Metric Function
open scoped Topology

noncomputable section

namespace CGP

/-- The centre of the closed unit cube. -/
def pushCentre : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2, 1 / 2)

/-- The closed unit cube is the closed ball of radius `1 / 2` of the sup norm around its
centre. -/
theorem mem_Icc_iff_norm_le {q : ℝ × ℝ × ℝ} :
    q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ↔ ‖q - pushCentre‖ ≤ 1 / 2 := by
  simp only [Prod.norm_def, pushCentre, max_le_iff, Real.norm_eq_abs, abs_le, mem_Icc,
    Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one, Prod.fst_sub,
    Prod.snd_sub]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

/-- The point at the distance `a` from the centre on the ray through `q`. -/
def rayPoint (a : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  pushCentre + (a / ‖q - pushCentre‖) • (q - pushCentre)

variable {q : ℝ × ℝ × ℝ} {a b : ℝ}

/-- The point at the distance `a` has this distance from the centre. -/
theorem norm_rayPoint_sub (hq : q ≠ pushCentre) (ha : 0 ≤ a) :
    ‖rayPoint a q - pushCentre‖ = a := by
  rw [rayPoint, add_sub_cancel_left, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg ha,
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hq))]

/-- A point is the point of its ray at its own distance from the centre. -/
theorem rayPoint_self (hq : q ≠ pushCentre) : rayPoint ‖q - pushCentre‖ q = q := by
  rw [rayPoint, div_self (norm_ne_zero_iff.2 (sub_ne_zero.2 hq)), one_smul, add_sub_cancel]

/-- The distance of two points of one ray. -/
theorem dist_rayPoint (hq : q ≠ pushCentre) (hab : a ≤ b) :
    dist (rayPoint a q) (rayPoint b q) = b - a := by
  rw [dist_comm, dist_eq_norm, rayPoint, rayPoint, add_sub_add_left_eq_sub, ← sub_smul,
    ← sub_div, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (sub_nonneg.2 hab),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hq))]

/-- The radius up to which points may be moved: a little beyond the boundary of the cube, less
than the distance of the point of the boundary to the set `Z`. -/
def pushLimit (Z : Set (ℝ × ℝ × ℝ)) (δ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  1 / 2 + min (infDist (rayPoint (1 / 2) q) Z / 2) δ

/-- The radius of a moved point at the time `s`. -/
def pushRadius (Z : Set (ℝ × ℝ × ℝ)) (δ s : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  max ‖q - pushCentre‖ ((1 - s) * ‖q - pushCentre‖ + s * pushLimit Z δ q)

/-- The moved point at the time `s`. -/
def pushTarget (Z : Set (ℝ × ℝ × ℝ)) (δ s : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  rayPoint (pushRadius Z δ s q) q

variable {Z : Set (ℝ × ℝ × ℝ)} {δ s : ℝ}

/-- The limit radius is at most `1 / 2 + δ`. -/
theorem pushLimit_le : pushLimit Z δ q ≤ 1 / 2 + δ :=
  add_le_add le_rfl (min_le_right _ _)

/-- At the time `0` nothing has moved. -/
theorem pushTarget_zero (hq : q ≠ pushCentre) : pushTarget Z δ 0 q = q := by
  rw [pushTarget, show pushRadius Z δ 0 q = ‖q - pushCentre‖ by simp [pushRadius],
    rayPoint_self hq]

/-- A point beyond the limit radius does not move. -/
theorem pushTarget_of_limit_le (hs : 0 ≤ s) (hq : q ≠ pushCentre)
    (h : pushLimit Z δ q ≤ ‖q - pushCentre‖) : pushTarget Z δ s q = q := by
  rw [pushTarget, show pushRadius Z δ s q = ‖q - pushCentre‖ from max_eq_left (by nlinarith),
    rayPoint_self hq]

/-- At the time `1` a point is outside the cube, when it was outside or had room beyond the
boundary. -/
theorem half_lt_pushRadius_one (hδ : 0 < δ)
    (h : ‖q - pushCentre‖ ≤ 1 / 2 → 0 < infDist (rayPoint (1 / 2) q) Z) :
    1 / 2 < pushRadius Z δ 1 q := by
  rcases le_or_gt ‖q - pushCentre‖ (1 / 2) with h3 | h3
  · refine lt_max_of_lt_right ?_
    rw [sub_self, zero_mul, one_mul, zero_add, pushLimit]
    linarith [lt_min (half_pos (h h3)) hδ]
  · exact lt_max_of_lt_left h3

/-- The moved point is on the ray outside the starting point, and it is either the starting
point, or in the cube, or nearer to the point of the boundary than the set `Z`. -/
theorem pushTarget_cases (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ≠ pushCentre)
    (h : ‖q - pushCentre‖ ≤ 1 / 2 → 0 < infDist (rayPoint (1 / 2) q) Z) :
    pushTarget Z δ s q = q ∨
      (pushTarget Z δ s q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧
        1 ≤ pushRadius Z δ s q / ‖q - pushCentre‖) ∨
      pushTarget Z δ s q ∉ Z := by
  have hn : 0 < ‖q - pushCentre‖ := norm_pos_iff.2 (sub_ne_zero.2 hq)
  have hle : ‖q - pushCentre‖ ≤ pushRadius Z δ s q := le_max_left _ _
  rcases eq_or_lt_of_le hle with h1 | h1
  · exact Or.inl (by rw [pushTarget, ← h1, rayPoint_self hq])
  rcases le_or_gt (pushRadius Z δ s q) (1 / 2) with h2 | h2
  · exact Or.inr (Or.inl ⟨mem_Icc_iff_norm_le.2 ((norm_rayPoint_sub hq (hn.trans h1).le).le.trans h2),
      mem_Icc_iff_norm_le.2 (h1.le.trans h2), (one_le_div hn).2 h1.le⟩)
  · have hlim : ‖q - pushCentre‖ < pushLimit Z δ q := by
      by_contra hcon
      exact h1.ne (max_eq_left (by nlinarith [hs.1, not_lt.1 hcon])).symm
    have hupper : pushRadius Z δ s q ≤ pushLimit Z δ q := by
      refine max_le hlim.le ?_
      nlinarith [hs.2, hlim.le]
    have hmin := min_le_left (infDist (rayPoint (1 / 2) q) Z / 2) δ
    have hpos : 0 < infDist (rayPoint (1 / 2) q) Z := by
      rcases le_or_gt ‖q - pushCentre‖ (1 / 2) with h3 | h3
      · exact h h3
      · rw [pushLimit] at hlim
        linarith
    refine Or.inr (Or.inr fun hmem => ?_)
    have hd := infDist_le_dist_of_mem (x := rayPoint (1 / 2) q) hmem
    rw [pushTarget, dist_rayPoint hq h2.le] at hd
    rw [pushLimit] at hupper
    linarith

/-- The motion is continuous away from the centre. -/
theorem continuousAt_pushTarget (hq : q ≠ pushCentre) :
    ContinuousAt (fun p : ℝ × (ℝ × ℝ × ℝ) => pushTarget Z δ p.1 p.2) (s, q) := by
  have hn : ‖q - pushCentre‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hq)
  have hd : ContinuousAt (fun p : ℝ × (ℝ × ℝ × ℝ) => ‖p.2 - pushCentre‖) (s, q) :=
    (continuousAt_snd.sub continuousAt_const).norm
  have hv : ContinuousAt (fun p : ℝ × (ℝ × ℝ × ℝ) => p.2 - pushCentre) (s, q) :=
    continuousAt_snd.sub continuousAt_const
  have hu : ContinuousAt (fun p : ℝ × (ℝ × ℝ × ℝ) => rayPoint (1 / 2) p.2) (s, q) :=
    continuousAt_const.add ((continuousAt_const.div hd hn).smul hv)
  have hg : ContinuousAt (fun p : ℝ × (ℝ × ℝ × ℝ) => pushLimit Z δ p.2) (s, q) :=
    continuousAt_const.add
      ((((continuous_infDist_pt Z).continuousAt.comp_of_eq hu rfl).div_const 2).min
        continuousAt_const)
  have hr : ContinuousAt (fun p : ℝ × (ℝ × ℝ × ℝ) => pushRadius Z δ p.1 p.2) (s, q) :=
    hd.max (((continuousAt_const.sub continuousAt_fst).mul hd).add (continuousAt_fst.mul hg))
  exact continuousAt_const.add ((hr.div hd hn).smul hv)

variable {M : Type*} [TopologicalSpace M]

/-- The inverse on the image of an injective map which sends the open subsets of an open set to
open sets is continuous there. -/
theorem continuousOn_invFunOn {Y : Type*} [TopologicalSpace Y] [Nonempty Y] {N : Set Y}
    {β : Y → M} (hN : IsOpen N) (hinj : InjOn β N) (hopen : ∀ U ⊆ N, IsOpen U → IsOpen (β '' U)) :
    ContinuousOn (invFunOn β N) (β '' N) := by
  rw [continuousOn_open_iff (hopen N subset_rfl hN)]
  intro V hV
  convert hopen (N ∩ V) inter_subset_left (hN.inter hV) using 1
  ext y
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hy⟩
    rw [mem_preimage, hinj.leftInvOn_invFunOn hq] at hy
    exact ⟨q, ⟨hq, hy⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hqV⟩, rfl⟩
    exact ⟨mem_image_of_mem β hq, by rwa [mem_preimage, hinj.leftInvOn_invFunOn hq]⟩

open Classical in
/-- The motion of the manifold: in the image of the ball of radius `1 / 2 + δ` the push along
the rays, the identity elsewhere. -/
def pushMap (N : Set (ℝ × ℝ × ℝ)) (β : ℝ × ℝ × ℝ → M) (Z : Set (ℝ × ℝ × ℝ)) (δ : ℝ)
    (p : ℝ × M) : M :=
  if p.2 ∈ β '' closedBall pushCentre (1 / 2 + δ) then
    β (pushTarget Z δ p.1 (invFunOn β N p.2))
  else p.2

variable {N : Set (ℝ × ℝ × ℝ)} {β : ℝ × ℝ × ℝ → M}

omit [TopologicalSpace M] in
/-- In the image of the neighbourhood the motion is the push along the rays. -/
theorem pushMap_apply (hinj : InjOn β N) (hs : 0 ≤ s) (hqN : q ∈ N) (hq : q ≠ pushCentre) :
    pushMap N β Z δ (s, β q) = β (pushTarget Z δ s q) := by
  by_cases h : β q ∈ β '' closedBall pushCentre (1 / 2 + δ)
  · rw [pushMap, if_pos h]
    simp only [hinj.leftInvOn_invFunOn hqN]
  · rw [pushMap, if_neg h]
    have hout : 1 / 2 + δ < ‖q - pushCentre‖ := by
      by_contra hcon
      exact h ⟨q, mem_closedBall_iff_norm.2 (not_lt.1 hcon), rfl⟩
    rw [pushTarget_of_limit_le hs hq (pushLimit_le.trans hout.le)]

variable [T2Space M] {P : Type*} [TopologicalSpace P]

/-- The motion is continuous on points which avoid the image of the centre, when the moved
points stay in the neighbourhood. -/
theorem continuous_pushMap (hN : IsOpen N) (hβ : ContinuousOn β N) (hinj : InjOn β N)
    (hopen : ∀ U ⊆ N, IsOpen U → IsOpen (β '' U))
    (hDN : closedBall pushCentre (1 / 2 + δ) ⊆ N) (v : P → M) (hv : Continuous v)
    (hne : ∀ y, ∀ q ∈ N, β q = v y → q ≠ pushCentre)
    (hmem : ∀ (s : unitInterval) y, ∀ q ∈ N, β q = v y → pushTarget Z δ s q ∈ N) :
    Continuous fun p : unitInterval × P => pushMap N β Z δ ((p.1 : ℝ), v p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, y⟩
  have hval : Continuous fun p : unitInterval × P => v p.2 := hv.comp continuous_snd
  by_cases hy : v y ∈ β '' N
  · obtain ⟨q, hqN, hqy⟩ := hy
    have hmemN : β '' N ∈ 𝓝 (v y) := (hopen N subset_rfl hN).mem_nhds ⟨q, hqN, hqy⟩
    have hev : ∀ᶠ p : unitInterval × P in 𝓝 (s, y),
        β (pushTarget Z δ p.1 (invFunOn β N (v p.2))) = pushMap N β Z δ ((p.1 : ℝ), v p.2) := by
      filter_upwards [hval.continuousAt.preimage_mem_nhds hmemN] with p hp
      obtain ⟨q', hq'N, hq'y⟩ := hp
      change β q' = v p.2 at hq'y
      rw [← hq'y, hinj.leftInvOn_invFunOn hq'N,
        pushMap_apply hinj p.1.2.1 hq'N (hne _ q' hq'N hq'y)]
    refine ContinuousAt.congr ?_ hev
    have hinv : ContinuousAt (fun p : unitInterval × P => invFunOn β N (v p.2)) (s, y) :=
      ((continuousOn_invFunOn hN hinj hopen).continuousAt hmemN).comp_of_eq
        (f := fun p : unitInterval × P => v p.2) hval.continuousAt rfl
    have hq0 : invFunOn β N (v y) = q := hqy ▸ hinj.leftInvOn_invFunOn hqN
    have hpair : ContinuousAt (fun p : unitInterval × P => ((p.1 : ℝ), invFunOn β N (v p.2)))
        (s, y) :=
      (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk hinv
    have ht : ContinuousAt
        (fun p : unitInterval × P => pushTarget Z δ p.1 (invFunOn β N (v p.2))) (s, y) :=
      ContinuousAt.comp_of_eq (g := fun p : ℝ × (ℝ × ℝ × ℝ) => pushTarget Z δ p.1 p.2)
        (f := fun p : unitInterval × P => ((p.1 : ℝ), invFunOn β N (v p.2)))
        (y := ((s : ℝ), q)) (continuousAt_pushTarget (hne y q hqN hqy)) hpair
        (Prod.ext rfl hq0)
    exact ContinuousAt.comp_of_eq (g := β)
      (f := fun p : unitInterval × P => pushTarget Z δ p.1 (invFunOn β N (v p.2)))
      (y := pushTarget Z δ s q) (hβ.continuousAt (hN.mem_nhds (hmem s y q hqN hqy))) ht
      (congrArg (pushTarget Z δ (s : ℝ)) hq0)
  · have hDc : IsClosed (β '' closedBall pushCentre (1 / 2 + δ)) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (hβ.mono hDN)).isClosed
    have hyD : v y ∉ β '' closedBall pushCentre (1 / 2 + δ) := fun h => hy (image_mono hDN h)
    refine hval.continuousAt.congr ?_
    filter_upwards [hval.continuousAt.preimage_mem_nhds (hDc.isOpen_compl.mem_nhds hyD)] with p hp
    exact (if_neg hp).symm

omit [T2Space M] in
/-- A ball a little larger than the cube lies in a thickening of the cube. -/
theorem closedBall_subset_of_cthickening_subset
    (h : cthickening δ (Icc (0 : ℝ × ℝ × ℝ) 1) ⊆ N) :
    closedBall pushCentre (1 / 2 + δ) ⊆ N := by
  intro q hq
  rw [mem_closedBall_iff_norm] at hq
  rcases le_or_gt ‖q - pushCentre‖ (1 / 2) with h1 | h1
  · exact h (self_subset_cthickening _ (mem_Icc_iff_norm_le.2 h1))
  · have hne : q ≠ pushCentre := fun e => by
      rw [e, sub_self, norm_zero] at h1
      norm_num at h1
    refine h (mem_cthickening_of_dist_le q (rayPoint (1 / 2) q) δ _
      (mem_Icc_iff_norm_le.2 (norm_rayPoint_sub hne (by norm_num)).le) ?_)
    have hd := dist_rayPoint hne h1.le
    rw [rayPoint_self hne, dist_comm] at hd
    linarith

variable {S : Set M} {R : Set (ℝ × ℝ × ℝ)}

/-- **Pushing out of the cube.**  The inclusion of the complement of `S ∪ β(R)` in the
complement of `S` is homotopic to a map through the complement of `S` and of the image of the
cube. -/
theorem exists_outside_push (hN : IsOpen N) (hcube : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ N)
    (hβ : ContinuousOn β N) (hinj : InjOn β N)
    (hopen : ∀ U ⊆ N, IsOpen U → IsOpen (β '' U)) (hS : IsClosed S) (hcR : pushCentre ∈ R)
    (hstar : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, q ∉ R → β q ∉ S → ∀ t : ℝ, 1 ≤ t →
      pushCentre + t • (q - pushCentre) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 →
        β (pushCentre + t • (q - pushCentre)) ∉ S)
    (j : C(↥(S ∪ β '' R)ᶜ, ↥Sᶜ)) (hj : ∀ y, (j y : M) = y)
    (i : C(↥(S ∪ β '' Icc 0 1)ᶜ, ↥Sᶜ)) (hi : ∀ y, (i y : M) = y) :
    ∃ ρ : C(↥(S ∪ β '' R)ᶜ, ↥(S ∪ β '' Icc 0 1)ᶜ), j.Homotopic (i.comp ρ) := by
  obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_cthickening_subset_open hN hcube
  have hDN := closedBall_subset_of_cthickening_subset hthick
  -- the points to be avoided, with a point far away so that there is one
  let Z : Set (ℝ × ℝ × ℝ) := insert (5, 5, 5) (N ∩ β ⁻¹' Sᶜ)ᶜ
  have hZc : IsClosed Z :=
    isClosed_singleton.union (hβ.isOpen_inter_preimage hN hS.isOpen_compl).isClosed_compl
  have hnotZ : ∀ {p : ℝ × ℝ × ℝ}, p ∉ Z → p ∈ N ∧ β p ∉ S := fun {p} hp => by
    simp only [Z, mem_insert_iff, mem_compl_iff, not_or, not_not] at hp
    exact hp.2
  have hq : ∀ y : ↥(S ∪ β '' R)ᶜ, ∀ q ∈ N, β q = y → q ∉ R ∧ β q ∉ S := fun y q _ e =>
    ⟨fun h => y.2 (Or.inr ⟨q, h, e⟩), fun h => y.2 (Or.inl (e ▸ h))⟩
  have hne : ∀ y : ↥(S ∪ β '' R)ᶜ, ∀ q ∈ N, β q = y → q ≠ pushCentre := fun y q hqN e h =>
    (hq y q hqN e).1 (h ▸ hcR)
  have hroom : ∀ y : ↥(S ∪ β '' R)ᶜ, ∀ q ∈ N, β q = y → ‖q - pushCentre‖ ≤ 1 / 2 →
      0 < infDist (rayPoint (1 / 2) q) Z := by
    intro y q hqN e hle
    have hn : 0 < ‖q - pushCentre‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne y q hqN e))
    have hu : rayPoint (1 / 2) q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
      mem_Icc_iff_norm_le.2 (norm_rayPoint_sub (hne y q hqN e) (by norm_num)).le
    refine (hZc.notMem_iff_infDist_pos ⟨_, mem_insert _ _⟩).1 ?_
    simp only [Z, mem_insert_iff, mem_compl_iff, not_or, not_not]
    refine ⟨fun h => ?_, hcube hu, hstar q (mem_Icc_iff_norm_le.2 hle) (hq y q hqN e).1
      (hq y q hqN e).2 _ ((one_le_div hn).2 hle) hu⟩
    have h5 : ((5 : ℝ), (5 : ℝ), (5 : ℝ)) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := h ▸ hu
    have := h5.2.1
    norm_num at this
  have hgood : ∀ (s : unitInterval) (y : ↥(S ∪ β '' R)ᶜ), ∀ q ∈ N, β q = y →
      pushTarget Z δ s q ∈ N ∧ β (pushTarget Z δ s q) ∉ S := by
    intro s y q hqN e
    rcases pushTarget_cases (δ := δ) s.2 (hne y q hqN e) (hroom y q hqN e) with
      h | ⟨h, hqI, h1⟩ | h
    · rw [h]
      exact ⟨hqN, (hq y q hqN e).2⟩
    · exact ⟨hcube h, hstar q hqI (hq y q hqN e).1 (hq y q hqN e).2 _ h1 h⟩
    · exact hnotZ h
  have hS' : ∀ (s : unitInterval) (y : ↥(S ∪ β '' R)ᶜ),
      pushMap N β Z δ ((s : ℝ), (y : M)) ∈ Sᶜ := by
    intro s y
    by_cases h : (y : M) ∈ β '' N
    · obtain ⟨q, hqN, e⟩ := h
      rw [← e, pushMap_apply hinj s.2.1 hqN (hne y q hqN e)]
      exact (hgood s y q hqN e).2
    · rw [pushMap, if_neg fun h' => h (image_mono hDN h')]
      exact fun h' => y.2 (Or.inl h')
  have hend : ∀ y : ↥(S ∪ β '' R)ᶜ,
      pushMap N β Z δ (1, (y : M)) ∈ (S ∪ β '' Icc 0 1)ᶜ := by
    rintro y (h | ⟨p, hp, hpy⟩)
    · exact hS' 1 y (by rwa [Icc.coe_one])
    by_cases h : (y : M) ∈ β '' N
    · obtain ⟨q, hqN, e⟩ := h
      rw [← e, pushMap_apply hinj zero_le_one hqN (hne y q hqN e)] at hpy
      have hg := (hgood 1 y q hqN e).1
      rw [Icc.coe_one] at hg
      rw [hinj (hcube hp) hg hpy] at hp
      have hbig := half_lt_pushRadius_one (q := q) (Z := Z) hδ (hroom y q hqN e)
      have h4 := mem_Icc_iff_norm_le.1 hp
      rw [pushTarget, norm_rayPoint_sub (hne y q hqN e) (half_pos zero_lt_one |>.trans hbig).le]
        at h4
      exact hbig.not_ge h4
    · rw [pushMap, if_neg fun h' => h (image_mono hDN h')] at hpy
      exact h ⟨p, hcube hp, hpy⟩
  have hcont := continuous_pushMap (Z := Z) hN hβ hinj hopen hDN
    (fun y : ↥(S ∪ β '' R)ᶜ => (y : M)) continuous_subtype_val hne
    fun s y q hqN e => (hgood s y q hqN e).1
  refine ⟨⟨fun y => ⟨pushMap N β Z δ (1, (y : M)), hend y⟩, ?_⟩,
    ⟨{ toFun := fun p => ⟨pushMap N β Z δ ((p.1 : ℝ), (p.2 : M)), hS' p.1 p.2⟩
       continuous_toFun := hcont.subtype_mk _
       map_zero_left := fun y => Subtype.ext ?_
       map_one_left := fun y => Subtype.ext ?_ }⟩⟩
  · refine Continuous.subtype_mk ?_ _
    have h := hcont.comp ((continuous_const (y := (1 : unitInterval))).prodMk continuous_id)
    simpa [comp_def] using h
  · rw [hj]
    show pushMap N β Z δ (((0 : unitInterval) : ℝ), (y : M)) = y
    rw [Icc.coe_zero]
    by_cases h : (y : M) ∈ β '' N
    · obtain ⟨q, hqN, e⟩ := h
      rw [← e, pushMap_apply hinj le_rfl hqN (hne y q hqN e),
        pushTarget_zero (hne y q hqN e)]
    · rw [pushMap, if_neg fun h' => h (image_mono hDN h')]
  · show pushMap N β Z δ (((1 : unitInterval) : ℝ), (y : M)) = (i _ : M)
    rw [hi, Icc.coe_one]
    rfl

end CGP
