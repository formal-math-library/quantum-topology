/-
The crossings of a curve diagram after one crossing is resolved.
-/
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.Removal

/-!
# Resolving a crossing of a curve diagram

Let the curve diagram `D'` be obtained from `D` when a crossing inside a disc is resolved, as in the
skein reduction (C) of D. Thurston, *Positive basis for surface skein algebras*. Then the centre of
the disc is a crossing of `D`, and the crossings of `D'` are the other crossings of `D`.

* `ComplementaryLemmas.CurveBranches.cross_eq_of_smoothing`.
-/

open Set Topology Filter CurveDiagram

namespace ComplementaryLemmas.CurveBranches

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D D' : CurveDiagram I S P}

/-- The centre of the closed unit disc. -/
def discCentre : Metric.closedBall (0 : ℂ) 1 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩

open Classical in
/-- An embedding of the closed unit disc, as a map on the plane. -/
noncomputable def discExt (e : Metric.closedBall (0 : ℂ) 1 → S) (z : ℂ) : S :=
  if h : z ∈ Metric.closedBall (0 : ℂ) 1 then e ⟨z, h⟩ else e discCentre

omit [TopologicalSpace S] in
theorem discExt_coe (e : Metric.closedBall (0 : ℂ) 1 → S) (z : Metric.closedBall (0 : ℂ) 1) :
    discExt e z = e z :=
  dif_pos z.2

theorem continuousOn_discExt {e : Metric.closedBall (0 : ℂ) 1 → S} (he : Continuous e) :
    ContinuousOn (discExt e) (Metric.closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : (Metric.closedBall (0 : ℂ) 1).domRestrict (discExt e) = e := by
    ext z
    exact discExt_coe e z
  rwa [h1]

omit [TopologicalSpace S] in
theorem discExt_injOn {e : Metric.closedBall (0 : ℂ) 1 → S} (he : Function.Injective e) :
    InjOn (discExt e) (Metric.closedBall 0 1) := by
  intro z hz w hw h
  have h1 : e ⟨z, hz⟩ = e ⟨w, hw⟩ :=
    (discExt_coe e ⟨z, hz⟩).symm.trans (h.trans (discExt_coe e ⟨w, hw⟩))
  exact congrArg Subtype.val (he h1)

omit [TopologicalSpace S] in
theorem discExt_image (e : Metric.closedBall (0 : ℂ) 1 → S) {A : Set ℂ} :
    e '' {z | ‖(z : ℂ)‖ < 1 ∧ ↑z ∈ A} = discExt e '' {z | ‖z‖ < 1 ∧ z ∈ A} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, discExt_coe e z⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, mem_closedBall_zero_iff.2 hz.1.le⟩, hz, (discExt_coe e _).symm⟩

/-- A diagram covers the image of a point of the open disc if and only if the picture holds it. -/
theorem discExt_mem_support {e : Metric.closedBall (0 : ℂ) 1 → S} {Q A : Set ℂ}
    (h : D.IsPictureIn e Q A) {z : ℂ} (hz : ‖z‖ < 1) : discExt e z ∈ D.support ↔ z ∈ A := by
  have h1 := h.2.2
  have h2 : e '' {z | ‖(z : ℂ)‖ < 1} = discExt e '' {z | ‖z‖ < 1} := by
    simpa using discExt_image e (A := univ)
  rw [discExt_image, h2] at h1
  constructor
  · intro hD
    have h3 : discExt e z ∈ D.support ∩ discExt e '' {z | ‖z‖ < 1} := ⟨hD, mem_image_of_mem _ hz⟩
    rw [h1] at h3
    obtain ⟨w, hw, hwz⟩ := h3
    have := discExt_injOn h.1.injective (mem_closedBall_zero_iff.2 hw.1.le)
      (mem_closedBall_zero_iff.2 hz.le) hwz
    exact this ▸ hw.2
  · intro hA
    have h3 : discExt e z ∈ discExt e '' {z | ‖z‖ < 1 ∧ z ∈ A} := mem_image_of_mem _ ⟨hz, hA⟩
    rw [← h1] at h3
    exact h3.1

include I in
/-- A point of the open disc has a neighbourhood that is the image of a small one in the plane. -/
theorem image_discExt_mem_nhds {e : Metric.closedBall (0 : ℂ) 1 → S} (he : IsEmbedding e)
    {z : ℂ} (hz : ‖z‖ < 1) {O : Set ℂ} (hO : O ∈ 𝓝 z) :
    discExt e '' {w | ‖w‖ < 1 ∧ w ∈ O} ∈ 𝓝 (discExt e z) := by
  obtain ⟨O', hO', hO'o, hzO'⟩ := mem_nhds_iff.1 hO
  have h1 := isOpen_image_disc (I := I) he hO'o
  rw [discExt_image] at h1
  exact mem_of_superset (h1.mem_nhds (mem_image_of_mem _ ⟨hz, hzO'⟩))
    (image_mono fun w hw ↦ ⟨hw.1, hO' hw.2⟩)

/-- A point of the disc that is no mark of the picture is not marked. -/
theorem discExt_notMem_marks {e : Metric.closedBall (0 : ℂ) 1 → S} {Q A : Set ℂ}
    (h : D.IsPictureIn e Q A) {z : ℂ} (hz : ‖z‖ ≤ 1) (hQ : z ∉ Q) : discExt e z ∉ (P : Set S) := by
  intro hP
  have h0 := discExt_coe e ⟨z, mem_closedBall_zero_iff.2 hz⟩
  have h1 : discExt e z ∈ ↑P ∩ range e := ⟨hP, by rw [show discExt e z = _ from h0]; exact ⟨_, rfl⟩⟩
  rw [h.2.1] at h1
  obtain ⟨w, hw, hwz⟩ := h1
  have h2 : w = ⟨z, mem_closedBall_zero_iff.2 hz⟩ := h.1.injective (hwz.trans h0)
  rw [h2] at hw
  exact hQ hw

/-- A picture that is a simple arc near a point has no crossing there. -/
theorem notMem_cross_of_arc [T2Space S] {e : Metric.closedBall (0 : ℂ) 1 → S} {Q A : Set ℂ}
    (h : D.IsPictureIn e Q A) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc (-1) 1))
    (hinj : InjOn γ (Icc (-1) 1)) (hball : ∀ t ∈ Icc (-1 : ℝ) 1, ‖γ t‖ < 1) (hQ : γ 0 ∉ Q)
    {O : Set ℂ} (hO : O ∈ 𝓝 (γ 0)) (hA : ∀ z ∈ O, ‖z‖ < 1 → (z ∈ A ↔ z ∈ γ '' Icc (-1) 1)) :
    discExt e (γ 0) ∉ D.cross := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : MapsTo γ (Icc (-1) 1) (Metric.closedBall 0 1) := fun t ht ↦
    mem_closedBall_zero_iff.2 (hball t ht).le
  rw [mem_cross_iff_hasBranches D (discExt_notMem_marks h (hball 0 h0).le hQ)]
  refine not_hasBranches_three (g := discExt e ∘ γ)
    ((continuousOn_discExt h.1.continuous).comp hγ hmem)
    ((discExt_injOn h.1.injective).comp hinj hmem)
    (image_discExt_mem_nhds (I := I) h.1 (hball 0 h0) hO) ?_
  rintro _ ⟨z, ⟨hz, hzO⟩, rfl⟩ -
  rw [discExt_mem_support h hz, hA z hzO hz, image_comp]
  refine ⟨fun h1 ↦ mem_image_of_mem _ h1, ?_⟩
  rintro ⟨w, ⟨t, ht, rfl⟩, h1⟩
  rw [← discExt_injOn h.1.injective (hmem ht) (mem_closedBall_zero_iff.2 hz.le) h1]
  exact mem_image_of_mem _ ht

/-- Near a point outside the picture, the diagram lies outside the open disc. -/
theorem hasBranches_outside [T2Space S] {n : ℕ} {e : Metric.closedBall (0 : ℂ) 1 → S} {Q A : Set ℂ}
    (h : D.IsPictureIn e Q A) (hA : IsClosed A) {x : S}
    (hx : ∀ z, ‖z‖ ≤ 1 → z ∈ A → discExt e z ≠ x) :
    HasBranches n D.support x ↔
      HasBranches n (D.support \ discExt e '' {z | ‖z‖ < 1}) x := by
  have hcl : IsClosed (discExt e '' (Metric.closedBall 0 1 ∩ A)) :=
    (((isCompact_closedBall (0 : ℂ) 1).inter_right hA).image_of_continuousOn
      ((continuousOn_discExt h.1.continuous).mono inter_subset_left)).isClosed
  have hxn : x ∉ discExt e '' (Metric.closedBall 0 1 ∩ A) := by
    rintro ⟨z, hz, hzx⟩
    exact hx z (mem_closedBall_zero_iff.1 hz.1) hz.2 hzx
  refine hasBranches_congr (hcl.isOpen_compl.mem_nhds hxn) fun y hy _ ↦ ⟨fun h1 ↦ ⟨h1, ?_⟩,
    fun h1 ↦ h1.1⟩
  rintro ⟨z, hz, rfl⟩
  have hz : ‖z‖ < 1 := hz
  exact hy (mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2 hz.le, (discExt_mem_support h hz).1 h1⟩)

theorem isClosed_support [T2Space S] (D : CurveDiagram I S P) : IsClosed D.support := by
  refine isClosed_iUnion_of_finite fun c ↦ ?_
  rw [image_dom_eq_closure]
  exact isClosed_closure

/-- At a point of the rim where one arc of the picture leaves the disc, the diagram has one branch
more than its part outside the open disc. -/
theorem hasBranches_rim [T2Space S] {n : ℕ} {e : Metric.closedBall (0 : ℂ) 1 → S} {Q A : Set ℂ}
    (h : D.IsPictureIn e Q A) {ζ : ℝ → ℂ} (hζ : ContinuousOn ζ (Icc 0 1)) (h0 : ‖ζ 0‖ = 1)
    (hball : ∀ t ∈ Ioc (0 : ℝ) 1, ‖ζ t‖ < 1)
    (hnear : ∀ z, ‖z‖ < 1 → ‖z - ζ 0‖ < 1 / 2 → (z ∈ A ↔ z ∈ ζ '' Ioc 0 1)) :
    HasBranches (n + 1) D.support (discExt e (ζ 0)) ↔
      HasBranches n (D.support \ discExt e '' {z | ‖z‖ < 1}) (discExt e (ζ 0)) := by
  have hV : IsOpen (discExt e '' {z | ‖z‖ < 1}) := by
    have h1 := isOpen_image_disc (I := I) h.1 isOpen_univ
    rw [discExt_image] at h1
    simpa using h1
  have hmem : MapsTo ζ (Icc 0 1) (Metric.closedBall 0 1) := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    rcases ht.1.eq_or_lt with rfl | h1
    · exact h0.le
    · exact (hball t ⟨h1, ht.2⟩).le
  have hleg : ∀ t ∈ Ioc (0 : ℝ) 1, discExt e (ζ t) ∈ discExt e '' {z | ‖z‖ < 1} := fun t ht ↦
    mem_image_of_mem _ (hball t ht)
  have hx : discExt e (ζ 0) ∉ discExt e '' {z | ‖z‖ < 1} := by
    rintro ⟨z, hz, hzx⟩
    have hz : ‖z‖ < 1 := hz
    have h1 := discExt_injOn h.1.injective (mem_closedBall_zero_iff.2 hz.le)
      (mem_closedBall_zero_iff.2 h0.le) hzx
    rw [h1, h0] at hz
    exact lt_irrefl _ hz
  have hO : IsClosed (insert (discExt e (ζ 0)) (D.support \ discExt e '' {z | ‖z‖ < 1})) := by
    rw [insert_eq]
    exact isClosed_singleton.union ((isClosed_support D).inter hV.isClosed_compl)
  rw [← hasBranches_union_leg (g := fun t ↦ discExt e (ζ t))
    ((continuousOn_discExt h.1.continuous).comp hζ hmem) rfl
    (fun t ht h1 ↦ hx (h1 ▸ hleg t ht)) hO fun t ht h1 ↦ h1.2 (hleg t ht)]
  -- a neighbourhood which meets the disc near the leg only
  have hcl : IsClosed (discExt e '' (Metric.closedBall 0 1 ∩ {z | 1 / 2 ≤ ‖z - ζ 0‖})) :=
    (((isCompact_closedBall (0 : ℂ) 1).inter_right (isClosed_le continuous_const
      (continuous_id.sub continuous_const).norm)).image_of_continuousOn
      ((continuousOn_discExt h.1.continuous).mono inter_subset_left)).isClosed
  have hxn : discExt e (ζ 0) ∉ discExt e '' (Metric.closedBall 0 1 ∩ {z | 1 / 2 ≤ ‖z - ζ 0‖}) := by
    rintro ⟨z, hz, hzx⟩
    have h1 := discExt_injOn h.1.injective hz.1 (mem_closedBall_zero_iff.2 h0.le) hzx
    have h2 : 1 / 2 ≤ ‖z - ζ 0‖ := hz.2
    rw [h1, sub_self, norm_zero] at h2
    norm_num at h2
  refine hasBranches_congr (hcl.isOpen_compl.mem_nhds hxn) fun y hy _ ↦ ?_
  by_cases hyV : y ∈ discExt e '' {z | ‖z‖ < 1}
  · obtain ⟨z, hz, rfl⟩ := hyV
    have hz : ‖z‖ < 1 := hz
    have hz2 : ‖z - ζ 0‖ < 1 / 2 := by
      by_contra h1
      exact hy (mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2 hz.le, not_lt.1 h1⟩)
    rw [discExt_mem_support h hz, hnear z hz hz2]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact Or.inr ⟨t, ht, rfl⟩
    · rintro (h1 | ⟨t, ht, h1⟩)
      · exact absurd (mem_image_of_mem (discExt e) (show z ∈ {z : ℂ | ‖z‖ < 1} from hz)) h1.2
      · have h2 := discExt_injOn h.1.injective (hmem ⟨ht.1.le, ht.2⟩)
          (mem_closedBall_zero_iff.2 hz.le) h1
        exact ⟨t, ht, h2⟩
  · constructor
    · exact fun h1 ↦ Or.inl ⟨h1, hyV⟩
    · rintro (h1 | ⟨t, ht, rfl⟩)
      · exact h1.1
      · exact absurd (hleg t ht) hyV

/-! ### The picture of a crossing -/

theorem isClosed_crossPicture : IsClosed crossPicture :=
  (isClosed_eq Complex.continuous_re continuous_const).union
    (isClosed_eq Complex.continuous_im continuous_const)

/-- The four directions of the picture of a crossing. -/
def crossDirections : Set ℂ := {1, Complex.I, -1, -Complex.I}

theorem norm_crossDirection {u : ℂ} (hu : u ∈ crossDirections) : ‖u‖ = 1 := by
  rcases hu with rfl | rfl | rfl | rfl <;> simp

theorem mem_crossPicture_iff {z : ℂ} :
    z ∈ crossPicture ↔ ∃ u ∈ crossDirections, ∃ r : ℝ, 0 ≤ r ∧ z = u * r := by
  constructor
  · rintro (h | h)
    · rcases le_total 0 z.im with h1 | h1
      · exact ⟨Complex.I, by simp [crossDirections], z.im, h1, by
          apply Complex.ext <;> simp [h]⟩
      · exact ⟨-Complex.I, by simp [crossDirections], -z.im, by linarith, by
          apply Complex.ext <;> simp [h]⟩
    · rcases le_total 0 z.re with h1 | h1
      · exact ⟨1, by simp [crossDirections], z.re, h1, by
          apply Complex.ext <;> simp [h]⟩
      · exact ⟨-1, by simp [crossDirections], -z.re, by linarith, by
          apply Complex.ext <;> simp [h]⟩
  · rintro ⟨u, hu, r, -, rfl⟩
    rcases hu with rfl | rfl | rfl | rfl
    · exact Or.inr (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
    · exact Or.inl (by simp)

/-- The picture of a crossing near the end of one of its four directions. -/
theorem crossPicture_near {u : ℂ} (hu : u ∈ crossDirections) {z : ℂ} (hz : ‖z‖ < 1)
    (hzu : ‖z - u‖ < 1 / 2) :
    z ∈ crossPicture ↔ z ∈ (fun t : ℝ ↦ u * ((1 - t / 2 : ℝ) : ℂ)) '' Ioc 0 1 := by
  constructor
  · intro h
    obtain ⟨v, hv, r, hr, rfl⟩ := mem_crossPicture_iff.1 h
    rw [norm_mul, norm_crossDirection hv, one_mul, Complex.norm_real, Real.norm_of_nonneg hr] at hz
    have h1 : v = u := by
      by_contra hvu
      have h2 : 1 ≤ ‖v * r - u‖ := by
        have h3 : 1 ^ 2 ≤ ‖v * r - u‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          rcases hv with rfl | rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl <;>
            first
              | exact absurd rfl hvu
              | (simp; nlinarith)
        exact le_of_sq_le_sq h3 (norm_nonneg _) |> fun h ↦ h
      linarith
    subst h1
    have h2 : ‖v * r - v‖ = 1 - r := by
      have h3 : v * r - v = v * ((r - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [h3, norm_mul, norm_crossDirection hv, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      ring
    rw [h2] at hzu
    refine ⟨2 * (1 - r), ⟨by linarith, by linarith⟩, ?_⟩
    change v * ((1 - 2 * (1 - r) / 2 : ℝ) : ℂ) = v * r
    congr 2
    ring
  · rintro ⟨t, ht, rfl⟩
    exact mem_crossPicture_iff.2 ⟨u, hu, 1 - t / 2, by linarith [ht.2], rfl⟩

/-! ### The picture of a resolved crossing -/

theorem isClosed_smoothingPicture (w : ℂ) : IsClosed (smoothingPicture w) :=
  (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const).union
    (isClosed_eq (continuous_id.add continuous_const).norm continuous_const)

/-- The circle of radius `1` about `1 + σ i` near the point `1` of the unit circle. -/
theorem smoothing_near_one {a b σ : ℝ} (hσ : σ ^ 2 = 1) (h1 : a ^ 2 + b ^ 2 < 1)
    (h2 : (a - 1) ^ 2 + b ^ 2 < 1 / 4) :
    ((a - 1) ^ 2 + (b - σ) ^ 2 = 1 ∨ (a + 1) ^ 2 + (b + σ) ^ 2 = 1) ↔
      ∃ t ∈ Ioc (0 : ℝ) 1, a = 1 - t / 2 ∧ b = σ * (1 - √(1 - (t / 2) ^ 2)) := by
  have ha : 1 / 2 < a := by nlinarith [sq_nonneg b]
  constructor
  · rintro (h | h)
    · have hb : (σ * b - 1) ^ 2 = 1 - (1 - a) ^ 2 := by nlinarith
      have hb1 : σ * b < 1 := by nlinarith [sq_nonneg a, sq_nonneg (σ * b)]
      have hs : √(1 - (1 - a) ^ 2) = 1 - σ * b := by
        rw [← hb, Real.sqrt_sq_eq_abs, abs_of_neg (by linarith)]
        ring
      have hb0 : 0 ≤ σ * b := by nlinarith [sq_nonneg (1 - a)]
      refine ⟨2 * (1 - a), ⟨?_, by linarith⟩, by ring, ?_⟩
      · nlinarith
      · rw [show 2 * (1 - a) / 2 = 1 - a by ring, hs]
        linear_combination (-b) * hσ
    · nlinarith [sq_nonneg (b + σ)]
  · rintro ⟨t, ht, rfl, rfl⟩
    left
    have hs : √(1 - (t / 2) ^ 2) ^ 2 = 1 - (t / 2) ^ 2 :=
      Real.sq_sqrt (by nlinarith [ht.1, ht.2])
    nlinarith

/-- The end of an arc of the resolved crossing at the point `u` of the rim: the point at the
distance `t / 2` before the rim. -/
noncomputable def smoothingLeg (u : ℂ) (σ t : ℝ) : ℂ :=
  u * (((1 - t / 2 : ℝ) : ℂ) + ((σ * (1 - √(1 - (t / 2) ^ 2)) : ℝ) : ℂ) * Complex.I)

theorem continuous_smoothingLeg (u : ℂ) (σ : ℝ) : Continuous (smoothingLeg u σ) := by
  unfold smoothingLeg
  fun_prop

theorem smoothingLeg_zero (u : ℂ) (σ : ℝ) : smoothingLeg u σ 0 = u := by
  simp [smoothingLeg]

theorem norm_smoothingLeg_lt {u : ℂ} (hu : ‖u‖ = 1) {σ t : ℝ} (hσ : σ ^ 2 = 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) : ‖smoothingLeg u σ t‖ < 1 := by
  rw [smoothingLeg, norm_mul, hu, one_mul]
  have hs : √(1 - (t / 2) ^ 2) ^ 2 = 1 - (t / 2) ^ 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2])
  have hs0 := Real.sqrt_nonneg (1 - (t / 2) ^ 2)
  have hs1 : 0 < √(1 - (t / 2) ^ 2) := Real.sqrt_pos.2 (by nlinarith [ht.1, ht.2])
  set r := √(1 - (t / 2) ^ 2)
  have h1 : ‖(((1 - t / 2 : ℝ) : ℂ) + ((σ * (1 - r) : ℝ) : ℂ) * Complex.I)‖ ^ 2 < 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have h2 : 1 < t / 2 + r := by nlinarith [mul_pos ht.1 hs1]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h1

/-- The picture of a resolved crossing near the end of one of the four directions. -/
theorem smoothingPicture_near {w u : ℂ} (hw : w = 1 + Complex.I ∨ w = 1 - Complex.I)
    (hu : u ∈ crossDirections) : ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ z, ‖z‖ < 1 → ‖z - u‖ < 1 / 2 →
      (z ∈ smoothingPicture w ↔ z ∈ smoothingLeg u σ '' Ioc 0 1) := by
  -- one of the two centres is `u (1 + σ i)`
  obtain ⟨σ, hσ, hσw⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧
      (w = u * (1 + σ * Complex.I) ∨ w = -(u * (1 + σ * Complex.I))) := by
    rcases hw with rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨1, by norm_num, Or.inl (by apply Complex.ext <;> simp)⟩
    · exact ⟨-1, by norm_num, Or.inl (by apply Complex.ext <;> simp)⟩
    · exact ⟨1, by norm_num, Or.inr (by apply Complex.ext <;> simp)⟩
    · exact ⟨-1, by norm_num, Or.inr (by apply Complex.ext <;> simp)⟩
    · exact ⟨-1, by norm_num, Or.inl (by apply Complex.ext <;> simp)⟩
    · exact ⟨1, by norm_num, Or.inr (by apply Complex.ext <;> simp)⟩
    · exact ⟨-1, by norm_num, Or.inr (by apply Complex.ext <;> simp)⟩
    · exact ⟨1, by norm_num, Or.inl (by apply Complex.ext <;> simp)⟩
  refine ⟨σ, hσ, fun z hz hzu ↦ ?_⟩
  have hu1 := norm_crossDirection hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu1
  obtain ⟨ζ, rfl⟩ : ∃ ζ, z = u * ζ := ⟨z / u, by field_simp⟩
  have hnorm : ∀ v : ℂ, ‖u * v‖ = ‖v‖ := fun v ↦ by rw [norm_mul, hu1, one_mul]
  have hsq : ∀ v : ℂ, ‖v‖ = 1 ↔ v.re ^ 2 + v.im ^ 2 = 1 := by
    intro v
    rw [← sq_eq_sq₀ (norm_nonneg v) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      one_pow, ← sq, ← sq]
  have h1 : u * ζ ∈ smoothingPicture w ↔
      ((ζ.re - 1) ^ 2 + (ζ.im - σ) ^ 2 = 1 ∨ (ζ.re + 1) ^ 2 + (ζ.im + σ) ^ 2 = 1) := by
    have h2 : ‖u * ζ - u * (1 + σ * Complex.I)‖ = 1 ↔ (ζ.re - 1) ^ 2 + (ζ.im - σ) ^ 2 = 1 := by
      rw [← mul_sub, hnorm, hsq]
      simp
    have h3 : ‖u * ζ + u * (1 + σ * Complex.I)‖ = 1 ↔ (ζ.re + 1) ^ 2 + (ζ.im + σ) ^ 2 = 1 := by
      rw [← mul_add, hnorm, hsq]
      simp
    rw [← h2, ← h3]
    change (‖u * ζ - w‖ = 1 ∨ ‖u * ζ + w‖ = 1) ↔ _
    rcases hσw with rfl | rfl
    · rfl
    · rw [sub_neg_eq_add, ← sub_eq_add_neg, or_comm]
  have h4 : ζ.re ^ 2 + ζ.im ^ 2 < 1 := by
    rw [hnorm] at hz
    have h5 : ‖ζ‖ ^ 2 < 1 ^ 2 := by gcongr
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow, ← sq, ← sq] at h5
  have h5 : (ζ.re - 1) ^ 2 + ζ.im ^ 2 < 1 / 4 := by
    have h6 : u * ζ - u = u * (ζ - 1) := by ring
    rw [h6, hnorm] at hzu
    have h7 : ‖ζ - 1‖ ^ 2 < (1 / 2) ^ 2 := by gcongr
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h7
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h7
    linarith
  rw [h1, smoothing_near_one hσ h4 h5]
  constructor
  · rintro ⟨t, ht, h6, h7⟩
    refine ⟨t, ht, ?_⟩
    rw [smoothingLeg, ← h6, ← h7, Complex.re_add_im]
  · rintro ⟨t, ht, h6⟩
    have h7 := mul_left_cancel₀ hu0 h6
    refine ⟨t, ht, ?_, ?_⟩
    · rw [← h7]; simp
    · rw [← h7]; simp

/-- The picture of a resolved crossing meets the unit circle in the four directions. -/
theorem mem_crossDirections_of_smoothing {w z : ℂ} (hw : w = 1 + Complex.I ∨ w = 1 - Complex.I)
    (hz : ‖z‖ = 1) (h : z ∈ smoothingPicture w) : z ∈ crossDirections := by
  have hsq : ∀ v : ℂ, ‖v‖ = 1 → v.re ^ 2 + v.im ^ 2 = 1 := by
    intro v hv
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h1
  have h0 := hsq z hz
  have key : z.re * z.im = 0 := by
    rcases hw with rfl | rfl <;> rcases h with h | h <;> have h1 := hsq _ h <;> simp at h1
    · have : z.re + z.im = 1 := by nlinarith
      nlinarith
    · have : z.re + z.im = -1 := by nlinarith
      nlinarith
    · have : z.re - z.im = 1 := by nlinarith
      nlinarith
    · have : z.re - z.im = -1 := by nlinarith
      nlinarith
  have h2 : z ∈ crossPicture := mul_eq_zero.1 key
  obtain ⟨u, hu, r, hr, rfl⟩ := mem_crossPicture_iff.1 h2
  rw [norm_mul, norm_crossDirection hu, one_mul, Complex.norm_real, Real.norm_of_nonneg hr] at hz
  rw [hz, Complex.ofReal_one, mul_one]
  exact hu

/-! ### Crossings inside the disc -/

theorem mem_support_of_mem_cross {x : S} (hx : x ∈ D.cross) : x ∈ D.support := by
  obtain ⟨q, -, -, hq, -, rfl, -⟩ := hx
  exact mem_iUnion.2 ⟨q.1, q.2, innerDom_subset_dom _ (openDom_subset_innerDom _ hq), rfl⟩

theorem notMem_marks_of_mem_cross {x : S} (hx : x ∈ D.cross) : x ∉ (P : Set S) := by
  obtain ⟨q, -, -, hq, -, rfl, -⟩ := hx
  exact notMem_marks D (openDom_subset_innerDom _ hq)

/-- A picture that is an arc of a circle near a point has no crossing there. -/
theorem notMem_cross_of_circle [T2Space S] {e : Metric.closedBall (0 : ℂ) 1 → S} {Q A : Set ℂ}
    (h : D.IsPictureIn e Q A) {c z : ℂ} (hzc : z ≠ c) (hz : ‖z‖ < 1) (hQ : z ∉ Q) {O : Set ℂ}
    (hO : O ∈ 𝓝 z) (hA : ∀ v ∈ O, ‖v‖ < 1 → (v ∈ A ↔ ‖v - c‖ = ‖z - c‖)) :
    discExt e z ∉ D.cross := by
  have hzc0 : z - c ≠ 0 := sub_ne_zero.2 hzc
  have hr : ‖z - c‖ ≠ 0 := norm_ne_zero_iff.2 hzc0
  let p : ℝ → ℂ := pos (.inr () : Unit ⊕ Unit)
  have hp0 : p 0 = 1 := by
    change Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ)) = 1
    simp
  have hpc : Continuous p := continuous_pos _
  have hcont : Continuous fun t : ℝ ↦ c + (z - c) * p t := by fun_prop
  obtain ⟨κ, hκ, hκb⟩ : ∃ κ ∈ Ioc (0 : ℝ) (1 / 4), ∀ t : ℝ, |t| ≤ κ → ‖c + (z - c) * p t‖ < 1 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖c + (z - c) * p t‖ < 1 := by
      refine (hcont.norm.tendsto 0).eventually (gt_mem_nhds ?_)
      rw [hp0, mul_one, add_sub_cancel]
      exact hz
    obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (ε / 2) (1 / 4), ⟨by positivity, min_le_right _ _⟩, fun t ht ↦ hεb ?_⟩
    rw [Real.dist_0_eq_abs]
    linarith [min_le_left (ε / 2) (1 / 4)]
  let γ : ℝ → ℂ := fun t ↦ c + (z - c) * p (κ * t)
  have hγ0 : γ 0 = z := by
    change c + (z - c) * p (κ * 0) = z
    rw [mul_zero, hp0, mul_one, add_sub_cancel]
  have habs : ∀ t ∈ Icc (-1 : ℝ) 1, |κ * t| ≤ κ := by
    intro t ht
    rw [abs_mul, abs_of_pos hκ.1]
    exact mul_le_of_le_one_right hκ.1.le (abs_le.2 ht)
  have hO : O ∩ {v | |((v - c) / (z - c)).arg| < 2 * Real.pi * κ} ∈ 𝓝 (γ 0) := by
    rw [hγ0]
    have hκpi : 0 < 2 * Real.pi * κ := by
      have := Real.pi_pos
      have := hκ.1
      positivity
    refine inter_mem hO ?_
    have h1 : ContinuousAt (fun v : ℂ ↦ |((v - c) / (z - c)).arg|) z := by
      refine ContinuousAt.abs (ContinuousAt.comp (g := Complex.arg) ?_ (by fun_prop))
      rw [div_self hzc0]
      exact Complex.continuousAt_arg (by simp)
    refine h1.eventually (gt_mem_nhds ?_)
    change |((z - c) / (z - c)).arg| < _
    rw [div_self hzc0, Complex.arg_one, abs_zero]
    exact hκpi
  rw [← hγ0]
  refine notMem_cross_of_arc h (γ := γ)
    (hcont.comp (continuous_const.mul continuous_id)).continuousOn (fun s hs t ht hst ↦ ?_)
    (fun t ht ↦ hκb _ (habs t ht)) (by rwa [hγ0]) hO (fun v hv hv1 ↦ ?_)
  · have h1 : p (κ * s) = p (κ * t) := mul_left_cancel₀ hzc0 (add_left_cancel hst)
    have h2 := eq_of_pos_eq _ h1 (by
      have h3 := habs s hs
      have h4 := habs t ht
      have h5 := hκ.2
      rw [abs_le] at h3 h4
      rw [abs_lt]
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2])
    exact mul_left_cancel₀ hκ.1.ne' h2
  · rw [hA v hv.1 hv1]
    constructor
    · intro h1
      have hu : ‖(v - c) / (z - c)‖ = 1 := by rw [norm_div, h1, div_self hr]
      have harg : |((v - c) / (z - c)).arg| < 2 * Real.pi * κ := hv.2
      have hpi := Real.pi_pos
      have hκ0 := hκ.1
      refine ⟨((v - c) / (z - c)).arg / (2 * Real.pi * κ), ?_, ?_⟩
      · rw [abs_lt] at harg
        constructor
        · rw [le_div_iff₀ (by positivity)]; linarith [harg.1]
        · rw [div_le_iff₀ (by positivity)]; linarith [harg.2]
      · change c + (z - c) * Complex.exp (2 * Real.pi * Complex.I *
          ((κ * (((v - c) / (z - c)).arg / (2 * Real.pi * κ)) : ℝ) : ℂ)) = v
        have h2 : 2 * Real.pi * Complex.I *
            ((κ * (((v - c) / (z - c)).arg / (2 * Real.pi * κ)) : ℝ) : ℂ) =
            ((v - c) / (z - c)).arg * Complex.I := by
          have hκ0' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ0.ne'
          push_cast
          field_simp
        have h3 := Complex.norm_mul_exp_arg_mul_I ((v - c) / (z - c))
        rw [hu, Complex.ofReal_one, one_mul] at h3
        rw [h2, h3]
        field_simp
        ring
    · rintro ⟨t, -, rfl⟩
      change ‖c + (z - c) * p (κ * t) - c‖ = ‖z - c‖
      rw [add_sub_cancel_left, norm_mul, show ‖p (κ * t)‖ = 1 from norm_pos_inr _, mul_one]

/-- There is no crossing in the open disc where a resolved crossing is shown. -/
theorem notMem_cross_of_smoothing [T2Space S] {e : Metric.closedBall (0 : ℂ) 1 → S} {Q : Set ℂ}
    {w : ℂ} (hw : w = 1 + Complex.I ∨ w = 1 - Complex.I)
    (h : D.IsPictureIn e Q (smoothingPicture w)) {z : ℂ} (hz : ‖z‖ < 1) (hQ : z ∉ Q) :
    discExt e z ∉ D.cross := by
  intro hx
  have hzA := (discExt_mem_support h hz).1 (mem_support_of_mem_cross hx)
  -- the centre of the circle through `z`
  have hw2 : ‖w‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rcases hw with rfl | rfl <;> simp <;> norm_num
  obtain ⟨c, hc2, hcA, hzc⟩ : ∃ c : ℂ, ‖c‖ ^ 2 = 2 ∧
      (∀ v, v ∈ smoothingPicture w ↔ ‖v - c‖ = 1 ∨ ‖v + c‖ = 1) ∧ ‖z - c‖ = 1 := by
    rcases hzA with h1 | h1
    · exact ⟨w, hw2, fun v ↦ Iff.rfl, h1⟩
    · refine ⟨-w, by rwa [norm_neg], fun v ↦ ?_, by rwa [sub_neg_eq_add]⟩
      rw [sub_neg_eq_add, ← sub_eq_add_neg, or_comm]
      rfl
  have hother : ‖z + c‖ ≠ 1 := by
    intro h1
    have h2 := parallelogram_law_with_norm ℝ z c
    rw [h1, hzc] at h2
    nlinarith [mul_self_nonneg ‖z‖, sq ‖c‖]
  have hO : {v : ℂ | ‖v + c‖ ≠ 1} ∈ 𝓝 z :=
    (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hother
  refine notMem_cross_of_circle h (c := c) (fun h1 ↦ ?_) hz hQ hO (fun v hv _ ↦ ?_) hx
  · rw [h1, sub_self, norm_zero] at hzc
    exact zero_ne_one hzc
  · rw [hcA, hzc]
    exact or_iff_left hv

/-- In the open disc where a crossing is shown, its centre is the only crossing. -/
theorem eq_zero_of_mem_cross [T2Space S] {e : Metric.closedBall (0 : ℂ) 1 → S} {Q : Set ℂ}
    (h : D.IsPictureIn e Q crossPicture) {z : ℂ} (hz : ‖z‖ < 1) (hQ : z ∉ Q)
    (hx : discExt e z ∈ D.cross) : z = 0 := by
  by_contra hz0
  have hzA := (discExt_mem_support h hz).1 (mem_support_of_mem_cross hx)
  obtain ⟨u, hu, r, hr, rfl⟩ := mem_crossPicture_iff.1 hzA
  have hu1 := norm_crossDirection hu
  have hr0 : 0 < r := lt_of_le_of_ne hr fun h0 ↦ hz0 (by rw [← h0]; simp)
  have hnorm : ∀ s : ℝ, ‖u * (s : ℂ)‖ = |s| := fun s ↦ by
    rw [norm_mul, hu1, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, abs_of_pos hr0] at hz
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu1
  -- the short segment about the point
  set κ := min r (1 - r) / 2 with hκ
  have hκ0 : 0 < κ := by
    have : 0 < min r (1 - r) := lt_min hr0 (by linarith)
    positivity
  have hκ1 : κ ≤ r / 2 := by
    rw [hκ]; linarith [min_le_left r (1 - r)]
  have hκ2 : κ ≤ (1 - r) / 2 := by
    rw [hκ]; linarith [min_le_right r (1 - r)]
  let γ : ℝ → ℂ := fun t ↦ u * ((r + κ * t : ℝ) : ℂ)
  have hγ0 : γ 0 = u * r := by
    change u * ((r + κ * 0 : ℝ) : ℂ) = u * r
    rw [mul_zero, add_zero]
  refine notMem_cross_of_arc h (γ := γ) (O := Metric.ball (u * r) κ) ?_ (fun s _ t _ hst ↦ ?_)
    (fun t ht ↦ ?_) (by rwa [hγ0]) (by rw [hγ0]; exact Metric.ball_mem_nhds _ hκ0)
    (fun v hv hv1 ↦ ?_) (by rwa [hγ0])
  · have : Continuous γ := by
      change Continuous fun t : ℝ ↦ u * ((r + κ * t : ℝ) : ℂ)
      fun_prop
    exact this.continuousOn
  · have h1 : ((r + κ * s : ℝ) : ℂ) = ((r + κ * t : ℝ) : ℂ) := mul_left_cancel₀ hu0 hst
    have h2 : r + κ * s = r + κ * t := by exact_mod_cast h1
    exact mul_left_cancel₀ hκ0.ne' (add_left_cancel h2)
  · change ‖u * ((r + κ * t : ℝ) : ℂ)‖ < 1
    rw [hnorm, abs_lt]
    constructor <;> nlinarith [ht.1, ht.2]
  · constructor
    · intro h1
      obtain ⟨u', hu', r', hr', rfl⟩ := mem_crossPicture_iff.1 h1
      have h2 : u' = u := by
        by_contra hne
        have h3 : r ≤ ‖u' * r' - u * r‖ := by
          have h4 : r ^ 2 ≤ ‖u' * r' - u * r‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            rcases hu' with rfl | rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl <;>
              first
                | exact absurd rfl hne
                | (simp; nlinarith)
          exact le_of_sq_le_sq h4 (norm_nonneg _)
        rw [Metric.mem_ball, dist_eq_norm] at hv
        linarith
      subst h2
      rw [Metric.mem_ball, dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, hnorm, abs_lt] at hv
      refine ⟨(r' - r) / κ, ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hκ0]; linarith [hv.1]
      · rw [div_le_iff₀ hκ0]; linarith [hv.2]
      · change u' * ((r + κ * ((r' - r) / κ) : ℝ) : ℂ) = u' * r'
        congr 2
        field_simp
        ring
    · rintro ⟨t, ht, rfl⟩
      exact mem_crossPicture_iff.2 ⟨u, hu, r + κ * t, by nlinarith [ht.1, ht.2], rfl⟩

/-- The centre of a disc in which a crossing is shown is a crossing. -/
theorem mem_cross_centre [T2Space S] {e : Metric.closedBall (0 : ℂ) 1 → S} {Q : Set ℂ}
    (h : D.IsPictureIn e Q crossPicture) (hQ : 0 ∉ Q) : discExt e 0 ∈ D.cross := by
  rw [mem_cross_iff_hasBranches D (discExt_notMem_marks h (by simp) hQ)]
  -- the four legs
  let g : ℂ → ℝ → S := fun u t ↦ discExt e (u * ((t / 2 : ℝ) : ℂ))
  have hnorm : ∀ u ∈ crossDirections, ∀ t ∈ Icc (0 : ℝ) 1, ‖u * ((t / 2 : ℝ) : ℂ)‖ = t / 2 := by
    intro u hu t ht
    rw [norm_mul, norm_crossDirection hu, one_mul, Complex.norm_real, Real.norm_of_nonneg
      (by linarith [ht.1])]
  have hmem : ∀ u ∈ crossDirections, MapsTo (fun t : ℝ ↦ u * ((t / 2 : ℝ) : ℂ)) (Icc 0 1)
      (Metric.closedBall 0 1) := by
    intro u hu t ht
    rw [mem_closedBall_zero_iff, hnorm u hu t ht]
    linarith [ht.2]
  have hg : ∀ u ∈ crossDirections, ContinuousOn (g u) (Icc 0 1) := by
    intro u hu
    refine (continuousOn_discExt h.1.continuous).comp (Continuous.continuousOn ?_) (hmem u hu)
    fun_prop
  have hg0 : ∀ u, g u 0 = discExt e 0 := fun u ↦ by
    change discExt e (u * ((0 / 2 : ℝ) : ℂ)) = _
    simp
  have hinj : ∀ u ∈ crossDirections, ∀ v ∈ crossDirections, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, g u s = g v t → u = v := by
    intro u hu v hv s hs t ht hst
    have h1 : u * ((s / 2 : ℝ) : ℂ) = v * ((t / 2 : ℝ) : ℂ) := discExt_injOn h.1.injective
      (hmem u hu ⟨hs.1.le, hs.2⟩) (hmem v hv ht) hst
    have h2 := congrArg norm h1
    rw [hnorm u hu s ⟨hs.1.le, hs.2⟩, hnorm v hv t ht] at h2
    rw [← h2] at h1
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (half_pos hs.1).ne') h1
  have hne : ∀ u ∈ crossDirections, ∀ t ∈ Ioc (0 : ℝ) 1, g u t ≠ discExt e 0 := by
    intro u hu t ht h1
    have h2 : u * ((t / 2 : ℝ) : ℂ) = 0 := discExt_injOn h.1.injective
      (hmem u hu ⟨ht.1.le, ht.2⟩) (by simp) h1
    have h3 := hnorm u hu t ⟨ht.1.le, ht.2⟩
    rw [h2, norm_zero] at h3
    linarith [ht.1]
  have hcl : ∀ u ∈ crossDirections, IsClosed (insert (discExt e 0) (g u '' Ioc 0 1)) := by
    intro u hu
    rw [← hg0 u, ← image_insert_eq, Ioc_insert_left zero_le_one]
    exact (isCompact_Icc.image_of_continuousOn (hg u hu)).isClosed
  have hins : ∀ A B : Set S, insert (discExt e 0) (A ∪ B) =
      insert (discExt e 0) A ∪ insert (discExt e 0) B := fun A B ↦ by
    ext y
    simp only [mem_insert_iff, mem_union]
    tauto
  have m1 : (1 : ℂ) ∈ crossDirections := Or.inl rfl
  have m2 : Complex.I ∈ crossDirections := Or.inr (Or.inl rfl)
  have m3 : (-1 : ℂ) ∈ crossDirections := Or.inr (Or.inr (Or.inl rfl))
  have m4 : -Complex.I ∈ crossDirections := Or.inr (Or.inr (Or.inr rfl))
  have n12 : (1 : ℂ) ≠ Complex.I := fun h ↦ by simpa using congrArg Complex.re h
  have n13 : (1 : ℂ) ≠ -1 := fun h ↦ by
    have := congrArg Complex.re h
    norm_num at this
  have n14 : (1 : ℂ) ≠ -Complex.I := fun h ↦ by simpa using congrArg Complex.re h
  have n23 : Complex.I ≠ -1 := fun h ↦ by simpa using congrArg Complex.im h
  have n24 : Complex.I ≠ -Complex.I := fun h ↦ by
    have := congrArg Complex.im h
    norm_num at this
  have n34 : (-1 : ℂ) ≠ -Complex.I := fun h ↦ by simpa using congrArg Complex.re h
  have key : HasBranches 3 (((g 1 '' Ioc 0 1 ∪ g Complex.I '' Ioc 0 1) ∪ g (-1) '' Ioc 0 1) ∪
      g (-Complex.I) '' Ioc 0 1) (discExt e 0) := by
    rw [hasBranches_union_leg (hg _ m4) (hg0 _) (hne _ m4), hasBranches_union_leg (hg _ m3) (hg0 _)
      (hne _ m3), hasBranches_union_leg (hg _ m2) (hg0 _) (hne _ m2) (hcl _ m1)]
    · exact hasBranches_zero
    · rintro t ht ⟨s, hs, h1⟩
      exact n12 (hinj _ m1 _ m2 s hs t ⟨ht.1.le, ht.2⟩ h1)
    · rw [hins]
      exact (hcl _ m1).union (hcl _ m2)
    · rintro t ht (⟨s, hs, h1⟩ | ⟨s, hs, h1⟩)
      · exact n13 (hinj _ m1 _ m3 s hs t ⟨ht.1.le, ht.2⟩ h1)
      · exact n23 (hinj _ m2 _ m3 s hs t ⟨ht.1.le, ht.2⟩ h1)
    · rw [hins, hins]
      exact ((hcl _ m1).union (hcl _ m2)).union (hcl _ m3)
    · rintro t ht ((⟨s, hs, h1⟩ | ⟨s, hs, h1⟩) | ⟨s, hs, h1⟩)
      · exact n14 (hinj _ m1 _ m4 s hs t ⟨ht.1.le, ht.2⟩ h1)
      · exact n24 (hinj _ m2 _ m4 s hs t ⟨ht.1.le, ht.2⟩ h1)
      · exact n34 (hinj _ m3 _ m4 s hs t ⟨ht.1.le, ht.2⟩ h1)
  refine key.congr (image_discExt_mem_nhds (I := I) h.1 (by simp : ‖(0 : ℂ)‖ < 1)
    (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))) ?_
  rintro _ ⟨z, ⟨hz, hz2⟩, rfl⟩ hz0
  rw [mem_ball_zero_iff] at hz2
  rw [discExt_mem_support h hz]
  have hleg : ∀ u ∈ crossDirections, discExt e z ∈ g u '' Ioc 0 1 → z ∈ crossPicture := by
    rintro u hu ⟨t, ht, h1⟩
    have h2 : u * ((t / 2 : ℝ) : ℂ) = z := discExt_injOn h.1.injective
      (hmem u hu ⟨ht.1.le, ht.2⟩) (mem_closedBall_zero_iff.2 hz.le) h1
    exact mem_crossPicture_iff.2 ⟨u, hu, t / 2, by linarith [ht.1], h2.symm⟩
  constructor
  · rintro (((h1 | h1) | h1) | h1)
    · exact hleg _ m1 h1
    · exact hleg _ m2 h1
    · exact hleg _ m3 h1
    · exact hleg _ m4 h1
  · intro h1
    obtain ⟨u, hu, r, hr, rfl⟩ := mem_crossPicture_iff.1 h1
    rw [norm_mul, norm_crossDirection hu, one_mul, Complex.norm_real, Real.norm_of_nonneg hr] at hz2
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hz0 (by simp)
    have h2 : discExt e (u * r) ∈ g u '' Ioc 0 1 := by
      refine ⟨2 * r, ⟨by positivity, by linarith⟩, ?_⟩
      change discExt e (u * ((2 * r / 2 : ℝ) : ℂ)) = _
      congr 3
      ring
    rcases hu with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl h2))
    · exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h2

/-- **The crossings after one crossing is resolved.** Let `D'` be `D` with the crossing in the disc
`e` resolved. Then the centre of the disc is a crossing of `D`, and the crossings of `D'` are the
other crossings of `D`. -/
theorem cross_eq_of_smoothing [T2Space S] {e : Metric.closedBall (0 : ℂ) 1 → S} {w : ℂ}
    (hw : w = 1 + Complex.I ∨ w = 1 - Complex.I)
    (h : D.Replaces e ∅ crossPicture (smoothingPicture w) D') :
    discExt e 0 ∈ D.cross ∧ D'.cross = D.cross \ {discExt e 0} := by
  obtain ⟨hD, hD', hout⟩ := h
  refine ⟨mem_cross_centre hD (notMem_empty _), ?_⟩
  have hP : IsClosed (P : Set S) := P.finite_toSet.isClosed
  have hV : e '' {z | ‖(z : ℂ)‖ < 1} = discExt e '' {z | ‖z‖ < 1} := by
    simpa using discExt_image e (A := univ)
  rw [hV] at hout
  have hrest : ∀ n x, x ∉ (P : Set S) →
      (HasBranches n (D'.support \ discExt e '' {z | ‖z‖ < 1}) x ↔
        HasBranches n (D.support \ discExt e '' {z | ‖z‖ < 1}) x) := by
    intro n x hx
    refine hasBranches_congr (hP.isOpen_compl.mem_nhds hx) fun y hy _ ↦ ?_
    constructor
    · intro h1
      have h2 : y ∈ D'.support \ (discExt e '' {z | ‖z‖ < 1} ∪ ↑P) :=
        ⟨h1.1, fun h ↦ h.elim h1.2 hy⟩
      rw [← hout] at h2
      exact ⟨h2.1, h1.2⟩
    · intro h1
      have h2 : y ∈ D.support \ (discExt e '' {z | ‖z‖ < 1} ∪ ↑P) :=
        ⟨h1.1, fun h ↦ h.elim h1.2 hy⟩
      rw [hout] at h2
      exact ⟨h2.1, h1.2⟩
  ext x
  by_cases hxP : x ∈ (P : Set S)
  · exact ⟨fun h ↦ absurd hxP (notMem_marks_of_mem_cross h),
      fun h ↦ absurd hxP (notMem_marks_of_mem_cross h.1)⟩
  by_cases hxV : x ∈ discExt e '' {z | ‖z‖ < 1}
  · obtain ⟨z, hz, rfl⟩ := hxV
    have hz : ‖z‖ < 1 := hz
    refine ⟨fun h ↦ absurd h (notMem_cross_of_smoothing hw hD' hz (notMem_empty _)), fun h ↦ ?_⟩
    exact absurd (by rw [eq_zero_of_mem_cross hD hz (notMem_empty _) h.1]; rfl) h.2
  have hx0 : x ∉ ({discExt e 0} : Set S) := by
    rintro rfl
    exact hxV (mem_image_of_mem (discExt e) (show (0 : ℂ) ∈ {z : ℂ | ‖z‖ < 1} by simp))
  rw [Set.mem_sdiff, and_iff_left hx0, mem_cross_iff_hasBranches D' hxP,
    mem_cross_iff_hasBranches D hxP]
  by_cases hrim : ∃ u ∈ crossDirections, discExt e u = x
  · obtain ⟨u, hu, rfl⟩ := hrim
    have hu1 := norm_crossDirection hu
    obtain ⟨σ, hσ, hσA⟩ := smoothingPicture_near hw hu
    have h1 := hasBranches_rim (n := 2) hD' (continuous_smoothingLeg u σ).continuousOn
      (by rw [smoothingLeg_zero, hu1]) (fun t ht ↦ norm_smoothingLeg_lt hu1 hσ ht)
      (by rw [smoothingLeg_zero]; exact hσA)
    rw [smoothingLeg_zero] at h1
    have h0 : u * ((1 - 0 / 2 : ℝ) : ℂ) = u := by simp
    have h2 := hasBranches_rim (n := 2) hD (ζ := fun t : ℝ ↦ u * ((1 - t / 2 : ℝ) : ℂ))
      (Continuous.continuousOn (by fun_prop)) (by rw [h0, hu1]) (fun t ht ↦ by
        rw [norm_mul, hu1, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
        linarith [ht.1]) (by rw [h0]; exact fun z hz hzu ↦ crossPicture_near hu hz hzu)
    beta_reduce at h2
    rw [h0] at h2
    rw [h1, h2, hrest _ _ hxP]
  · push Not at hrim
    have hnot : ∀ A : Set ℂ, (∀ z, ‖z‖ = 1 → z ∈ A → z ∈ crossDirections) →
        ∀ z, ‖z‖ ≤ 1 → z ∈ A → discExt e z ≠ x := by
      intro A hA z hz hzA hzx
      rcases hz.lt_or_eq with h1 | h1
      · exact hxV (hzx ▸ mem_image_of_mem (discExt e) (show z ∈ {z : ℂ | ‖z‖ < 1} from h1))
      · exact hrim z (hA z h1 hzA) hzx
    rw [hasBranches_outside hD' (isClosed_smoothingPicture w) (hnot _ fun z hz hzA ↦
      mem_crossDirections_of_smoothing hw hz hzA), hasBranches_outside hD isClosed_crossPicture
      (hnot _ fun z hz hzA ↦ ?_), hrest _ _ hxP]
    obtain ⟨u, hu, r, hr, rfl⟩ := mem_crossPicture_iff.1 hzA
    rw [norm_mul, norm_crossDirection hu, one_mul, Complex.norm_real, Real.norm_of_nonneg hr] at hz
    rw [hz, Complex.ofReal_one, mul_one]
    exact hu

end ComplementaryLemmas.CurveBranches
