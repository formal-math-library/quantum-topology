/-
A pair of pants with seams around both holes has no standard chart.
-/
import Canon.Lemmas.BordismPresentation.Markings.Components
import Canon.Lemmas.Surface.EncirclingSeams
import Mathlib.Topology.ExtendFrom

/-!
# Seams which are not standard

Suppose a pair of pants had a chart in which given seams are the seams around both holes and
another in which they are the standard ones.  The change of charts on the open triangle of the
standard seams extends to its corners and carries the standard seams onto those around both
holes, which is impossible in the standard pair of pants.

## Main results

* `BordismPresentation.Markings.IsStandardPants`
* `BordismPresentation.Markings.not_isStandardPants_of_encircling`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Surface Surface.Planar

noncomputable section

namespace BordismPresentation.Markings

/-- Values eventually lie in every open set around the fibre of their limit, over a compact set. -/
theorem eventually_mem_of_tendsto {α β γ : Type*} [TopologicalSpace β] [TopologicalSpace γ]
    [T2Space γ] {F : Filter α} {K O : Set β} (hK : IsCompact K) {f : β → γ}
    (hf : ContinuousOn f K) {h : α → β} {y : γ} (hh : Tendsto (f ∘ h) F (𝓝 y))
    (hmem : ∀ᶠ x in F, h x ∈ K) (hO : IsOpen O) (hy : ∀ w ∈ K, f w = y → w ∈ O) :
    ∀ᶠ x in F, h x ∈ O := by
  have hcl : IsClosed (f '' (K \ O)) :=
    ((hK.diff hO).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  have hny : y ∉ f '' (K \ O) := by
    rintro ⟨w, ⟨hw, hwO⟩, e⟩
    exact hwO (hy w hw e)
  filter_upwards [hmem, hh (hcl.isOpen_compl.mem_nhds hny)] with x hx hx'
  by_contra hxO
  exact hx' ⟨h x, ⟨hx, hxO⟩, rfl⟩

/-- The closed triangle of the standard seams. -/
def triangle : Set ℂ :=
  {z | z.im ≤ -1 / 2 ∧ 3 / 2 * |z.re| - 2 ≤ z.im}

/-- The triangle is convex. -/
theorem convex_triangle : Convex ℝ triangle := by
  intro z hz w hw a b ha hb hab
  simp only [triangle, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero] at hz hw ⊢
  have e : |a * z.re + b * w.re| ≤ a * |z.re| + b * |w.re| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  constructor <;> nlinarith [hz.1, hz.2, hw.1, hw.2, hab]

/-- The lowest points of the circles are the corners of the triangle. -/
theorem vertices_subset_triangle : vertices 2 pantsHoles ⊆ triangle := by
  intro v hv
  rw [PantsModel.vertices_eq] at hv
  rcases hv with rfl | rfl | rfl <;>
    simp [triangle, outerPoint, leftPoint, rightPoint] <;> norm_num

/-- The standard seams lie in the triangle. -/
theorem standardSeams_subset_triangle {s : Set ℂ} (hs : s ∈ standardSeams) : s ⊆ triangle := by
  have hv : ∀ {v}, v ∈ ({outerPoint, leftPoint, rightPoint} : Set ℂ) → v ∈ triangle :=
    fun h => vertices_subset_triangle (PantsModel.vertices_eq ▸ h)
  simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl <;>
    exact convex_triangle.segment_subset (hv (by simp)) (hv (by simp))

/-- Off the corners the triangle lies in the interior of the pair of pants. -/
theorem triangle_subset : triangle ⊆ openHoledDisc 2 pantsHoles ∪ vertices 2 pantsHoles := by
  intro z hz
  by_cases hv : z ∈ vertices 2 pantsHoles
  · exact Or.inr hv
  refine Or.inl ?_
  rw [PantsModel.vertices_eq] at hv
  simp only [mem_insert_iff, mem_singleton_iff, not_or, Complex.ext_iff, outerPoint, leftPoint,
    rightPoint] at hv
  simp at hv
  obtain ⟨h1, h2⟩ := hz
  have hpos := abs_nonneg z.re
  have hsq := sq_abs z.re
  refine sq_bounds ?_ ?_ ?_
  · rcases eq_or_lt_of_le (show (0 : ℝ) ≤ z.im + 2 by linarith) with h | h
    · exfalso
      have h0 : z.re = 0 := abs_eq_zero.1 (le_antisymm (by linarith) hpos)
      exact hv.1 h0 (by linarith)
    · nlinarith
  · rcases eq_or_lt_of_le h1 with h | h
    · have hne : z.re + 1 ≠ 0 := fun e => hv.2.1 (by linarith) (by rw [h]; norm_num)
      nlinarith [mul_self_pos.2 hne]
    · nlinarith [mul_self_nonneg (z.re + 1)]
  · rcases eq_or_lt_of_le h1 with h | h
    · have hne : z.re - 1 ≠ 0 := fun e => hv.2.2 (by linarith) (by rw [h]; norm_num)
      nlinarith [mul_self_pos.2 hne]
    · nlinarith [mul_self_nonneg (z.re - 1)]

/-- Different corners have distance at least one. -/
theorem one_le_dist_vertices {a b : ℂ} (ha : a ∈ vertices 2 pantsHoles)
    (hb : b ∈ vertices 2 pantsHoles) (h : dist a b < 1) : a = b := by
  have h2 : ‖a - b‖ ^ 2 < 1 := by
    rw [dist_eq_norm] at h
    nlinarith [norm_nonneg (a - b)]
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  rw [PantsModel.vertices_eq] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
      | rfl
      | (exfalso
         simp [outerPoint, leftPoint, rightPoint] at h2
         norm_num at h2)

/-- A retraction of the plane onto the triangle. -/
def retract (z : ℂ) : ℂ :=
  ⟨max (-1) (min 1 z.re), max (3 / 2 * |max (-1) (min 1 z.re)| - 2) (min (-1 / 2) z.im)⟩

/-- The retraction is continuous. -/
theorem continuous_retract : Continuous retract := by
  have e : retract = fun z : ℂ => ((max (-1) (min 1 z.re) : ℝ) : ℂ) +
      ((max (3 / 2 * |max (-1) (min 1 z.re)| - 2) (min (-1 / 2) z.im) : ℝ) : ℂ) * Complex.I := by
    funext z
    exact (Complex.re_add_im (retract z)).symm
  rw [e]
  fun_prop

/-- The retraction maps into the triangle. -/
theorem retract_mem (z : ℂ) : retract z ∈ triangle := by
  have h : |max (-1) (min 1 z.re)| ≤ 1 :=
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  exact ⟨max_le (by linarith) (min_le_left _ _), le_max_left _ _⟩

/-- The retraction fixes the triangle. -/
theorem retract_of_mem {z : ℂ} (hz : z ∈ triangle) : retract z = z := by
  obtain ⟨h1, h2⟩ := hz
  have h : |z.re| ≤ 1 := by linarith
  have e : max (-1) (min 1 z.re) = z.re := by
    rw [min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]
  apply Complex.ext
  · exact e
  · show max _ _ = z.im
    rw [e, min_eq_right h1, max_eq_right h2]

/-- Near a corner the rest of the triangle is connected. -/
theorem isPreconnected_triangle_near {v : ℂ} (hv : v ∈ vertices 2 pantsHoles) (ε : ℝ) :
    IsPreconnected ((triangle ∩ ball v ε) \ {v}) := by
  have key : ∀ s : Set ℂ, Convex ℝ s → (triangle ∩ ball v ε) \ {v} = triangle ∩ ball v ε ∩ s →
      IsPreconnected ((triangle ∩ ball v ε) \ {v}) := fun s hs e =>
    e ▸ ((convex_triangle.inter (convex_ball v ε)).inter hs).isPreconnected
  rw [PantsModel.vertices_eq] at hv
  rcases hv with rfl | rfl | rfl
  · refine key {z | -2 < z.im} (convex_halfSpace_im_gt _) (Set.ext fun z => ?_)
    refine ⟨fun ⟨hz, hne⟩ => ⟨hz, ?_⟩, fun ⟨hz, hlt⟩ => ⟨hz, fun e => ?_⟩⟩
    · by_contra hle
      simp only [mem_ofPred_eq, not_lt] at hle
      have := hz.1.2
      exact hne (Complex.ext (by
        simp [outerPoint]; exact abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)))
        (by simp [outerPoint]; linarith [abs_nonneg z.re]))
    · rw [mem_singleton_iff.1 e] at hlt
      simp [outerPoint] at hlt
  · refine key {z | -1 < z.re} (convex_halfSpace_re_gt _) (Set.ext fun z => ?_)
    refine ⟨fun ⟨hz, hne⟩ => ⟨hz, ?_⟩, fun ⟨hz, hlt⟩ => ⟨hz, fun e => ?_⟩⟩
    · by_contra hle
      simp only [mem_ofPred_eq, not_lt] at hle
      obtain ⟨a, b⟩ := hz.1
      have := neg_le_abs z.re
      exact hne (Complex.ext (by simp [leftPoint]; linarith) (by simp [leftPoint]; linarith))
    · rw [mem_singleton_iff.1 e] at hlt
      simp [leftPoint] at hlt
  · refine key {z | z.re < 1} (convex_halfSpace_re_lt _) (Set.ext fun z => ?_)
    refine ⟨fun ⟨hz, hne⟩ => ⟨hz, ?_⟩, fun ⟨hz, hlt⟩ => ⟨hz, fun e => ?_⟩⟩
    · by_contra hle
      simp only [mem_ofPred_eq, not_lt] at hle
      obtain ⟨a, b⟩ := hz.1
      have := le_abs_self z.re
      exact hne (Complex.ext (by simp [rightPoint]; linarith) (by simp [rightPoint]; linarith))
    · rw [mem_singleton_iff.1 e] at hlt
      simp [rightPoint] at hlt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X} {P : Set S}

/-- The pair of pants `P` of `M` has standard seams. -/
def IsStandardPants (M : Marking X) (P : Set S) : Prop :=
  ∃ φ, M.IsStandardChart φ ∧ φ '' openHoledDisc 2 pantsHoles = P

/-- The point of a circle over which a distinguished point lies is the lowest one. -/
theorem eq_vertex_of_mem {φ : ℂ → S}
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ) {w : ℂ}
    (hw : w ∈ holedDisc 2 pantsHoles) (hwi : w ∉ openHoledDisc 2 pantsHoles)
    (hv : φ w ∈ M.points ∪ X.markedPoints) : w ∈ vertices 2 pantsHoles := by
  obtain ⟨k, hk⟩ := PantsModel.pants.mem_sdiff_inner.1
    ⟨PantsModel.carrier_eq ▸ hw, PantsModel.inner_eq ▸ hwi⟩
  have hC := PantsModel.circles_eq.symm ▸ mem_range_self (f := fun k =>
    sphere (PantsModel.pants.centre k) (PantsModel.pants.radius k)) k
  obtain ⟨v, hvv, hvC⟩ : ∃ v ∈ vertices 2 pantsHoles,
      v ∈ sphere (PantsModel.pants.centre k) (PantsModel.pants.radius k) := by
    refine ⟨![outerPoint, leftPoint, rightPoint] k, ?_, ?_⟩
    · rw [PantsModel.vertices_eq]
      fin_cases k <;> simp
    · fin_cases k <;> simp [PantsModel.pants, outerPoint, leftPoint, rightPoint]
      rw [show (-1 - Complex.I / 2 + 1 : ℂ) = -(Complex.I / 2) by ring]
      simp
  obtain ⟨hinj, hc⟩ := hφ.2.2.2.2.1 _ hC
  suffices e : φ w = φ v from hinj hk hvC e ▸ hvv
  have hv' := hφ.2.2.2.2.2 hvv
  rcases hc with hc | ⟨y, hy, he⟩
  · have hres : ∀ p ∈ φ '' sphere (PantsModel.pants.centre k) (PantsModel.pants.radius k),
        p ∈ M.points ∪ X.markedPoints → p ∈ M.points := fun p hp h => h.resolve_right fun hm =>
      disjoint_left.1 (M.disjoint_boundary _ hc) hp (X.markedPoints_subset hm)
    obtain ⟨p, -, hu⟩ := M.existsUnique_point _ hc
    exact (hu _ ⟨hres _ (mem_image_of_mem φ hk) hv, mem_image_of_mem φ hk⟩).trans
      (hu _ ⟨hres _ (mem_image_of_mem φ hvC) hv', mem_image_of_mem φ hvC⟩).symm
  · have hres : ∀ p ∈ φ '' sphere (PantsModel.pants.centre k) (PantsModel.pants.radius k),
        p ∈ M.points ∪ X.markedPoints → p ∈ X.markedPoints :=
          fun p hp h => h.resolve_left fun hm => by
      obtain ⟨c, hc, hpc⟩ := M.points_subset hm
      exact disjoint_left.1 (M.disjoint_boundary c hc) hpc
        (connectedComponentIn_subset _ _ (he ▸ hp))
    obtain ⟨p, -, hu⟩ := X.existsUnique_markedPoint y hy
    exact (hu _ ⟨hres _ (mem_image_of_mem φ hk) hv, he ▸ mem_image_of_mem φ hk⟩).trans
      (hu _ ⟨hres _ (mem_image_of_mem φ hvC) hv', he ▸ mem_image_of_mem φ hvC⟩).symm

/-- A pair of pants whose seams are, in some chart, those around both holes has no standard
seams. -/
theorem not_isStandardPants_of_encircling {φ : ℂ → S}
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ)
    (hφP : φ '' openHoledDisc 2 pantsHoles = P)
    (hs : seamsIn M.seams P = (fun s => φ '' s) '' encirclingSeams) :
    ¬ IsStandardPants M P := by
  rintro ⟨ψ, ⟨hψ, hψs⟩, hψP⟩
  rw [hψP, hs] at hψs
  have := X.t2Space
  have hP : IsPants M P := hφP ▸ hφ.2.2.1
  set O := openHoledDisc 2 pantsHoles with hO
  set K := holedDisc 2 pantsHoles with hK
  set V := vertices 2 pantsHoles with hV
  have hKc : IsCompact K := (isCompact_closedBall 0 2).diff
    (isOpen_biUnion fun z _ => isOpen_ball)
  have hOK : O ⊆ K := openHoledDisc_subset 2 _
  have hVK : V ⊆ K := fun v hv => PantsModel.carrier_eq.subset (PantsModel.vertices_subset hv).1
  have hnotP : ∀ x ∈ M.points ∪ X.markedPoints, x ∉ P := fun x hx hxP =>
    notMem_region_of_mem_vertices M hx (subset_region hP hxP)
  have hout : ∀ w ∈ K, φ w ∈ P → w ∈ O := by
    intro w hw hwP
    by_contra hwO
    obtain ⟨k, hk⟩ := PantsModel.pants.mem_sdiff_inner.1
      ⟨PantsModel.carrier_eq.symm.subset hw, fun h' => hwO (PantsModel.inner_eq.subset h')⟩
    have hC := PantsModel.circles_eq.symm ▸ mem_range_self (f := fun k =>
      sphere (PantsModel.pants.centre k) (PantsModel.pants.radius k)) k
    rcases (hφ.2.2.2.2.1 _ hC).2 with hc | ⟨y, -, he⟩
    · exact (mem_region.1 (subset_region hP hwP)).2 _ hc (mem_image_of_mem φ hk)
    · exact (mem_region.1 (subset_region hP hwP)).1
        (connectedComponentIn_subset _ _ (he ▸ mem_image_of_mem φ hk))
  -- the change of charts on the open triangle
  let h : ℂ → ℂ := fun z => Function.invFunOn φ O (ψ z)
  have hh : ∀ z ∈ O, h z ∈ O ∧ φ (h z) = ψ z := fun z hz => by
    obtain ⟨w, hw, he⟩ := hφP.symm ▸ hψP ▸ mem_image_of_mem ψ hz
    exact ⟨Function.invFunOn_mem ⟨w, hw, he⟩, Function.invFunOn_eq ⟨w, hw, he⟩⟩
  set A := triangle ∩ O with hA
  have hlim : ∀ z ∈ triangle, Tendsto (φ ∘ h) (𝓝[A] z) (𝓝 (ψ z)) := by
    intro z hz
    have hzK : z ∈ K := (triangle_subset hz).elim (fun h => hOK h) fun h => hVK h
    refine ((hψ.1 z hzK).mono (show A ⊆ K from fun w hw => hOK hw.2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ((hh w hw.2).2).symm
  have hmemK : ∀ z, ∀ᶠ w in 𝓝[A] z, h w ∈ K := fun z =>
    eventually_nhdsWithin_of_forall fun w hw => hOK (hh w hw.2).1
  have hinterior : ∀ z ∈ A, Tendsto h (𝓝[A] z) (𝓝 (h z)) := by
    intro z hz
    refine tendsto_nhds.2 fun G hG hzG => ?_
    refine eventually_mem_of_tendsto hKc hφ.1 (hlim z hz.1) (hmemK z) hG fun w hw he => ?_
    have hwO := hout w hw (he ▸ hψP ▸ mem_image_of_mem ψ hz.2)
    exact (hφ.2.1 hwO (hh z hz.2).1 (he.trans (hh z hz.2).2.symm)) ▸ hzG
  have hsep : ∀ a ∈ V, ∀ b ∈ V, ∀ z, z ∈ ball a (1 / 2) → z ∈ ball b (1 / 2) → a = b := by
    intro a ha b hb z hza hzb
    have hd : dist a b < 1 := by
      have := dist_triangle_right a b z
      rw [mem_ball, dist_comm] at hza hzb
      linarith
    exact one_le_dist_vertices ha hb hd
  have hcorner : ∀ v ∈ V, ∃ w, Tendsto h (𝓝[A] v) (𝓝 w) := by
    intro v hv
    have hev := eventually_mem_of_tendsto hKc hφ.1 (hlim v (vertices_subset_triangle hv))
      (hmemK v) (O := ⋃ a ∈ V, ball a (1 / 2)) (isOpen_biUnion fun a _ => isOpen_ball)
      fun w hw he => by
        have hvV := hψ.2.2.2.2.2 hv
        refine mem_iUnion₂.2 ⟨w, eq_vertex_of_mem hφ hw (fun hwO => ?_) (he ▸ hvV),
          mem_ball_self (by norm_num)⟩
        exact hnotP _ hvV (he ▸ hφP ▸ mem_image_of_mem φ hwO)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    set C := (triangle ∩ ball v (min ε (1 / 2))) \ {v} with hC
    have hCA : C ⊆ A := by
      rintro z ⟨⟨hzT, hzb⟩, hzv⟩
      refine ⟨hzT, (triangle_subset hzT).resolve_right fun hzV => hzv ?_⟩
      exact hsep z hzV v hv z (mem_ball_self (by norm_num))
        (ball_subset_ball (min_le_right _ _) hzb)
    have hnhd : C ∈ 𝓝[A] v := by
      refine mem_of_superset (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds v (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)))))
        ?_
      rintro z ⟨hzA, hzb⟩
      exact ⟨⟨hzA.1, hzb⟩, fun e => hnotP _ (hψ.2.2.2.2.2 hv)
        (mem_singleton_iff.1 e ▸ hψP ▸ mem_image_of_mem ψ hzA.2)⟩
    rcases eq_empty_or_nonempty C with hCe | ⟨z₀, hz₀⟩
    · refine ⟨0, ?_⟩
      rw [show (𝓝[A] v) = ⊥ from empty_mem_iff_bot.1 (hCe ▸ hnhd)]
      exact tendsto_bot
    have hhC : ∀ z ∈ C, ∃ a ∈ V, h z ∈ ball a (1 / 2) := fun z hz => by
      simpa using hball z (ball_subset_ball (min_le_left _ _) hz.1.2) (hCA hz)
    obtain ⟨a₀, ha₀, hz₀a⟩ := hhC z₀ hz₀
    have himg : h '' C ⊆ ball a₀ (1 / 2) := by
      refine IsPreconnected.subset_left_of_subset_union
        (v := ⋃ a ∈ V \ {a₀}, ball a (1 / 2)) isOpen_ball
        (isOpen_biUnion fun a _ => isOpen_ball) ?_ ?_ ⟨_, mem_image_of_mem h hz₀, hz₀a⟩
        ((isPreconnected_triangle_near hv _).image h fun z hz =>
          (hinterior z (hCA hz)).mono_left (nhdsWithin_mono z hCA))
      · refine disjoint_left.2 fun z hz hz' => ?_
        obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hz'
        exact ha.2 (hsep a ha.1 a₀ ha₀ z hza hz)
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨a, ha, hza⟩ := hhC z hz
        by_cases e : a = a₀
        exacts [Or.inl (e ▸ hza), Or.inr (mem_iUnion₂.2 ⟨a, ⟨ha, e⟩, hza⟩)]
    refine ⟨a₀, tendsto_nhds.2 fun G hG haG => ?_⟩
    refine eventually_mem_of_tendsto (hKc.inter_right isClosed_closedBall)
      (hφ.1.mono inter_subset_left) (hlim v (vertices_subset_triangle hv))
      (K := K ∩ closedBall a₀ (1 / 2)) ?_ hG fun w hw he => ?_
    · filter_upwards [hmemK v, hnhd] with z hz hzC
      exact ⟨hz, ball_subset_closedBall (himg (mem_image_of_mem h hzC))⟩
    · have hvV := hψ.2.2.2.2.2 hv
      have hwV : w ∈ V := eq_vertex_of_mem hφ hw.1
        (fun hwO => hnotP _ hvV (he ▸ hφP ▸ mem_image_of_mem φ hwO)) (he ▸ hvV)
      have hd : dist w a₀ ≤ 1 / 2 := hw.2
      exact (one_le_dist_vertices hwV ha₀ (by linarith)) ▸ haG
  -- each corner is a limit of the open triangle, so the change of charts extends
  have hseg : ∀ s ∈ standardSeams, s ⊆ closure (s ∩ O) := fun s hs =>
    (isPantsSeams_subset isPantsSeams_standardSeams hs).2.1
  have htri : triangle ⊆ closure A := by
    intro z hz
    rcases triangle_subset hz with hzO | hzV
    · exact subset_closure ⟨hz, hzO⟩
    obtain ⟨s, hs, hzs⟩ : ∃ s ∈ standardSeams, z ∈ s := by
      rw [PantsModel.vertices_eq] at hzV
      rcases hzV with rfl | rfl | rfl
      exacts [⟨_, by simp [standardSeams], right_mem_segment ℝ leftPoint outerPoint⟩,
        ⟨_, by simp [standardSeams], left_mem_segment ℝ leftPoint outerPoint⟩,
        ⟨_, by simp [standardSeams], left_mem_segment ℝ rightPoint outerPoint⟩]
    exact closure_mono (inter_subset_inter_left O (standardSeams_subset_triangle hs))
      (hseg s hs hzs)
  have hextc : ContinuousOn (extendFrom A h) triangle :=
    continuousOn_extendFrom htri fun z hz => (triangle_subset hz).elim
      (fun hzO => ⟨h z, hinterior z ⟨hz, hzO⟩⟩) (hcorner z)
  set g := extendFrom A h with hg
  have hgA : ∀ z ∈ A, g z = h z := fun z hz => extendFrom_eq (subset_closure hz) (hinterior z hz)
  have hgK : ∀ z ∈ triangle, g z ∈ K := fun z hz => by
    have h1 := ((hextc z hz).mono (show A ⊆ triangle from fun w hw => hw.1)).mem_closure_image
      (htri hz)
    refine hKc.isClosed.closure_subset_iff.2 ?_ h1
    rintro _ ⟨w, hw, rfl⟩
    exact hgA w hw ▸ hOK (hh w hw.2).1
  have hfix : ∀ z ∈ triangle, φ (g z) = ψ z := fun z hz => by
    have hbot : (𝓝[A] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (htri hz)
    have h1 : Tendsto (φ ∘ g) (𝓝[A] z) (𝓝 (φ (g z))) :=
      ((hφ.1.comp hextc hgK) z hz).mono fun w hw => hw.1
    refine tendsto_nhds_unique h1 ((hlim z hz).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [Function.comp_apply, Function.comp_apply, hgA w hw]
  -- images of the seams
  have himage : ∀ s ∈ standardSeams, ∀ s' ∈ encirclingSeams, φ '' s' = ψ '' s → g '' s = s' := by
    intro s hs s' hs' e
    obtain ⟨hs'sub, hs'cl, -⟩ := isPantsSeams_subset isPantsSeams_encirclingSeams hs'
    have hst := standardSeams_subset_triangle hs
    have hopen : g '' (s ∩ O) = s' ∩ O := by
      ext w
      constructor
      · rintro ⟨z, ⟨hzs, hzO⟩, rfl⟩
        rw [hgA z ⟨hst hzs, hzO⟩]
        obtain ⟨w, hw, hwe⟩ := e.symm ▸ mem_image_of_mem ψ hzs
        have hwO : w ∈ O := hout w ((hs'sub hw).elim (fun h => hOK h) fun h => hVK h)
          (hwe ▸ hψP ▸ mem_image_of_mem ψ hzO)
        rw [hφ.2.1 (hh z hzO).1 hwO ((hh z hzO).2.trans hwe.symm)]
        exact ⟨hw, hwO⟩
      · rintro ⟨hws, hwO⟩
        obtain ⟨z, hz, hze⟩ := e ▸ mem_image_of_mem φ hws
        have hzO : z ∈ O := (triangle_subset (hst hz)).resolve_right fun hzV =>
          hnotP _ (hψ.2.2.2.2.2 hzV) (hze ▸ hφP ▸ mem_image_of_mem φ hwO)
        refine ⟨z, ⟨hz, hzO⟩, ?_⟩
        rw [hgA z ⟨hst hz, hzO⟩]
        exact hφ.2.1 (hh z hzO).1 hwO ((hh z hzO).2.trans hze)
    have hsc : IsCompact s := by
      simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl <;>
        (rw [segment_eq_image_lineMap]
         exact isCompact_Icc.image AffineMap.lineMap_continuous)
    have hs'c : IsCompact s' := by
      obtain ⟨a, b, c, ⟨α, hα, rfl, -⟩, ⟨β, hβ, rfl, -⟩, ⟨γ, hγ, rfl, -⟩, -, -, -, he⟩ :=
        isPantsSeams_encirclingSeams
      rw [he] at hs'
      rcases hs' with rfl | rfl | rfl
      exacts [isCompact_range hα.continuous, isCompact_range hβ.continuous,
        isCompact_range hγ.continuous]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine hs'c.isClosed.closure_subset_iff.2 ?_
        (((hextc z (hst hz)).mono (inter_subset_left.trans hst)).mem_closure_image (hseg s hs hz))
      exact hopen.subset.trans inter_subset_left
    · refine hs'cl.trans ((hsc.image_of_continuousOn (hextc.mono hst)).isClosed.closure_subset_iff.2
        ?_)
      exact hopen ▸ image_mono inter_subset_left
  have hgV : ∀ v ∈ V, g v ∈ V := fun v hv => by
    refine eq_vertex_of_mem hφ (hgK v (vertices_subset_triangle hv)) (fun hO' => ?_) ?_
    · exact hnotP _ (hψ.2.2.2.2.2 hv)
        (hfix v (vertices_subset_triangle hv) ▸ hφP ▸ mem_image_of_mem φ hO')
    · exact (hfix v (vertices_subset_triangle hv)).symm ▸ hψ.2.2.2.2.2 hv
  -- each standard seam has two different corners, and so does its image
  have hdist : ∀ a b : ℂ, IsPantsArc (segment ℝ a b) a b → segment ℝ a b ∈ standardSeams →
      g a ≠ g b := by
    intro a b harc hs e
    obtain ⟨s', hs', hse⟩ := hψs.symm ▸ mem_image_of_mem (fun s => ψ '' s) hs
    have him := himage _ hs s' hs' hse
    obtain ⟨p, q, hpV, hqV, hne, hp, hq⟩ :
        ∃ p q, p ∈ V ∧ q ∈ V ∧ p ≠ q ∧ p ∈ s' ∧ q ∈ s' := by
      have hv : leftPoint ∈ V ∧ rightPoint ∈ V ∧ outerPoint ∈ V := by
        simp [hV, PantsModel.vertices_eq]
      have hd : leftPoint ≠ rightPoint ∧ leftPoint ≠ outerPoint ∧ rightPoint ≠ outerPoint := by
        simp [leftPoint, rightPoint, outerPoint, Complex.ext_iff]
        norm_num
      obtain ⟨A', B', C', ⟨α, -, rfl, a0, a1, -⟩, ⟨β, -, rfl, b0, b1, -⟩, ⟨γ, -, rfl, c0, c1, -⟩,
        -, -, -, he⟩ := isPantsSeams_encirclingSeams
      rw [he] at hs'
      rcases hs' with rfl | rfl | rfl
      exacts [⟨_, _, hv.1, hv.2.1, hd.1, ⟨0, a0⟩, ⟨1, a1⟩⟩,
        ⟨_, _, hv.1, hv.2.2, hd.2.1, ⟨0, b0⟩, ⟨1, b1⟩⟩,
        ⟨_, _, hv.2.1, hv.2.2, hd.2.2, ⟨0, c0⟩, ⟨1, c1⟩⟩]
    have hcases : ∀ r ∈ s', r ∈ V → r = g a := by
      intro r hr hrV
      obtain ⟨z, hz, rfl⟩ := him.symm ▸ hr
      rcases triangle_subset (standardSeams_subset_triangle hs hz) with hzO | hzV
      · exfalso
        rw [hgA z ⟨standardSeams_subset_triangle hs hz, hzO⟩] at hrV
        exact hnotP _ (hφ.2.2.2.2.2 hrV) (hφP ▸ mem_image_of_mem φ (hh z hzO).1)
      · rcases (isPantsArc_ends harc).1 hz with hzO | hz'
        · exact absurd (hψP ▸ mem_image_of_mem ψ hzO) (hnotP _ (hψ.2.2.2.2.2 hzV))
        · rcases hz' with rfl | rfl
          exacts [rfl, e.symm]
    exact hne ((hcases p hp hpV).trans (hcases q hq hqV).symm)
  refine PantsModel.image_standardSeams_ne_encirclingSeams (χ := PantsModel.lift ∘ g ∘ retract)
    ?_ ?_ ?_ ?_
  · refine PantsModel.continuousOn_lift.comp ((hextc.comp continuous_retract.continuousOn
      fun z _ => retract_mem z)) fun z _ => ?_
    exact PantsModel.carrier_eq ▸ hgK _ (retract_mem z)
  · intro v hv w hw e
    simp only [Function.comp_apply, retract_of_mem (vertices_subset_triangle hv),
      retract_of_mem (vertices_subset_triangle hw)] at e
    have e' : g v = g w := PantsModel.injOn_lift
      (PantsModel.carrier_eq ▸ hgK v (vertices_subset_triangle hv))
      (PantsModel.carrier_eq ▸ hgK w (vertices_subset_triangle hw)) e
    have d1 := hdist leftPoint rightPoint isPantsArc_leftRight
      (by simp [standardSeams])
    have d2 := hdist leftPoint outerPoint isPantsArc_leftOuter
      (by simp [standardSeams])
    have d3 := hdist rightPoint outerPoint isPantsArc_rightOuter
      (by simp [standardSeams])
    rw [PantsModel.vertices_eq] at hv hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      first | rfl | exact absurd e' (by first | exact d1 | exact d2 | exact d3
                                              | exact d1.symm | exact d2.symm | exact d3.symm)
  · intro v hv
    show PantsModel.lift (g (retract v)) ∈ Subtype.val ⁻¹' _
    rw [retract_of_mem (vertices_subset_triangle hv), mem_preimage,
      PantsModel.val_lift (PantsModel.carrier_eq ▸ hgK v (vertices_subset_triangle hv))]
    exact hgV v hv
  · have hcomp : ∀ s ∈ standardSeams, (PantsModel.lift ∘ g ∘ retract) '' s =
        PantsModel.lift '' (g '' s) := fun s hs => by
      rw [image_comp PantsModel.lift, image_comp g]
      congr 2
      exact (image_congr fun z hz => retract_of_mem (standardSeams_subset_triangle hs hz)).trans
        (image_id' s)
    ext L
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨s', hs', he⟩ := hψs.symm ▸ mem_image_of_mem (fun s => ψ '' s) hs
      exact ⟨s', hs', by dsimp only; rw [hcomp s hs, himage s hs s' hs' he]⟩
    · rintro ⟨s', hs', rfl⟩
      obtain ⟨s, hs, he⟩ := hψs ▸ mem_image_of_mem (fun s => φ '' s) hs'
      exact ⟨s, hs, by dsimp only; rw [hcomp s hs, himage s hs s' hs' he.symm]⟩

end BordismPresentation.Markings
