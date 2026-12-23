/-
A compact one-manifold with boundary has an even number of boundary points.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic

/-!
# The number of ends of a compact one-manifold

Let `N` be a compact Hausdorff space with charts in the closed half line; no differentiability and
no orientation is assumed.  Finitely many points `P`, the boundary points among them, cut `N` into
open arcs, each of which has two end points in `P`; an interior point of `P` is an end point of
two arcs and a boundary point of one.  Counting the pairs of an arc and an end point twice shows
that there is an even number of boundary points.

## Main results

* `FloerAnalysis.OneManifold.finite_boundary`: there are finitely many boundary points.
* `FloerAnalysis.OneManifold.even_ncard_boundary`: their number is even.
* `FloerAnalysis.OneManifold.natCast_card_eq_zero_of_boundary_equiv`: a type in bijection with
  the boundary has zero elements modulo two.
-/

open Set Filter Topology
open scoped Manifold

noncomputable section

namespace FloerAnalysis.OneManifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 1) N]

/-- The point of the half line with coordinate `t`; negative numbers give the end point. -/
def halfLinePoint (t : ℝ) : EuclideanHalfSpace 1 :=
  ⟨EuclideanSpace.single 0 (max t 0), by simp⟩

/-- The coordinate of a point in the chart at `x`, as a real number. -/
def coord (x y : N) : ℝ :=
  (chartAt (EuclideanHalfSpace 1) x y).1 0

/-- The point with coordinate `t` in the chart at `x`. -/
def param (x : N) (t : ℝ) : N :=
  (chartAt (EuclideanHalfSpace 1) x).symm (halfLinePoint t)

/-- The coordinates of the points in the domain of the chart at `x`. -/
def coordRange (x : N) : Set ℝ :=
  {t | 0 ≤ t ∧ halfLinePoint t ∈ (chartAt (EuclideanHalfSpace 1) x).target}

theorem continuous_halfLinePoint : Continuous halfLinePoint :=
  ((PiLp.continuous_toLp 2 fun _ : Fin 1 => ℝ).comp
    (continuous_pi fun i => by
      simpa [Subsingleton.elim i 0] using
        (continuous_id.max continuous_const : Continuous fun t : ℝ => max t 0))).subtype_mk _

theorem halfLinePoint_apply {t : ℝ} (ht : 0 ≤ t) : (halfLinePoint t).1 0 = t := by
  simp [halfLinePoint, ht]

theorem halfLinePoint_coord (p : EuclideanHalfSpace 1) : halfLinePoint (p.1 0) = p := by
  apply Subtype.ext
  ext i
  rw [Subsingleton.elim i 0, halfLinePoint_apply p.2]

theorem coord_nonneg (x y : N) : 0 ≤ coord x y :=
  (chartAt (EuclideanHalfSpace 1) x y).2

theorem param_coord {x y : N} (hy : y ∈ (chartAt (EuclideanHalfSpace 1) x).source) :
    param x (coord x y) = y := by
  rw [param, coord, halfLinePoint_coord, OpenPartialHomeomorph.left_inv _ hy]

theorem coord_mem_coordRange {x y : N} (hy : y ∈ (chartAt (EuclideanHalfSpace 1) x).source) :
    coord x y ∈ coordRange x :=
  ⟨coord_nonneg x y, by
    rw [coord, halfLinePoint_coord]
    exact OpenPartialHomeomorph.map_source _ hy⟩

theorem param_mem_source {x : N} {t : ℝ} (ht : t ∈ coordRange x) :
    param x t ∈ (chartAt (EuclideanHalfSpace 1) x).source :=
  OpenPartialHomeomorph.map_target _ ht.2

theorem coord_param {x : N} {t : ℝ} (ht : t ∈ coordRange x) : coord x (param x t) = t := by
  rw [coord, param, OpenPartialHomeomorph.right_inv _ ht.2, halfLinePoint_apply ht.1]

theorem continuousOn_coord (x : N) :
    ContinuousOn (coord x) (chartAt (EuclideanHalfSpace 1) x).source :=
  (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val).continuousOn.comp
    (chartAt (EuclideanHalfSpace 1) x).continuousOn (mapsTo_univ _ _))

theorem continuousOn_param (x : N) : ContinuousOn (param x) (coordRange x) :=
  (chartAt (EuclideanHalfSpace 1) x).continuousOn_symm.comp
    continuous_halfLinePoint.continuousOn fun _ ht => ht.2

theorem injOn_coord (x : N) : InjOn (coord x) (chartAt (EuclideanHalfSpace 1) x).source :=
  fun y hy z hz h => by rw [← param_coord hy, ← param_coord hz, h]

theorem injOn_param (x : N) : InjOn (param x) (coordRange x) :=
  fun s hs t ht h => by rw [← coord_param hs, ← coord_param ht, h]

/-- The points of the chart domain with coordinate in an open set form an open set. -/
theorem isOpen_chart_inter (x : N) {O : Set ℝ} (hO : IsOpen O) :
    IsOpen ((chartAt (EuclideanHalfSpace 1) x).source ∩ coord x ⁻¹' O) :=
  (continuousOn_coord x).isOpen_inter_preimage
    (chartAt (EuclideanHalfSpace 1) x).open_source hO

/-- The points of the chart domain with coordinate in `I`, a subset of the range of the
coordinate, are the image of `I`. -/
theorem chart_inter_eq_image {x : N} {I : Set ℝ} (hI : I ⊆ coordRange x) :
    (chartAt (EuclideanHalfSpace 1) x).source ∩ coord x ⁻¹' I = param x '' I := by
  refine subset_antisymm (fun y hy => ⟨coord x y, hy.2, param_coord hy.1⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨param_mem_source (hI ht), by rwa [mem_preimage, coord_param (hI ht)]⟩

/-- Near each of its values the coordinate takes all non-negative values. -/
theorem exists_coordRange_ball {x y : N}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 1) x).source) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → |t - coord x y| < δ → t ∈ coordRange x := by
  have hO : IsOpen {t : ℝ | halfLinePoint t ∈ (chartAt (EuclideanHalfSpace 1) x).target} :=
    (chartAt (EuclideanHalfSpace 1) x).open_target.preimage continuous_halfLinePoint
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 hO _ (coord_mem_coordRange hy).2
  exact ⟨δ, hδ, fun t ht htδ => ⟨ht, h (by rwa [Metric.mem_ball, Real.dist_eq])⟩⟩

/-- Every point has a coordinate interval which is a neighbourhood of it. -/
theorem exists_interval_nhds (x : N) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ coordRange x ∧ param x '' Icc a b ∈ 𝓝 x := by
  obtain ⟨δ, hδ, h⟩ := exists_coordRange_ball (mem_chart_source (EuclideanHalfSpace 1) x)
  have h0 := coord_nonneg x x
  have hsub : Icc (max (coord x x - δ / 2) 0) (coord x x + δ / 2) ⊆ coordRange x := fun t ht => by
    refine h t ((le_max_right _ _).trans ht.1) (abs_sub_lt_iff.2 ⟨?_, ?_⟩)
    · linarith [ht.2]
    · linarith [le_max_left (coord x x - δ / 2) 0, ht.1]
  refine ⟨_, _, max_lt (by linarith) (by linarith), hsub, ?_⟩
  refine mem_of_superset ((isOpen_chart_inter x isOpen_Ioo).mem_nhds
    ⟨mem_chart_source _ x, show coord x x ∈ Ioo (coord x x - δ / 2) (coord x x + δ / 2) from
      ⟨by linarith, by linarith⟩⟩) ?_
  rw [← chart_inter_eq_image hsub]
  exact fun y hy => ⟨hy.1, max_le hy.2.1.le (coord_nonneg x y), hy.2.2.le⟩

/-- At a point with positive coordinate an injective continuous real function on a neighbourhood
has no extremum. -/
theorem coord_eq_zero_of_extremum {x z : N}
    (hz : z ∈ (chartAt (EuclideanHalfSpace 1) x).source) {U : Set N} (hU : U ∈ 𝓝 z) {f : N → ℝ}
    (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hext : (∀ y ∈ U, f z ≤ f y) ∨ ∀ y ∈ U, f y ≤ f z) : coord x z = 0 := by
  by_contra hne
  have hpos : 0 < coord x z := lt_of_le_of_ne (coord_nonneg x z) (Ne.symm hne)
  obtain ⟨δ, hδ, h⟩ := exists_coordRange_ball hz
  have hev : ∀ᶠ t in 𝓝 (coord x z), t ∈ coordRange x := by
    filter_upwards [eventually_gt_nhds hpos, Metric.ball_mem_nhds _ hδ] with t ht htb
    exact h t ht.le (by rwa [← Real.dist_eq])
  have hcont : ContinuousAt (param x) (coord x z) :=
    (continuousOn_param x).continuousAt hev
  have hU' : ∀ᶠ t in 𝓝 (coord x z), param x t ∈ U :=
    hcont.preimage_mem_nhds (by rwa [param_coord hz])
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hev.and hU')
  rw [Real.closedBall_eq_Icc] at hball
  have hsub : Icc (coord x z - r) (coord x z + r) ⊆ coordRange x := fun t ht => (hball ht).1
  have hmaps : MapsTo (param x) (Icc (coord x z - r) (coord x z + r)) U :=
    fun t ht => (hball ht).2
  have hmem₁ : coord x z - r ∈ Icc (coord x z - r) (coord x z + r) := ⟨le_rfl, by linarith⟩
  have hmem₂ : coord x z + r ∈ Icc (coord x z - r) (coord x z + r) := ⟨by linarith, le_rfl⟩
  have hmem₀ : coord x z ∈ Icc (coord x z - r) (coord x z + r) := ⟨by linarith, by linarith⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (a := coord x z - r) (b := coord x z + r)
      (by linarith) (hf.comp ((continuousOn_param x).mono hsub) hmaps)
      (hinj.comp ((injOn_param x).mono hsub) hmaps) with hm | hm
  · have h₁ := hm hmem₁ hmem₀ (by linarith)
    have h₂ := hm hmem₀ hmem₂ (by linarith)
    simp only [Function.comp_apply, param_coord hz] at h₁ h₂
    rcases hext with hh | hh
    · linarith [hh _ (hmaps hmem₁)]
    · linarith [hh _ (hmaps hmem₂)]
  · have h₁ := hm hmem₁ hmem₀ (by linarith)
    have h₂ := hm hmem₀ hmem₂ (by linarith)
    simp only [Function.comp_apply, param_coord hz] at h₁ h₂
    rcases hext with hh | hh
    · linarith [hh _ (hmaps hmem₂)]
    · linarith [hh _ (hmaps hmem₁)]

/-- A point of coordinate zero in its own chart has coordinate zero in every chart. -/
theorem coord_eq_zero_of_coord_self {x z : N}
    (hz : z ∈ (chartAt (EuclideanHalfSpace 1) x).source) (h : coord z z = 0) : coord x z = 0 :=
  coord_eq_zero_of_extremum hz
    ((chartAt (EuclideanHalfSpace 1) z).open_source.mem_nhds (mem_chart_source _ z))
    (continuousOn_coord z) (injOn_coord z) (Or.inl fun y _ => h.le.trans (coord_nonneg z y))

/-- The boundary points are the points of coordinate zero. -/
theorem isBoundaryPoint_iff_coord {z : N} : (𝓡∂ 1).IsBoundaryPoint z ↔ coord z z = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace,
    mem_ofPred]
  exact eq_comm

variable [T2Space N] {P : Set N}

/-- An interval of a chart whose interior avoids `P` and whose ends lie in `P` is a component of
the complement of `P`, and its ends are the points of `P` in its closure. -/
theorem arc_component {x : N} {c e : ℝ} (hce : c < e) (hsub : Icc c e ⊆ coordRange x)
    (hc : param x c ∈ P) (he : param x e ∈ P) (hmid : ∀ t ∈ Ioo c e, param x t ∉ P) :
    (∀ y ∈ param x '' Ioo c e, connectedComponentIn Pᶜ y = param x '' Ioo c e) ∧
      closure (param x '' Ioo c e) = param x '' Icc c e ∧
      closure (param x '' Ioo c e) ∩ P = {param x c, param x e} := by
  have hcont : ContinuousOn (param x) (Icc c e) := (continuousOn_param x).mono hsub
  have hcl : closure (param x '' Ioo c e) = param x '' Icc c e := by
    refine subset_antisymm
      ((isCompact_Icc.image_of_continuousOn hcont).isClosed.closure_subset_iff.2
      (image_mono Ioo_subset_Icc_self)) ?_
    have h := ContinuousOn.image_closure (f := param x) (s := Ioo c e)
      (by rwa [closure_Ioo hce.ne])
    rwa [closure_Ioo hce.ne] at h
  have hend : closure (param x '' Ioo c e) ∩ P = {param x c, param x e} := by
    rw [hcl]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨t, ht, rfl⟩, htP⟩
      rcases eq_or_lt_of_le ht.1 with rfl | h₁
      · exact Or.inl rfl
      rcases eq_or_lt_of_le ht.2 with rfl | h₂
      · exact Or.inr rfl
      exact absurd htP (hmid t ⟨h₁, h₂⟩)
    · rintro _ (rfl | rfl)
      · exact ⟨mem_image_of_mem _ (left_mem_Icc.2 hce.le), hc⟩
      · exact ⟨mem_image_of_mem _ (right_mem_Icc.2 hce.le), he⟩
  refine ⟨fun y hy => ?_, hcl, hend⟩
  have hI : Ioo c e ⊆ coordRange x := Ioo_subset_Icc_self.trans hsub
  have hopen : IsOpen (param x '' Ioo c e) := by
    rw [← chart_inter_eq_image hI]
    exact isOpen_chart_inter x isOpen_Ioo
  have havoid : param x '' Ioo c e ⊆ Pᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hmid t ht
  refine subset_antisymm ?_ ((isPreconnected_Ioo.image _ ((continuousOn_param x).mono hI)
    ).subset_connectedComponentIn hy havoid)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen
    isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_)
    ⟨y, mem_connectedComponentIn (havoid hy), hy⟩
  have hzP : z ∈ Pᶜ := connectedComponentIn_subset _ _ hz
  by_cases hzc : z ∈ closure (param x '' Ioo c e)
  · rw [hcl] at hzc
    obtain ⟨t, ht, rfl⟩ := hzc
    exact Or.inl (mem_image_of_mem _ ⟨lt_of_le_of_ne ht.1 (by rintro rfl; exact hzP hc),
      lt_of_le_of_ne ht.2 (by rintro rfl; exact hzP he)⟩)
  · exact Or.inr hzc

variable [CompactSpace N]

omit [T2Space N] in
variable (N) in
/-- Finitely many points, all boundary points among them, such that every other point lies
strictly inside an interval of a chart with ends among these points. -/
theorem exists_cut_points : ∃ P : Set N, P.Finite ∧ (∀ z, coord z z = 0 → z ∈ P) ∧
    ∀ y ∉ P, ∃ x a b, Icc a b ⊆ coordRange x ∧ param x a ∈ P ∧ param x b ∈ P ∧
      y ∈ param x '' Ioo a b := by
  choose a b hab hsub hnhds using fun x : N => exists_interval_nhds x
  obtain ⟨s, -, hcover⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => param x '' Icc (a x) (b x)) fun x _ => hnhds x
  refine ⟨⋃ x ∈ s, {param x (a x), param x (b x)},
    s.finite_toSet.biUnion fun x _ => toFinite _, fun z hz => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, t, ht, rfl⟩ := mem_iUnion₂.1 (hcover (mem_univ z))
    have h0 := coord_eq_zero_of_coord_self (param_mem_source (hsub x ht)) hz
    rw [coord_param (hsub x ht)] at h0
    have ha : a x = t := le_antisymm ht.1 (h0 ▸ (hsub x ⟨le_rfl, (hab x).le⟩).1)
    exact mem_iUnion₂.2 ⟨x, hx, Or.inl (by rw [ha])⟩
  · obtain ⟨x, hx, t, ht, rfl⟩ := mem_iUnion₂.1 (hcover (mem_univ y))
    refine ⟨x, a x, b x, hsub x, mem_iUnion₂.2 ⟨x, hx, Or.inl rfl⟩,
      mem_iUnion₂.2 ⟨x, hx, Or.inr rfl⟩, mem_image_of_mem _ ⟨?_, ?_⟩⟩
    · exact lt_of_le_of_ne ht.1 (by rintro rfl; exact hy (mem_iUnion₂.2 ⟨x, hx, Or.inl rfl⟩))
    · exact lt_of_le_of_ne ht.2 (by rintro rfl; exact hy (mem_iUnion₂.2 ⟨x, hx, Or.inr rfl⟩))

omit [CompactSpace N] in
/-- Every component of the complement of the cut points is an arc with two ends among them. -/
theorem exists_arc (hP : P.Finite) (hcut : ∀ y ∉ P, ∃ x a b, Icc a b ⊆ coordRange x ∧
      param x a ∈ P ∧ param x b ∈ P ∧ y ∈ param x '' Ioo a b) {y : N} (hy : y ∉ P) :
    ∃ x c e, c < e ∧ Icc c e ⊆ coordRange x ∧
      closure (connectedComponentIn Pᶜ y) = param x '' Icc c e ∧
      closure (connectedComponentIn Pᶜ y) ∩ P = {param x c, param x e} := by
  obtain ⟨x, a, b, hsub, ha, hb, t, ht, rfl⟩ := hcut y hy
  set Q : Set ℝ := {s ∈ Icc a b | param x s ∈ P}
  have hQ : Q.Finite := (hP.image (coord x)).subset fun s hs =>
    ⟨_, hs.2, coord_param (hsub hs.1)⟩
  obtain ⟨c, ⟨⟨hcI, hcP⟩, hct⟩, hcmax⟩ := (hQ.inter_of_left (Iio t)).exists_maximalFor id _
    ⟨a, ⟨left_mem_Icc.2 (ht.1.trans ht.2).le, ha⟩, ht.1⟩
  obtain ⟨e, ⟨⟨heI, heP⟩, het⟩, hemin⟩ := (hQ.inter_of_left (Ioi t)).exists_minimalFor id _
    ⟨b, ⟨right_mem_Icc.2 (ht.1.trans ht.2).le, hb⟩, ht.2⟩
  simp only [mem_Iio] at hct
  simp only [mem_Ioi] at het
  have hce : Icc c e ⊆ Icc a b := Icc_subset_Icc hcI.1 heI.2
  have hmid : ∀ s ∈ Ioo c e, param x s ∉ P := by
    intro s hs hsP
    have hsQ : s ∈ Q := ⟨hce (Ioo_subset_Icc_self hs), hsP⟩
    rcases lt_trichotomy s t with h | rfl | h
    · exact hs.1.not_ge (hcmax ⟨hsQ, h⟩ hs.1.le)
    · exact hy hsP
    · exact hs.2.not_ge (hemin ⟨hsQ, h⟩ hs.2.le)
  obtain ⟨hcomp, hcl, hend⟩ := arc_component (hct.trans het) (hce.trans hsub) hcP heP hmid
  rw [hcomp (param x t) ⟨t, ⟨hct, het⟩, rfl⟩]
  exact ⟨x, c, e, hct.trans het, hce.trans hsub, hcl, hend⟩

/-- The set of the arcs at the point `p`: the components of the complement of `P` whose closures
contain `p`. -/
def arcsAt (P : Set N) (p : N) : Set (Set N) :=
  {C | p ∈ closure C ∧ ∃ y ∉ P, connectedComponentIn Pᶜ y = C}

omit [CompactSpace N] in
/-- An interior cut point is an end of two arcs and a boundary point of one. -/
theorem ncard_arcsAt (hP : P.Finite) (hcut : ∀ y ∉ P, ∃ x a b, Icc a b ⊆ coordRange x ∧
      param x a ∈ P ∧ param x b ∈ P ∧ y ∈ param x '' Ioo a b) {p : N} (hp : p ∈ P) :
    (coord p p = 0 → (arcsAt P p).ncard = 1) ∧ (coord p p ≠ 0 → (arcsAt P p).ncard = 2) := by
  have hps := mem_chart_source (EuclideanHalfSpace 1) p
  set t₀ := coord p p with ht₀
  have h0 : 0 ≤ t₀ := coord_nonneg p p
  -- a neighbourhood without further cut points
  obtain ⟨δ, hδ, hball⟩ := exists_coordRange_ball hps
  have hev : ∀ᶠ t in 𝓝[Ici 0] t₀, t ∈ coordRange p := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ)] with t h h'
    exact hball t h (by rwa [← Real.dist_eq])
  have hcont : Tendsto (param p) (𝓝[Ici 0] t₀) (𝓝 p) := by
    have h := continuousOn_param p t₀ (coord_mem_coordRange hps)
    rw [ContinuousWithinAt, param_coord hps] at h
    exact h.mono_left (le_inf inf_le_left (le_principal_iff.2 hev))
  have havoid : ∀ᶠ t in 𝓝[Ici 0] t₀, param p t ∉ P \ {p} :=
    hcont.eventually (((hP.sdiff (t := {p})).isClosed.isOpen_compl).mem_nhds
      (show p ∈ (P \ {p})ᶜ from fun h => h.2 rfl))
  obtain ⟨r, hr, hgood⟩ := Metric.mem_nhdsWithin_iff.1 (hev.and havoid)
  have hrange : ∀ {t}, 0 ≤ t → t₀ - r < t → t < t₀ + r → t ∈ coordRange p := fun h h' h'' =>
    (hgood ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith, h⟩).1
  have hfree : ∀ {t}, 0 ≤ t → t₀ - r < t → t < t₀ + r → t ≠ t₀ → param p t ∉ P :=
    fun {t} h h' h'' hne hP' => (hgood ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith, h⟩).2
      ⟨hP', fun he => hne (by
        rw [← coord_param (hrange h h' h''), mem_singleton_iff.1 he])⟩
  -- the arc through a punctured half neighbourhood
  have hside : ∀ {u v t : ℝ}, 0 ≤ u → t₀ - r ≤ u → v ≤ t₀ + r → t₀ ∉ Ioo u v → t ∈ Ioo u v →
      param p '' Ioo u v ⊆ connectedComponentIn Pᶜ (param p t) := by
    intro u v t hu hu' hv hnot ht
    have hI : Ioo u v ⊆ coordRange p := fun s hs =>
      hrange (hu.trans hs.1.le) (hu'.trans_lt hs.1) (hs.2.trans_le hv)
    refine (isPreconnected_Ioo.image _ ((continuousOn_param p).mono hI)
      ).subset_connectedComponentIn (mem_image_of_mem _ ht) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hfree (hu.trans hs.1.le) (hu'.trans_lt hs.1) (hs.2.trans_le hv) fun h => hnot (h ▸ hs)
  have hnhd : (chartAt (EuclideanHalfSpace 1) p).source ∩ coord p ⁻¹' Ioo (t₀ - r) (t₀ + r) ∈ 𝓝 p :=
    (isOpen_chart_inter p isOpen_Ioo).mem_nhds ⟨hps, ⟨by linarith, by linarith⟩⟩
  have hR : t₀ + r / 2 ∈ Ioo t₀ (t₀ + r) := ⟨by linarith, by linarith⟩
  have hRsub := hside h0 (by linarith) le_rfl (fun h => h.1.false) hR
  have hRend : p ∈ closure (param p '' Ioo t₀ (t₀ + r)) := by
    have hsub : Icc t₀ (t₀ + r / 2) ⊆ coordRange p := fun s hs =>
      hrange (h0.trans hs.1) (by linarith [hs.1]) (by linarith [hs.2])
    have h := ContinuousOn.image_closure (f := param p) (s := Ioo t₀ (t₀ + r / 2))
      (by rw [closure_Ioo (by linarith)]; exact (continuousOn_param p).mono hsub)
    rw [closure_Ioo (by linarith)] at h
    exact closure_mono (image_mono (Ioo_subset_Ioo_right (by linarith)))
      (h ⟨t₀, left_mem_Icc.2 (by linarith), param_coord hps⟩)
  have hRmem : connectedComponentIn Pᶜ (param p (t₀ + r / 2)) ∈ arcsAt P p :=
    ⟨closure_mono hRsub hRend,
      _, hfree (by linarith) (by linarith) (by linarith) (by linarith), rfl⟩
  -- every arc at `p` meets the punctured neighbourhood
  have hall : ∀ C ∈ arcsAt P p, ∃ t, 0 ≤ t ∧ t₀ - r < t ∧ t < t₀ + r ∧ t ≠ t₀ ∧
      C = connectedComponentIn Pᶜ (param p t) := by
    rintro C ⟨hpC, y, -, rfl⟩
    obtain ⟨z, ⟨hzs, hzI⟩, hzC⟩ := mem_closure_iff_nhds.1 hpC _ hnhd
    refine ⟨coord p z, coord_nonneg p z, hzI.1, hzI.2, fun h => ?_, ?_⟩
    · exact connectedComponentIn_subset _ _ hzC (injOn_coord p hzs hps h ▸ hp)
    · rw [param_coord hzs]
      exact connectedComponentIn_eq hzC
  refine ⟨fun hb => ?_, fun hi => ?_⟩
  · refine ncard_eq_one.2 ⟨_, subset_antisymm (fun C hC => ?_) (singleton_subset_iff.2 hRmem)⟩
    obtain ⟨t, ht0, -, ht, hne, rfl⟩ := hall C hC
    have hlt : t₀ < t := lt_of_le_of_ne (hb.le.trans ht0) hne.symm
    exact connectedComponentIn_eq (hRsub ⟨t, ⟨hlt, ht⟩, rfl⟩) |>.symm
  · have hpos : 0 < t₀ := lt_of_le_of_ne h0 (Ne.symm hi)
    set u := max (t₀ - r) 0
    have hu : u < t₀ := max_lt (by linarith) hpos
    have hL : (u + t₀) / 2 ∈ Ioo u t₀ := ⟨by linarith, by linarith⟩
    have hLsub := hside (le_max_right _ _) (le_max_left _ _) (by linarith) (fun h => h.2.false) hL
    have hLend : p ∈ closure (param p '' Ioo u t₀) := by
      have hsub : Icc ((u + t₀) / 2) t₀ ⊆ coordRange p := fun s hs =>
        hrange (by linarith [le_max_right (t₀ - r) 0, hs.1])
          (by linarith [le_max_left (t₀ - r) 0, hs.1]) (by linarith [hs.2])
      have h := ContinuousOn.image_closure (f := param p) (s := Ioo ((u + t₀) / 2) t₀)
        (by rw [closure_Ioo (by linarith)]; exact (continuousOn_param p).mono hsub)
      rw [closure_Ioo (by linarith)] at h
      exact closure_mono (image_mono (Ioo_subset_Ioo_left (by linarith)))
        (h ⟨t₀, right_mem_Icc.2 (by linarith), param_coord hps⟩)
    have hLmem : connectedComponentIn Pᶜ (param p ((u + t₀) / 2)) ∈ arcsAt P p :=
      ⟨closure_mono hLsub hLend, _, hfree (by linarith [le_max_right (t₀ - r) 0])
        (by linarith [le_max_left (t₀ - r) 0]) (by linarith) (by linarith), rfl⟩
    refine ncard_eq_two.2 ⟨_, _, fun heq => ?_, subset_antisymm (fun C hC => ?_)
      (Set.insert_subset hLmem (singleton_subset_iff.2 hRmem))⟩
    · -- an arc cannot return to its own end
      set C := connectedComponentIn Pᶜ (param p ((u + t₀) / 2)) with hC
      obtain ⟨x, c, e, hce, hsub, hcl, hend⟩ := exists_arc hP hcut (y := param p ((u + t₀) / 2))
        (hfree (by linarith [le_max_right (t₀ - r) 0]) (by linarith [le_max_left (t₀ - r) 0])
          (by linarith) (by linarith))
      have hU : (chartAt (EuclideanHalfSpace 1) p).source ∩ coord p ⁻¹' Ioo u (t₀ + r) ⊆
          param x '' Icc c e := by
        rintro z ⟨hzs, hz₁, hz₂⟩
        rw [← hcl]
        rcases lt_trichotomy (coord p z) t₀ with h | h | h
        · exact subset_closure (hLsub ⟨_, ⟨hz₁, h⟩, param_coord hzs⟩)
        · rw [injOn_coord p hzs hps h]
          exact closure_mono hLsub hLend
        · refine subset_closure (show z ∈ C from ?_)
          rw [heq]
          exact hRsub ⟨_, ⟨h, hz₂⟩, param_coord hzs⟩
      have himg : param x '' Icc c e ⊆ (chartAt (EuclideanHalfSpace 1) x).source :=
        image_subset_iff.2 fun t ht => param_mem_source (hsub ht)
      have hval : ∀ z ∈ param x '' Icc c e, coord x z ∈ Icc c e := by
        rintro _ ⟨t, ht, rfl⟩
        rwa [coord_param (hsub ht)]
      have hpend : p ∈ ({param x c, param x e} : Set N) :=
        hend ▸ ⟨closure_mono hLsub hLend, hp⟩
      refine hi (coord_eq_zero_of_extremum hps ((isOpen_chart_inter p isOpen_Ioo).mem_nhds
        ⟨hps, hu, by linarith⟩) ((continuousOn_coord x).mono (hU.trans himg))
        ((injOn_coord x).mono (hU.trans himg)) ?_)
      rcases hpend with rfl | rfl
      · exact Or.inl fun z hz =>
          (coord_param (hsub (left_mem_Icc.2 hce.le))).trans_le (hval z (hU hz)).1
      · exact Or.inr fun z hz =>
          (hval z (hU hz)).2.trans_eq (coord_param (hsub (right_mem_Icc.2 hce.le))).symm
    · obtain ⟨t, ht0, ht', ht, hne, rfl⟩ := hall C hC
      rcases lt_or_gt_of_ne hne with h | h
      · rcases eq_or_lt_of_le (max_le ht'.le ht0 : u ≤ t) with h' | h'
        · -- `t = u` forces `t = 0`, an end of the half line
          have hsub : Icc u ((u + t₀) / 2) ⊆ coordRange p := fun s hs =>
            hrange (h'.symm ▸ ht0 |>.trans hs.1) (by linarith [hs.1]) (by linarith [hs.2])
          have hpre : param p '' Icc u ((u + t₀) / 2) ⊆ Pᶜ := by
            rintro _ ⟨s, hs, rfl⟩
            exact hfree (by linarith [hs.1, le_max_right (t₀ - r) 0])
              (by linarith [hs.1]) (by linarith [hs.2]) (by linarith [hs.2])
          exact Or.inl ((connectedComponentIn_eq ((isPreconnected_Icc.image _
            ((continuousOn_param p).mono hsub)).subset_connectedComponentIn
              ⟨(u + t₀) / 2, right_mem_Icc.2 hL.1.le, rfl⟩ hpre
              ⟨t, ⟨h'.le, by linarith⟩, rfl⟩)).symm)
        · exact Or.inl (connectedComponentIn_eq (hLsub ⟨t, ⟨h', h⟩, rfl⟩)).symm
      · exact Or.inr (connectedComponentIn_eq (hRsub ⟨t, ⟨h, ht⟩, rfl⟩)).symm

omit [T2Space N] in
variable (N) in
/-- A compact one-manifold has finitely many boundary points. -/
theorem finite_boundary : ((𝓡∂ 1).boundary N).Finite := by
  obtain ⟨P, hP, hb, -⟩ := exists_cut_points N
  exact hP.subset fun z hz => hb z (isBoundaryPoint_iff_coord.1 hz)

variable (N) in
/-- A compact one-manifold has an even number of boundary points. -/
theorem even_ncard_boundary : Even ((𝓡∂ 1).boundary N).ncard := by
  classical
  obtain ⟨P, hP, hb, hcut⟩ := exists_cut_points N
  have hfin : ∀ p ∈ P, (arcsAt P p).Finite := fun p hp => finite_of_ncard_ne_zero (by
    by_cases h : coord p p = 0
    · simp [(ncard_arcsAt hP hcut hp).1 h]
    · simp [(ncard_arcsAt hP hcut hp).2 h])
  set 𝒞 : Set (Set N) := (fun y => connectedComponentIn Pᶜ y) '' Pᶜ
  have hends : ∀ C ∈ 𝒞, (closure C ∩ P).ncard = 2 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, c, e, hce, hsub, -, hend⟩ := exists_arc hP hcut hy
    rw [hend, ncard_pair fun h => hce.ne
      (injOn_param x (hsub (left_mem_Icc.2 hce.le)) (hsub (right_mem_Icc.2 hce.le)) h)]
  have h𝒞 : 𝒞.Finite := (hP.biUnion hfin).subset fun C hC => by
    obtain ⟨p, hpC, hpP⟩ := nonempty_of_ncard_ne_zero (by rw [hends C hC]; simp)
    obtain ⟨y, hy, rfl⟩ := hC
    exact mem_iUnion₂.2 ⟨p, hpP, hpC, y, hy, rfl⟩
  have hcount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := hP.toFinset) (t := h𝒞.toFinset) fun p C => p ∈ closure C
  have hC : ∀ C ∈ h𝒞.toFinset,
      (hP.toFinset.bipartiteBelow (fun p C => p ∈ closure C) C).card = 2 := fun C hC => by
    rw [← hends C (h𝒞.mem_toFinset.1 hC), ← ncard_coe_finset]
    congr 1
    ext p
    simp [Finset.bipartiteBelow, and_comm]
  have hpt : ∀ p ∈ hP.toFinset,
      (h𝒞.toFinset.bipartiteAbove (fun p C => p ∈ closure C) p).card +
        (if coord p p = 0 then 1 else 0) = 2 := fun p hp => by
    have hset : (h𝒞.toFinset.bipartiteAbove (fun p C => p ∈ closure C) p).card =
        (arcsAt P p).ncard := by
      rw [← ncard_coe_finset]
      congr 1
      ext C
      simp [Finset.bipartiteAbove, arcsAt, 𝒞, and_comm]
    by_cases h : coord p p = 0
    · simp [hset, (ncard_arcsAt hP hcut (hP.mem_toFinset.1 hp)).1 h, h]
    · simp [hset, (ncard_arcsAt hP hcut (hP.mem_toFinset.1 hp)).2 h, h]
  have hsum := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, hcount, Finset.sum_congr rfl hC, Finset.sum_boole] at hsum
  have hB : ((𝓡∂ 1).boundary N).ncard = (hP.toFinset.filter fun p => coord p p = 0).card := by
    rw [← ncard_coe_finset]
    congr 1
    ext z
    simp only [Finset.coe_filter, Finite.mem_toFinset, mem_ofPred]
    exact ⟨fun h => ⟨hb z (isBoundaryPoint_iff_coord.1 h), isBoundaryPoint_iff_coord.1 h⟩,
      fun h => isBoundaryPoint_iff_coord.2 h.2⟩
  simp only [Finset.sum_const, smul_eq_mul, Nat.cast_id] at hsum
  exact hB ▸ ⟨hP.toFinset.card - h𝒞.toFinset.card, by omega⟩

/-- A type in bijection with the boundary of a compact one-manifold is finite and has zero
elements modulo two. -/
theorem natCast_card_eq_zero_of_boundary_equiv {α : Type*} (e : ↥((𝓡∂ 1).boundary N) ≃ α) :
    Finite α ∧ (Nat.card α : ZMod 2) = 0 := by
  have := (finite_boundary N).to_subtype
  refine ⟨Finite.of_equiv _ e, ?_⟩
  rw [← Nat.card_congr e, Nat.card_coe_set_eq]
  exact ZMod.natCast_eq_zero_iff_even.2 (even_ncard_boundary N)

end FloerAnalysis.OneManifold
