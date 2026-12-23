/-
Matched collars of the exteriors of two bottom-top tangles of the same type.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Presentation.StandardArcs
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleExterior
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Matched collars

The boundary of the exterior of a bottom-top tangle is parametrised by the part of the boundary of
the cube outside the feet and by the sides of the tubes, and which parameters give one point does
not depend on the tangle.  So, given collars of the exteriors of two tangles of one type, the
unions of tubes and collars are homeomorphic compatibly with the parametrisations.

## Main definitions

* `FiniteTypeFoundations.standardTangle`: the standard arcs in the cube as a bottom-top tangle.
* `FiniteTypeFoundations.BottomTopTangle.RimCollar`: a collar of the exterior over the parameters.
* `FiniteTypeFoundations.BottomTopTangle.RimCollar.near`: the tubes with the collar below a height.

## Main results

* `FiniteTypeFoundations.BottomTopTangle.nonempty_rimCollar`.
* `FiniteTypeFoundations.BottomTopTangle.RimCollar.exists_match`.
-/

open Set Topology TopManifold Metric
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

theorem exists_homeomorph_of_surjective {K Y Z : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z] {u : K → Y} {v : K → Z}
    (hu : Continuous u) (hv : Continuous v) (hus : Function.Surjective u)
    (hvs : Function.Surjective v) (h : ∀ x y, u x = u y ↔ v x = v y) :
    ∃ e : Y ≃ₜ Z, ∀ x, e (u x) = v x := by
  have : CompactSpace Y := hus.compactSpace hu
  choose s hs using hus
  have hvsu : ∀ x, v (s (u x)) = v x := fun x => (h _ _).1 (hs _)
  have hc : Continuous (v ∘ s) := by
    refine ((hu.isClosedMap.isQuotientMap hu fun y => ⟨s y, hs y⟩).continuous_iff).2 ?_
    rw [show (v ∘ s) ∘ u = v from funext hvsu]
    exact hv
  have hb : Function.Bijective (v ∘ s) := by
    refine ⟨fun y y' e => ?_, fun z => ?_⟩
    · rw [← hs y, ← hs y', (h _ _).2 e]
    · obtain ⟨x, rfl⟩ := hvs z
      exact ⟨u x, hvsu x⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb) hc, hvsu⟩

theorem standardArc_mem_standardCube (a : ArcIndex g f) (p : TubeDomain) :
    standardArc a ((p.1 : ℝ), (p.2 : ℂ)) ∈ standardCube := by
  have hw := mem_closedBall_zero_iff.1 p.2.2
  rcases eq_or_ne (p.1 : ℝ) 0 with h | h
  · rw [h, standardArc_zero hw]
    exact (mem_modelSurface_zero.1 (endPoint a false p.2).2).1
  rcases eq_or_ne (p.1 : ℝ) 1 with h' | h'
  · rw [h', standardArc_one hw]
    exact (mem_modelSurface_zero.1 (endPoint a true p.2).2).1
  obtain ⟨h0, h1, h2⟩ := standardArc_mem_openCube (a := a)
    ⟨p.1.2.1.lt_of_ne h.symm, p.1.2.2.lt_of_ne h'⟩ hw
  exact ⟨h0.le, h1.le, h2.le⟩

/-- The tube around a standard arc in the cube. -/
def standardArcTube (a : ArcIndex g f) : C(TubeDomain, standardCube) :=
  ⟨fun p => ⟨_, standardArc_mem_standardCube a p⟩,
    ((contDiff_standardArc a).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

/-- The standard arcs in the cube, as a bottom-top tangle. -/
def standardTangle (g f : ℕ) : BottomTopTangle g f where
  toCobordism := cubeCobordism
  tube := standardArcTube
  isEmbedding_tube := by
    have : T2Space cubeCobordism.carrier := cubeCobordism.isTopologicalManifold.t2Space
    refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact continuous_prod_of_discrete_left.2 fun a => (standardArcTube a).continuous
    · rintro ⟨a, t, w⟩ ⟨b, s, v⟩ e
      have hI : ∀ u : I, (u : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) := fun u =>
        ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
      have h := injOn_standardArc (g := g) (f := f) (x₁ := (a, (t : ℝ), (w : ℂ)))
        (x₂ := (b, (s : ℝ), (v : ℂ))) ⟨hI t, mem_closedBall_zero_iff.1 w.2⟩
        ⟨hI s, mem_closedBall_zero_iff.1 v.2⟩ (congrArg Subtype.val e)
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, ht, hw⟩ := h
      exact Prod.ext rfl (Prod.ext (Subtype.ext ht) (Subtype.ext hw))
  tube_zero a w := Subtype.ext (standardArc_zero (mem_closedBall_zero_iff.1 w.2))
  tube_one a w := Subtype.ext (standardArc_one (mem_closedBall_zero_iff.1 w.2))
  tube_notMem a t w h0 h1 h := by
    refine (mem_boundary_standardCube _).1 h ?_
    exact standardArc_mem_openCube (a := a)
      ⟨t.2.1.lt_of_ne fun e => h0 (Subtype.ext e.symm),
        t.2.2.lt_of_ne fun e => h1 (Subtype.ext e)⟩ (mem_closedBall_zero_iff.1 w.2)

namespace BottomTopTangle

/-- The open feet of the components on the boundary of the cube. -/
def openFeet (g f : ℕ) : Set (modelSurface 0 0) :=
  ⋃ (a : ArcIndex g f) (e : Bool), endPoint a e '' ball 0 1

/-- The parameters of the boundary of the exterior. -/
abbrev RimParam (g f : ℕ) : Type :=
  ↥(openFeet g f)ᶜ ⊕ ArcIndex g f × I × Circle

/-- A point of a tube as a parameter. -/
def tubeParam (p : I × closedBall (0 : ℂ) 1) : TubeDomain :=
  (p.1, ⟨p.2, closedBall_subset_closedBall one_le_two p.2.2⟩)

/-- A point of the side of a tube as a parameter. -/
def sideTubePoint (p : I × Circle) : TubeDomain :=
  TubeDomain.of p.1 p.2 (by rw [Circle.norm_coe]; norm_num)

theorem continuous_tubeParam : Continuous tubeParam := by
  unfold tubeParam; fun_prop

theorem continuous_sideTubePoint : Continuous sideTubePoint := by
  unfold sideTubePoint TubeDomain.of; fun_prop

variable (T : BottomTopTangle g f)

theorem param_mem_exterior_iff (q : modelSurface 0 0) :
    T.param q ∈ T.exterior ↔ q ∉ openFeet g f := by
  refine ⟨fun h hq => ?_, fun hq h => ?_⟩
  · obtain ⟨a, e, w, hw, rfl⟩ := mem_iUnion₂.1 hq
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    refine h (mem_iUnion.2 ⟨a, ((if e then 1 else 0 : I), ⟨w, ?_⟩), hw', ?_⟩)
    · rw [mem_closedBall_zero_iff]; linarith
    · cases e
      exacts [T.tube_zero _ _, T.tube_one _ _]
  · obtain ⟨a, ⟨t, w⟩, hw, e⟩ := mem_iUnion.1 h
    refine hq (mem_iUnion₂.2 ?_)
    have hb : t = 0 ∨ t = 1 := by
      by_contra hne
      rw [not_or] at hne
      exact T.tube_notMem a t w hne.1 hne.2 (e ▸ T.range_param.subset ⟨q, rfl⟩)
    rcases hb with rfl | rfl
    · exact ⟨a, false, w, mem_ball_zero_iff.2 hw,
        T.isEmbedding_param.injective ((T.tube_zero a w).symm.trans e)⟩
    · exact ⟨a, true, w, mem_ball_zero_iff.2 hw,
        T.isEmbedding_param.injective ((T.tube_one a w).symm.trans e)⟩

instance compactSpace_rimParam : CompactSpace (RimParam g f) := by
  let T := standardTangle g f
  have h : (openFeet g f)ᶜ = T.param ⁻¹' T.exterior :=
    Set.ext fun q => (T.param_mem_exterior_iff q).symm
  have := T.isTopologicalManifold.t2Space
  have := T.compactSpace
  have : CompactSpace (modelSurface 0 0) := by
    have hr : IsCompact (range T.param) := by
      rw [T.range_param]
      exact (isClosed_boundary_of_forall_exists_chart fun x =>
        T.isTopologicalManifold.exists_halfSpace_chart x).isCompact
    exact ⟨T.isEmbedding_param.isInducing.isCompact_iff.2 (by rw [image_univ]; exact hr)⟩
  have : CompactSpace ↥(openFeet g f)ᶜ :=
    isCompact_iff_compactSpace.1 (h ▸ (T.isClosed_exterior.preimage T.param.continuous).isCompact)
  infer_instance

/-- The parametrisation of the boundary of the exterior. -/
def rim : C(RimParam g f, T.carrier) :=
  ⟨Sum.elim (fun q => T.param q.1) fun p => T.tube p.1 (sideTubePoint p.2),
    Continuous.sumElim (T.param.continuous.comp continuous_subtype_val)
      (continuous_prod_of_discrete_left.2 fun a =>
        (T.tube a).continuous.comp continuous_sideTubePoint)⟩

theorem rim_mem_exterior (x : RimParam g f) : T.rim x ∈ T.exterior := by
  rcases x with q | ⟨a, p⟩
  · exact (T.param_mem_exterior_iff _).2 q.2
  · exact (T.tube_mem_exterior_iff _ _).2 (Circle.norm_coe _).ge

theorem rim_mem_boundary (x : RimParam g f) :
    (⟨T.rim x, T.rim_mem_exterior x⟩ : T.exterior) ∈ boundary 3 T.exterior := by
  rw [T.boundary_exterior]
  rcases x with q | ⟨a, p⟩
  · exact Or.inl (T.range_param.subset ⟨_, rfl⟩)
  · exact Or.inr (mem_iUnion.2 ⟨a, _, Circle.norm_coe _, rfl⟩)

theorem mem_range_rim {y : T.carrier} (hy : y ∈ T.exterior)
    (h : (⟨y, hy⟩ : T.exterior) ∈ boundary 3 T.exterior) : y ∈ range T.rim := by
  rw [T.boundary_exterior] at h
  rcases h with h | h
  · obtain ⟨q, rfl⟩ := T.range_param.symm.subset h
    exact ⟨Sum.inl ⟨q, (T.param_mem_exterior_iff q).1 hy⟩, rfl⟩
  · obtain ⟨a, ⟨t, w⟩, hw, e⟩ := mem_iUnion.1 h
    exact ⟨Sum.inr (a, t, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩), e⟩

theorem param_eq_tube {q : modelSurface 0 0} {a : ArcIndex g f} {p : TubeDomain}
    (h : T.param q = T.tube a p) (T' : BottomTopTangle g f) : T'.param q = T'.tube a p := by
  obtain ⟨t, w⟩ := p
  have hb : t = 0 ∨ t = 1 := by
    by_contra hne
    rw [not_or] at hne
    exact T.tube_notMem a t w hne.1 hne.2 (h ▸ T.range_param.subset ⟨q, rfl⟩)
  rcases hb with rfl | rfl
  · rw [T'.tube_zero, T.isEmbedding_param.injective (h.trans (T.tube_zero a w))]
  · rw [T'.tube_one, T.isEmbedding_param.injective (h.trans (T.tube_one a w))]

/-- Which parameters give one point does not depend on the tangle. -/
theorem rim_eq_rim {x y : RimParam g f} (h : T.rim x = T.rim y) (T' : BottomTopTangle g f) :
    T'.rim x = T'.rim y := by
  rcases x with q | ⟨a, p⟩ <;> rcases y with q' | ⟨b, p'⟩
  · exact congrArg T'.param (T.isEmbedding_param.injective h)
  · exact T.param_eq_tube h T'
  · exact (T.param_eq_tube h.symm T').symm
  · exact congrArg (fun r : ArcIndex g f × TubeDomain => T'.tube r.1 r.2)
      (T.isEmbedding_tube.injective (a₁ := (a, sideTubePoint p)) (a₂ := (b, sideTubePoint p')) h)

/-- A collar of the exterior over the parameters of its boundary. -/
structure RimCollar where
  /-- The collar. -/
  map : C(RimParam g f × I, T.carrier)
  /-- It lies in the exterior. -/
  mem_exterior : ∀ q, map q ∈ T.exterior
  /-- It starts with the boundary. -/
  map_zero : ∀ x, map (x, 0) = T.rim x
  /-- Its fibres are those of the parametrisation. -/
  map_eq_iff : ∀ x y s t, map (x, s) = map (y, t) ↔ T.rim x = T.rim y ∧ s = t
  /-- Below height one it is open together with the tubes. -/
  isOpen_below : IsOpen (T.exteriorᶜ ∪ map '' {q | (q.2 : ℝ) < 1})

/-- **The exterior has a collar.** -/
theorem nonempty_rimCollar : Nonempty T.RimCollar := by
  have := T.compactSpace
  obtain ⟨k, hk, hk0, -, hko⟩ := exists_boundaryCollar T.isTopologicalManifold_exterior
  let r : C(RimParam g f × I, boundary 3 T.exterior × I) :=
    ⟨fun q => (⟨⟨T.rim q.1, T.rim_mem_exterior q.1⟩, T.rim_mem_boundary q.1⟩, q.2),
      (((T.rim.continuous.comp continuous_fst).subtype_mk _).subtype_mk _).prodMk continuous_snd⟩
  refine ⟨⟨⟨fun q => k (r q), continuous_subtype_val.comp (k.continuous.comp r.continuous)⟩,
    fun q => (k (r q)).2, fun x => congrArg Subtype.val (hk0 _), fun x y s t => ?_, ?_⟩⟩
  · show (k (r (x, s)) : T.carrier) = k (r (y, t)) ↔ _
    rw [Subtype.val_injective.eq_iff, hk.injective.eq_iff]
    simp [r, Subtype.ext_iff]
  · obtain ⟨O, hO, hOk⟩ := isOpen_induced_iff.1 hko
    have himg : (fun q : RimParam g f × I => (k (r q) : T.carrier)) '' {q | (q.2 : ℝ) < 1} =
        O ∩ T.exterior := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨hOk.superset ⟨r q, hq, rfl⟩, (k (r q)).2⟩
      · rintro ⟨hyO, hyE⟩
        obtain ⟨⟨⟨z, hz⟩, s⟩, hs, e⟩ := hOk.subset (show (⟨y, hyE⟩ : T.exterior) ∈ _ from hyO)
        obtain ⟨x, hx⟩ := T.mem_range_rim z.2 hz
        refine ⟨(x, s), hs, (congrArg (fun p => (k (p, s) : T.carrier)) ?_).trans
          (congrArg Subtype.val e)⟩
        exact Subtype.ext (Subtype.ext hx)
    change IsOpen (T.exteriorᶜ ∪ (fun q : RimParam g f × I => (k (r q) : T.carrier)) '' _)
    rw [himg, union_inter_distrib_left, compl_union_self, inter_univ]
    exact T.isClosed_exterior.isOpen_compl.union hO

/-- The parameters of the tubes with the collar. -/
abbrev NearParam (g f : ℕ) : Type :=
  ArcIndex g f × (I × closedBall (0 : ℂ) 1) ⊕ RimParam g f × I

/-- The height of a parameter. -/
def height : NearParam g f → ℝ :=
  Sum.elim (fun _ => 0) fun q => q.2

namespace RimCollar

variable {T} (c : T.RimCollar)

/-- The tubes with the collar. -/
def chart : C(NearParam g f, T.carrier) :=
  ⟨Sum.elim (fun p => T.tube p.1 (tubeParam p.2)) c.map,
    Continuous.sumElim (continuous_prod_of_discrete_left.2 fun a =>
      (T.tube a).continuous.comp continuous_tubeParam) c.map.continuous⟩

/-- The tubes with the collar below a height. -/
def near (r : ℝ) : Set T.carrier :=
  c.chart '' {x | height x < r}

theorem map_inr_zero (a : ArcIndex g f) (p : I × closedBall (0 : ℂ) 1)
    (hp : ‖(p.2 : ℂ)‖ = 1) :
    c.chart (Sum.inl (a, p)) =
      c.chart (Sum.inr (Sum.inr (a, p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 hp⟩), 0)) :=
  (c.map_zero (Sum.inr (a, p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 hp⟩))).symm

/-- A point of a tube in the collar is on the side. -/
theorem norm_eq_of_tube_eq_map {a : ArcIndex g f} {p : I × closedBall (0 : ℂ) 1}
    {q : RimParam g f × I} (h : c.chart (Sum.inl (a, p)) = c.map q) : ‖(p.2 : ℂ)‖ = 1 :=
  le_antisymm (mem_closedBall_zero_iff.1 p.2.2)
    ((T.tube_mem_exterior_iff a (tubeParam p)).1
      (show c.chart (Sum.inl (a, p)) ∈ T.exterior from h ▸ c.mem_exterior q))

variable {T' : BottomTopTangle g f} (c' : T'.RimCollar)

/-- Which parameters give one point does not depend on the tangle or on the collar. -/
theorem chart_eq_chart {x y : NearParam g f} (h : c.chart x = c.chart y) :
    c'.chart x = c'.chart y := by
  have key : ∀ (u v : RimParam g f) (s t : I), c.map (u, s) = c.map (v, t) →
      c'.map (u, s) = c'.map (v, t) := fun u v s t e => by
    obtain ⟨e1, rfl⟩ := (c.map_eq_iff _ _ _ _).1 e
    exact (c'.map_eq_iff _ _ _ _).2 ⟨T.rim_eq_rim e1 T', rfl⟩
  rcases x with ⟨a, p⟩ | ⟨u, s⟩ <;> rcases y with ⟨b, p'⟩ | ⟨v, t⟩
  · have e := T.isEmbedding_tube.injective (a₁ := (a, tubeParam p)) (a₂ := (b, tubeParam p')) h
    exact congrArg (fun r : ArcIndex g f × TubeDomain => T'.tube r.1 r.2) e
  · have hp := c.norm_eq_of_tube_eq_map h
    rw [c'.map_inr_zero a p hp]
    rw [c.map_inr_zero a p hp] at h
    exact key _ _ _ _ h
  · have hp := c.norm_eq_of_tube_eq_map h.symm
    rw [c'.map_inr_zero b p' hp]
    rw [c.map_inr_zero b p' hp] at h
    exact key _ _ _ _ h
  · exact key _ _ _ _ h

theorem exteriorCompl_subset_near {r : ℝ} (hr : 0 < r) : T.exteriorᶜ ⊆ c.near r := by
  intro y hy
  obtain ⟨a, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion.1 (not_not.1 hy)
  exact ⟨Sum.inl (a, t, ⟨w, mem_closedBall_zero_iff.2 (le_of_lt hw)⟩), hr, rfl⟩

/-- Heights below one: the tubes and the collar. -/
theorem near_eq {r : ℝ} (hr : 0 < r) :
    c.near r = T.exteriorᶜ ∪ c.map '' {q | (q.2 : ℝ) < r} := by
  refine Subset.antisymm ?_ (union_subset (c.exteriorCompl_subset_near hr) ?_)
  · rintro _ ⟨⟨a, p⟩ | q, hx, rfl⟩
    · by_cases hp : ‖(p.2 : ℂ)‖ = 1
      · exact Or.inr ⟨_, show ((0 : I) : ℝ) < r from hr, (c.map_inr_zero a p hp).symm⟩
      · exact Or.inl fun h => hp (le_antisymm (mem_closedBall_zero_iff.1 p.2.2)
          ((T.tube_mem_exterior_iff a (tubeParam p)).1 h))
    · exact Or.inr ⟨q, hx, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨Sum.inr q, hq, rfl⟩

/-- **The tubes with the collar below a height form an open set.** -/
theorem isOpen_near {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : IsOpen (c.near r) := by
  have := T.isTopologicalManifold.t2Space
  have hA : IsClosed (c.map '' {q | r ≤ (q.2 : ℝ)}) :=
    ((isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_snd)).isCompact.image c.map.continuous).isClosed
  have e : c.near r = (T.exteriorᶜ ∪ c.map '' {q | (q.2 : ℝ) < 1}) \
      c.map '' {q | r ≤ (q.2 : ℝ)} := by
    rw [c.near_eq hr]
    refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
    · rcases hy with hy | ⟨⟨x, s⟩, hs, rfl⟩
      · exact ⟨Or.inl hy, fun ⟨q, _, e⟩ => hy (e ▸ c.mem_exterior q)⟩
      · refine ⟨Or.inr ⟨_, lt_of_lt_of_le hs hr1, rfl⟩, fun ⟨⟨z, t⟩, ht, e⟩ => ?_⟩
        obtain ⟨-, rfl⟩ := (c.map_eq_iff _ _ _ _).1 e
        exact absurd (show (t : ℝ) < r from hs) (not_lt.2 ht)
    · obtain ⟨hy | ⟨q, -, rfl⟩, hn⟩ := hy
      · exact Or.inl hy
      · exact Or.inr ⟨q, (not_le (α := ℝ)).1 fun h => hn ⟨q, h, rfl⟩, rfl⟩
  rw [e]
  exact c.isOpen_below.sdiff hA

theorem param_mem_near {r : ℝ} (hr : 0 < r) (q : modelSurface 0 0) : T.param q ∈ c.near r := by
  by_cases hq : q ∈ openFeet g f
  · exact c.exteriorCompl_subset_near hr fun h => (T.param_mem_exterior_iff q).1 h hq
  · exact ⟨Sum.inr (Sum.inl ⟨q, hq⟩, 0), hr, c.map_zero _⟩

theorem chart_eq_param {x : NearParam g f} {q : modelSurface 0 0} (h : c.chart x = T.param q) :
    c'.chart x = T'.param q := by
  by_cases hq : q ∈ openFeet g f
  · rcases x with ⟨a, p⟩ | y
    · exact (T.param_eq_tube h.symm T').symm
    · exact absurd hq ((T.param_mem_exterior_iff q).1
        ((show c.map y = T.param q from h) ▸ c.mem_exterior y))
  · exact (c.chart_eq_chart c' (y := Sum.inr (Sum.inl ⟨q, hq⟩, 0))
      (h.trans (c.map_zero (Sum.inl ⟨q, hq⟩)).symm)).trans (c'.map_zero (Sum.inl ⟨q, hq⟩))

/-- **Matched collars.**  The tubes with the collars of two tangles of one type are homeomorphic,
compatibly with the parametrisations and with the heights. -/
theorem exists_match :
    ∃ e : range c.chart ≃ₜ range c'.chart,
      (∀ x, (e ⟨c.chart x, mem_range_self x⟩ : T'.carrier) = c'.chart x) ∧
      (∀ (r : ℝ) (y : range c.chart), (y : T.carrier) ∈ c.near r ↔
        (e y : T'.carrier) ∈ c'.near r) ∧
      ∀ (y : range c.chart) (q : modelSurface 0 0),
        (y : T.carrier) = T.param q ↔ (e y : T'.carrier) = T'.param q := by
  have := T.isTopologicalManifold.t2Space
  have := T'.isTopologicalManifold.t2Space
  obtain ⟨e, he⟩ := exists_homeomorph_of_surjective (K := NearParam g f)
    (u := rangeFactorization c.chart) (v := rangeFactorization c'.chart)
    (c.chart.continuous.subtype_mk _) (c'.chart.continuous.subtype_mk _)
    rangeFactorization_surjective rangeFactorization_surjective fun x y =>
      ⟨fun h => Subtype.ext (c.chart_eq_chart c' (congrArg Subtype.val h)),
        fun h => Subtype.ext (c'.chart_eq_chart c (congrArg Subtype.val h))⟩
  have he' : ∀ x, (e ⟨c.chart x, mem_range_self x⟩ : T'.carrier) = c'.chart x := fun x =>
    congrArg Subtype.val (he x)
  refine ⟨e, he', fun r => ?_, fun y q => ?_⟩
  · rintro ⟨_, x, rfl⟩
    rw [he']
    refine ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, c.chart_eq_chart c' h⟩,
      fun ⟨z, hz, h⟩ => ⟨z, hz, c'.chart_eq_chart c h⟩⟩
  · obtain ⟨_, x, rfl⟩ := y
    rw [he']
    exact ⟨fun h => c.chart_eq_param c' h, fun h => c'.chart_eq_param c h⟩

end RimCollar

end BottomTopTangle

end FiniteTypeFoundations

end
