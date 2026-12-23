/-
Tests for the cobordism maps of foams with dots.
-/
import Canon.InstantonFloer.Webs.Web.Sanity
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.Homology
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Identity
import Canon.Lemmas.FurtherTheorems.DottedFoams.CylinderData
import Canon.Lemmas.FurtherTheorems.DottedFoams.OfFoam
import Canon.Lemmas.FurtherProofs.EmbeddedBridge.Data
import Canon.Lemmas.StatementNotions.ConicalBifold.CylinderData
import Canon.FurtherTheorems.DottedFoams.DottedCobordism
import Canon.FurtherTheorems.DottedFoams.DottedFoam.Sanity

/-!
# Tests for the cobordism maps of foams with dots

Foams are the foams with dots that have no dots; for these the data and the map are those of the
foam.  The cylinder on the empty web has data, and its map is the identity of a homology of
dimension one.  Dots may be left out.  There is at most one map, and it counts instantons whose
index is the number of dots.  Each edge has at most one operator.  A web with an embedded bridge,
such as the dumbbell, has data for its cylinder with any dots at different times; there the maps are
zero, and so is the operator of every edge.
-/

noncomputable section

namespace FurtherTheorems.DottedFoams.DottedCobordismSanity

open Set InstantonWeb DottedFoamSanity

variable {K K₀ K₁ K₂ : Web} {a : SharpData K₀} {b : SharpData K₁} {F F' : DottedFoam K₀ K₁}

/-! ### Foams without dots -/

/-- The foams are the foams with dots that have no dots. -/
theorem exists_ofFoam_eq_iff : (∃ G, .ofFoam G = F) ↔ F.dots = ∅ :=
  ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => ⟨F.foam, DottedFoam.ext rfl h.symm⟩⟩

/-- Different foams are different foams with dots. -/
theorem ofFoam_injective : Function.Injective (DottedFoam.ofFoam (K₀ := K₀) (K₁ := K₁)) :=
  fun _ _ h => congrArg DottedFoam.foam h

/-- Foams without dots are stacked as foams. -/
theorem stack_ofFoam (G : Foam K₁ K₂) (F : Foam K₀ K₁) :
    (DottedFoam.ofFoam G).stack (.ofFoam F) = .ofFoam (Foam.stack G F) :=
  DottedFoam.ext rfl (dots_stack_eq_empty rfl rfl)

/-- Foams without dots are isotopic if the foams are. -/
theorem isIsotopic_ofFoam {F F' : Foam K₀ K₁} :
    (DottedFoam.ofFoam F).IsIsotopic (.ofFoam F') ↔ Foam.IsIsotopic F F' :=
  isIsotopic_iff_of_dots_eq_empty rfl rfl

/-! ### Data -/

/-- A dot lies in the ball of its section. -/
theorem dot_mem_ball (D : DottedCobordismData F a b) (q : F.dots) :
    (q.1.1, toSphere q.1.2) ∈ (D.cut.dotSection q).ball := by
  obtain ⟨-, e, h0, -⟩ := (D.cut.dotSection q).isDotBall
  have := (e ⟨0, Metric.mem_ball_self one_pos⟩).2
  rwa [h0] at this

/-- **Dots may be left out.** -/
theorem nonempty_of_subset (hF : F'.foam = F.foam) (hd : F'.dots ⊆ F.dots)
    (h : Nonempty (DottedCobordismData F a b)) : Nonempty (DottedCobordismData F' a b) := by
  obtain ⟨G, dots, hfin, hp⟩ := F'
  obtain rfl : G = F.foam := hF
  obtain ⟨C, D⟩ := h
  have : Finite dots := hfin
  obtain ⟨D'⟩ := nonempty_dotCut_comp D (inclusion_injective hd)
  exact ⟨⟨C, D'⟩⟩

/-- **Without dots the data are those of the foam.** -/
theorem nonempty_ofFoam_iff {F : Foam K₀ K₁} :
    Nonempty (DottedCobordismData (.ofFoam F) a b) ↔ Nonempty (CobordismData F a b) := by
  have : IsEmpty (DottedFoam.ofFoam F).dots := isEmpty_coe_sort.2 rfl
  refine ⟨fun ⟨D⟩ => ⟨D.toCobordismData⟩, fun ⟨C⟩ => ?_⟩
  exact (nonempty_dotCut_iff (X := C.cobordism) (δ := (DottedFoam.ofFoam F).point) |>.2
    C.goodCobordism.2.1).map (.mk C)

/-! ### The map -/

/-- **Without dots the map is the one of the foam**, if the count is a chain map. -/
theorem inducesMap_ofFoam_iff {F : Foam K₀ K₁} (D : DottedCobordismData (.ofFoam F) a b)
    (h : D.toCobordismData.cobordism.chainMap ∘ₗ a.data.differential =
      b.data.differential ∘ₗ D.toCobordismData.cobordism.chainMap)
    {f : a.homology →ₗ[ZMod 2] b.homology} :
    D.InducesMap f ↔ D.toCobordismData.InducesMap f :=
  have : IsEmpty (DottedFoam.ofFoam F).dots := isEmpty_coe_sort.2 rfl
  inducesMap_iff D.cut h

/-- **The cylinder on the empty web,** without dots, induces the identity of a homology of dimension
one, and not zero. -/
theorem exists_data_cylinder_empty : ∃ (a : SharpData Web.empty)
    (D : DottedCobordismData (.ofFoam (Foam.cylinder Web.empty)) a a),
      Module.finrank (ZMod 2) a.homology = 1 ∧ ∀ f, D.InducesMap f ↔ f = LinearMap.id := by
  let a := GaugeAnalysis.EmptyWebValue.roundSharpData one_pos
  obtain ⟨e⟩ := GaugeAnalysis.EmptyWebValue.nonempty_homology_equiv one_pos
  obtain ⟨C, hC⟩ := StatementNotions.ConicalBifold.exists_cobordismData
    (GaugeAnalysis.WebTemporalGauge.isGoodUpTo_productCylinder (a := a.data) rfl)
  obtain ⟨D, rfl⟩ := exists_data_ofFoam C
  have h : a.data.differential = 0 :=
    GaugeAnalysis.differential_eq_zero _ (GaugeAnalysis.EmptyWebValue.isEmpty_trajectory one_pos)
  refine ⟨a, D, e.finrank_eq.trans (Module.finrank_self _), fun f => ?_⟩
  exact (inducesMap_ofFoam_iff D (by rw [h, LinearMap.comp_zero, LinearMap.zero_comp])).trans
    ((hC f).trans (GaugeAnalysis.WebTemporalGauge.inducesMap_productCylinder_iff (a := a.data) rfl
      a.data.convex_domain f))

/-- **There is at most one map** of a foam with dots. -/
theorem inducesMap_unique (D : DottedCobordismData F a b)
    {f f' : a.homology →ₗ[ZMod 2] b.homology} (hf : D.InducesMap f) (hf' : D.InducesMap f') :
    f = f' :=
  hf.eq hf'

/-- **The map counts instantons whose index is the number of dots:** without these it is zero. -/
theorem inducesMap_iff_eq_zero (D : DottedCobordismData F a b)
    (hD : ∀ T, D.toCobordismData.cobordism.IsInstanton T →
      ¬ D.toCobordismData.cobordism.HasIndex T F.dots.ncard)
    {f : a.homology →ₗ[ZMod 2] b.homology} : D.InducesMap f ↔ f = 0 :=
  DotCut.inducesMap_iff_eq_zero hD

/-! ### Operators of edges -/

/-- **Each edge has at most one operator.** -/
theorem isEdgeOperator_unique {e : K.Edge} {a : SharpData K}
    {u v : a.homology →ₗ[ZMod 2] a.homology} (hu : IsEdgeOperator e a u)
    (hv : IsEdgeOperator e a v) : u = v := by
  obtain ⟨s, x, hx, rfl⟩ := e
  have hF := isEdgeDot_edgeDot ⟨_, x, hx, rfl⟩ (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    (mem_connectedComponentIn hx)
  obtain ⟨⟨D⟩, hu⟩ := hu _ hF
  exact inducesMap_unique D (hu D) ((hv _ hF).2 D)

/-- If the homology is not zero, not every map is the operator of an edge. -/
theorem exists_not_isEdgeOperator (e : K.Edge) {a : SharpData K} [Nontrivial a.homology] :
    ∃ u, ¬ IsEdgeOperator e a u := by
  by_contra! h
  obtain ⟨y, hy⟩ := exists_ne (0 : a.homology)
  exact hy (LinearMap.congr_fun (isEdgeOperator_unique (h LinearMap.id) (h 0)) y)

/-- **The operator of an edge counts instantons of index one:** it is zero if for some data there
are none on the cylinder. -/
theorem isEdgeOperator_eq_zero {e : K.Edge} {a : SharpData K}
    {u : a.homology →ₗ[ZMod 2] a.homology} (hu : IsEdgeOperator e a u) {F : DottedFoam K K}
    (hF : F.IsEdgeDot e) (D : DottedCobordismData F a a)
    (hD : ∀ T, D.toCobordismData.cobordism.IsInstanton T →
      ¬ D.toCobordismData.cobordism.HasIndex T 1) : u = 0 := by
  obtain ⟨-, q, -, hq⟩ := id hF
  refine (inducesMap_iff_eq_zero D ?_).1 ((hu F hF).2 D)
  rwa [hq, ncard_singleton]

/-! ### Webs with an embedded bridge -/

/-- If there are no generators, there are data on the cylinder for dots at different times, with
balls at times as close to theirs as one likes. -/
theorem exists_data {a : SharpData K} (ha : IsEmpty a.data.CriticalClass) {F : DottedFoam K K}
    (hF : F.foam = Foam.cylinder K) (ht : InjOn Prod.fst F.dots) {η : ℝ} (hη : 0 < η) :
    ∃ D : DottedCobordismData F a a,
      ∀ q, ∀ p ∈ (D.cut.dotSection q).ball, |p.1 - q.1.1| < η := by
  obtain ⟨G, dots, hfin, hp⟩ := F
  obtain rfl : G = _ := hF
  have : Finite dots := hfin
  obtain ⟨C, D, hD⟩ := exists_cylinderCut ha (δ := fun q : dots => q.1)
    (fun q q' h => Subtype.ext (ht q.2 q'.2 h)) (fun q => hp q.1 q.2) hη
  exact ⟨⟨C, D⟩, hD⟩

/-- **Cylinders on a web with an embedded bridge.**  For some data of the web, with zero homology,
dots at different times on the cylinder have data, and the zero map is the operator of every
edge. -/
theorem exists_isEdgeOperator_of_isEmbeddedBridge {e₀ : K.Edge} (h : K.IsEmbeddedBridge e₀) :
    ∃ a : SharpData K, Subsingleton a.homology ∧ (∀ F : DottedFoam K K,
      F.foam = Foam.cylinder K → InjOn Prod.fst F.dots → Nonempty (DottedCobordismData F a a)) ∧
        ∀ e : K.Edge, IsEdgeOperator e a 0 := by
  obtain ⟨a, ha, hs⟩ := FurtherProofs.EmbeddedBridge.exists_sharpData h
  have hd : ∀ F : DottedFoam K K, F.foam = Foam.cylinder K → InjOn Prod.fst F.dots →
      Nonempty (DottedCobordismData F a a) := fun F hF ht =>
    (exists_data ha hF ht one_pos).nonempty
  exact ⟨a, hs, hd, fun e F ⟨hF, q, _, hq⟩ => ⟨hd F hF (hq ▸ injOn_singleton _ _), fun D =>
    (DotCut.inducesMap_iff_eq_zero fun T hT => (ha.false (Quot.mk _ ⟨T.2.1, hT.1⟩)).elim).2 rfl⟩⟩

/-- **The dumbbell:** the bar and the loops have operators, for some data. -/
theorem exists_isEdgeOperator_dumbbell :
    ∃ a : SharpData WebSanity.dumbbell, IsEdgeOperator WebSanity.barEdge a 0 ∧
      IsEdgeOperator WebSanity.loopEdge a 0 :=
  have ⟨a, _, _, h⟩ := exists_isEdgeOperator_of_isEmbeddedBridge WebSanity.isEmbeddedBridge_dumbbell
  ⟨a, h _, h _⟩

/-- Some edge has an operator. -/
theorem exists_isEdgeOperator : ∃ (K : Web) (e : K.Edge) (a : SharpData K)
    (u : a.homology →ₗ[ZMod 2] a.homology), IsEdgeOperator e a u :=
  have ⟨a, h, _⟩ := exists_isEdgeOperator_dumbbell
  ⟨_, _, a, 0, h⟩

/-- **A dot early on a cylinder:** for the cylinder on some web with a dot at the time `1 / 4` over
the origin there are data with the ball of the dot at times as close to `1 / 4` as one likes. -/
theorem exists_data_early_dot : ∃ (K : Web) (a : SharpData K) (F : DottedFoam K K),
    F.dots = {(1 / 4, 0)} ∧ ∀ η > 0, ∃ D : DottedCobordismData F a a,
      ∀ q, ∀ p ∈ (D.cut.dotSection q).ball, |p.1 - 1 / 4| < η := by
  obtain ⟨a, ha, -⟩ :=
    FurtherProofs.EmbeddedBridge.exists_sharpData WebSanity.isEmbeddedBridge_dumbbell
  have h0 : (0 : Space) ∈ WebSanity.barEdge.points := mem_connectedComponentIn <| by
    refine ⟨Or.inl (Or.inl ⟨rfl, rfl, by simp, by simp⟩), ?_⟩
    rintro (h | h) <;> simpa using congrArg (fun y : Space => y 0) h
  let F := edgeDot WebSanity.barEdge (t := 1 / 4) ⟨by norm_num, by norm_num⟩ h0
  refine ⟨_, a, F, rfl, fun η hη => ?_⟩
  obtain ⟨D, hD⟩ := exists_data ha (F := F) rfl (injOn_singleton _ _) hη
  refine ⟨D, ?_⟩
  rintro ⟨_, rfl⟩
  exact hD _

end FurtherTheorems.DottedFoams.DottedCobordismSanity

end
