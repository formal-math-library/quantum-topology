import Canon.Lemmas.BordismPresentation.StringNet.Marked.ClosedEquiv

/-!
# The string nets of an extended surface as the image of projectors

Round a marked point a small loop crosses the edge from the point by the half-braiding.  With the
simple objects as colours, weighted by their dimensions, these loops form a projector on the string
nets off the marked points.  The projectors of the marked points commute, and the string nets that
they all fix are those of the extended surface.

## Main definitions and results

* `BordismPresentation.StringNets.markedFill`: a string net in normal form as a drawn one off the
  marked points.
* `BordismPresentation.StringNets.AddsCrossLoop`: a linear map that adds a small loop round a marked
  point; `BordismPresentation.StringNets.exists_addsCrossLoop` is its existence.
* `BordismPresentation.StringNets.bijective_mkQ_loopProjector`: the string nets that the projectors
  fix are the quotient by the relation of Figure 18.
* `BordismPresentation.StringNets.nonempty_extendedClosedSpace_linearEquiv_iInf_ker`: they are the
  string nets of the extended surface in normal form.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set Filter Topology
open _root_.BordismPresentation.StringNet
open _root_.StringNet (extendedSpace extendedMk extendedLoops extendedPlaquette loopAt
  extendedCrossRelations extendedClosedSpace discSource boundaryWord)
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : _root_.StringNet.Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  (Δ : CellDecomposition σ M base)

omit [T2Space S] in
/-- The marked points are among the vertices of the decomposition. -/
theorem range_markedArc_subset {Φ : Set F} :
    (range fun f : Φ => markedArc Δ f 0) ⊆ range Δ.point := by
  rintro _ ⟨f, rfl⟩
  exact ⟨_, (markedArc_zero Δ f).symm⟩

variable (k) in
/-- The linear map `T` of the string nets off the marked points adds a small loop coloured `A` round
the marked point of the face `f`: it takes every graph to the graph with the loop, where the loop
crosses the edge from the marked point by the half-braiding. -/
def AddsCrossLoop (f : {f | (Y f).isSome}) (A : C)
    (T : Module.End k (MarkedSpace k σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0)
      (markedArc Δ) (discColour Y))) : Prop :=
  ∀ (h : ℂ → S) (time place : D → ℝ) (τ q : ℝ), IsLegSquare Δ f h time place τ q →
    ∀ G : MarkedGraph σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ)
      (discColour Y), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ L : MarkedGraph σ
        (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ) (discColour Y),
      IsCrossLoop h τ r ((Y f).get f.2) A G.1.toGraphData L.1.toGraphData →
        markedMk k L = T (markedMk k G)

omit [MonoidalPreadditive C] in
/-- Every graph has small loops round a marked point. -/
theorem eventually_exists_isCrossLoop {Q : Set S} (hQ : Q.Finite) {f : {f | (Y f).isSome}}
    {h : ℂ → S} {time place : D → ℝ} {τ q : ℝ} (hh : IsLegSquare Δ f h time place τ q) (A : C)
    (G : MarkedGraph σ Q (markedArc Δ) (discColour Y)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ L : MarkedGraph σ Q (markedArc Δ) (discColour Y),
      IsCrossLoop h τ r ((Y f).get f.2) A G.1.toGraphData L.1.toGraphData :=
  exists_isCrossLoop hQ hh.disc (hh.centre.trans (markedArc_zero Δ f).symm) hh.leg_place.1
    hh.leg_time.choose_spec (fun s hs => hh.leg s ⟨hs.1, by linarith [hs.2]⟩) (by simp [discColour])
    A G

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- There is only one such map. -/
theorem AddsCrossLoop.eq {f : {f | (Y f).isSome}} {A : C} {T T'} (hT : AddsCrossLoop k Δ f A T)
    (hT' : AddsCrossLoop k Δ f A T') : T = T' := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have hP := (finite_range Δ.point).subset (range_markedArc_subset Δ (Φ := {f | (Y f).isSome}))
  obtain ⟨h, time, place, τ, q, hh, -⟩ := exists_isLegSquare Δ f univ_mem
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun G a => ?_)
  obtain ⟨r, ⟨L, hL⟩, h1, h2⟩ := ((eventually_exists_isCrossLoop Δ hP hh A G).and
    ((hT h time place τ q hh G).and (hT' h time place τ q hh G))).exists
  rw [← Finsupp.smul_single_one, map_smul, map_smul]
  exact congrArg (a • ·) ((h1 L hL).symm.trans (h2 L hL))

variable (hΦ : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))

variable (k) in
/-- A string net in normal form as a drawn string net off the marked points. -/
noncomputable def markedFill : extendedSpace k C M o base.1 Y →ₗ[k]
    MarkedSpace k σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ)
      (discColour Y) :=
  markedInclusion k σ (markedArc Δ) (discColour Y) (range_markedArc_subset Δ) ∘ₗ
    markedRealise k Δ hΦ

/-- **Every string net off the marked points has a normal form.** -/
theorem markedFill_surjective : Function.Surjective (markedFill (o := o) k Δ hΦ) := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  exact (markedInclusion_surjective (finite_range Δ.point) (range_markedArc_subset Δ)
    mem_range_self).comp (markedRealise_surjective Δ hΦ)

/-- The drawn string net of a coloured graph in normal form. -/
theorem markedFill_mk (X : E → C) (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f)
    (G : MarkedGraph σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ)
      (discColour Y))
    (hG : G.1.toGraphData = markedDualData Δ o X (discColour Y) (centreColour ψ)) :
    markedFill k Δ hΦ (extendedMk k M o base.1 Y X ψ) = markedMk k G := by
  refine (congrArg _ (markedRealise_mk Δ hΦ X ψ)).trans
    ((markedInclusion_markedMk (range_markedArc_subset Δ) _).trans (congrArg (markedMk k) ?_))
  obtain ⟨⟨G⟩, _⟩ := G
  obtain rfl : G = _ := hG
  rfl

/-- A coloured graph in normal form as a graph off the marked points. -/
theorem exists_markedFill_mk (X : E → C)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f) :
    ∃ G : MarkedGraph σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ)
      (discColour Y), G.1.toGraphData = markedDualData Δ o X (discColour Y) (centreColour ψ) ∧
        markedFill k Δ hΦ (extendedMk k M o base.1 Y X ψ) = markedMk k G :=
  ⟨⟨(markedDualGraph Δ o X (discColour Y) (centreColour ψ) hΦ).ofSubset (subset_univ _),
    (isMarkedGraph_markedDualData Δ o X _ _).mono (range_markedArc_subset Δ)⟩, rfl,
    markedFill_mk Δ hΦ X ψ _ rfl⟩

include hΦ in
/-- The graphs in normal form span the string nets off the marked points. -/
theorem span_markedMk_dual (o : _root_.StringNet.Orientation M) :
    Submodule.span k (markedMk k '' {G : MarkedGraph σ
      (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ) (discColour Y) |
        ∃ (X : E → C) (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f),
          G.1.toGraphData = markedDualData Δ o X (discColour Y) (centreColour ψ)}) = ⊤ := by
  rw [eq_top_iff, ← (LinearMap.range_eq_top (f := markedFill (o := o) k Δ hΦ)).2
    (markedFill_surjective Δ hΦ), LinearMap.range_eq_map,
    ← _root_.StringNet.span_range_extendedMk (k := k), Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨⟨X, ψ⟩, rfl⟩, rfl⟩
  obtain ⟨G, hG, h⟩ := exists_markedFill_mk (k := k) Δ hΦ X ψ
  exact ⟨G, ⟨X, ψ, hG⟩, h.symm⟩

variable [IsSpherical C] [IsFusion k C]

/-- **A loop round an unmarked vertex is its dimension.** -/
theorem markedFill_extendedLoops (hC : IsUnitCentral C) {p : V}
    (hp : ∀ f : {f | (Y f).isSome}, M.vert (base.1 f) ≠ p) (A : C)
    (x : extendedSpace k C M o base.1 Y) :
    markedFill k Δ hΦ (extendedLoops k M o base.1 Y (loopAt p A) x) =
      PivotalCategoryB.scalarDim k A • markedFill k Δ hΦ x := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  suffices h : markedFill k Δ hΦ ∘ₗ extendedLoops k M o base.1 Y (loopAt p A) =
      PivotalCategoryB.scalarDim k A • markedFill k Δ hΦ from LinearMap.congr_fun h x
  refine LinearMap.ext_on (_root_.StringNet.span_range_extendedMk (k := k)) ?_
  rintro _ ⟨⟨X, ψ⟩, rfl⟩
  let G : MarkedGraph σ (range Δ.point) (markedArc Δ) (discColour Y) :=
    ⟨(markedDualGraph Δ o X (discColour Y) (centreColour ψ) hΦ).ofSubset (subset_univ _),
      isMarkedGraph_markedDualData Δ o X _ _⟩
  refine (congrArg (markedInclusion k σ (markedArc Δ) (discColour Y) (range_markedArc_subset Δ))
    (roundValue_markedDual hΦ hC hp A X ψ (G := G.1) rfl).symm).trans
      ((markedInclusion_roundValue hC (finite_range Δ.point) (range_markedArc_subset Δ)
        mem_range_self ⟨⟨p, rfl⟩, ?_⟩ A G).trans
          (congrArg _ (congrArg _ (markedRealise_mk Δ hΦ X ψ).symm)))
  rintro ⟨f, hf⟩
  exact hp f (Δ.point_injective ((markedArc_zero Δ f).symm.trans hf))

variable [IsAlgClosed k] [CharZero k]

/-- **What dies when the unmarked vertices are filled in**: a linear map for which loops round these
vertices are their dimensions is one of the drawn string nets off the marked points. -/
theorem exists_comp_markedFill (hC : IsUnitCentral C) {N : Type*} [AddCommGroup N] [Module k N]
    (F : extendedSpace k C M o base.1 Y →ₗ[k] N)
    (hF : ∀ p : V, (∀ f : {f | (Y f).isSome}, M.vert (base.1 f) ≠ p) → ∀ (i : SimpleClass C) x,
      F (extendedLoops k M o base.1 Y (loopAt p i.out) x) =
        PivotalCategoryB.scalarDim k i.out • F x) :
    ∃ F' : MarkedSpace k σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ)
        (discColour Y) →ₗ[k] N, ∀ x, F' (markedFill k Δ hΦ x) = F x := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have hQ := finite_range Δ.point
  have hvQ : ∀ f : {f | (Y f).isSome}, markedArc Δ f 0 ∈ range Δ.point := fun f =>
    range_markedArc_subset Δ (mem_range_self f)
  have hR := markedRealise_bijective (o := o) (k := k) (Δ := Δ) hΦ hC
  let e := LinearEquiv.ofBijective (markedRealise (o := o) k Δ hΦ) hR
  have he : ∀ x, (F ∘ₗ e.symm.toLinearMap) (markedRealise k Δ hΦ x) = F x := fun x =>
    congrArg F (e.symm_apply_apply x)
  obtain ⟨F', hF'⟩ := exists_comp_markedInclusion hC hQ (range_markedArc_subset Δ) mem_range_self
    (F ∘ₗ e.symm.toLinearMap) (by
    rintro _ ⟨⟨p, rfl⟩, hp⟩ i H
    have hp' : ∀ f : {f | (Y f).isSome}, M.vert (base.1 f) ≠ p := fun f hf =>
      hp ⟨f, (markedArc_zero Δ f).trans (congrArg _ hf)⟩
    obtain ⟨φ, hφ⟩ := (isLocalIn_roundValue (isLocalIn_markedClass (k := k) (V := discColour Y)
      hQ hvQ) hC isOpen_univ hQ (subset_univ _) ⟨p, rfl⟩ i.out).exists_markedMap
      (v := markedArc Δ) (V := discColour Y)
    have key : φ ∘ₗ markedRealise k Δ hΦ =
        markedRealise k Δ hΦ ∘ₗ extendedLoops k M o base.1 Y (loopAt p i.out) := by
      refine LinearMap.ext_on (_root_.StringNet.span_range_extendedMk (k := k)) ?_
      rintro _ ⟨⟨X, ψ⟩, rfl⟩
      exact (congrArg φ (markedRealise_mk Δ hΦ X ψ)).trans ((hφ _).trans
        (roundValue_markedDual hΦ hC hp' _ X ψ rfl))
    obtain ⟨x, hx⟩ := hR.2 (markedMk k H)
    rw [← hφ H, ← hx, he, ← hF p hp']
    exact (congrArg _ (LinearMap.congr_fun key x)).trans (he _))
  exact ⟨F', fun x => (LinearMap.congr_fun hF' (markedRealise k Δ hΦ x)).trans (he x)⟩

/-- **Adding a small loop round a marked point is a linear map** of the string nets off the marked
points.  On the normal forms it adds a loop round the vertex. -/
theorem exists_addsCrossLoop (hC : IsUnitCentral C) (f : {f | (Y f).isSome}) (A : C) :
    ∃ T, AddsCrossLoop k Δ f A T ∧ ∀ x : extendedSpace k C M o base.1 Y,
      T (markedFill k Δ hΦ x) = markedFill k Δ hΦ
        (extendedLoops k M o base.1 Y (loopAt (M.vert (base.1 f)) A) x) := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have hQ := finite_range Δ.point
  have hPQ := range_markedArc_subset Δ (Φ := {f | (Y f).isSome})
  have hP := hQ.subset hPQ
  obtain ⟨T, hT⟩ := exists_comp_markedFill Δ hΦ hC
    (markedFill k Δ hΦ ∘ₗ extendedLoops k M o base.1 Y (loopAt (M.vert (base.1 f)) A))
    fun p hp i x => by
      refine Eq.trans ?_ (markedFill_extendedLoops Δ hΦ hC hp i.out _)
      exact congrArg (markedFill k Δ hΦ) (LinearMap.congr_fun
        (_root_.StringNet.commute_extendedLoops_loopAt k M o base.1 Y (hp f) A i.out) x)
  refine ⟨T, fun h time place τ q hh G => ?_, hT⟩
  refine eventually_crossLoop_of_span hP mem_range_self hh.disc
    (hh.centre.trans (markedArc_zero Δ f).symm)
    (eventually_exists_isCrossLoop Δ hP hh A) LinearMap.id T
    (span_markedMk_dual Δ hΦ o) ?_ G
  rintro H ⟨X, ψ, hH⟩
  have hH' : IsMarkedGraph (range Δ.point) (markedArc Δ) (discColour Y) H.1.toGraphData :=
    hH ▸ isMarkedGraph_markedDualData Δ o X _ _
  filter_upwards [eventually_exists_isCrossLoop Δ hQ hh A ⟨H.1, hH'⟩,
    markedMk_crossLoop (k := k) (o := o) hΦ hC hh] with r ⟨L, hL⟩ h
  refine ⟨⟨L.1, L.2.mono hPQ⟩, hL, ?_⟩
  rw [LinearMap.id_apply, ← markedInclusion_markedMk hPQ L, h A X ψ L (hH ▸ hL),
    ← markedFill_mk Δ hΦ X ψ H hH, hT]
  rfl

/-- The map that adds small loops round a marked point adds them round the vertex. -/
theorem AddsCrossLoop.apply_markedFill {f : {f | (Y f).isSome}} {A : C} {T}
    (hT : AddsCrossLoop k Δ f A T) (hC : IsUnitCentral C) (x : extendedSpace k C M o base.1 Y) :
    T (markedFill k Δ hΦ x) = markedFill k Δ hΦ
      (extendedLoops k M o base.1 Y (loopAt (M.vert (base.1 f)) A) x) := by
  obtain ⟨T', hT', h⟩ := exists_addsCrossLoop (k := k) (o := o) Δ hΦ hC f A
  rw [hT.eq Δ hT', h]

section Projector

variable (o) {T : {f | (Y f).isSome} → C → Module.End k (MarkedSpace k σ
    (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ) (discColour Y))}
  (hT : ∀ f A, AddsCrossLoop k Δ f A (T f A)) (hC : IsUnitCentral C)

include hT hC

/-- The projector of a marked point is that of the vertex. -/
theorem loopProjector_markedFill (f : {f | (Y f).isSome}) (x : extendedSpace k C M o base.1 Y) :
    _root_.StringNet.loopProjector k (T f) (markedFill k Δ hΦ x) =
      markedFill k Δ hΦ (extendedPlaquette k M o base.1 Y (M.vert (base.1 f)) x) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  rw [_root_.StringNet.loopProjector, extendedPlaquette, PivotalCategoryB.categoryDim]
  simp only [finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
    map_sum, (hT _ _).apply_markedFill Δ hΦ hC]

include o hΦ in
/-- **The projectors of the marked points**: they are idempotent and commute, and the string nets
that they fix are those of the extended surface. -/
theorem bijective_mkQ_loopProjector :
    (∀ f, IsIdempotentElem (_root_.StringNet.loopProjector k (T f))) ∧
    (∀ f g, Commute (_root_.StringNet.loopProjector k (T f))
      (_root_.StringNet.loopProjector k (T g))) ∧
    Function.Bijective ((Submodule.span k {x | ∃ (f : {f | (Y f).isSome})
      (G G' : MarkedGraph σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ)
        (discColour Y)), IsPullAcross σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0)
          ((Y f).get f.2) (markedArc Δ f 0) G.1.toGraphData G'.1.toGraphData ∧
            x = markedMk k G - markedMk k G'}).mkQ ∘ₗ
      (⨅ f, LinearMap.ker (_root_.StringNet.loopProjector k (T f) - 1)).subtype) := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have := Fintype.ofFinite {f | (Y f).isSome}
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have hP := (finite_range Δ.point).subset (range_markedArc_subset Δ (Φ := {f | (Y f).isSome}))
  have hS := markedFill_surjective (k := k) (o := o) Δ hΦ
  have hB := loopProjector_markedFill o Δ hΦ hT hC
  have hi : ∀ f, IsIdempotentElem (_root_.StringNet.loopProjector k (T f)) := fun f =>
    LinearMap.ext fun y => by
      obtain ⟨x, rfl⟩ := hS y
      rw [Module.End.mul_apply, hB, hB]
      exact congrArg (markedFill k Δ hΦ) (LinearMap.congr_fun
        (_root_.StringNet.isIdempotentElem_extendedPlaquette k M o base.1 Y base.2 _) x)
  have hc : ∀ f g, Commute (_root_.StringNet.loopProjector k (T f))
      (_root_.StringNet.loopProjector k (T g)) := fun f g => LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := hS y
    rw [Module.End.mul_apply, Module.End.mul_apply, hB, hB, hB, hB]
    exact congrArg (markedFill k Δ hΦ) (LinearMap.congr_fun
      (_root_.StringNet.commute_extendedPlaquette k M o base.1 Y _ _) x)
  refine ⟨hi, hc, _root_.StringNet.bijective_mkQ_comp_subtype _ hi (fun f g _ => hc f g) _ ?_ ?_⟩
  · rintro _ ⟨f, G, G', h, rfl⟩
    refine ⟨f, ?_⟩
    rw [map_sub, sub_eq_zero]
    refine eq_of_isPullAcross Δ _ (by simp [discColour]) hP mem_range_self
      (fun h time place τ q hh A G => ?_) h
    filter_upwards [hT f A h time place τ q hh G] with r h L hL
    obtain ⟨x, hx⟩ := hS (markedMk k G)
    rw [h L hL, ← hx, (hT f A).apply_markedFill Δ hΦ hC, hB, hB, ← map_smul]
    exact congrArg (markedFill k Δ hΦ) (LinearMap.congr_fun
      (_root_.StringNet.extendedPlaquette_mul_extendedLoops_loopAt k M o base.1 Y base.2 _ A) x)
  · intro f y
    obtain ⟨N, hN⟩ : ∃ N, N = Submodule.span k {x | ∃ (f : {f | (Y f).isSome})
      (G G' : MarkedGraph σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ)
        (discColour Y)), IsPullAcross σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0)
          ((Y f).get f.2) (markedArc Δ f 0) G.1.toGraphData G'.1.toGraphData ∧
            x = markedMk k G - markedMk k G'} := ⟨_, rfl⟩
    rw [← hN]
    have hTN : ∀ A, N.mkQ ∘ₗ T f A = PivotalCategoryB.scalarDim k A • N.mkQ := fun A => by
      obtain ⟨h, time, place, τ, q, hh, h4⟩ := exists_crossLoop_eq_smul Δ (f := f) N.mkQ
        (fun H H' h => (Submodule.Quotient.eq _).2 (hN ▸ Submodule.subset_span ⟨f, H, H', h, rfl⟩))
        hC hP mem_range_self A
      refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun G a => ?_)
      obtain ⟨r, ⟨L, hL⟩, h1, h2⟩ := ((eventually_exists_isCrossLoop Δ hP hh A G).and
        ((hT f A h time place τ q hh G).and (h4 G))).exists
      rw [← Finsupp.smul_single_one, map_smul, map_smul]
      exact congrArg (a • ·) ((congrArg N.mkQ (h1 L hL).symm).trans (h2 L hL))
    have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
    have := Fintype.ofFinite (SimpleClass C)
    have hD : ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2 ≠ 0 := by
      have := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
      rwa [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at this
    refine (Submodule.Quotient.eq N).1 (Eq.symm ?_)
    refine (?_ : N.mkQ (_root_.StringNet.loopProjector k (T f) y) = N.mkQ y)
    rw [_root_.StringNet.loopProjector, PivotalCategoryB.categoryDim]
    have hTN' : ∀ A, N.mkQ (T f A y) = PivotalCategoryB.scalarDim k A • N.mkQ y := fun A =>
      LinearMap.congr_fun (hTN A) y
    simp only [finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum, hTN', smul_smul, ← sq]
    rw [← Finset.sum_smul, smul_smul, inv_mul_cancel₀ hD, one_smul]

include hΦ in
/-- **The string nets of an extended surface are those that the projectors of the marked points
fix.** -/
theorem nonempty_extendedClosedSpace_linearEquiv_iInf_ker :
    Nonempty (extendedClosedSpace k C M o base Y ≃ₗ[k]
      (⨅ f, LinearMap.ker (_root_.StringNet.loopProjector k (T f) - 1) : Submodule k _)) := by
  obtain ⟨Ψ, -⟩ := exists_extendedClosedEquiv (k := k) (o := o) Δ hΦ hC
  exact ⟨Ψ.trans (LinearEquiv.ofBijective _ (bijective_mkQ_loopProjector o Δ hΦ hT hC).2.2).symm⟩

end Projector

end BordismPresentation.StringNets
