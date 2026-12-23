/-
Tests for coloured spines of handlebodies.
-/
import Canon.DGGPR.DecoratedCobordism.Sanity
import Canon.DGGPR.SpineHandlebody
import Canon.Lemmas.Brouwer.Sphere
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.Checks.BordismB.HomologyLagrangian
import Canon.Lemmas.DGGPR.BallSpine
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.DGGPR.TripodSpine
import Canon.Lemmas.FurtherTheory.HandlebodySpine.BallStar
import Canon.Lemmas.FurtherTheory.HandlebodySpine.FusionTriple
import Canon.Lemmas.FurtherTheory.HandlebodySpine.SolidTorus

/-!
# Tests for coloured spines of handlebodies

* The diameter is a spine of the ball over the sphere with two points, one vertex without edges one
  over the sphere without points, the tripod one over the sphere with three points, uni-trivalent
  with a trivalent vertex.
* The core circle is a spine of the solid torus; one vertex with `n` edges to `n` points of the
  sphere is a spine of the ball for `n ≤ 3` alone, and uni-trivalent for `n = 3` alone.
* The empty graph is no spine of the ball or of the 3-sphere, and a small circle none of the solid
  torus.  For a spine the surface without the marked points is a deformation retract of the
  complement of the graph.
* For a graph with three ends at each vertex the notion is that of a uni-trivalent spine: only the
  complement matters.
* A standard handlebody with a spine has the weight `0`, and the Lagrangian subspace of its boundary
  is, under Poincaré duality, the kernel of the map of the homology of the surface to that of the
  handlebody.  Every filling with a spine is one for exactly one Lagrangian subspace of the surface;
  for the solid torus this is one line of the two winding classes, the other one fails.
* The colourings are the labellings that give an edge which runs into a marked point the colour of
  that point.  They are free on the edges without ends at marked points: a circle may take every
  colour, the diameter only the colour of its ends.
* The colourings that give vectors of the graph basis are admissible.  For the simple objects of
  quantum `sl₂` these are the colourings whose three colours at every vertex have an even sum, at
  most twice the level, and obey the triangle inequalities; the tripod with three ends of the colour
  `W_1` has a colouring, and no admissible one.
* Recolouring an unknot or the core of a solid torus gives that of the new colour, and no other;
  the tripod gets another morphism at its vertex, and the diameter keeps the colour of its ends.
-/

noncomputable section

namespace DGGPR.SpineHandlebodyTest

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set QuantumGroup.UnrolledSl2

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Example: the diameter between the two marked poles is a spine of the ball. -/
theorem isSpine_ballDiameter (r : ℕ) [NeZero r] (B : CGP.UnitBall.Model) (n : ℤ) :
    (ballDiameter B r n).graph.IsSpine :=
  ⟨fun c => c.elim0, exists_homeomorph_compl_ballDiameter B r n⟩

/-- Example: a vertex without edges, valence `0`, is a spine of the ball. -/
theorem isSpine_ballCoupon (B : CGP.UnitBall.Model) (f : 𝟙_ C ⟶ 𝟙_ C) (n : ℤ) :
    (ballCoupon B f n).graph.IsSpine :=
  ⟨fun _ => ⟨rfl, Nat.zero_le _⟩, exists_homeomorph_compl_ballCoupon B f n⟩

/-- The source's valences include `0`: some spine has a vertex without edges. -/
theorem exists_isSpine_lone_vertex :
    ∃ (S : DecoratedSurface (WeightModuleB 2))
      (M : DecoratedCobordism DecoratedSurface.empty S),
      M.graph.IsSpine ∧ ∃ c, M.graph.diagram.graph.legs c true = [] := by
  obtain ⟨B⟩ := CGP.UnitBall.nonempty_model
  exact ⟨_, _, isSpine_ballCoupon B (𝟙 _) 0, (0 : Fin 1), rfl⟩

/-- The graph of `M` is uni-trivalent: three edges meet at every vertex, on the top base of its
coupon. -/
def IsUniTrivalent {S S' : DecoratedSurface C} (M : DecoratedCobordism S S') : Prop :=
  ∀ c, M.graph.diagram.graph.legs c false = [] ∧ (M.graph.diagram.graph.legs c true).length = 3

/-- The notion gives back the uni-trivalent spines: a uni-trivalent graph is a spine exactly when
its complement is the product. -/
theorem IsUniTrivalent.isSpine_iff {S : DecoratedSurface C}
    {M : DecoratedCobordism DecoratedSurface.empty S} (hM : IsUniTrivalent M) :
    M.graph.IsSpine ↔ ∃ h : {x : M.toBordismB.carrier // x ∉ M.graph.support} ≃ₜ
        {p : S.surface.carrier // p ∉ MarkedPoint.pt '' S.marks} × Ico (0 : ℝ) 1,
      ∀ x p, x.1 = M.toBordismB.outEnd p.1 → h x = (p, ⟨0, le_rfl, zero_lt_one⟩) :=
  ⟨And.right, fun h => ⟨fun c => ⟨(hM c).1, (hM c).2.le⟩, h⟩⟩

/-- Example: a tripod is a spine of the ball. -/
theorem isSpine_ballTripod (B : CGP.UnitBall.Model) (X : Fin 3 → C)
    (f : 𝟙_ C ⟶ Tripod.graph.baseColour X 0 true) (n : ℤ) :
    (ballTripod B X f n).graph.IsSpine :=
  ⟨fun _ => ⟨rfl, le_rfl⟩, exists_homeomorph_compl_ballTripod B X f n⟩

/-- The tripod is uni-trivalent. -/
theorem isUniTrivalent_ballTripod (B : CGP.UnitBall.Model) (X : Fin 3 → C)
    (f : 𝟙_ C ⟶ Tripod.graph.baseColour X 0 true) (n : ℤ) : IsUniTrivalent (ballTripod B X f n) :=
  fun _ => ⟨rfl, rfl⟩

/-- Example: a connected surface with three points has a filling with a uni-trivalent spine that has
a trivalent vertex. -/
theorem exists_isUniTrivalent_trivalent_vertex :
    ∃ (S : DecoratedSurface (WeightModuleB 2)) (M : DecoratedCobordism DecoratedSurface.empty S),
      S.marks.ncard = 3 ∧ M.graph.IsSpine ∧ IsUniTrivalent M ∧
        ∃ c, (M.graph.diagram.graph.legs c true).length = 3 := by
  obtain ⟨B⟩ := CGP.UnitBall.nonempty_model
  let X : Fin 3 → WeightModuleB 2 := fun _ => typicalModule 2 0
  refine ⟨tripodSurface X, ballTripod B X 0 0, ?_, isSpine_ballTripod B X 0 0,
    isUniTrivalent_ballTripod B X 0 0, (0 : Fin 1), rfl⟩
  show (range (tripodMark X)).ncard = 3
  rw [ncard_range_of_injective (fun i j h => injective_pt_tripodMark X (congrArg MarkedPoint.pt h)),
    Nat.card_fin]

/-- Example: the core circle is a spine of the solid torus. -/
theorem isSpine_solidTorus (X : C) (n : ℤ) :
    (FurtherTheory.SolidTorus.solidTorus X n).graph.IsSpine :=
  ⟨fun c => c.elim0, FurtherTheory.SolidTorus.exists_homeomorph_compl X n⟩

/-- Example and non-example: one vertex with `n` edges to `n` points of the sphere is a spine of the
ball for `n ≤ 3` alone. -/
theorem isSpine_ballStar_iff (B : CGP.UnitBall.Model) {n : ℕ} (X : Fin n → C)
    (f : 𝟙_ C ⟶ (FurtherTheory.BallStar.graph n).baseColour X 0 true) :
    (FurtherTheory.BallStar.ballStar B X f 0).graph.IsSpine ↔ n ≤ 3 := by
  have h : ((FurtherTheory.BallStar.graph n).legs (0 : Fin 1) true).length = n := by simp
  refine ⟨fun hM => ?_, fun hn => ⟨fun c => ⟨rfl, ?_⟩,
    FurtherTheory.BallStar.exists_homeomorph_compl_ballStar B X f 0⟩⟩
  · have := (hM.1 (0 : Fin 1)).2
    exact h.symm.le.trans this
  · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h.le.trans hn

/-- Example and non-example: the same graph is uni-trivalent for `n = 3` alone. -/
theorem isUniTrivalent_ballStar_iff (B : CGP.UnitBall.Model) {n : ℕ} (X : Fin n → C)
    (f : 𝟙_ C ⟶ (FurtherTheory.BallStar.graph n).baseColour X 0 true) :
    IsUniTrivalent (FurtherTheory.BallStar.ballStar B X f 0) ↔ n = 3 := by
  have h : ((FurtherTheory.BallStar.graph n).legs (0 : Fin 1) true).length = n := by simp
  refine ⟨fun hM => h.symm.trans (hM (0 : Fin 1)).2, fun hn c => ⟨rfl, ?_⟩⟩
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact h.trans hn

/-- A contractible space is not the product of the sphere and a half open interval. -/
theorem isEmpty_homeomorph_compl_empty {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] (e : Y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {G : Set X}
    {P : Set Y} (hG : G = ∅) (hP : P = ∅) :
    IsEmpty ({x // x ∉ G} ≃ₜ {p // p ∉ P} × Ico (0 : ℝ) 1) := by
  subst hG hP
  refine ⟨fun h => ?_⟩
  let g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X) :=
    ⟨fun v => (h.symm (⟨e.symm v, notMem_empty _⟩, ⟨0, le_rfl, zero_lt_one⟩)).1, by fun_prop⟩
  exact Brouwer.not_nullhomotopic_of_leftInverse g
    ⟨fun x => e (h ⟨x, notMem_empty x⟩).1.1, by fun_prop⟩ (fun v => by simp [g])
    ((id_nullhomotopic X).comp_left g)

/-- Non-example: the empty graph is no spine of the ball, which is no collar of its boundary. -/
theorem not_isSpine_emptyBall (B : CGP.UnitBall.Model) (n : ℤ) :
    ¬ (DecoratedCobordism.plain (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := sphereSurface C) rfl rfl B.W n).graph.IsSpine := by
  rintro ⟨-, h, -⟩
  have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  have : ContractibleSpace B.W.carrier := (homeomorphClosedBall B).contractibleSpace
  refine (isEmpty_homeomorph_compl_empty (X := B.W.carrier) (Homeomorph.refl _) ?_
    (image_empty _)).false h
  exact CobordismGraph.support_withoutRibbons (S := (DecoratedSurface.empty : DecoratedSurface C))
    (S' := sphereSurface C) rfl rfl B.W

/-- Without surface, every point of a manifold with a spine is on the spine. -/
theorem mem_support_of_isEmpty {S : DecoratedSurface C}
    {M : DecoratedCobordism DecoratedSurface.empty S} [IsEmpty S.surface.carrier]
    (hM : M.graph.IsSpine) (x : M.toBordismB.carrier) : x ∈ M.graph.support := by
  by_contra hx
  obtain ⟨h, -⟩ := hM.2
  exact isEmptyElim (h ⟨x, hx⟩).1.1

/-- The 3-sphere with the empty graph. -/
def voidSphere (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty :=
  ⟨DecoratedCobordismTest.sphereThree, DecoratedCobordismTest.void rfl rfl _, 0⟩

/-- Non-example: the empty graph is no spine of the 3-sphere. -/
theorem not_isSpine_voidSphere : ¬ (voidSphere (WeightModuleB 2)).graph.IsSpine := by
  intro h
  rcases mem_support_of_isEmpty h (CGP.SphereUnknot.chart 0) with (h | h) | h
  · obtain ⟨hne, -⟩ := mem_iUnion.1 h
    exact Set.not_nonempty_empty hne
  · obtain ⟨_, ⟨p, hp, -⟩, -⟩ := h
    exact hp.elim
  · obtain ⟨_, ⟨p, hp, -⟩, -⟩ := h
    exact hp.elim

/-- The vertices of a spine are coloured by morphisms out of the unit object. -/
theorem baseColour_false {S : DecoratedSurface C}
    {M : DecoratedCobordism DecoratedSurface.empty S} (hM : M.graph.IsSpine)
    (χ : Fin M.graph.diagram.graph.ribbons → C) (c : Fin M.graph.diagram.graph.coupons) :
    M.graph.diagram.graph.baseColour χ c false = 𝟙_ C := by
  rw [RibbonGraphB.baseColour, (hM.1 c).1]
  rfl

/-- The surface without the marked points is a deformation retract of the complement of a spine, so
a spine is not knotted. -/
theorem exists_homotopyEquiv_compl {S : DecoratedSurface C}
    {M : DecoratedCobordism DecoratedSurface.empty S} (hM : M.graph.IsSpine) :
    ∃ e : ContinuousMap.HomotopyEquiv {p : S.surface.carrier // p ∉ MarkedPoint.pt '' S.marks}
      {x : M.toBordismB.carrier // x ∉ M.graph.support}, ∀ p, (e p).1 = M.toBordismB.outEnd p.1 := by
  obtain ⟨-, h, hh⟩ := hM
  let ι : C({p : S.surface.carrier // p ∉ MarkedPoint.pt '' S.marks},
      {x : M.toBordismB.carrier // x ∉ M.graph.support}) :=
    ⟨fun p => ⟨M.toBordismB.outEnd p.1, fun hp => p.2 ((M.graph.outEnd_mem_support_iff _).1 hp)⟩,
      by fun_prop⟩
  let ρ : C({x : M.toBordismB.carrier // x ∉ M.graph.support},
      {p : S.surface.carrier // p ∉ MarkedPoint.pt '' S.marks}) := ⟨fun x => (h x).1, by fun_prop⟩
  have hι p : h (ι p) = (p, ⟨0, le_rfl, zero_lt_one⟩) := hh _ _ rfl
  have hρ : ρ.comp ι = .id _ := ContinuousMap.ext fun p => congrArg Prod.fst (hι p)
  refine ⟨⟨ι, ρ, hρ ▸ .refl _, ⟨⟨⟨fun x => h.symm ((h x.2).1, ⟨x.1 * (h x.2).2,
    mul_nonneg x.1.2.1 (h x.2).2.2.1, (mul_le_of_le_one_left (h x.2).2.2.1 x.1.2.2).trans_lt
      (h x.2).2.2.2⟩), by fun_prop⟩, fun x => ?_, fun x => ?_⟩⟩⟩, fun p => rfl⟩
  · refine h.symm_apply_eq.2 (Eq.trans ?_ (hι _).symm)
    exact Prod.ext rfl (Subtype.ext (zero_mul _))
  · simp

section Lagrangian

open AlgebraicTopology FurtherTheory.SolidTorus Manifold.FlatTorus

variable {S : DecoratedSurface C} (M : DecoratedCobordism DecoratedSurface.empty S)

/-- The surface `S` with another Lagrangian subspace. -/
def withLagrangian (S : DecoratedSurface C)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L) : DecoratedSurface C :=
  { S with
    lagrangian := L
    isLagrangian := hL }

/-- The filling `M` of `S` as a filling of `S` with another Lagrangian subspace, of weight `n`. -/
def changeLagrangian (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L) (n : ℤ) :
    DecoratedCobordism DecoratedSurface.empty (withLagrangian S L hL) where
  toBordismB := M.toBordismB
  graph := { M.graph with }
  weight := n

/-- In homology the condition is that of the source: a spine, the weight `0`, and for the Lagrangian
subspace the kernel of the map from the homology of the surface to that of the handlebody. -/
theorem isSpineHandlebody_iff_ker
    {D : singularCohomologyB ℝ S.surface.carrier ℝ 1 ≃ₗ[ℝ] Checks.HomologyOne S.surface.carrier}
    (hD : Checks.IsDuality S.surface D) :
    M.IsSpineHandlebody ↔ M.graph.IsSpine ∧ M.weight = 0 ∧
      S.lagrangian.map D.toLinearMap =
        LinearMap.ker (Checks.HomologyOne.map M.toBordismB.outEnd) := by
  rw [← Checks.map_pushLagrangian_bot M.toBordismB hD,
    (Submodule.map_injective_of_injective D.injective).eq_iff, and_comm (a := M.weight = 0)]
  exact Iff.rfl

/-- A filling with a spine is a standard handlebody for exactly one Lagrangian subspace of its
surface. -/
theorem existsUnique_lagrangian (hM : M.graph.IsSpine) :
    ∃! L, ∃ hL, (changeLagrangian M L hL 0).IsSpineHandlebody := by
  obtain ⟨β, hβ, h0⟩ := (DecoratedSurface.empty (C := C)).isLagrangian
  obtain ⟨ω, hω, -⟩ := S.isLagrangian
  exact ⟨_, ⟨⟨ω, hω, M.toBordismB.isLagrangianB_pushLagrangian hβ hω h0⟩, hM, rfl, rfl⟩,
    fun _ ⟨_, h⟩ => h.2.1⟩

/-- Over a surface without first cohomology, as the sphere, only the weight is left. -/
theorem isSpineHandlebody_iff_weight
    [Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1)] (hM : M.graph.IsSpine) :
    M.IsSpineHandlebody ↔ M.weight = 0 :=
  ⟨fun h => h.2.2, fun h => ⟨hM, Subsingleton.elim _ _, h⟩⟩

/-- Example and non-example: the ball with the diameter is a standard handlebody for the weight `0`
alone. -/
theorem isSpineHandlebody_ballDiameter_iff (r : ℕ) [NeZero r] (B : CGP.UnitBall.Model) (n : ℤ) :
    (ballDiameter B r n).IsSpineHandlebody ↔ n = 0 :=
  have : Subsingleton (singularCohomologyB ℝ (ballSurface r).surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  isSpineHandlebody_iff_weight _ (isSpine_ballDiameter r B n)

/-- Example and non-example: the ball with one vertex and `n` edges to `n` points of the sphere is a
standard handlebody with its graph as a spine for `n ≤ 3` alone. -/
theorem isSpineHandlebody_ballStar_iff (B : CGP.UnitBall.Model) {n : ℕ} (X : Fin n → C)
    (f : 𝟙_ C ⟶ (FurtherTheory.BallStar.graph n).baseColour X 0 true) :
    (FurtherTheory.BallStar.ballStar B X f 0).IsSpineHandlebody ↔ n ≤ 3 := by
  have : Subsingleton (singularCohomologyB ℝ
      (FurtherTheory.BallStar.starSurface X).surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  exact ⟨fun h => (isSpine_ballStar_iff B X f).1 h.1, fun h =>
    (isSpineHandlebody_iff_weight _ ((isSpine_ballStar_iff B X f).2 h)).2 rfl⟩

/-- The circle of the torus that bounds the disc, in the solid torus. -/
theorem outEnd_circleSlice (x : circle.carrier) :
    solid.outEnd (circleSlice x) = solidProd.symm (disc.outEnd x, 1) := by
  refine solidProd.injective ((toProd_outCollar_prodCircleBordism disc CircleChart.empty.prod
    CircleChart.empty.isProd.1 CircleChart.flat.prod CircleChart.flat.isProd.1 _ _).trans ?_)
  rw [show CircleChart.flat.prod (circleSlice x) = (x, 1) from circleProd.apply_symm_apply _]
  exact (solidProd.apply_symm_apply _).symm

/-- A class of the torus extends to the solid torus when it vanishes on the circle that bounds the
disc. -/
theorem pushLagrangian_solid : solid.pushLagrangian ⊥ = Submodule.span ℝ {windingClassTwo ℝ} := by
  obtain ⟨β, hβ, h0⟩ := ExtendedSurface.empty.isLagrangian
  have h := solid.isLagrangianB_pushLagrangian hβ (isIntersectionForm_flatTorus_periodForm ℝ) h0
  have hle : solid.pushLagrangian ⊥ ≤ Submodule.span ℝ {windingClassTwo ℝ} := by
    rintro _ ⟨c, -, rfl⟩
    have := Metric.contractibleSpace_closedBall (x := (0 : ℂ)) (r := 1) zero_le_one
    have := (isStandardDisc_val.1.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr isStandardDisc_val.2.1)).contractibleSpace
    have := subsingleton_singularCohomology_of_contractibleSpace ℝ disc.carrier ℝ one_ne_zero
    let slice : C(circle.carrier, flatTorusExtended.surface.carrier) := circleSlice
    let g : C(disc.carrier, solid.carrier) :=
      ⟨fun d => solidProd.symm (d, 1), solidProd.symm.continuous.comp
        (continuous_id.prodMk continuous_const)⟩
    have hg : solid.outEnd.comp slice = g.comp disc.outEnd :=
      ContinuousMap.ext outEnd_circleSlice
    refine (ker_map_circleSlice ℝ).le (LinearMap.mem_ker.2 ?_)
    show singularCohomologyB.map ℝ ℝ 1 slice _ = 0
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hg, singularCohomologyB.map_comp,
      LinearMap.comp_apply, Subsingleton.elim (singularCohomologyB.map ℝ ℝ 1 g c) 0, map_zero]
  exact le_antisymm hle (h.2 _ hle
    (isLagrangian_periodForm_span_singleton (K := ℝ) (windingClassTwo_ne_zero ℝ)).1)

/-- Value: the solid torus with its core is a standard handlebody when its weight is `0` and the
Lagrangian subspace of the torus is the line of the classes that vanish on the circle that bounds
the disc. -/
theorem isSpineHandlebody_solidTorus_iff (X : C)
    (L : Submodule ℝ (singularCohomologyB ℝ flatTorus.carrier ℝ 1)) (hL : flatTorus.IsLagrangianB L)
    (n : ℤ) :
    (changeLagrangian (solidTorus X 0) L hL n).IsSpineHandlebody ↔
      L = Submodule.span ℝ {windingClassTwo ℝ} ∧ n = 0 := by
  rw [← pushLagrangian_solid]
  exact ⟨And.right, And.intro (isSpine_solidTorus X 0)⟩

/-- Non-example: over the torus with the line of the other winding class the solid torus with its
core is no standard handlebody. -/
theorem not_isSpineHandlebody_windingClassOne (X : C)
    (hL : flatTorus.IsLagrangianB (Submodule.span ℝ {windingClassOne ℝ})) (n : ℤ) :
    ¬ (changeLagrangian (solidTorus X 0) _ hL n).IsSpineHandlebody := by
  intro h
  have h1 : windingClassOne ℝ ∈ Submodule.span ℝ {windingClassTwo ℝ} :=
    ((isSpineHandlebody_solidTorus_iff X _ hL n).1 h).1.le (Submodule.mem_span_singleton_self _)
  rw [← ker_map_circleSlice, ker_map_circleSlice_eq_ker_periodOne, LinearMap.mem_ker,
    periodOne_windingClassOne] at h1
  exact one_ne_zero h1

end Lagrangian

section SmallCircle

open AlgebraicTopology FurtherTheory.SolidTorus Manifold Manifold.FlatTorus
open scoped ContDiff

/-- The cube, shrunk into the tube round the circle. -/
def shrink (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 4, 1 / 2, 1 / 2) + (1 / 8 : ℝ) • (p - (1 / 2, 1 / 2, 1 / 2))

theorem contDiff_shrink : ContDiff ℝ ∞ shrink := by
  unfold shrink
  fun_prop

theorem shrink_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) :
    shrink p ∈ tube ∧ (around (shrink p)).re < 0 := by
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hp
  dsimp only at h1 h2 h3 h4
  have hre : (around (shrink p)).re = (p.1 - 5 / 2) / 8 := by
    simp [around, shrink]
    ring
  have him : (around (shrink p)).im = (p.2.1 - 1 / 2) / 8 := by
    simp [around, shrink]
    ring
  have hlt := (Complex.norm_le_abs_re_add_abs_im (around (shrink p))).trans_lt
    (show _ < (3 / 8 : ℝ) by
      rw [hre, him, ← lt_sub_iff_add_lt, abs_lt]
      constructor <;> linarith [abs_lt.2 (⟨by linarith, by linarith⟩ :
        -(1 / 16 : ℝ) < (p.2.1 - 1 / 2) / 8 ∧ (p.2.1 - 1 / 2) / 8 < 1 / 16)])
  have hgt := (Complex.abs_re_le_norm (around (shrink p))).trans_lt' (show (3 / 16 : ℝ) < _ by
      rw [hre, lt_abs]
      right
      linarith)
  refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_, by rw [hre]; linarith⟩
  have h7 : |(across (shrink p)).re| < 1 / 2 := by
    simp only [across, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero, abs_lt]
    constructor <;> linarith
  have h8 : |(across (shrink p)).im| < 1 / 2 := by
    have : (across (shrink p)).im = (1 / 2 - p.2.2) / 8 := by
      simp [across, shrink]
      ring
    rw [this, abs_lt]
    constructor <;> linarith
  linarith

theorem preservesAt_shrink (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) shrink p := by
  refine preservesAt_space_of_det3_pos ?_
  have h : HasFDerivAt shrink ((1 / 8 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p :=
    (((hasFDerivAt_id p).sub_const _).const_smul (1 / 8 : ℝ)).const_add _
  rw [h.fderiv]
  simp [det3]

/-- The solid torus with a small circle, coloured by `X`. -/
def smallCircle (X : C) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      (DecoratedSurface.ofExtended flatTorusExtended) where
  toBordismB := solid
  graph :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := Diagram.roundAnnulus X true
      nhd := openCube
      chart := fun _ => FurtherTheory.SolidTorus.chart ∘ shrink
      isOpen_nhd := isOpen_openCube
      support_subset_nhd := inter_subset_right
      contMDiffOn_chart := fun _ p hp => ((contMDiffAt_chart (shrink_mem hp).1).comp p
        contDiff_shrink.contMDiff.contMDiffAt).contMDiffWithinAt
      injOn_chart := fun _ p hp q hq h => by
        have := injOn_chart (shrink_mem hp).1 (shrink_mem hq).1 h
        simpa [shrink] using this
      preservesAt_chart := fun _ p hp => (preservesAt_chart (shrink_mem hp).1).comp
        (preservesAt_shrink p) ((contMDiffAt_chart (shrink_mem hp).1).mdifferentiableAt (by simp))
        (contDiff_shrink.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_top := fun p hp => (Set.notMem_empty p hp).elim }
  weight := 0

/-- Non-example: a small circle in the solid torus has its homotopy type and is no spine. -/
theorem not_isSpine_smallCircle (X : C) : ¬ (smallCircle X).graph.IsSpine := by
  rintro ⟨-, h, hh⟩
  have hd (d : disc.carrier) : solidProd.symm (d, 1) ∉ (smallCircle X).graph.support := by
    rintro ((hx | ⟨_, ⟨p, hp, -⟩, -⟩) | ⟨_, ⟨p, hp, -⟩, -⟩)
    · obtain ⟨_, p, ⟨-, hp⟩, he⟩ := mem_iUnion.1 hx
      have h1 : PlanarDomain.dir (around (shrink p)) = 1 :=
        congrArg Prod.snd (solidProd.symm.injective he)
      have h2 := (shrink_mem hp).2
      rw [← PlanarDomain.norm_mul_dir (around_ne_zero (shrink_mem hp).1), h1] at h2
      simp at h2
      exact (norm_nonneg _).not_gt h2
    · exact hp.elim
    · exact hp.elim
  let g : C(disc.carrier, flatTorus.carrier) :=
    ⟨fun d => (h ⟨solidProd.symm (d, 1), hd d⟩).1.1, by
      have : Continuous fun d : disc.carrier => solidProd.symm (d, 1) :=
        solidProd.symm.continuous.comp (continuous_id.prodMk continuous_const)
      fun_prop⟩
  let slice : C(circle.carrier, flatTorus.carrier) := circleSlice
  have hg : slice = g.comp disc.outEnd := by
    ext1 x
    exact (congrArg (fun q => q.1.1) (hh ⟨_, hd _⟩ ⟨circleSlice x, fun ⟨_, hp, _⟩ => hp.elim⟩
      (outEnd_circleSlice x).symm)).symm
  have := Metric.contractibleSpace_closedBall (x := (0 : ℂ)) (r := 1) zero_le_one
  have := (isStandardDisc_val.1.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr isStandardDisc_val.2.1)).contractibleSpace
  have := subsingleton_singularCohomology_of_contractibleSpace ℝ disc.carrier ℝ one_ne_zero
  have h0 : singularCohomologyB.map ℝ ℝ 1 slice = 0 := by
    rw [hg, singularCohomologyB.map_comp, Subsingleton.elim (singularCohomologyB.map ℝ ℝ 1 g) 0,
      LinearMap.comp_zero]
  have h1 : windingClassOne ℝ ∈ LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 circleSlice) :=
    LinearMap.mem_ker.2 (LinearMap.congr_fun h0 _)
  rw [ker_map_circleSlice_eq_ker_periodOne, LinearMap.mem_ker, periodOne_windingClassOne] at h1
  exact one_ne_zero h1

end SmallCircle

section Ends

open Filter Manifold Topology

/-- The end `b` of a ribbon of the graph of `M` runs into the marked point `p` of the outgoing
surface. -/
def RunsInto {S S' : DecoratedSurface C} (M : DecoratedCobordism S S')
    (b : Fin M.graph.diagram.graph.ribbons × Bool) (p : MarkedPoint C S'.surface) : Prop :=
  ∃ h, Tendsto (fun s => M.graph.chart h (M.graph.diagram.strand b.1 s))
    (𝓝[Ioo 0 1] (level b.2)) (𝓝 (M.toBordismB.outEnd p.pt))

/-- A ribbon that ends at a point of the top face runs into the marked point over it. -/
theorem RunsInto.of_isProductEnd {S S' : DecoratedSurface C} {M : DecoratedCobordism S S'}
    {b : Fin M.graph.diagram.graph.ribbons × Bool} {p : MarkedPoint C S'.surface}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (hv : IsVerticalEnd (M.graph.diagram.strand b.1) (M.graph.diagram.framing b.1) b.2 true
      a.1 a.2.1) (h : M.graph.nhd.Nonempty)
    (hp : IsProductEnd M.toBordismB.outCollar M.graph.nhd (M.graph.chart h) true a p) :
    RunsInto M b p := by
  obtain ⟨-, -, g, k, U, δ, -, haU, hδ, hk, hk01, hlim, hg, -, hq⟩ := hp
  refine ⟨h, fun O hO => mem_map.2 ?_⟩
  have hc : Continuous fun u : ℝ => M.toBordismB.outCollar (halfLineMk u, p.pt) :=
    M.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (continuous_halfLineMk.prodMk continuous_const)
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds hO)
  have hδ' : 0 < min δ ε := lt_min hδ hε
  obtain ⟨η, hη, hcov⟩ := CGP.exists_eq_height_near_face hδ'
    (hk.mono (Ioo_subset_Ioo_right (min_le_left _ _)))
    (fun u hu => hk01 u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩) true hlim
  have hcont : Tendsto (fun s => (M.graph.diagram.strand b.1 s).2.2) (𝓝[Ioo 0 1] (level b.2))
      (𝓝 1) := by
    have h1 := ((M.graph.diagram.strand_contDiff b.1).continuous.snd.snd).tendsto (level b.2)
    rw [hv.1] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono _ Ioo_subset_Icc_self hv.2.2,
    hcont.eventually_const_lt (show 1 - η < 1 by linarith [hη.1])] with s hs hsv hsη
  have hcube := M.graph.diagram.strand_mem_openCube b.1 s (Ioo_subset_Icc_self hs) fun e _ he => by
    cases e
    · exact hs.1.ne' he
    · exact hs.2.ne he
  obtain ⟨u, hu, hku⟩ := hcov (1 - (M.graph.diagram.strand b.1 s).2.2)
    ⟨by linarith [hcube.2.2], by linarith⟩
  have hz : M.graph.diagram.strand b.1 s = (a.1.1, a.1.2, k u) :=
    Prod.ext hsv.1 (Prod.ext hsv.2.1 (by rw [hku]; simp [level, outward]))
  have huδ : u ∈ Ioo (0 : ℝ) δ := ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  rw [mem_preimage, hz, (hq a.1 haU u huδ).2, hg]
  refine hεO ?_
  rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hu.1]
  exact hu.2.trans_le (min_le_right _ _)

/-- Every free end of a filling runs into a marked point with the colour of the ribbon. -/
theorem exists_runsInto {S : DecoratedSurface C} (M : DecoratedCobordism DecoratedSurface.empty S)
    {b : Fin M.graph.diagram.graph.ribbons × Bool} (hb : M.graph.diagram.graph.IsFree b) :
    ∃ p ∈ S.marks, RunsInto M b p ∧ M.graph.diagram.colouring.ribbon b.1 = p.colour := by
  obtain ⟨top, a, ha, hcol, -, hv⟩ := M.graph.diagram.free_end b hb
  cases top
  · obtain ⟨p, hp, -⟩ := M.graph.bottom_end a ha
    exact hp.elim
  · obtain ⟨p, hp, h, hprod⟩ := M.graph.top_end a ha
    exact ⟨p, hp, .of_isProductEnd hv h hprod, hcol.trans hprod.1⟩

/-- An end runs into one marked point at most. -/
theorem RunsInto.unique {S S' : DecoratedSurface C} {M : DecoratedCobordism S S'}
    {b : Fin M.graph.diagram.graph.ribbons × Bool} {p q : MarkedPoint C S'.surface}
    (hp : p ∈ S'.marks) (hq : q ∈ S'.marks) (h : RunsInto M b p) (h' : RunsInto M b q) :
    p = q := by
  have : (𝓝[Ioo (0 : ℝ) 1] (level b.2)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    cases b.2 <;> simp [level]
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  exact S'.injOn_pt hp hq
    (congrArg Prod.snd (M.toBordismB.injective_outCollar (tendsto_nhds_unique h h')))

/-- The colourings are the labellings of the source: an edge that runs into a marked point has the
colour of that point, and nothing else is asked. -/
theorem mem_edgeColourings_iff {S : DecoratedSurface C}
    (M : DecoratedCobordism DecoratedSurface.empty S) {ι : Type*} (V : ι → C)
    (c : Fin M.graph.diagram.graph.ribbons → ι) :
    c ∈ M.edgeColourings V ↔ ∀ p ∈ S.marks, ∀ b, M.graph.diagram.graph.IsFree b →
      RunsInto M b p → V (c b.1) = p.colour := by
  refine ⟨fun hc p hp b hb hbp => ?_, fun hc b hb => ?_⟩
  · obtain ⟨q, hq, hbq, hcol⟩ := exists_runsInto M hb
    obtain rfl := hbp.unique hp hq hbq
    exact (hc b hb).trans hcol
  · obtain ⟨p, hp, hbp, hcol⟩ := exists_runsInto M hb
    exact (hc p hp b hb hbp).trans hcol.symm

end Ends

/-- A circle without vertices may have every colour of the list. -/
theorem edgeColourings_unknot {ι : Type*} (X : C) (V : ι → C) :
    (DecoratedCobordismTest.unknot X true 0).edgeColourings V = univ :=
  eq_univ_of_forall fun c b hb => absurd hb.1 (by
    simp [DecoratedCobordismTest.unknot, Diagram.roundAnnulus, annulusGraph])

/-- The core circle of the solid torus may have every colour of the list, each of them
admissible: the basis of the space of the torus has a vector for each. -/
theorem admissibleColourings_solidTorus {ι : Type*} (X : C) (V : ι → C) :
    (FurtherTheory.SolidTorus.solidTorus X 0).edgeColourings V = univ ∧
      (FurtherTheory.SolidTorus.solidTorus X 0).admissibleColourings V = univ :=
  ⟨edgeColourings_unknot X V, eq_univ_of_forall fun c =>
    And.intro (eq_univ_iff_forall.1 (edgeColourings_unknot X V) c) fun v => v.elim0⟩

/-- The diameter keeps the colour of its two ends. -/
theorem edgeColourings_ballDiameter (r : ℕ) [NeZero r] (B : CGP.UnitBall.Model) :
    (ballDiameter B r 0).edgeColourings (fun X : WeightModuleB r => X) =
      {fun _ => typicalModule r 0} := by
  refine Set.ext fun c => ⟨fun hc => funext fun ρ => ?_, ?_⟩
  · exact hc (ρ, true) (RibbonGraphB.strandGraph_isFree true _)
  · rintro rfl b -
    rfl

/-- The tripod keeps the colours of its three ends. -/
theorem edgeColourings_ballTripod {ι : Type*} {V : ι → C} (hV : Function.Injective V)
    (B : CGP.UnitBall.Model) (a : Fin 3 → ι)
    (f : 𝟙_ C ⟶ Tripod.graph.baseColour (fun i => V (a i)) 0 true) :
    (ballTripod B (fun i => V (a i)) f 0).edgeColourings V = {a} :=
  Set.ext fun _ => ⟨fun hc => funext fun i => hV (hc (i, true) ((Tripod.isFree_iff _).2 rfl)),
    fun hc b _ => congrArg V (congrFun hc b.1)⟩

/-- The colour of the diameter is admissible. -/
theorem admissibleColourings_ballDiameter (r : ℕ) [NeZero r] (B : CGP.UnitBall.Model) :
    (ballDiameter B r 0).admissibleColourings (fun X : WeightModuleB r => X) =
      {fun _ => typicalModule r 0} := by
  rw [← edgeColourings_ballDiameter r B]
  exact Set.ext fun c => ⟨And.left, fun hc => And.intro hc fun v => v.elim0⟩

/-- The number of colourings by different colours, if there is one: each edge without an end at a
marked point may have every colour of the list, the others have one each. -/
theorem natCard_edgeColourings {S S' : DecoratedSurface C} (M : DecoratedCobordism S S') {ι : Type*}
    {V : ι → C} (hV : Function.Injective V) (hM : (M.edgeColourings V).Nonempty) :
    Nat.card (M.edgeColourings V) = Nat.card ι ^
      Nat.card {r : Fin M.graph.diagram.graph.ribbons //
        ∀ e, ¬ M.graph.diagram.graph.IsFree (r, e)} := by
  classical
  obtain ⟨c₀, hc₀⟩ := hM
  rw [← Nat.card_fun]
  refine Nat.card_congr
    { toFun := fun c r => c.1 r
      invFun := fun f => ⟨fun r => if h : ∀ e, ¬ M.graph.diagram.graph.IsFree (r, e) then f ⟨r, h⟩
        else c₀ r, fun b hb => (congrArg V (dif_neg fun h => h b.2 hb)).trans (hc₀ b hb)⟩
      left_inv := fun c => Subtype.ext (funext fun r => ?_)
      right_inv := fun f => funext fun r => dif_pos r.2 }
  by_cases h : ∀ e, ¬ M.graph.diagram.graph.IsFree (r, e)
  · exact dif_pos h
  · obtain ⟨e, he⟩ := not_forall_not.1 h
    exact (dif_neg h).trans (hV ((hc₀ (r, e) he).trans (c.2 (r, e) he).symm))

/-- The colourings that index a vector of the graph basis are admissible, so that the index of the
basis is that of the admissible colourings alone. -/
theorem nonempty_equiv_admissible (k : Type) [Field k] [Preadditive C] [Linear k C]
    {S : DecoratedSurface C} (M : DecoratedCobordism DecoratedSurface.empty S) {ι : Type*}
    (V : ι → C) :
    Nonempty ((Σ c : M.edgeColourings V, ∀ v, Fin (Module.finrank k
        (M.graph.diagram.graph.baseColour (fun r => V (c.1 r)) v false ⟶
          M.graph.diagram.graph.baseColour (fun r => V (c.1 r)) v true))) ≃
      Σ c : M.admissibleColourings V, ∀ v, Fin (Module.finrank k
        (M.graph.diagram.graph.baseColour (fun r => V (c.1 r)) v false ⟶
          M.graph.diagram.graph.baseColour (fun r => V (c.1 r)) v true))) :=
  ⟨{ toFun := fun x => ⟨⟨x.1.1, x.1.2, fun v => Module.nontrivial_of_finrank_pos (x.2 v).pos⟩, x.2⟩
     invFun := fun x => ⟨⟨x.1.1, x.1.2.1⟩, x.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

section QuantumSl2

open QuantumSl2 QuantumSl2.VerlindeCat

/-- The source's rule for the colours of three edges at a vertex, with `p = K + 2`. -/
def IsAdmissibleTriple (K i j l : ℕ) : Prop :=
  Even (i + j + l) ∧ (i ≤ j + l ∧ j ≤ i + l ∧ l ≤ i + j) ∧ i + j + l ≤ 2 * K

variable {k : Type} [Field k] {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)
  [RightRigidCategory (VerlindeCat s)]

/-- There is a non-zero morphism at a vertex with three edges whose colours are `W_i`, `W_j`, `W_l`
or their duals exactly when the colours obey the rule. -/
theorem nontrivial_hom_iff_isAdmissibleTriple {K : ℕ} (hK : K + 2 = ℓ) {i j l : ℕ} (hi : i ≤ K)
    (hj : j ≤ K) (hl : l ≤ K) {X Y Z : VerlindeCat s} (eX : Nonempty (X ≅ weylSeq hℓ hs i))
    (eY : Nonempty (Y ≅ weylSeq hℓ hs j)) (eZ : Nonempty (Z ≅ weylSeq hℓ hs l)) :
    Nontrivial (𝟙_ (VerlindeCat s) ⟶ X ⊗ (Y ⊗ Z)) ↔ IsAdmissibleTriple K i j l := by
  obtain ⟨eX⟩ := eX
  obtain ⟨eY⟩ := eY
  obtain ⟨eZ⟩ := eZ
  rw [(Linear.homCongr k (Iso.refl (𝟙_ (VerlindeCat s)))
      (eX ⊗ᵢ (eY ⊗ᵢ eZ))).toEquiv.nontrivial_congr, nontrivial_iff_exists_ne 0,
    FurtherTheory.HandlebodySpine.exists_unit_hom_ne_zero_iff hℓ hs K hK i j l hi hj hl,
    IsAdmissibleTriple]
  tauto

/-- For quantum `sl₂` the notion gives back the source's colourings: the admissible colourings of a
uni-trivalent spine by the simple objects `W_0, …, W_K` are those that extend the colours of the
marks and obey the rule at every vertex. -/
theorem admissibleColourings_quantumSl2 {K : ℕ} (hK : K + 2 = ℓ)
    {S : DecoratedSurface (VerlindeCat s)} {M : DecoratedCobordism DecoratedSurface.empty S}
    (hM : IsUniTrivalent M) :
    M.admissibleColourings (fun i : Fin (K + 1) => weylSeq hℓ hs i) =
      {c | (∀ b, M.graph.diagram.graph.IsFree b →
          weylSeq hℓ hs (c b.1) = M.graph.diagram.colouring.ribbon b.1) ∧
        ∀ v b₁ b₂ b₃, M.graph.diagram.graph.legs v true = [b₁, b₂, b₃] →
          IsAdmissibleTriple K (c b₁.1) (c b₂.1) (c b₃.1)} := by
  refine Set.ext fun c => and_congr_right fun _ => forall_congr' fun v => ?_
  have hleg : ∀ b, Nonempty (M.graph.diagram.graph.legColour
      (fun r => (weylSeq hℓ hs (c r) : VerlindeCat s)) false b ≅ weylSeq hℓ hs (c b.1)) := by
    intro b
    unfold RibbonGraphB.legColour
    split_ifs
    · exact ⟨Iso.refl _⟩
    · exact FurtherTheory.HandlebodySpine.nonempty_rightDual_weylSeq_iso hℓ hs K hK _ (by omega)
  obtain ⟨b₁, b₂, b₃, hb⟩ := List.length_eq_three.1 (hM v).2
  have hle : ∀ b : Fin M.graph.diagram.graph.ribbons × Bool, (c b.1 : ℕ) ≤ K := fun b => by omega
  have key := nontrivial_hom_iff_isAdmissibleTriple hℓ hs hK (hle b₁) (hle b₂) (hle b₃)
    (hleg b₁) (hleg b₂) (hleg b₃)
  rw [RibbonGraphB.baseColour, RibbonGraphB.baseColour, (hM v).1, hb]
  refine key.trans ⟨fun h b₁' b₂' b₃' h' => ?_, fun h => h b₁ b₂ b₃ rfl⟩
  simp only [List.cons.injEq, and_true] at h'
  obtain ⟨rfl, rfl, rfl⟩ := h'
  exact h

/-- Value: the tripod whose ends have the colours `W_i`, `W_j`, `W_l` has one admissible colouring,
by these three, when they obey the rule, and otherwise none. -/
theorem admissibleColourings_ballTripod {K : ℕ} (hK : K + 2 = ℓ) (B : CGP.UnitBall.Model)
    (a c : Fin 3 → Fin (K + 1))
    (f : 𝟙_ (VerlindeCat s) ⟶ Tripod.graph.baseColour (fun i => weylSeq hℓ hs (a i)) 0 true) :
    c ∈ (ballTripod B (fun i => weylSeq hℓ hs (a i)) f 0).admissibleColourings
        (fun i : Fin (K + 1) => weylSeq hℓ hs i) ↔
      c = a ∧ IsAdmissibleTriple K (a 0) (a 1) (a 2) := by
  rw [admissibleColourings_quantumSl2 hℓ hs hK
    (isUniTrivalent_ballTripod B (fun i => weylSeq hℓ hs (a i)) f 0)]
  constructor
  · rintro ⟨hc, hv⟩
    have hca : c = a := funext fun i => Fin.ext <| eq_of_nonempty_weylSeq_iso hℓ hs _ _ (by omega)
      (by omega) ⟨eqToIso (hc (i, true) ((Tripod.isFree_iff _).2 rfl))⟩
    have := hv (0 : Fin 1) ((0 : Fin 3), false) ((1 : Fin 3), false) ((2 : Fin 3), false) rfl
    exact ⟨hca, hca ▸ this⟩
  · rintro ⟨rfl, h⟩
    refine ⟨fun b _ => rfl, fun v b₁ b₂ b₃ hb => ?_⟩
    have hb' : [((0 : Fin 3), false), (1, false), (2, false)] = [b₁, b₂, b₃] := hb
    cases hb'
    exact h

/-- The two notions differ: the tripod whose three ends have the colour `W_1` has one colouring that
extends these colours, and no admissible one. -/
theorem admissibleColourings_ballTripod_one {K : ℕ} (hK : K + 2 = ℓ) (h1 : 1 ≤ K)
    (B : CGP.UnitBall.Model) (f : 𝟙_ (VerlindeCat s) ⟶
      Tripod.graph.baseColour (fun _ => weylSeq hℓ hs 1) 0 true) :
    ((ballTripod B (fun _ => weylSeq hℓ hs 1) f 0).edgeColourings
        (fun i : Fin (K + 1) => weylSeq hℓ hs i)).Nonempty ∧
      (ballTripod B (fun _ => weylSeq hℓ hs 1) f 0).admissibleColourings
        (fun i : Fin (K + 1) => weylSeq hℓ hs i) = ∅ := by
  refine ⟨⟨fun _ => ⟨1, by omega⟩, fun b _ => rfl⟩, Set.eq_empty_of_forall_notMem fun c hc => ?_⟩
  obtain ⟨-, h, -⟩ := (admissibleColourings_ballTripod hℓ hs hK B (fun _ => ⟨1, by omega⟩) c f).1 hc
  exact (by decide : ¬ Even (1 + 1 + 1)) h

/-- The source's exceptional case, a sphere with one point: its spine, one edge from one vertex, has
an admissible colouring for the colour `W_0` of the point alone. -/
theorem admissibleColourings_ballStar_one {K : ℕ} (hK : K + 2 = ℓ) (B : CGP.UnitBall.Model)
    (a c : Fin 1 → Fin (K + 1)) (f : 𝟙_ (VerlindeCat s) ⟶
      (FurtherTheory.BallStar.graph 1).baseColour (fun i => weylSeq hℓ hs (a i)) 0 true) :
    c ∈ (FurtherTheory.BallStar.ballStar B (fun i => weylSeq hℓ hs (a i)) f 0).admissibleColourings
        (fun i : Fin (K + 1) => weylSeq hℓ hs i) ↔
      c = a ∧ a 0 = 0 := by
  obtain ⟨e0⟩ := nonempty_weylSeq_zero_iso hℓ hs
  have hhom : Nontrivial (𝟙_ (VerlindeCat s) ⟶ weylSeq hℓ hs (a 0)) ↔ a 0 = 0 := by
    rw [(Linear.homCongr k e0.symm (Iso.refl (weylSeq hℓ hs (a 0)))).toEquiv.nontrivial_congr]
    refine ⟨fun ⟨g, g', hg⟩ => ?_, fun h => ?_⟩
    · by_contra h0
      have h0' : 0 ≠ ((a 0 : Fin (K + 1)) : ℕ) := fun h => h0 (Fin.ext h.symm)
      exact hg ((hom_weylSeq_eq_zero hℓ hs h0' (by omega) (by omega) g).trans
        (hom_weylSeq_eq_zero hℓ hs h0' (by omega) (by omega) g').symm)
    · rw [h]
      exact ⟨𝟙 _, 0, id_weylSeq_ne_zero hℓ hs K hK 0⟩
  constructor
  · rintro ⟨hc, hv⟩
    have hca : c = a := funext fun i => Fin.ext <| eq_of_nonempty_weylSeq_iso hℓ hs _ _ (by omega)
      (by omega) ⟨eqToIso (hc (i, true) ((FurtherTheory.BallStar.isFree_iff _).2 rfl))⟩
    subst hca
    exact ⟨rfl, hhom.1 (hv (0 : Fin 1))⟩
  · rintro ⟨rfl, h⟩
    exact ⟨fun b _ => rfl, fun _ => hhom.2 h⟩

end QuantumSl2

/-- Recolouring keeps manifold, weight and core curves. -/
theorem recolour_data {S S' : DecoratedSurface (WeightModuleB 2)} (M : DecoratedCobordism S S')
    (χ : M.graph.diagram.graph.Colouring (WeightModuleB 2))
    (h : ∀ b, M.graph.diagram.graph.IsFree b →
      χ.ribbon b.1 = M.graph.diagram.colouring.ribbon b.1) :
    (M.recolour χ h).toBordismB = M.toBordismB ∧ (M.recolour χ h).weight = M.weight ∧
      (M.recolour χ h).graph.diagram.strand = M.graph.diagram.strand :=
  ⟨rfl, rfl, rfl⟩

/-- The unknot recoloured by `Y` is the unknot of the colour `Y` and the same weight, and no other:
it is diffeomorphic to the unknot of the colour `Z` and the weight `m` for `Z = Y` and the same
weight alone. -/
theorem isDiffeomorphic_recolour_roundUnknot_iff (X Y Z : C) (n m : ℤ) :
    ((DecoratedCobordism.roundUnknot X true n).recolour ⟨fun _ => Y, fun c => c.elim0⟩
        fun _ hb => absurd hb.1.symm Bool.false_ne_true).IsDiffeomorphic
      (DecoratedCobordism.roundUnknot Z true m) ↔ Y = Z ∧ n = m :=
  DecoratedCobordismTest.isDiffeomorphic_unknot_iff Y Z true n m

/-- Value: the solid torus whose core is recoloured by `Y` is the solid torus with a core of the
colour `Y`. -/
theorem recolour_solidTorus (X Y : C) (n : ℤ) :
    (FurtherTheory.SolidTorus.solidTorus X n).recolour ⟨fun _ => Y, fun c => c.elim0⟩
        (fun _ hb => absurd hb.1.symm Bool.false_ne_true) =
      FurtherTheory.SolidTorus.solidTorus Y n :=
  rfl

/-- Value: the ball with a tripod, recoloured by another morphism at the vertex, is the ball with
the tripod of this morphism. -/
theorem recolour_ballTripod (B : CGP.UnitBall.Model) (X : Fin 3 → C)
    (f g : 𝟙_ C ⟶ Tripod.graph.baseColour X 0 true) (n : ℤ) :
    (ballTripod B X f n).recolour (Tripod.diagram X g).colouring (fun _ _ => rfl) =
      ballTripod B X g n :=
  rfl

/-- The ends of the diameter fix its colour, so that no recolouring changes it. -/
theorem recolour_ballDiameter (r : ℕ) [NeZero r] (B : CGP.UnitBall.Model) (n : ℤ)
    (χ : (ballDiameter B r n).graph.diagram.graph.Colouring (WeightModuleB r))
    (h : ∀ b, (ballDiameter B r n).graph.diagram.graph.IsFree b →
      χ.ribbon b.1 = (ballDiameter B r n).graph.diagram.colouring.ribbon b.1) :
    (ballDiameter B r n).recolour χ h = ballDiameter B r n := by
  obtain ⟨ribbon, coupon⟩ := χ
  obtain rfl : ribbon = (ballDiameter B r n).graph.diagram.colouring.ribbon :=
    funext fun ρ => h (ρ, true) (RibbonGraphB.strandGraph_isFree true _)
  obtain rfl : coupon = (ballDiameter B r n).graph.diagram.colouring.coupon :=
    funext fun c => c.elim0
  rfl

/-- A recoloured spine is a spine, and no recolouring makes a spine of another graph. -/
theorem isSpine_recolour_iff {S : DecoratedSurface C}
    (M : DecoratedCobordism DecoratedSurface.empty S) (χ : M.graph.diagram.graph.Colouring C)
    (h : ∀ b, M.graph.diagram.graph.IsFree b →
      χ.ribbon b.1 = M.graph.diagram.colouring.ribbon b.1) :
    (M.recolour χ h).graph.IsSpine ↔ M.graph.IsSpine :=
  Iff.rfl

/-- Recolouring with the own colouring changes nothing. -/
theorem recolour_self {S S' : DecoratedSurface C} (M : DecoratedCobordism S S') :
    M.recolour M.graph.diagram.colouring (fun _ _ => rfl) = M :=
  rfl

end DGGPR.SpineHandlebodyTest

end
