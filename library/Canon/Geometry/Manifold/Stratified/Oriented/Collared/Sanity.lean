/-
Tests for stratified bordisms.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Collared
import Canon.Geometry.Manifold.Stratified.Oriented.Cylinder
import Canon.Geometry.Manifold.Stratified.Oriented.DisjointUnion
import Canon.Geometry.Manifold.Stratified.Oriented.Sanity
import Canon.Lemmas.OrientedStratified.Circle
import Canon.Lemmas.OrientedStratified.ModelsTopOriented
import Canon.Lemmas.OrientedStratified.SignRigidity
import Canon.Lemmas.OrientedStratified.UnitLine

/-!
# Examples of stratified bordisms

Cylinders are bordisms, and a circle with a signed point is one from nothing to nothing; the line
is no closed manifold and the interval no bordism from one point to nothing. The collars carry the
orientations: the incoming one that of the source followed by the inward direction, the outgoing
one the opposite. Equivalence is reflexive, symmetric and transitive; it ignores the orientation
of the manifold, and for two points it separates the cylinder from the cylinder with the two
outgoing ends exchanged, although these are isomorphic, and a circle with a positive point is
not equivalent to one with a negative point. Only the germs of the collars count: a cylinder
with an incoming collar shortened away from the boundary is equivalent to the cylinder.
-/

noncomputable section

namespace OrientedStratified.Sanity

open Set Filter Topology TopologicalSpace SignedModel

/-- Every closed stratified manifold has the cylinder as a bordism to itself. -/
theorem exists_cylinder {n : ℕ} (M : Closed.{0} n) :
    ∃ W : Bord M M, ∃ h : W.carrier ≃ₜ M.carrier × unitInterval, ∀ y : M.carrier,
      h (W.inCollar.toFun (y, halfLineZero)) = (y, 0) ∧
        h (W.outCollar.toFun (y, halfLineZero)) = (y, 1) :=
  ⟨Bord.cylinder M, Homeomorph.refl _,
    fun y => ⟨Cylinder.collarMap_zero M.toMfd false y, Cylinder.collarMap_zero M.toMfd true y⟩⟩

/-- A point of either collar is interior exactly when it is off the boundary slice. -/
theorem collar_mem_interior_iff {n : ℕ} {M N : Closed.{0} n} (W : Bord M N)
    (y : M.carrier) (z : N.carrier) (t : (Ici 0 : Set ℝ)) :
    (W.inCollar.toFun (y, t) ∈ W.strat.interior ↔ 0 < (t : ℝ)) ∧
      (W.outCollar.toFun (z, t) ∈ W.strat.interior ↔ 0 < (t : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [Stratification.mem_interior_iff_of_isOrientedIsoAt (W.inCollar.isOrientedIsoAt _),
      Stratification.mem_interior_prodHalf_iff]
  · rw [Stratification.mem_interior_iff_of_isOrientedIsoAt (W.outCollar.isOrientedIsoAt _),
      Stratification.interior_rev, Stratification.mem_interior_prodHalf_iff]

/-- The incoming boundary is filtered as the source, shifted up by one dimension. -/
theorem inCollar_mem_stratum_iff {n : ℕ} {M N : Closed.{0} n} (W : Bord M N) (y : M.carrier)
    (j : ℕ) :
    W.inCollar.toFun (y, halfLineZero) ∈ W.strat.stratum (j + 1) ↔ y ∈ M.strat.stratum j :=
  (Stratification.mem_stratum_iff (W.inCollar.isOrientedIsoAt _).2.1.self_of_nhds (j + 1)).trans
    Stratification.mem_stratumOf_prodSkeleton

/-- The chart of a point of a discrete space with the sign `+`. -/
def discreteChart {X : Type} [TopologicalSpace X] [DiscreteTopology X] (b : X) :
    OpenPartialHomeomorph X (SignedModel (fullSpace 0)) where
  toFun _ := (1, ⟨fun i => i.elim0, trivial⟩)
  invFun _ := b
  source := {b}
  target := {p | p.1 = 1}
  map_source' _ _ := rfl
  map_target' _ _ := rfl
  left_inv' _ hx := hx.symm
  right_inv' p hp := Prod.ext hp.symm (Subtype.ext (funext fun i => i.elim0))
  open_source := isOpen_discrete _
  open_target := (isOpen_discrete {(1 : ℤˣ)}).preimage continuous_fst
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const

/-- The atlas of positive points. -/
def discreteAtlas (G : StructureGroupoid (SignedModel (fullSpace 0))) [ClosedUnderRestriction G]
    (X : Type) [TopologicalSpace X] [DiscreteTopology X] : MaximalAtlas G X :=
  MaximalAtlas.generate (range discreteChart) (fun x => ⟨_, ⟨x, rfl⟩, rfl⟩) (by
    rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    refine StructureGroupoid.mem_of_eventuallyEq fun p hp =>
      ⟨OpenPartialHomeomorph.refl _, StructureGroupoid.id_mem _, trivial, ?_⟩
    filter_upwards [((isOpen_discrete {(1 : ℤˣ)}).preimage continuous_fst).mem_nhds hp.1] with q hq
    exact Prod.ext hq.symm (Subtype.ext (funext fun i => i.elim0)))

theorem isIsoAt_discreteAtlas (G : StructureGroupoid (SignedModel (fullSpace 0)))
    [ClosedUnderRestriction G] {X : Type} [TopologicalSpace X] [DiscreteTopology X] (f : X → X)
    (x : X) : (discreteAtlas G X).IsIsoAt (discreteAtlas G X) f x :=
  ⟨discreteChart x, MaximalAtlas.subset_generate _ _ ⟨x, rfl⟩, discreteChart (f x),
    MaximalAtlas.subset_generate _ _ ⟨f x, rfl⟩, rfl, fun _ hy => congrArg f hy, fun _ _ => rfl⟩

/-- Two positive points. -/
def twoPointsStrat : Stratification fullSpace 0 Bool where
  skeleton _ := univ
  monotone _ _ _ := subset_rfl
  skeleton_top := rfl
  orientation := discreteAtlas _ Bool
  strataAtlas
    | 0 => discreteAtlas _ _
    | j + 1 => MaximalAtlas.generate ∅
        (fun x => absurd trivial (x.2.2 0 j.succ_pos)) fun _ h => absurd h id
  isModel := Or.inl rfl

/-- Two positive points as a closed stratified manifold. -/
def twoPoints : Closed.{0} 0 where
  carrier := Bool
  strat := twoPointsStrat
  isFrontierFinite := ⟨fun A hA B hB ⟨x, hxA, hxB⟩ => by
    rw [closure_discrete] at hxB ⊢
    rw [Stratification.strataIn_eq_of_mem hA hB hxA hxB], Set.toFinite _⟩

/-- The exchange of the two points is an isomorphism. -/
theorem isOrientedIsoAt_not (b : Bool) :
    twoPointsStrat.IsOrientedIsoAt twoPointsStrat not b := by
  refine ⟨isIsoAt_discreteAtlas _ _ _, Eventually.of_forall fun _ _ => Iff.rfl, fun j hj => ?_⟩
  cases j with
  | zero =>
    exact ⟨fun y => ⟨!(y : Bool), trivial, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
      Eventually.of_forall fun _ => rfl, isIsoAt_discreteAtlas _ _ _⟩
  | succ j => exact absurd trivial (hj.2 0 j.succ_pos)

/-- The outgoing collar of the twisted cylinder. -/
def twistedOut : StratifiedEmbedding twoPoints.strat.prodHalf.rev (Bord.cylinder twoPoints).strat :=
  ⟨(Bord.cylinder twoPoints).outCollar.toFun ∘ Prod.map not id,
    fun p =>
      ((isOrientedIsoAt_not p.1).prodHalf p.2).rev.comp
        ((Bord.cylinder twoPoints).outCollar.isOrientedIsoAt _),
    (Bord.cylinder twoPoints).outCollar.injective.comp
    (Function.Injective.prodMap (fun (a b : Bool) h => Bool.not_inj h) Function.injective_id)⟩

/-- The cylinder of two points with its outgoing ends exchanged. -/
def twistedCylinder : Bord twoPoints twoPoints where
  toMfdWithBoundary := (Bord.cylinder twoPoints).toMfdWithBoundary
  compactSpace := (Bord.cylinder twoPoints).compactSpace
  inCollar := (Bord.cylinder twoPoints).inCollar
  outCollar := twistedOut
  disjoint_range := (Bord.cylinder twoPoints).disjoint_range.mono_right
    (range_comp_subset_range (Prod.map not id) (Bord.cylinder twoPoints).outCollar.toFun)
  boundary_eq := by
    rw [(Bord.cylinder twoPoints).boundary_eq]
    congr 1
    refine Subset.antisymm (range_subset_iff.2 fun y => ⟨!(show Bool from y), ?_⟩)
      (range_subset_iff.2 fun y => ⟨!(show Bool from y), rfl⟩)
    show (Bord.cylinder twoPoints).outCollar.toFun (!!(show Bool from y), halfLineZero) = _
    rw [Bool.not_not]

/-- The cylinder of two points is not equivalent to its twisted form: equivalences fix both
boundary parametrisations. -/
theorem not_equiv_twisted : ¬ (Bord.cylinder twoPoints).Equiv twistedCylinder := by
  rintro ⟨h, -, δ, hδ, hin, hout⟩
  let k : Bool × unitInterval ≃ₜ Bool × unitInterval := h
  have h0 : k (true, 0) = (true, 0) := by
    have e := Cylinder.collarMap_zero twoPoints.toMfd false true
    have := hin (true, halfLineZero) hδ
    change k (Cylinder.collarMap twoPoints.toMfd false (true, Cylinder.zeroLine)) =
      Cylinder.collarMap twoPoints.toMfd false (true, Cylinder.zeroLine) at this
    rwa [e] at this
  have h1 : k (true, 1) = (false, 1) := by
    have e := Cylinder.collarMap_zero twoPoints.toMfd true true
    have e' := Cylinder.collarMap_zero twoPoints.toMfd true false
    have := hout (true, halfLineZero) hδ
    change k (Cylinder.collarMap twoPoints.toMfd true (true, Cylinder.zeroLine)) =
      Cylinder.collarMap twoPoints.toMfd true (false, Cylinder.zeroLine) at this
    rwa [e, e'] at this
  have hc : Continuous fun s : unitInterval => (k (true, s)).1 :=
    continuous_fst.comp (k.continuous.comp (Continuous.prodMk_right _))
  have := PreconnectedSpace.constant inferInstance hc (x := (0 : unitInterval)) (y := 1)
  rw [h0, h1] at this
  exact absurd this (by decide)

/-- A collar is continuous at every point. -/
theorem collar_continuousAt {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {T : Stratification halfSpace 1 E} {S : Stratification halfSpace 1 X} (c : StratifiedEmbedding T S) (p : E) :
    ContinuousAt c.toFun p :=
  (c.isOrientedIsoAt p).1.continuousAt

/-- A bordism between empty manifolds has no boundary. -/
theorem interior_of_isEmpty {n : ℕ} {M N : Closed.{0} n} [IsEmpty M.carrier] [IsEmpty N.carrier]
    (W : Bord M N) : W.strat.interior = univ := by
  have h := W.boundary_eq
  rw [range_eq_empty, range_eq_empty, union_empty, compl_empty_iff] at h
  exact h

/-- The circle satisfies the frontier and finiteness conditions. -/
theorem circle_isFrontierFinite : Circle.strat.IsFrontierFinite univ := by
  have hcomp : ∀ A ∈ Circle.strat.strataIn univ, A = univ := by
    rintro A ⟨j, x, ⟨hx, -⟩, rfl⟩
    match j, hx with
    | 0, hx => exact absurd hx.1 id
    | 1, hx =>
      refine eq_univ_of_forall fun y => ?_
      have hconn : IsPreconnected (univ : Set (UnitSphere 1)) := by
        have : IsPreconnected (range Circle.point) :=
          isPreconnected_range Circle.continuous_point
        rwa [range_eq_univ.2 fun p => ⟨_, Circle.eq_point 0 p⟩] at this
      have hsub : (univ : Set (UnitSphere 1)) ⊆ Circle.strat.stratum 1 ∩ univ := fun z _ =>
        ⟨Circle.stratumOf_plainSkeleton_one.ge trivial, trivial⟩
      exact hconn.subset_connectedComponentIn trivial hsub trivial
    | j + 2, hx => exact absurd trivial (hx.2 1 (by omega))
  refine ⟨fun A hA B hB _ => ?_, (finite_singleton univ).subset fun A hA => hcomp A hA⟩
  rw [hcomp A hA, hcomp B hB, closure_univ]

/-- The circle's top stratum is an open subspace. -/
theorem isOpen_circle_stratum : IsOpen (Circle.strat.stratum 1) := by
  show IsOpen (stratumOf Circle.plainSkeleton 1)
  rw [Circle.stratumOf_plainSkeleton_one]
  exact isOpen_univ

/-- A chart of the smooth circle is one of the oriented circle. -/
theorem circle_atlas_subset : Circle.atlas.charts ⊆ Circle.orientation.charts := fun e he => by
  unfold Circle.orientation
  unfold Circle.atlas at he
  exact fun g hg => smoothGroupoid_le_degreeGroupoid (he g hg)

/-- The circle as a closed stratified manifold. -/
def circle : Closed.{0} 1 where
  carrier := UnitSphere 1
  strat := Circle.strat
  isFrontierFinite := circle_isFrontierFinite

theorem mem_discreteAtlas (G : StructureGroupoid (SignedModel (fullSpace 0)))
    [ClosedUnderRestriction G] {X : Type} [TopologicalSpace X] [DiscreteTopology X] (b : X) :
    discreteChart b ∈ (discreteAtlas G X).charts :=
  MaximalAtlas.subset_generate _ _ ⟨b, rfl⟩

/-- All charts of a maximal smooth atlas of a point agree in sign. -/
theorem sign_eq_of_mem {X : Type} [TopologicalSpace X] {C : Set (Fin 0 → ℝ)}
    (a : MaximalAtlas (smoothGroupoid C) X)
    {e e' : OpenPartialHomeomorph X (SignedModel C)} (he : e ∈ a.charts)
    (he' : e' ∈ a.charts) {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    (e x).1 = (e' x).1 := by
  have hmem : e x ∈ (e.symm.trans e').source := ⟨e.map_source hx, by
    show e.symm (e x) ∈ e'.source
    rwa [e.left_inv hx]⟩
  obtain ⟨-, g, -, -, hd⟩ := (a.compatible e he e' he').1 (e x) hmem
  have h1 : (e.symm.trans e') (e x) = e' x := by
    show e' (e.symm (e x)) = e' x
    rw [e.left_inv hx]
  rw [h1, one_mul, ContinuousLinearMap.det, LinearMap.det_eq_one_of_subsingleton, mul_one] at hd
  rcases Int.units_eq_one_or (e x).1 with ha | ha <;>
    rcases Int.units_eq_one_or (e' x).1 with hb | hb <;> simp_all [sign] <;> linarith

/-- Charts of `signAtlas` have its sign. -/
theorem sign_of_mem_signAtlas (ε : ℤˣ) {X : Type} [TopologicalSpace X] [Subsingleton X]
    {e : OpenPartialHomeomorph X (SignedModel (fullSpace 0))}
    (he : e ∈ (signAtlas ε (smoothGroupoid (fullSpace 0)) (X := X)).charts) {x : X}
    (hx : x ∈ e.source) : (e x).1 = ε := by
  have h : Nonempty X := ⟨x⟩
  unfold signAtlas at he
  rw [dif_pos h] at he
  unfold singleChartAtlas at he
  exact sign_eq_of_mem _ he (MaximalAtlas.subset_generate _ _ rfl) hx (mem_univ x)

theorem mem_interior_fullSpace {n : ℕ} (z : Fin n → ℝ) : z ∈ _root_.interior (fullSpace n) := by
  simp [fullSpace]

/-- Two atlases identified by the identity share their charts near the point. -/
theorem exists_chart_of_isIsoAt {H X Y : Type} [TopologicalSpace H] [TopologicalSpace X]
    [TopologicalSpace Y] {G : StructureGroupoid H} [ClosedUnderRestriction G]
    {a : MaximalAtlas G X} {b : MaximalAtlas G Y} {f : X → Y} {x : X}
    (h : a.IsIsoAt b f x) {c : OpenPartialHomeomorph Y H} (hc : c ∈ b.charts)
    (hx : f x ∈ c.source) : ∃ e ∈ a.charts, x ∈ e.source ∧ ∀ᶠ y in 𝓝 x, e y = c (f y) := by
  obtain ⟨e, he, e', he', hxe, hm, heq⟩ := h
  have hback : ∀ y ∈ e.source, e'.symm (e y) = f y := fun y hy => by
    rw [← show e' (f y) = e y from heq hy, e'.left_inv (hm hy)]
  refine ⟨e.trans (e'.symm.trans c),
    MaximalAtlas.trans_mem _ he (b.compatible e' he' c hc), ⟨hxe, ?_, ?_⟩, ?_⟩
  · show e x ∈ e'.target
    rw [← show e' (f x) = e x from heq hxe]
    exact e'.map_source (hm hxe)
  · show e'.symm (e x) ∈ c.source
    rwa [hback x hxe]
  · filter_upwards [e.open_source.mem_nhds hxe] with y hy
    show c (e'.symm (e y)) = c (f y)
    rw [hback y hy]

/-- A chart at the source of a local isomorphism gives one at the image that agrees with it. -/
theorem exists_chart_at_image {H X Y : Type} [TopologicalSpace H] [TopologicalSpace X]
    [TopologicalSpace Y] {G : StructureGroupoid H} [ClosedUnderRestriction G]
    {a : MaximalAtlas G X} {b : MaximalAtlas G Y} {f : X → Y} {x : X}
    (h : a.IsIsoAt b f x) {c : OpenPartialHomeomorph X H} (hc : c ∈ a.charts)
    (hx : x ∈ c.source) : ∃ e ∈ b.charts, f x ∈ e.source ∧ ∀ᶠ y in 𝓝 x, e (f y) = c y := by
  obtain ⟨φ, hφ, hφx, -, hleft⟩ := h.exists_inverse
  obtain ⟨e, he, hxe, hev⟩ := exists_chart_of_isIsoAt hφ hc (hφx.symm ▸ hx)
  exact ⟨e, he, hxe, (hleft.and (h.continuousAt.eventually hev)).mono fun y hy => by
    rw [hy.2, hy.1]⟩

/-- The filtration of the circle by one point. -/
def markedCircleSkeleton : ℕ → Set (UnitSphere 1)
  | 0 => {Circle.point 0}
  | _ + 1 => univ

theorem stratumOf_markedCircle_one :
    stratumOf markedCircleSkeleton 1 = {Circle.point 0}ᶜ :=
  Set.ext fun _ => ⟨fun h h0 => h.2 0 one_pos h0,
    fun h => ⟨trivial, fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact h⟩⟩

theorem isOpen_markedCircle_stratum : IsOpen (stratumOf markedCircleSkeleton 1) := by
  rw [stratumOf_markedCircle_one]
  exact isOpen_compl_singleton

/-- The circle with a point of sign `ε`, its arc oriented by the circle. -/
def markedCircle (ε : ℤˣ) : Stratification fullSpace 1 (UnitSphere 1) where
  skeleton := markedCircleSkeleton
  monotone := monotone_nat_of_le_succ fun _ => subset_univ _
  skeleton_top := rfl
  orientation := Circle.orientation
  strataAtlas
    | 0 =>
      have : Subsingleton (stratumOf markedCircleSkeleton 0) :=
        ⟨fun x y => Subtype.ext ((mem_singleton_iff.1 x.2.1).trans
          (mem_singleton_iff.1 y.2.1).symm)⟩
      signAtlas ε _
    | 1 => Circle.atlas.comap Subtype.val
        isOpen_markedCircle_stratum.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    | j + 2 => MaximalAtlas.generate ∅ (fun x => absurd trivial (x.2.2 1 (by omega)))
        fun _ h => absurd h id
  isModel := Or.inl rfl

/-- The punctured circle is the image of the angles between `0` and `2π`. -/
theorem image_point_Ioo : Circle.point '' Ioo 0 (2 * Real.pi) = {Circle.point 0}ᶜ := by
  ext p
  constructor
  · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩ (h : Circle.point θ = Circle.point 0)
    have := congrArg (fun u : UnitSphere 1 => (u : Euc 2).ofLp 0) h
    simp [Circle.point] at this
    exact h1.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h2).1 this)
  · intro (hp : p ≠ Circle.point 0)
    set w := (Circle.rot Real.pi (p : Euc 2).ofLp).arg
    have hw : Circle.point (Real.pi - w) = p := Circle.eq_point Real.pi p
    have h1 : -Real.pi < w := Complex.neg_pi_lt_arg _
    have h2 : w ≤ Real.pi := Complex.arg_le_pi _
    refine ⟨Real.pi - w, ⟨?_, by linarith⟩, hw⟩
    refine lt_of_le_of_ne (by linarith) fun h => hp ?_
    rw [← hw, ← h]

theorem markedCircle_isFrontierFinite (ε : ℤˣ) : (markedCircle ε).IsFrontierFinite univ := by
  have hcases : ∀ A ∈ (markedCircle ε).strataIn univ,
      A = {Circle.point 0} ∨ A = {Circle.point 0}ᶜ := by
    rintro A ⟨j, x, ⟨hx, -⟩, rfl⟩
    match j, hx with
    | 0, hx =>
      exact Or.inl (Subset.antisymm
        (fun y hy => (connectedComponentIn_subset _ _ hy).1.1)
        (singleton_subset_iff.2 ((mem_singleton_iff.1 hx.1) ▸
          mem_connectedComponentIn (F := (markedCircle ε).stratum 0 ∩ univ) ⟨hx, trivial⟩)))
    | 1, hx =>
      refine Or.inr (Subset.antisymm (fun y hy =>
        stratumOf_markedCircle_one.le (connectedComponentIn_subset _ _ hy).1) ?_)
      rw [← image_point_Ioo]
      refine (isPreconnected_Ioo.image _ Circle.continuous_point.continuousOn
        ).subset_connectedComponentIn ?_ fun y hy => ⟨?_, trivial⟩
      · rw [image_point_Ioo]
        exact stratumOf_markedCircle_one.le hx
      · exact stratumOf_markedCircle_one.ge (image_point_Ioo.le hy)
    | j + 2, hx => exact absurd trivial (hx.2 1 (by omega))
  have hclosure : Circle.point 0 ∈ closure ({Circle.point 0}ᶜ : Set (UnitSphere 1)) := by
    rw [← image_point_Ioo]
    refine image_closure_subset_closure_image Circle.continuous_point ⟨0, ?_, rfl⟩
    rw [closure_Ioo Real.two_pi_pos.ne]
    exact ⟨le_rfl, Real.two_pi_pos.le⟩
  refine ⟨fun A hA B hB hAB => ?_,
    ((finite_singleton ({Circle.point 0}ᶜ : Set (UnitSphere 1))).insert {Circle.point 0}).subset
      fun A hA => hcases A hA⟩
  rcases hcases A hA with rfl | rfl <;> rcases hcases B hB with rfl | rfl
  · exact subset_closure
  · exact singleton_subset_iff.2 hclosure
  · obtain ⟨z, hz, hz'⟩ := hAB
    rw [closure_singleton] at hz'
    exact absurd hz' hz
  · exact subset_closure

/-- The circle with one signed point, as a closed stratified manifold. -/
def markedClosed (ε : ℤˣ) : Closed.{0} 1 where
  carrier := UnitSphere 1
  strat := markedCircle ε
  isFrontierFinite := markedCircle_isFrontierFinite ε

/-- A closed manifold of one dimension more as a bordism from nothing to nothing. -/
def closedBord {n : ℕ} (M : Closed.{0} (n + 1)) :
    Bord (Closed.empty.{0} n) (Closed.empty.{0} n) where
  carrier := M.carrier
  strat := M.strat.toHalf
  interior_isFrontierFinite := by
    have h : M.strat.toHalf.interior = univ :=
      eq_univ_of_forall (Stratification.mem_interior_toHalf M.strat)
    rw [h]
    exact M.isFrontierFinite
  neat j x := iff_of_true (by
    obtain ⟨e, he, hx⟩ := (M.strat.strataAtlas j).exists_mem_source x
    refine ⟨_, MaximalAtlas.trans_mem_push _ _ (interiorChange_source j)
      (Stratification.toHalf_mem_smoothGroupoid j) he, ⟨hx, by rw [interiorChange_source]; trivial⟩, ?_⟩
    exact (isSmoothChangeAt_interiorChange j (e x)).1.1 (mem_interior_fullSpace _))
    (Stratification.mem_interior_toHalf M.strat x.1)
  meets_interior T hT := by
    obtain ⟨j, x, hx, rfl⟩ := hT
    exact ⟨x, mem_connectedComponentIn hx, Stratification.mem_interior_toHalf M.strat x⟩
  boundary_isFrontierFinite :=
    ⟨fun _ hA => absurd hA fun ⟨_, x, hx, _⟩ => hx.2 (Stratification.mem_interior_toHalf M.strat x),
      finite_empty.subset fun _ ⟨_, x, hx, _⟩ =>
        absurd (Stratification.mem_interior_toHalf M.strat x) hx.2⟩
  inCollar := ⟨fun p => p.1.elim, fun p => p.1.elim, fun p => p.1.elim⟩
  outCollar := ⟨fun p => p.1.elim, fun p => p.1.elim, fun p => p.1.elim⟩
  disjoint_range := disjoint_left.2 fun _ ⟨p, _⟩ => p.1.elim
  boundary_eq := by
    ext x
    exact iff_of_false (fun h => h (Stratification.mem_interior_toHalf M.strat x))
      (fun h => h.elim (fun ⟨y, _⟩ => y.elim) fun ⟨y, _⟩ => y.elim)

/-- A closed stratified manifold is compact: it is no line. -/
theorem closed_not_homeomorphic_line {n : ℕ} (M : Closed.{0} n) : IsEmpty (M.carrier ≃ₜ Euc 1) :=
  ⟨fun h => not_compactSpace_iff.2 inferInstance h.compactSpace⟩

/-- A circle with a signed point is a closed stratified manifold with two strata. -/
theorem exists_stratified_closed (ε : ℤˣ) : ∃ M : Closed.{0} 1,
    M.strat.stratum 0 ≠ ∅ ∧ M.strat.stratum 1 ≠ ∅ ∧ (M.strat.strataIn univ).Finite ∧
      ∀ e ∈ (M.strat.strataAtlas 0).charts, ∀ x ∈ e.source, (e x).1 = ε := by
  refine ⟨markedClosed ε, nonempty_iff_ne_empty.1 ⟨Circle.point 0, rfl, fun i hi =>
      absurd hi (Nat.not_lt_zero i)⟩,
    nonempty_iff_ne_empty.1 ⟨Circle.point Real.pi, stratumOf_markedCircle_one.ge
      (image_point_Ioo.le ⟨Real.pi, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, rfl⟩)⟩,
    (markedCircle_isFrontierFinite ε).2, fun e he x hx => ?_⟩
  have hS : Subsingleton (stratumOf markedCircleSkeleton 0) :=
    ⟨fun u v => Subtype.ext ((mem_singleton_iff.1 u.2.1).trans (mem_singleton_iff.1 v.2.1).symm)⟩
  exact @sign_of_mem_signAtlas ε (stratumOf markedCircleSkeleton 0) _ hS e he x hx

/-- A circle with a signed point is a bordism from nothing to nothing, and every stratified
closed manifold has a cylinder. -/
theorem exists_stratified_bordism (ε : ℤˣ) :
    (∃ W : Bord (Closed.empty.{0} 0) (Closed.empty.{0} 0),
      (∀ x, x ∈ W.strat.interior) ∧ W.strat.stratum 1 ≠ ∅ ∧
        ∃ x : W.strat.stratum 0, ∃ e ∈ (W.strat.strataAtlas 0).charts,
          x ∈ e.source ∧ (e x).1 = ε) ∧
    ∃ (M : Closed.{0} 1) (W : Bord M M) (y : M.carrier), y ∈ M.strat.stratum 0 ∧
      W.inCollar.toFun (y, halfLineZero) ∈ W.strat.stratum 1 \ W.strat.interior := by
  refine ⟨⟨closedBord (markedClosed ε), Stratification.mem_interior_toHalf (markedCircle ε),
    nonempty_iff_ne_empty.1 ⟨Circle.point Real.pi, stratumOf_markedCircle_one.ge
      (image_point_Ioo.le ⟨Real.pi, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, rfl⟩)⟩, ?_⟩,
    markedClosed ε, Bord.cylinder (markedClosed ε), Circle.point 0,
    ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
    (inCollar_mem_stratum_iff _ _ 0).2 ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
    fun h => lt_irrefl (0 : ℝ) (((collar_mem_interior_iff _ _ (Circle.point 0) _).1).1 h)⟩
  let x : (markedCircle ε).stratum 0 :=
    ⟨Circle.point 0, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨c, hc, hxc⟩ := ((markedCircle ε).strataAtlas 0).exists_mem_source x
  have hS : Subsingleton (stratumOf markedCircleSkeleton 0) :=
    ⟨fun u v => Subtype.ext ((mem_singleton_iff.1 u.2.1).trans (mem_singleton_iff.1 v.2.1).symm)⟩
  exact ⟨x, _, MaximalAtlas.trans_mem_push _ _ (interiorChange_source 0)
      (Stratification.toHalf_mem_smoothGroupoid 0) hc, ⟨hxc, trivial⟩,
    @sign_of_mem_signAtlas ε (stratumOf markedCircleSkeleton 0) _ hS c hc x hxc⟩

/-- The interval is no bordism from at most one point to nothing. -/
theorem interval_not_bordism (M N : Closed.{0} 0) [Subsingleton M.carrier]
    [IsEmpty N.carrier] (W : Bord M N) : IsEmpty (W.carrier ≃ₜ unitInterval) := by
  refine ⟨fun h => ?_⟩
  have key : ∀ a : unitInterval, ((a : ℝ) = 0 ∨ (a : ℝ) = 1) → h.symm a ∉ W.strat.interior := by
    rintro a ha ⟨e, -, hxe, hint⟩
    set z := ((e (h.symm a)).2 : Fin 1 → ℝ) with hz
    have hzr : (fun _ : Fin 1 => z 0) = z := funext fun i => congrArg z (Fin.fin_one_eq_zero i).symm
    let P : Set ℝ := {r | (fun _ : Fin 1 => r) ∈ _root_.interior (halfSpace 1)}
    have hP : IsOpen P := isOpen_interior.preimage (continuous_pi fun _ => continuous_id)
    have hz0 : z 0 ∈ P := show _ ∈ _root_.interior _ by rw [hzr]; exact hint
    let g : P → SignedModel (halfSpace 1) := fun r =>
      ((e (h.symm a)).1, ⟨fun _ => r.1, interior_subset r.2⟩)
    have hg : Continuous g := continuous_const.prodMk
      ((continuous_pi fun _ => continuous_subtype_val).subtype_mk _)
    have hg0 : g ⟨z 0, hz0⟩ = e (h.symm a) := Prod.ext rfl (Subtype.ext hzr)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
      (hP.isOpenMap_subtype_val _ (e.open_target.preimage hg)) (z 0)
      ⟨⟨z 0, hz0⟩, by rw [mem_preimage, hg0]; exact e.map_source hxe, rfl⟩
    rw [Real.ball_eq_Ioo] at hball
    classical
    let f : ℝ → ℝ := fun r => if hr : r ∈ P then (h (e.symm (g ⟨r, hr⟩)) : ℝ) else 0
    have hI : ∀ r ∈ Ioo (z 0 - δ) (z 0 + δ), ∃ hr : r ∈ P, g ⟨r, hr⟩ ∈ e.target := fun r hr => by
      obtain ⟨⟨u, hu⟩, hu', rfl⟩ := hball hr
      exact ⟨hu, hu'⟩
    have hc : ContinuousOn f (Ioo (z 0 - δ) (z 0 + δ)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun r : Ioo (z 0 - δ) (z 0 + δ) =>
          (h (e.symm (g ⟨r, (hI r r.2).1⟩)) : ℝ) :=
        continuous_subtype_val.comp (h.continuous.comp (e.continuousOn_symm.comp_continuous
          (hg.comp (continuous_subtype_val.subtype_mk _)) fun r => (hI r r.2).2))
      exact this.congr fun r => by simp [f, (hI r r.2).1]
    have hinj : InjOn f (Ioo (z 0 - δ) (z 0 + δ)) := fun r hr r' hr' hrr => by
      obtain ⟨h1, h1'⟩ := hI r hr
      obtain ⟨h2, h2'⟩ := hI r' hr'
      simp only [f, dif_pos h1, dif_pos h2] at hrr
      have := e.symm.injOn h1' h2' (h.injective (Subtype.ext hrr))
      exact congrFun (congrArg Subtype.val (congrArg Prod.snd this)) 0
    have hf0 : f (z 0) = a := by
      simp only [f, dif_pos hz0]
      rw [hg0, e.left_inv hxe, h.apply_symm_apply]
    have hf : ∀ r, f r ∈ Icc (0 : ℝ) 1 := fun r => by
      simp only [f]
      split_ifs
      exacts [(h _).2, ⟨le_rfl, zero_le_one⟩]
    have h1 : z 0 - δ / 2 ∈ Ioo (z 0 - δ) (z 0 + δ) := ⟨by linarith, by linarith⟩
    have h2 : z 0 ∈ Ioo (z 0 - δ) (z 0 + δ) := ⟨by linarith, by linarith⟩
    have h3 : z 0 + δ / 2 ∈ Ioo (z 0 - δ) (z 0 + δ) := ⟨by linarith, by linarith⟩
    rcases hc.strictMonoOn_of_injOn_Ioo (by linarith) hinj with hm | hm <;>
      have l1 := hm h1 h2 (by linarith) <;> have l2 := hm h2 h3 (by linarith) <;>
      rcases ha with ha | ha <;>
      nlinarith [(hf (z 0 - δ / 2)).1, (hf (z 0 - δ / 2)).2, (hf (z 0 + δ / 2)).1,
        (hf (z 0 + δ / 2)).2]
  obtain ⟨y, hy⟩ | ⟨y, -⟩ := W.boundary_eq.le (key 0 (Or.inl rfl))
  · obtain ⟨y', hy'⟩ | ⟨y', -⟩ := W.boundary_eq.le (key 1 (Or.inr rfl))
    · have h01 : h.symm 0 = h.symm 1 := by rw [← hy, ← hy', Subsingleton.elim y y']
      exact zero_ne_one (congrArg Subtype.val (h.symm.injective h01))
    · exact IsEmpty.false y'
  · exact IsEmpty.false y

/-- Near the incoming end of a bordism of dimension one, the inward coordinate is a chart with the
sign of the point; near the outgoing end it is a chart with the opposite sign. -/
theorem collar_signs {M N : Closed.{0} 0} (W : Bord M N) (y : M.carrier) (z : N.carrier)
    (t : (Ici 0 : Set ℝ)) :
    (∃ d ∈ M.strat.orientation.charts, y ∈ d.source ∧ ∃ e ∈ W.strat.orientation.charts,
      W.inCollar.toFun (y, t) ∈ e.source ∧ (e (W.inCollar.toFun (y, t))).1 = (d y).1 ∧
        ∀ᶠ p in 𝓝 (y, t), ((e (W.inCollar.toFun p)).2 : Fin 1 → ℝ) 0 = (p.2 : ℝ)) ∧
    ∃ d ∈ N.strat.orientation.charts, z ∈ d.source ∧ ∃ e ∈ W.strat.orientation.charts,
      W.outCollar.toFun (z, t) ∈ e.source ∧ (e (W.outCollar.toFun (z, t))).1 = -(d z).1 ∧
        ∀ᶠ p in 𝓝 (z, t), ((e (W.outCollar.toFun p)).2 : Fin 1 → ℝ) 0 = (p.2 : ℝ) := by
  constructor
  · obtain ⟨d, hd, hy⟩ := M.strat.orientation.exists_mem_source y
    obtain ⟨e, he, hxe, hev⟩ := exists_chart_at_image (W.inCollar.isOrientedIsoAt (y, t)).1
      (MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn 0 (Ici (0 : ℝ))))
        M.strat.orientation (fun _ => liftPartial_mem_degreeGroupoid (Ici 0)) hd)
      ⟨⟨hy, trivial⟩, trivial⟩
    refine ⟨d, hd, hy, e, he, hxe, by rw [hev.self_of_nhds]; rfl,
      hev.mono fun p hp => ?_⟩
    rw [hp]
    show (Fin.snoc ((d p.1).2 : Fin 0 → ℝ) (p.2 : ℝ) : Fin 1 → ℝ) (Fin.last 0) = _
    rw [Fin.snoc_last]
  · obtain ⟨d, hd, hz⟩ := N.strat.orientation.exists_mem_source z
    obtain ⟨e, he, hxe, hev⟩ := exists_chart_at_image (W.outCollar.isOrientedIsoAt (z, t)).1
      (MaximalAtlas.trans_mem_push _ _ rfl Stratification.rev_mem_degreeGroupoid
        (MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn 0 (Ici (0 : ℝ))))
          N.strat.orientation (fun _ => liftPartial_mem_degreeGroupoid (Ici 0)) hd))
      ⟨⟨⟨hz, trivial⟩, trivial⟩, trivial⟩
    refine ⟨d, hd, hz, e, he, hxe, by rw [hev.self_of_nhds]; exact neg_one_mul _,
      hev.mono fun p hp => ?_⟩
    rw [hp]
    show (Fin.snoc ((d p.1).2 : Fin 0 → ℝ) (p.2 : ℝ) : Fin 1 → ℝ) (Fin.last 0) = _
    rw [Fin.snoc_last]

/-- The signs of the two collars of some bordism, at interior points. -/
theorem exists_collar_signs : ∃ (M N : Closed.{0} 0) (W : Bord M N) (y : M.carrier)
    (z : N.carrier) (t : (Ici 0 : Set ℝ)), 0 < (t : ℝ) ∧
    (∃ d ∈ M.strat.orientation.charts, y ∈ d.source ∧ ∃ e ∈ W.strat.orientation.charts,
      W.inMap (y, t) ∈ e.source ∧ (e (W.inMap (y, t))).1 = (d y).1 ∧
        ∀ᶠ p in 𝓝 (y, t), ((e (W.inMap p)).2 : Fin 1 → ℝ) 0 = (p.2 : ℝ)) ∧
    ∃ d ∈ N.strat.orientation.charts, z ∈ d.source ∧ ∃ e ∈ W.strat.orientation.charts,
      W.outMap (z, t) ∈ e.source ∧ (e (W.outMap (z, t))).1 = -(d z).1 ∧
        ∀ᶠ p in 𝓝 (z, t), ((e (W.outMap p)).2 : Fin 1 → ℝ) 0 = (p.2 : ℝ) :=
  ⟨twoPoints, twoPoints, Bord.cylinder twoPoints, true, true, ⟨1, zero_le_one (α := ℝ)⟩, one_pos,
    collar_signs _ _ _ _⟩

/-- Equivalence of bordisms is reflexive, symmetric and transitive. -/
theorem equiv_refl_symm_trans {n : ℕ} {M N : Closed.{0} n} (U V W : Bord M N) :
    U.Equiv U ∧ (U.Equiv V → V.Equiv U) ∧ (U.Equiv V → V.Equiv W → U.Equiv W) :=
  ⟨Bord.equiv_equivalence.refl U, Bord.equiv_equivalence.symm, Bord.equiv_equivalence.trans⟩

/-- Two bordisms may be isomorphic with the same incoming collars and yet not equivalent. -/
theorem exists_same_inCollar_not_equiv : ∃ (M N : Closed.{0} 0) (W W' : Bord M N)
    (h : W.carrier ≃ₜ W'.carrier), (∀ x, W.strat.IsIsoAt W'.strat h x) ∧
      (∀ p, h (W.inCollar.toFun p) = W'.inCollar.toFun p) ∧ ¬ W.Equiv W' :=
  ⟨twoPoints, twoPoints, Bord.cylinder twoPoints, twistedCylinder, Homeomorph.refl _,
    fun x => Stratification.isIsoAt_id _ x, fun _ => rfl, not_equiv_twisted⟩

/-- The circle with its orientation reversed and that of its stratum kept. -/
def reversedTop : Closed.{0} 1 where
  carrier := UnitSphere 1
  strat := { Circle.strat with orientation := Circle.strat.rev.orientation }
  isFrontierFinite := circle_isFrontierFinite

/-- Equivalence compares the orientations of the strata only: some equivalent bordisms have no
isomorphism preserving also the orientation of the manifold. -/
theorem exists_equiv_forgetting_orientation : ∃ (M N : Closed.{0} 0) (W W' : Bord M N),
    W.Equiv W' ∧ ∀ h : W.carrier ≃ₜ W'.carrier, ¬ ∀ x, W.strat.IsOrientedIsoAt W'.strat h x := by
  refine ⟨_, _, closedBord circle, closedBord reversedTop,
    ⟨Homeomorph.refl _, fun x => Stratification.isIsoAt_id Circle.strat.toHalf x, 1, one_pos,
      fun p => p.1.elim, fun p => p.1.elim⟩, fun h hh => ?_⟩
  have hW : ∀ x, Stratification.TopOrientedAt Circle.strat.toHalf x := fun x =>
    (Stratification.topOrientedAt_of_restrict Circle.atlas circle_atlas_subset fun _ =>
      MaximalAtlas.isIsoAt_comap Circle.atlas Subtype.val
        isOpen_circle_stratum.isOpenEmbedding_subtypeVal.isLocalHomeomorph _).toHalf
  have hW' : reversedTop.strat.toHalf.IsTopOriented :=
    Stratification.isTopOriented_of_forall fun y => by
      obtain ⟨x, rfl⟩ := h.surjective y
      exact (hW x).map (hh x)
  let x : Circle.strat.stratum 1 :=
    ⟨Circle.point 0, Circle.stratumOf_plainSkeleton_one.ge trivial⟩
  have hC : Stratification.TopOrientedAt Circle.strat x.1 :=
    Stratification.topOrientedAt_of_restrict Circle.atlas circle_atlas_subset fun _ =>
      MaximalAtlas.isIsoAt_comap Circle.atlas Subtype.val
        isOpen_circle_stratum.isOpenEmbedding_subtypeVal.isLocalHomeomorph _
  obtain ⟨e, he, hx, d, hd, hdx, hde⟩ := hC x.2
  obtain ⟨d₃, hd₃, hdx₃, hde₃⟩ := hW' _
    (MaximalAtlas.trans_mem_push _ _ (interiorChange_source 1) (Stratification.toHalf_mem_smoothGroupoid 1) he)
    x ⟨hx, trivial⟩
  have hd' : _ ∈ reversedTop.strat.toHalf.orientation.charts :=
    MaximalAtlas.trans_mem_push _ _ (interiorChange_source 1) (Stratification.toHalf_mem_degreeGroupoid 1)
      (MaximalAtlas.trans_mem_push _ _ rfl Stratification.rev_mem_degreeGroupoid hd)
  refine MaximalAtlas.not_opposite _ hd₃ hd' hdx₃ ⟨⟨hdx, trivial⟩, trivial⟩ ?_ ?_
  · rw [hde₃.self_of_nhds]
    exact (isSmoothChangeAt_interiorChange 1 (e x)).1.1 (mem_interior_fullSpace _)
  · refine Filter.Eventually.filter_mono
      (isOpen_circle_stratum.isOpenEmbedding_subtypeVal.map_nhds_eq x).ge (eventually_map.2 ?_)
    filter_upwards [hde, hde₃] with y hy hy'
    rw [hy']
    show interiorChange 1 (mulSign (-1) (d y)) = mulSign (-1) (interiorChange 1 (e y))
    rw [hy]
    rfl

/-- The change `t ↦ (1 - exp (-t)) / 2` of the line onto the numbers below `1 / 2`. -/
def belowHalf : OpenPartialHomeomorph ℝ ℝ where
  toFun t := (1 - Real.exp (-t)) / 2
  invFun L := -Real.log (1 - 2 * L)
  source := univ
  target := Iio (1 / 2)
  map_source' t _ := show (1 - Real.exp (-t)) / 2 < 1 / 2 by linarith [Real.exp_pos (-t)]
  map_target' _ _ := trivial
  left_inv' t _ := by
    rw [show (1 : ℝ) - 2 * ((1 - Real.exp (-t)) / 2) = Real.exp (-t) by ring, Real.log_exp,
      neg_neg]
  right_inv' L hL := by
    rw [neg_neg, Real.exp_log (by linarith [mem_Iio.1 hL])]
    ring
  open_source := isOpen_univ
  open_target := isOpen_Iio
  continuousOn_toFun := Continuous.continuousOn (by fun_prop)
  continuousOn_invFun := (ContinuousOn.log (by fun_prop) fun L hL => by
    linarith [mem_Iio.1 hL]).neg

/-- A bounded change of the collar coordinate that is the identity near `0`. -/
def shorten : OpenPartialHomeomorph ℝ ℝ := belowHalf.trans UnitLine.line

theorem shorten_apply (t : ℝ) : shorten t = UnitLine.line ((1 - Real.exp (-t)) / 2) := rfl

theorem shorten_lt (t : ℝ) : shorten t < UnitLine.line (1 / 2 : ℝ) :=
  UnitLine.strictMono_log_profile
    (show (1 - Real.exp (-t)) / 2 < 1 / 2 by linarith [Real.exp_pos (-t)])

theorem shorten_of_le {t : ℝ} (h : t ≤ 1 / 4) : shorten t = t := by
  have he : 3 / 4 ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  rw [shorten_apply, UnitLine.line_of_le (by linarith),
    show (1 : ℝ) - 2 * ((1 - Real.exp (-t)) / 2) = Real.exp (-t) by ring, Real.log_exp, neg_neg]

theorem hasDerivAt_belowHalf (t : ℝ) : HasDerivAt belowHalf (Real.exp (-t) / 2) t := by
  have h := (((hasDerivAt_neg t).exp).const_sub 1).div_const 2
  simp only [mul_neg, mul_one, neg_neg] at h
  exact h

theorem deriv_shorten_pos (t : ℝ) : 0 < deriv shorten t := by
  have h1 : HasDerivAt UnitLine.line (deriv UnitLine.line (belowHalf t)) (belowHalf t) :=
    (UnitLine.contDiff_line.differentiable (by simp)).differentiableAt.hasDerivAt
  have h : HasDerivAt shorten
      (deriv UnitLine.line (belowHalf t) * (Real.exp (-t) / 2)) t :=
    h1.comp t (hasDerivAt_belowHalf t)
  rw [h.deriv]
  exact mul_pos (UnitLine.deriv_line_pos _) (by positivity)

theorem contDiffOn_shorten : ContDiffOn ℝ (⊤ : ℕ∞) shorten shorten.source :=
  (UnitLine.contDiff_line.comp
    ((contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2)).contDiffOn

theorem contDiffOn_shorten_symm : ContDiffOn ℝ (⊤ : ℕ∞) shorten.symm shorten.target := by
  intro t ht
  exact (shorten.contDiffAt_symm_deriv (deriv_shorten_pos _).ne' ht
    (((contDiffOn_shorten.contDiffAt (shorten.open_source.mem_nhds (shorten.map_target ht))
      ).differentiableAt (by simp)).hasDerivAt)
    (contDiffOn_shorten.contDiffAt (shorten.open_source.mem_nhds (shorten.map_target ht)))
    ).contDiffWithinAt

theorem shorten_zero : shorten (0 : ℝ) = 0 := shorten_of_le (by norm_num)

theorem shorten_pos_iff (t : ℝ) : 0 < shorten t ↔ 0 < t := by
  rw [shorten_apply, UnitLine.line_pos_iff]
  constructor
  · intro h
    have h1 : Real.exp (-t) < 1 := by linarith
    linarith [Real.exp_lt_one_iff.1 h1]
  · intro h
    linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 h)]

theorem shorten_eq_zero_iff (t : ℝ) : t = 0 ↔ shorten t = 0 :=
  ⟨fun h => h ▸ shorten_zero, fun h => shorten.injOn ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
    (h.trans shorten_zero.symm)⟩

/-- The bounded change of coordinate on the half line. -/
def shortenLine (t : (Ici 0 : Set ℝ)) : (Ici 0 : Set ℝ) :=
  ⟨shorten t, by
    rcases (show (0 : ℝ) ≤ t from t.2).lt_or_eq with h | h
    · exact ((shorten_pos_iff t).2 h).le
    · exact ((shorten_eq_zero_iff t).1 h.symm).ge⟩

/-- A bordism with its incoming collar shortened away from the boundary. -/
def shortenIn {n : ℕ} {M N : Closed.{0} n} (W : Bord M N) : Bord M N where
  toMfdWithBoundary := W.toMfdWithBoundary
  compactSpace := W.compactSpace
  inCollar := ⟨W.inCollar.toFun ∘ Prod.map id shortenLine,
    fun p => (M.strat.isOrientedIsoAt_reparam shorten contDiffOn_shorten contDiffOn_shorten_symm
      (fun t _ => (shorten_pos_iff t).symm) (fun t _ => shorten_eq_zero_iff t) p
      ⟨trivial, trivial⟩ (Prod.map id shortenLine) (fun q _ => ⟨rfl, rfl⟩)
      fun t _ => deriv_shorten_pos t).comp (W.inCollar.isOrientedIsoAt _),
    W.inCollar.injective.comp (Function.injective_id.prodMap fun s t h => Subtype.ext
      (shorten.injOn (x₁ := (s : ℝ)) (x₂ := (t : ℝ)) ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
        (congrArg (fun u : (Ici 0 : Set ℝ) => (u : ℝ)) h)))⟩
  outCollar := W.outCollar
  disjoint_range := W.disjoint_range.mono_left
    (range_comp_subset_range (Prod.map id shortenLine) W.inCollar.toFun)
  boundary_eq := by
    rw [W.boundary_eq]
    congr 1
    refine congrArg range (funext fun y => congrArg W.inCollar.toFun (Prod.ext rfl ?_))
    exact Subtype.ext shorten_zero.symm

/-- Only the germs of the collars count: some equivalent bordisms have no homeomorphism carrying
the whole collars of the one to those of the other. -/
theorem exists_equiv_collars_differ : ∃ (M N : Closed.{0} 0) (W W' : Bord M N),
    W.Equiv W' ∧ ¬ ∃ h : W.carrier ≃ₜ W'.carrier,
      (∀ p, h (W.inMap p) = W'.inMap p) ∧ ∀ p, h (W.outMap p) = W'.outMap p := by
  let W := Bord.cylinder twoPoints
  refine ⟨_, _, W, shortenIn W, ⟨Homeomorph.refl _, fun x => Stratification.isIsoAt_id _ x,
    1 / 4, by norm_num, fun p hp => ?_, fun p _ => rfl⟩, ?_⟩
  · have e : Prod.map id shortenLine p = p :=
      Prod.ext rfl (Subtype.ext (shorten_of_le hp.le))
    exact (congrArg W.inCollar.toFun e).symm
  rintro ⟨h, hin, hout⟩
  let k : Bool × unitInterval ≃ₜ Bool × unitInterval := h
  let x : Bool × unitInterval := (true, ⟨1 / 2, by norm_num, by norm_num⟩)
  have hcoe : ∀ b (t : (Ici 0 : Set ℝ)),
      ((Cylinder.collarMap twoPoints.toMfd b (true, t)).2 : ℝ) =
        1 / 2 + (cond b 1 (-1)) * (Real.exp (-(t : ℝ)) / 2) := by
    intro b t
    have e : Real.exp (-(Cylinder.shrinkLine t : ℝ)) = (1 + Real.exp (-(t : ℝ))) / 2 := by
      show Real.exp (- -Real.log ((1 + Real.exp (-(t : ℝ))) / 2)) = _
      rw [neg_neg, Real.exp_log (by positivity)]
    cases b <;> simp [Cylinder.collarMap, Cylinder.incl, Cylinder.lineToInterval, e] <;> ring
  have hfst : ∀ b (p : Bool × (Ici 0 : Set ℝ)),
      (Cylinder.collarMap twoPoints.toMfd b p).1 = p.1 := by
    rintro (_ | _) p <;> rfl
  let s : ℕ → (Ici 0 : Set ℝ) := fun m => ⟨m, mem_Ici.2 m.cast_nonneg⟩
  have hs : Tendsto (fun m : ℕ => Real.exp (-(s m : ℝ)) / 2) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop).div_const 2)
  have hlim : ∀ b, Tendsto (fun m => Cylinder.collarMap twoPoints.toMfd b (true, s m)) atTop
      (𝓝 x) := fun b => by
    refine Prod.tendsto_iff _ _ |>.2 ⟨?_, tendsto_subtype_rng.2 ?_⟩
    · exact tendsto_const_nhds.congr fun m => (hfst b (true, s m)).symm
    · have e := ((hs.const_mul (cond b (1 : ℝ) (-1))).const_add (1 / 2)).congr
        fun m => (hcoe b (s m)).symm
      rwa [mul_zero, add_zero] at e
  have hkout : ((k x).2 : ℝ) = 1 / 2 := by
    have h1 : Tendsto (fun m => k (Cylinder.collarMap twoPoints.toMfd true (true, s m))) atTop
        (𝓝 (k x)) := (k.continuous.tendsto x).comp (hlim true)
    have h2 : ∀ m, k (Cylinder.collarMap twoPoints.toMfd true (true, s m)) =
        Cylinder.collarMap twoPoints.toMfd true (true, s m) := fun m => hout (true, s m)
    simp only [h2] at h1
    rw [tendsto_nhds_unique h1 (hlim true)]
  set L := UnitLine.line (1 / 2 : ℝ)
  have hkin : ((k x).2 : ℝ) ≤ 1 / 2 - Real.exp (-L) / 2 := by
    have h1 : Tendsto (fun m => ((k (Cylinder.collarMap twoPoints.toMfd false (true, s m))).2 : ℝ))
        atTop (𝓝 (k x).2) :=
      ((continuous_subtype_val.comp (continuous_snd.comp k.continuous)).tendsto x).comp
        (hlim false)
    refine le_of_tendsto h1 (Eventually.of_forall fun m => ?_)
    have h2 : k (Cylinder.collarMap twoPoints.toMfd false (true, s m)) =
        Cylinder.collarMap twoPoints.toMfd false (true, shortenLine (s m)) := hin (true, s m)
    rw [h2, hcoe]
    have h3 : Real.exp (-L) ≤ Real.exp (-(shortenLine (s m) : ℝ)) :=
      Real.exp_le_exp.2 (neg_le_neg (shorten_lt _).le)
    simp only [cond_false]
    linarith
  linarith [Real.exp_pos (-L)]

/-- Equivalence preserves the orientation of every stratum: circles with a positive and with a
negative point are inequivalent bordisms, though only the sign of the point differs. -/
theorem not_equiv_markedClosed_neg :
    ¬ (closedBord (markedClosed 1)).Equiv (closedBord (markedClosed (-1))) := by
  rintro ⟨h, hh, -⟩
  have hS : Subsingleton (stratumOf markedCircleSkeleton 0) :=
    ⟨fun u v => Subtype.ext ((mem_singleton_iff.1 u.2.1).trans (mem_singleton_iff.1 v.2.1).symm)⟩
  let x : (markedCircle 1).stratum 0 :=
    ⟨Circle.point 0, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨φ, -, hφ⟩ := (hh x.1).2 0 x.2
  obtain ⟨c, hc, hxc⟩ := ((markedCircle 1).strataAtlas 0).exists_mem_source x
  obtain ⟨e, he, hxe, hev⟩ := exists_chart_at_image hφ
    (MaximalAtlas.trans_mem_push _ _ (interiorChange_source 0)
      (Stratification.toHalf_mem_smoothGroupoid 0) hc) ⟨hxc, trivial⟩
  let z : (markedCircle (-1)).stratum 0 := φ x
  obtain ⟨d, hd, hzd⟩ := ((markedCircle (-1)).strataAtlas 0).exists_mem_source z
  have hz := sign_eq_of_mem _ he (MaximalAtlas.trans_mem_push _ _ (interiorChange_source 0)
      (Stratification.toHalf_mem_smoothGroupoid 0) hd) hxe (x := φ x) ⟨hzd, trivial⟩
  have hc1 : (c x).1 = 1 := @sign_of_mem_signAtlas 1 (stratumOf markedCircleSkeleton 0) _ hS c hc x hxc
  have hd1 : (d z).1 = -1 :=
    @sign_of_mem_signAtlas (-1) (stratumOf markedCircleSkeleton 0) _ hS d hd z hzd
  exact units_ne_neg_self (1 : ℤˣ)
    (hc1.symm.trans (((congrArg Prod.fst hev.self_of_nhds).symm.trans hz).trans hd1))

end OrientedStratified.Sanity

end
