import Canon.BoxMap.Basic.Sanity
import Canon.Burnside.CubePlus.Sanity
import Canon.Burnside.Realization
import Canon.Burnside.SpatialRefinement.Sanity
import Canon.Lemmas.Burnside.ChainLength
import Canon.Lemmas.Burnside.CoherentExists
import Canon.Lemmas.Burnside.CubeArrowFunctor
import Canon.Lemmas.Burnside.PointFunctor
import Canon.Lemmas.Burnside.RealizationOneCohomology
import Canon.Lemmas.Burnside.RealizationOneSphere
import Canon.Lemmas.Burnside.RealizationSphere
import Canon.Lemmas.Burnside.RefinementZero
import Canon.Lemmas.CubeChains.Functor
import Canon.Lemmas.HomotopyCoherent.HocolimConnected
import Canon.Topology.StableSpace.Sanity

/-!
# Tests for the realisation of a cube-shaped diagram

* The extension of a homotopy coherent diagram on the cube to `2^n_+`: its spaces, its maps on
  the sequences inside the cube, which are the maps of the given diagram, its maps into the
  further object `∗`, and the absence of sequences from `∗` to a vertex.
* Values: the realisation of a `k`-dimensional spatial refinement has degree `-k`. For the
  cube `2^0` its space is the wedge of the `k`-dimensional spheres over the value of the
  functor at the vertex. For a functor with empty values, on a cube of any dimension, its space
  is a point.
* Example: the realisations of the functor on `2^0` with one element at the vertex are stably
  homotopy equivalent to the sphere spectrum `(S⁰, 0)`, in every dimension `k`.
* Property: for the cube `2^0` any two realisations of a functor, of any two dimensions and
  with any little boxes, are stably homotopy equivalent.
* Non-examples: the realisation of the functor with one element is not stably a point, and
  its formal suspension is not stably homotopy equivalent to it.
* Values: for the cube `2^0` and a set with one element, the reduced cohomology of the
  realisation is the coefficient module in degree `0` and zero in the other degrees; the
  realisation of a refinement of dimension one of the one-point diagram is the circle,
  desuspended once.
* Property: over a cube of positive dimension, for one-point sets and one-element
  correspondences, the space of the realisation of a refinement of dimension zero is
  connected, because the further object `∗` joins the spheres of dimension zero at the
  vertices to the base point; for the cube `2^0` it is not connected.
* Values on the cube `2^1`, whose vertices are `1` and `0`: if the set at `0` is empty, the
  space of the realisation is the wedge of spheres of dimension `k + 1` over the set at `1`;
  if the set at `1` is empty, it is the wedge of spheres of dimension `k` over the set at `0`.
  So one element at `1` gives the formal suspension `(S⁰, 1)` of the sphere spectrum, with the
  coefficient module as reduced cohomology in degree `1` only, and one element at `0` gives
  the sphere spectrum `(S⁰, 0)` itself: the vertex at which an element sits decides its
  degree. Both cases occur, with refinements of every dimension, and two refinements of one
  such functor have stably homotopy equivalent realisations.
* Values on the cube `2^1` with elements at both vertices, where the map of the diagram along
  the morphism `1 ⟶ 0` enters. The reduced cohomology of the realisation, with coefficients
  in a finite module, lies in the degrees `0` and `1` and does not depend on the spatial
  refinement. A correspondence that matches the elements at the two vertices gives no
  cohomology; a merge of two elements into one gives the coefficient module in degree `0`
  only, and a split of one element into two gives it in degree `1` only; `n` parallel elements
  between sets with one element give the integers modulo `n` in degree `1`, with integer
  coefficients, so the number of elements of the correspondence is the degree of the map of
  spheres. One element at each vertex and one along the edge give a realisation that is
  stably a point and not a formal suspension `(S⁰, m)` of the sphere spectrum.
* Examples: every correspondence between finite sets occurs along the edge of a functor on
  `2^1` that has spatial refinements of every dimension `k ≥ 1`; a merge, a split and `n`
  parallel elements occur with the stated cohomology.
-/

namespace Burnside

namespace RealizationSanity

universe w u₁ u₂

open CategoryTheory

open CubePlus (vertex toCube Space extend)

variable {n : ℕ}

/-- Value. The space of the extended diagram at `∗` has exactly one point. -/
theorem nonempty_unique_space_star (X : Cube n → Type w) :
    Nonempty (Unique (Space X (CubePlus.star : CubePlus n))) :=
  ⟨inferInstanceAs (Unique PUnit)⟩

/-- Non-example. No sequence of composable morphisms of `2^n_+` leads from `∗` to a vertex of
the cube. -/
theorem isEmpty_path_star_vertex (w : Cube n) :
    IsEmpty (Quiver.Path (CubePlus.star : CubePlus n) (vertex w)) :=
  ⟨fun p => Option.some_ne_none w (CubePlus.eq_star_of_path p)⟩

variable {X : Cube n → Type w} [T : ∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}

/-- Value. The extended diagram has the space `X v`, with its topology and its base point, at
the vertex `v`. -/
theorem space_vertex (v : Cube n) :
    Space X (vertex v) = X v ∧
      (Space.topologicalSpace X (vertex v) : TopologicalSpace (X v)) = T v ∧
      (Space.base base (vertex v) : X v) = base v :=
  ⟨rfl, rfl, rfl⟩

/-- The sequence of morphisms of `2^n_+` that is a sequence of morphisms of the cube. -/
def inclPath : ∀ {v w : Cube n}, Quiver.Path v w → Quiver.Path (vertex v) (vertex w) :=
  fun p => (CubePlusSanity.incl n).toPrefunctor.mapPath p

/-- A sequence of morphisms of the cube, seen in `2^n_+` and sent back to the cube, is the
sequence itself. -/
theorem mapPath_inclPath : ∀ {v w : Cube n} (p : Quiver.Path v w),
    (toCube n).toPrefunctor.mapPath (inclPath p) = p
  | _, _, .nil => rfl
  | _, _, .cons p e => by
    change ((toCube n).toPrefunctor.mapPath (inclPath p)).cons _ = _
    rw [mapPath_inclPath p]
    rfl

/-- Property. On the cube the extended diagram is the given diagram: a sequence of composable
morphisms of the cube, seen in `2^n_+`, has the map that it has in the diagram on the cube. -/
theorem extend_map_inclPath (G : HomotopyCoherentDiagram X base) {v w : Cube n}
    (p : Quiver.Path v w) (t : ℕ → unitInterval) (a : X v) :
    (extend G).map (inclPath p) (fun j => t j, a) = G.map p (fun j => t j, a) :=
  congrArg (fun q : Quiver.Path v w => G.map q (fun j => t j, a)) (mapPath_inclPath p)

/-- Property. The extended diagram sends every sequence of morphisms that ends at `∗` to the
constant map to the point of the space at `∗`. -/
theorem extend_map_star (G : HomotopyCoherentDiagram X base) {x : CubePlus n}
    (p : Quiver.Path x CubePlus.star) (t : Fin (p.length - 1) → unitInterval) (a : Space X x) :
    (extend G).map p (t, a) = Space.base base CubePlus.star :=
  rfl

/-- Value. The realisation of a `k`-dimensional spatial refinement is a formal `k`-fold
desuspension: its degree is `-k`. -/
theorem degree_realization
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{w}} {k : ℕ}
    (R : SpatialRefinement F k) : R.realization.degree = -(k : ℤ) :=
  rfl

/-- Value. For the cube `2^0` the space of the realisation of a `k`-dimensional spatial
refinement of `F` is the wedge of the `k`-dimensional spheres over the value of `F` at the
vertex, by a homeomorphism that preserves the base points. -/
theorem exists_homeomorph_realization_zero
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 0)) FiniteSet.{w}} {k : ℕ}
    (R : SpatialRefinement F k) (v : Cube 0) :
    ∃ e : BoxMap.Wedge (F.obj ⟨v⟩).carrier k ≃ₜ R.realization.space.right,
      e BoxMap.Wedge.base = R.realization.space.pt :=
  R.exists_homeomorph_realization_zero v

/-- Property. For the cube `2^0` the realisation does not depend on the choices, up to stable
homotopy equivalence: two spatial refinements of a functor, of any two dimensions and with any
little boxes, have stably homotopy equivalent realisations. -/
theorem stablyEquivalent_realization_zero
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 0)) FiniteSet.{w}} {k k' : ℕ}
    (R : SpatialRefinement F k) (R' : SpatialRefinement F k') :
    R.realization.StablyEquivalent R'.realization :=
  (R.stablyEquivalent_realization_zero ⟨fun i => i.elim0⟩).trans
    (R'.stablyEquivalent_realization_zero ⟨fun i => i.elim0⟩).symm

/-- Example. The realisation of a spatial refinement, of any dimension, of a functor on the
cube `2^0` with one element at the vertex is stably homotopy equivalent to the sphere spectrum
`(S⁰, 0)`. -/
theorem stablyEquivalent_sphereSpectrum_of_card_eq_one
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 0)) FiniteSet.{0}} {k : ℕ}
    (R : SpatialRefinement F k) (hF : Nat.card (F.obj ⟨⟨fun i => i.elim0⟩⟩).carrier = 1) :
    R.realization.StablyEquivalent (FormalSuspensionSanity.sphereSpectrum 0) := by
  obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 hF
  have : Unique (F.obj ⟨⟨fun i => i.elim0⟩⟩).carrier := ⟨⟨x⟩, fun y => hs.elim _ _⟩
  exact R.stablyEquivalent_realization_zero_of_unique ⟨fun i => i.elim0⟩

/-- Example. In every dimension `k` there is a spatial refinement of a functor on the cube
`2^0` whose realisation is stably homotopy equivalent to the sphere spectrum `(S⁰, 0)`. -/
theorem exists_stablyEquivalent_sphereSpectrum (k : ℕ) :
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 0)) FiniteSet.{0})
      (R : SpatialRefinement F k),
      R.realization.StablyEquivalent (FormalSuspensionSanity.sphereSpectrum 0) := by
  obtain ⟨R⟩ := nonempty_spatialRefinement (chainLengthLE_cube 0)
    (CubeChains.discreteFunctor fun _ : Fin 0 → Bool => PUnit.{1}) k (Nat.zero_le k)
  exact ⟨_, R, stablyEquivalent_sphereSpectrum_of_card_eq_one R
    (@Nat.card_unique PUnit.{1} _ _)⟩

/-- Non-example. The realisation of a functor on the cube `2^0` with one element at the vertex
is not stably homotopy equivalent to a formal suspension of the one-point space. -/
theorem not_stablyEquivalent_point_of_card_eq_one
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 0)) FiniteSet.{0}} {k : ℕ}
    (R : SpatialRefinement F k) (hF : Nat.card (F.obj ⟨⟨fun i => i.elim0⟩⟩).carrier = 1)
    (m : ℤ) : ¬ R.realization.StablyEquivalent ⟨FormalSuspensionSanity.point, m⟩ := fun h =>
  FormalSuspensionSanity.not_stablyEquivalent_sphereSpectrum_point 0 m
    ((stablyEquivalent_sphereSpectrum_of_card_eq_one R hF).symm.trans h)

/-- Non-example. The degree of the realisation matters: for a functor on the cube `2^0` with
one element at the vertex, the formal suspension of the realisation is not stably homotopy
equivalent to the realisation. -/
theorem not_stablyEquivalent_suspend_of_card_eq_one
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 0)) FiniteSet.{0}} {k : ℕ}
    (R : SpatialRefinement F k) (hF : Nat.card (F.obj ⟨⟨fun i => i.elim0⟩⟩).carrier = 1) :
    ¬ (R.realization.suspend 1).StablyEquivalent R.realization := fun h =>
  FormalSuspensionSanity.not_stablyEquivalent_suspend_sphereSpectrum
    ((((stablyEquivalent_sphereSpectrum_of_card_eq_one R hF).suspend 1).symm.trans h).trans
      (stablyEquivalent_sphereSpectrum_of_card_eq_one R hF))

/-- Value. The space of the realisation of a functor with empty values, on a cube of any
dimension, is a point: all the spaces of the extended diagram are points. -/
theorem subsingleton_realization_of_isEmpty
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{w}} {k : ℕ}
    (R : SpatialRefinement F k) (hF : ∀ v : Cube n, IsEmpty (F.obj ⟨v⟩).carrier) :
    Subsingleton R.realization.space.right := by
  have hX : ∀ x : CubePlus n, ∀ a : Space (fun v : Cube n => BoxMap.Wedge (F.obj ⟨v⟩).carrier k) x,
      a = Space.base (fun _ => BoxMap.Wedge.base) x := by
    intro x a
    cases x with
    | star => rfl
    | vertex v =>
      induction a using BoxMap.Wedge.ind with
      | hbase => rfl
      | hmk y p => exact (hF v).elim y
  have hpt : ∀ z : R.realization.space.right, z = R.realization.space.pt := by
    intro z
    induction z using HomotopyCoherentDiagram.Hocolim.induction_on with
    | base => rfl
    | mk p t a =>
      rw [hX _ a]
      exact HomotopyCoherentDiagram.Hocolim.mk_base _ p t
  exact ⟨fun a b => (hpt a).trans (hpt b).symm⟩

/-- Value. If the set at the vertex of the cube of dimension zero has one element, the
reduced cohomology of the realisation of a spatial refinement of any dimension is the
coefficient module in degree `0`. -/
theorem nonempty_reducedCohomology_zero_of_unique (S : Type u₁) [CommRing S] (A : Type u₂)
    [AddCommGroup A] [Module S A]
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 0)) FiniteSet.{w}} {k : ℕ}
    (R : SpatialRefinement F k) (v : Cube 0) [Unique (F.obj ⟨v⟩).carrier] :
    Nonempty (R.realization.reducedCohomology S A 0 ≃ₗ[S] A) :=
  R.nonempty_reducedCohomology_realization_zero_of_unique S A v

/-- Value. If the set at the vertex of the cube of dimension zero has one element, the
reduced cohomology of the realisation vanishes in every degree other than `0`. -/
theorem subsingleton_reducedCohomology_of_unique (S : Type u₁) [CommRing S] (A : Type u₂)
    [AddCommGroup A] [Module S A]
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 0)) FiniteSet.{w}} {k : ℕ}
    (R : SpatialRefinement F k) (v : Cube 0) [Unique (F.obj ⟨v⟩).carrier] {i : ℤ}
    (hi : i ≠ 0) : Subsingleton (R.realization.reducedCohomology S A i) :=
  R.subsingleton_reducedCohomology_realization_zero_of_unique S A v hi

/-- Example. The one-point diagram on the cube of dimension zero has a spatial refinement of
dimension one. -/
theorem nonempty_spatialRefinement_point_one :
    Nonempty (SpatialRefinement (cubePointFunctor.{0} 0) 1) :=
  nonempty_spatialRefinement (chainLengthLE_cube 0) _ 1 (Nat.zero_le 1)

/-- Value. The realisation of a spatial refinement of dimension one of the one-point diagram
on the cube of dimension zero is the circle, formally desuspended once. -/
theorem nonempty_homeomorph_addCircle (R : SpatialRefinement (cubePointFunctor.{0} 0) 1) :
    Nonempty (R.realization.space.right ≃ₜ AddCircle (1 : ℝ)) ∧ R.realization.degree = -1 := by
  obtain ⟨e, -⟩ := exists_homeomorph_realization_zero R ⟨fun _ => false⟩
  obtain ⟨e'⟩ := BoxMap.BasicSanity.nonempty_homeomorph_addCircle
  exact ⟨⟨e.symm.trans e'⟩, rfl⟩

/-- Example. For every `n`, the one-point diagram on the cube `2^n` has a one-point set at
every vertex and a one-element correspondence on every morphism, and it has a spatial
refinement of dimension zero. -/
theorem exists_spatialRefinement_zero_card_eq_one (n : ℕ) :
    ∃ F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0},
      (∀ v : Cube n, Nat.card (F.obj ⟨v⟩).carrier = 1) ∧
      (∀ {v w : Cube n} (f : v ⟶ w), Nat.card (F.map f.toLoc).carrier = 1) ∧
      Nonempty (SpatialRefinement F 0) := by
  refine ⟨cubePointFunctor n, fun v => Nat.card_unique (α := PUnit.{1}), fun f => ?_, ?_⟩
  · rw [cubePointFunctor_map]
    exact Nat.card_unique (α := PUnit.{1})
  · refine nonempty_spatialRefinement_zero (chainLengthLE_cube n) _ fun f => ?_
    rw [cubePointFunctor_map]
    exact fun _ _ _ => rfl

/-- Property. Over a cube of positive dimension, let every set of the diagram have one
element and every correspondence one element. Then the space of the realisation of a spatial
refinement of dimension zero is connected, although the spheres of dimension zero at the
vertices are not: every vertex other than `(0, …, 0)` has a morphism to the further object
`∗`, whose space is a point, and the homotopy colimit joins the sphere at that vertex to the
base point and to the sphere at `(0, …, 0)`. -/
theorem connectedSpace_of_card_eq_one
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube (n + 1))) FiniteSet.{w}}
    (hobj : ∀ v : Cube (n + 1), Nat.card (F.obj ⟨v⟩).carrier = 1)
    (hmap : ∀ {v w : Cube (n + 1)} (f : v ⟶ w), Nat.card (F.map f.toLoc).carrier = 1)
    (R : SpatialRefinement F 0) : ConnectedSpace R.realization.space.right := by
  open HomotopyCoherentDiagram in
  refine Hocolim.connectedSpace_of_forall_mk_nil (extend R.diagram) fun x a => ?_
  -- the points at the vertices other than `(0, …, 0)` are joined to the point at `∗`
  have hne : ∀ (v : Cube (n + 1)) (_ : v ≠ ⟨fun _ => false⟩)
      (a : BoxMap.Wedge (F.obj ⟨v⟩).carrier 0),
      Hocolim.mk (extend R.diagram) (Quiver.Path.nil : Quiver.Path (vertex v) (vertex v))
        (fun j => j.elim0) a ∈ connectedComponent (Hocolim (extend R.diagram)).pt := by
    intro v hv a
    let e : vertex v ⟶ (CubePlus.star : CubePlus (n + 1)) := ⟨⟨hv⟩⟩
    have h₁ := Hocolim.mk_nil_map_mem_connectedComponent (extend R.diagram) e.toPath
      (fun _ => 0) a
    have h₂ : Hocolim.mk (extend R.diagram)
        (Quiver.Path.nil : Quiver.Path (CubePlus.star : CubePlus (n + 1)) CubePlus.star)
        (fun j => j.elim0) ((extend R.diagram).map e.toPath (fun _ => 0, a)) =
          (Hocolim (extend R.diagram)).pt :=
      Hocolim.mk_base (extend R.diagram) _ _
    rw [h₂] at h₁
    rw [← connectedComponent_eq h₁]
    exact mem_connectedComponent
  cases x with
  | star => exact (Hocolim.mk_base (extend R.diagram) _ _).symm ▸ mem_connectedComponent
  | vertex v =>
    by_cases hv : v = ⟨fun _ => false⟩
    · subst hv
      induction a using BoxMap.Wedge.ind with
      | hbase => exact (Hocolim.mk_base (extend R.diagram) _ _).symm ▸ mem_connectedComponent
      | hmk c q =>
        -- the point is the image of a point at the vertex `(1, …, 1)`
        let f : (⟨fun _ => true⟩ : Cube (n + 1)) ⟶ ⟨fun _ => false⟩ :=
          ⟨⟨fun _ => Bool.false_le _⟩⟩
        obtain ⟨-, ⟨α⟩⟩ := Nat.card_eq_one_iff_unique.1 (hmap f)
        obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.1 (hobj ⟨fun _ => false⟩)
        obtain ⟨q', hq'⟩ := SpatialRefinementSanity.exists_map_eq_mk R f α q
        rw [hsub.elim ((F.map f.toLoc).target α) c] at hq'
        have h₁ := Hocolim.mk_nil_map_mem_connectedComponent (extend R.diagram)
          (inclPath f.toPath) (fun _ => 0)
          (BoxMap.Wedge.mk ((F.map f.toLoc).source α) q')
        have h₂ : (extend R.diagram).map (inclPath f.toPath)
            (fun _ => 0, BoxMap.Wedge.mk ((F.map f.toLoc).source α) q') =
              BoxMap.Wedge.mk c q :=
          (extend_map_inclPath R.diagram f.toPath (fun _ => 0) _).trans hq'
        rw [h₂] at h₁
        refine (connectedComponent_eq (hne _ ?_ _)).symm ▸ h₁
        exact fun h => Bool.noConfusion (congrFun (congrArg Cube.vertex h) 0)
    · exact hne v hv a

/-- Non-example. For the cube of dimension zero the space of the realisation of a spatial
refinement of dimension zero of the one-point diagram is the sphere of dimension zero, which
is not connected: there the object `∗` receives no morphism from the vertex. -/
theorem not_connectedSpace_point_zero (R : SpatialRefinement (cubePointFunctor.{0} 0) 0) :
    ¬ ConnectedSpace R.realization.space.right := by
  intro hc
  obtain ⟨e, he⟩ := exists_homeomorph_realization_zero R ⟨fun _ => false⟩
  have hd : DiscreteTopology
      (BoxMap.Wedge ((cubePointFunctor.{0} 0).obj ⟨⟨fun _ => false⟩⟩).carrier 0) :=
    discreteTopology_wedge_zero _
  have h := PreconnectedSpace.constant inferInstance e.symm.continuous
    (x := R.realization.space.pt) (y := e (BoxMap.Wedge.mk PUnit.unit fun j => j.elim0))
  rw [← he, e.symm_apply_apply, e.symm_apply_apply] at h
  obtain ⟨j, -⟩ := (BoxMap.Wedge.mk_eq_base_iff _ _).1 h.symm
  exact j.elim0

section One

/-! ### The cube of dimension one -/

/-- The sets of a diagram on the cube `2^1` with one element at the vertex `b` and no element
at the other vertex. -/
def oneSet (b : Bool) (v : Fin 1 → Bool) : Type :=
  {_u : PUnit.{1} // v 0 = b}

instance (b : Bool) (v : Fin 1 → Bool) : Finite (oneSet b v) :=
  inferInstanceAs (Finite {_u : PUnit.{1} // v 0 = b})

/-- Example. For each vertex `b` of the cube `2^1` there is a functor to the Burnside category
with one element at `b` and no element at the other vertex, and it has spatial refinements of
every dimension. -/
theorem exists_spatialRefinement_one (b : Bool) (k : ℕ) :
    ∃ F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{0},
      Nat.card (F.obj ⟨⟨fun _ => b⟩⟩).carrier = 1 ∧
      IsEmpty (F.obj ⟨⟨fun _ => !b⟩⟩).carrier ∧ Nonempty (SpatialRefinement F k) := by
  have h₁ : Unique (oneSet b fun _ => b) := ⟨⟨⟨PUnit.unit, rfl⟩⟩, fun _ => Subtype.ext rfl⟩
  have h₀ : IsEmpty (oneSet b fun _ => !b) := ⟨fun x => by cases b <;> exact absurd x.2 (by decide)⟩
  refine ⟨CubeChains.discreteFunctor (oneSet b), Nat.card_unique (α := oneSet b fun _ => b),
    h₀, ?_⟩
  refine nonempty_spatialRefinement_one_of_isEmpty _ k ?_
  cases b
  · exact Or.inl h₀
  · exact Or.inr h₀

variable {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{w}} {k k' : ℕ}

/-- Value. On the cube `2^1`, if the set at the vertex `0` is empty, the space of the
realisation of a `k`-dimensional spatial refinement is the wedge of the spheres of dimension
`k + 1` over the set at the vertex `1`: the spheres at the vertex `1` appear suspended once. -/
theorem exists_homeomorph_realization_one_of_isEmpty_zero (R : SpatialRefinement F k)
    (h₀ : IsEmpty (F.obj ⟨⟨fun _ => false⟩⟩).carrier) :
    ∃ e : BoxMap.Wedge (F.obj ⟨⟨fun _ => true⟩⟩).carrier (k + 1) ≃ₜ R.realization.space.right,
      e BoxMap.Wedge.base = R.realization.space.pt :=
  R.exists_homeomorph_realization_one_suspension

/-- Value. On the cube `2^1`, if the set at the vertex `1` is empty, the space of the
realisation of a `k`-dimensional spatial refinement is the wedge of the spheres of dimension
`k` over the set at the vertex `0`. -/
theorem exists_homeomorph_realization_one_of_isEmpty_one (R : SpatialRefinement F k)
    (h₁ : IsEmpty (F.obj ⟨⟨fun _ => true⟩⟩).carrier) :
    ∃ e : BoxMap.Wedge (F.obj ⟨⟨fun _ => false⟩⟩).carrier k ≃ₜ R.realization.space.right,
      e BoxMap.Wedge.base = R.realization.space.pt :=
  R.exists_homeomorph_realization_one_zero

/-- Property. On the cube `2^1`, for a functor with an empty set at one of the two vertices,
the realisation does not depend on the choices, up to stable homotopy equivalence: two spatial
refinements, of any two dimensions and with any little boxes, have stably homotopy equivalent
realisations. -/
theorem stablyEquivalent_realization_one_of_isEmpty (R : SpatialRefinement F k)
    (R' : SpatialRefinement F k')
    (h : IsEmpty (F.obj ⟨⟨fun _ => false⟩⟩).carrier ∨
      IsEmpty (F.obj ⟨⟨fun _ => true⟩⟩).carrier) :
    R.realization.StablyEquivalent R'.realization := by
  obtain h₀ | h₁ := h
  · exact R.stablyEquivalent_realization_one_suspension.trans
      R'.stablyEquivalent_realization_one_suspension.symm
  · exact R.stablyEquivalent_realization_one_zero.trans
      R'.stablyEquivalent_realization_one_zero.symm

/-- Value. On the cube `2^1`, one element at the vertex `1` and none at the vertex `0` give,
for a spatial refinement of any dimension, a realisation that is stably homotopy equivalent to
the formal suspension `(S⁰, 1)` of the sphere spectrum. -/
theorem stablyEquivalent_sphereSpectrum_one
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{0}}
    (R : SpatialRefinement F k) (h₁ : Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 1)
    (h₀ : IsEmpty (F.obj ⟨⟨fun _ => false⟩⟩).carrier) :
    R.realization.StablyEquivalent (FormalSuspensionSanity.sphereSpectrum 1) := by
  obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 h₁
  have : Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier := ⟨⟨x⟩, fun y => hs.elim _ _⟩
  exact R.stablyEquivalent_realization_one_suspension.trans
    (Topology.FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl
      (BoxMap.Wedge.nonempty_basedHomotopyEquiv_zero_bool _))

/-- Value. On the cube `2^1`, one element at the vertex `0` and none at the vertex `1` give a
realisation that is stably homotopy equivalent to the sphere spectrum `(S⁰, 0)`. -/
theorem stablyEquivalent_sphereSpectrum_zero
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{0}}
    (R : SpatialRefinement F k) (h₀ : Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 1)
    (h₁ : IsEmpty (F.obj ⟨⟨fun _ => true⟩⟩).carrier) :
    R.realization.StablyEquivalent (FormalSuspensionSanity.sphereSpectrum 0) := by
  obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 h₀
  have : Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier := ⟨⟨x⟩, fun y => hs.elim _ _⟩
  exact R.stablyEquivalent_realization_one_zero.trans
    (Topology.FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl
      (BoxMap.Wedge.nonempty_basedHomotopyEquiv_zero_bool _))

/-- Non-example. The vertex matters: on the cube `2^1`, the realisation for one element at the
vertex `1` and none at `0` is not stably homotopy equivalent to the sphere spectrum `(S⁰, 0)`,
which is the realisation for one element at the vertex `0`. -/
theorem not_stablyEquivalent_sphereSpectrum_zero
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{0}}
    (R : SpatialRefinement F k) (h₁ : Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 1)
    (h₀ : IsEmpty (F.obj ⟨⟨fun _ => false⟩⟩).carrier) :
    ¬ R.realization.StablyEquivalent (FormalSuspensionSanity.sphereSpectrum 0) := fun h =>
  absurd ((FormalSuspensionSanity.stablyEquivalent_sphereSpectrum_iff 1 0).1
    ((stablyEquivalent_sphereSpectrum_one R h₁ h₀).symm.trans h)) one_ne_zero

/-- Example. In every dimension `k` there are a functor on the cube `2^1` and a spatial
refinement of it whose realisation is stably homotopy equivalent to the formal suspension
`(S⁰, 1)` of the sphere spectrum, and another functor on `2^1` with a spatial refinement whose
realisation is stably homotopy equivalent to the sphere spectrum `(S⁰, 0)`. -/
theorem exists_stablyEquivalent_sphereSpectrum_one (k : ℕ) :
    (∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{0})
      (R : SpatialRefinement F k),
      R.realization.StablyEquivalent (FormalSuspensionSanity.sphereSpectrum 1)) ∧
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{0})
      (R : SpatialRefinement F k),
      R.realization.StablyEquivalent (FormalSuspensionSanity.sphereSpectrum 0) := by
  obtain ⟨F, h₁, h₀, ⟨R⟩⟩ := exists_spatialRefinement_one true k
  obtain ⟨F', h₀', h₁', ⟨R'⟩⟩ := exists_spatialRefinement_one false k
  exact ⟨⟨F, R, stablyEquivalent_sphereSpectrum_one R h₁ h₀⟩,
    F', R', stablyEquivalent_sphereSpectrum_zero R' h₀' h₁'⟩

/-- Value. On the cube `2^1`, for one element at the vertex `1` and none at the vertex `0`,
the reduced cohomology of the realisation is the coefficient module in degree `1`. -/
theorem nonempty_reducedCohomology_one_of_unique (S : Type u₁) [CommRing S] (A : Type u₂)
    [AddCommGroup A] [Module S A] (R : SpatialRefinement F k)
    (h₀ : IsEmpty (F.obj ⟨⟨fun _ => false⟩⟩).carrier)
    (h₁ : Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier) :
    Nonempty (R.realization.reducedCohomology S A 1 ≃ₗ[S] A) :=
  R.nonempty_reducedCohomology_realization_one_suspension S A

/-- Value. On the cube `2^1`, for one element at the vertex `1` and none at the vertex `0`,
the reduced cohomology of the realisation vanishes in every degree other than `1`. -/
theorem subsingleton_reducedCohomology_one_of_unique (S : Type u₁) [CommRing S] (A : Type u₂)
    [AddCommGroup A] [Module S A] (R : SpatialRefinement F k)
    (h₀ : IsEmpty (F.obj ⟨⟨fun _ => false⟩⟩).carrier)
    (h₁ : Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier) {i : ℤ} (hi : i ≠ 1) :
    Subsingleton (R.realization.reducedCohomology S A i) :=
  R.subsingleton_reducedCohomology_realization_one_suspension S A hi

end One

section Edge

/-! ### The cube of dimension one: the map along the edge -/

/-- Example. Every correspondence between finite sets occurs along the edge of the cube `2^1`:
there is a functor on `2^1` with the source of the correspondence at the vertex `1`, its
target at the vertex `0` and the correspondence on the morphism `1 ⟶ 0`, and it has spatial
refinements of every dimension `k ≥ 1`. -/
theorem exists_spatialRefinement_edge {X Y : FiniteSet.{w}} (A : Correspondence X Y) (k : ℕ)
    (hk : 1 ≤ k) :
    ∃ F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{w},
      F.obj ⟨⟨fun _ => true⟩⟩ = X ∧ F.obj ⟨⟨fun _ => false⟩⟩ = Y ∧
        HEq (F.map CubePlus.edgeOne.toLoc) A ∧ Nonempty (SpatialRefinement F k) :=
  ⟨cubeArrowFunctor A, rfl, rfl, heq_of_eq (cubeArrowFunctor_map A _),
    nonempty_spatialRefinement (chainLengthLE_cube 1) _ k hk⟩

variable {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{w}} {k : ℕ}
  (S : Type u₁) [CommRing S] (M : Type u₂) [AddCommGroup M] [Module S M] [Module.Finite S M]

/-- Value. On the cube `2^1` the reduced cohomology of the realisation, with coefficients in
a finite module, vanishes outside the degrees `0` and `1`, the degrees of the two vertices. -/
theorem subsingleton_reducedCohomology_one_of_ne (R : SpatialRefinement F k) {i : ℤ}
    (h0 : i ≠ 0) (h1 : i ≠ 1) : Subsingleton (R.realization.reducedCohomology S M i) :=
  R.subsingleton_reducedCohomology_realization_one_of_ne S M h0 h1

/-- Value. On the cube `2^1`, if the correspondence of the morphism `1 ⟶ 0` matches the
elements at the vertex `1` with the elements at the vertex `0`, that is, if its source and
target maps are bijective, the reduced cohomology of the realisation vanishes in every
degree: the map of the diagram cancels the spheres at the two vertices. -/
theorem subsingleton_reducedCohomology_one_of_bijective (R : SpatialRefinement F k)
    (hs : Function.Bijective (F.map CubePlus.edgeOne.toLoc).source)
    (ht : Function.Bijective (F.map CubePlus.edgeOne.toLoc).target) (i : ℤ) :
    Subsingleton (R.realization.reducedCohomology S M i) := by
  have hb := Correspondence.bijective_pullback (F.map CubePlus.edgeOne.toLoc) S M hs ht
  by_cases h0 : i = 0
  · subst h0
    obtain ⟨e⟩ := R.nonempty_reducedCohomology_realization_one_zero_equiv S M
    have := Submodule.subsingleton_iff_eq_bot.2 (LinearMap.ker_eq_bot.2 hb.1)
    exact e.toEquiv.subsingleton
  by_cases h1 : i = 1
  · subst h1
    obtain ⟨e⟩ := R.nonempty_reducedCohomology_realization_one_one_equiv S M
    have := Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 hb.2)
    exact e.toEquiv.subsingleton
  · exact R.subsingleton_reducedCohomology_realization_one_of_ne S M h0 h1

/-- Value: a merge. On the cube `2^1`, let the set at the vertex `1` have one element and the
set at the vertex `0` two, and let the correspondence of the morphism `1 ⟶ 0` have one element
to each of the two. Then the reduced cohomology of the realisation is the coefficient module
in degree `0` and vanishes in the other degrees: the map of the diagram cancels one of the two
spheres at the vertex `0` against the sphere at the vertex `1`. -/
theorem nonempty_reducedCohomology_one_of_merge (R : SpatialRefinement F k)
    [Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier]
    (h₀ : Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 2)
    (ht : Function.Bijective (F.map CubePlus.edgeOne.toLoc).target) :
    Nonempty (R.realization.reducedCohomology S M 0 ≃ₗ[S] M) ∧
      ∀ i : ℤ, i ≠ 0 → Subsingleton (R.realization.reducedCohomology S M i) := by
  have hne : Nonempty (F.obj ⟨⟨fun _ => false⟩⟩).carrier :=
    (Nat.card_pos_iff.1 (by omega)).1
  refine ⟨?_, fun i h0 => ?_⟩
  · obtain ⟨e⟩ := R.nonempty_reducedCohomology_realization_one_zero_equiv S M
    obtain ⟨e'⟩ := Correspondence.nonempty_ker_pullback_linearEquiv
      (F.map CubePlus.edgeOne.toLoc) S M h₀ ht
    exact ⟨e.trans e'⟩
  · by_cases h1 : i = 1
    · subst h1
      obtain ⟨e⟩ := R.nonempty_reducedCohomology_realization_one_one_equiv S M
      have := Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2
        (Correspondence.surjective_pullback_of_bijective_target
          (F.map CubePlus.edgeOne.toLoc) S M ht))
      exact e.toEquiv.subsingleton
    · exact R.subsingleton_reducedCohomology_realization_one_of_ne S M h0 h1

/-- Value: a split. On the cube `2^1`, let the set at the vertex `0` have one element and the
set at the vertex `1` two, and let the correspondence of the morphism `1 ⟶ 0` have one element
from each of the two. Then the reduced cohomology of the realisation is the coefficient module
in degree `1` and vanishes in the other degrees. -/
theorem nonempty_reducedCohomology_one_of_split (R : SpatialRefinement F k)
    [Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier]
    (h₁ : Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 2)
    (hs : Function.Bijective (F.map CubePlus.edgeOne.toLoc).source) :
    Nonempty (R.realization.reducedCohomology S M 1 ≃ₗ[S] M) ∧
      ∀ i : ℤ, i ≠ 1 → Subsingleton (R.realization.reducedCohomology S M i) := by
  have hne : Nonempty (F.obj ⟨⟨fun _ => true⟩⟩).carrier :=
    (Nat.card_pos_iff.1 (by omega)).1
  refine ⟨?_, fun i h1 => ?_⟩
  · obtain ⟨e⟩ := R.nonempty_reducedCohomology_realization_one_one_equiv S M
    obtain ⟨e'⟩ := Correspondence.nonempty_quotient_range_pullback_linearEquiv
      (F.map CubePlus.edgeOne.toLoc) S M h₁ hs
    exact ⟨e.trans e'⟩
  · by_cases h0 : i = 0
    · subst h0
      obtain ⟨e⟩ := R.nonempty_reducedCohomology_realization_one_zero_equiv S M
      have := Submodule.subsingleton_iff_eq_bot.2 (LinearMap.ker_eq_bot.2
        (Correspondence.injective_pullback_of_bijective_source
          (F.map CubePlus.edgeOne.toLoc) S M hs))
      exact e.toEquiv.subsingleton
    · exact R.subsingleton_reducedCohomology_realization_one_of_ne S M h0 h1

/-- Value: parallel elements. On the cube `2^1`, let the sets at the two vertices have one
element each, and let the correspondence of the morphism `1 ⟶ 0` have `n` elements. Then the
reduced cohomology of the realisation with integer coefficients in degree `1` is the group of
the integers modulo `n`: the map of the diagram is a map of spheres of degree `n`, one for
each element, and the realisation is a Moore spectrum. -/
theorem nonempty_reducedCohomology_one_linearEquiv_zmod (R : SpatialRefinement F k)
    [Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier] [Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier] :
    Nonempty (R.realization.reducedCohomology ℤ ℤ 1 ≃ₗ[ℤ]
      ZMod (Nat.card (F.map CubePlus.edgeOne.toLoc).carrier)) := by
  obtain ⟨e⟩ := R.nonempty_reducedCohomology_realization_one_one_equiv ℤ ℤ
  obtain ⟨e'⟩ := Correspondence.nonempty_quotient_range_pullback_linearEquiv_zmod
    (F.map CubePlus.edgeOne.toLoc)
  exact ⟨e.trans e'⟩

/-- Value: parallel elements. In the situation of
`nonempty_reducedCohomology_one_linearEquiv_zmod` with `n ≠ 0`, the reduced cohomology of the
realisation with integer coefficients vanishes in degree `0`. -/
theorem subsingleton_reducedCohomology_one_zero_of_card_ne_zero (R : SpatialRefinement F k)
    [Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier] [Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier]
    (hn : Nat.card (F.map CubePlus.edgeOne.toLoc).carrier ≠ 0) :
    Subsingleton (R.realization.reducedCohomology ℤ ℤ 0) := by
  obtain ⟨e⟩ := R.nonempty_reducedCohomology_realization_one_zero_equiv ℤ ℤ
  have := Submodule.subsingleton_iff_eq_bot.2 (LinearMap.ker_eq_bot.2
    (Correspondence.injective_pullback_of_subsingleton (F.map CubePlus.edgeOne.toLoc) ℤ ℤ
      fun m hm => (smul_eq_zero.1 hm).resolve_left hn))
  exact e.toEquiv.subsingleton

variable {k' : ℕ} in
/-- Property. On the cube `2^1` the reduced cohomology of the realisation does not depend on
the choices: two spatial refinements of a functor, of any two dimensions and with any little
boxes, have realisations with isomorphic reduced cohomology in every degree. -/
theorem nonempty_reducedCohomology_one_linearEquiv (R : SpatialRefinement F k)
    (R' : SpatialRefinement F k') (i : ℤ) :
    Nonempty (R.realization.reducedCohomology S M i ≃ₗ[S]
      R'.realization.reducedCohomology S M i) := by
  by_cases h0 : i = 0
  · subst h0
    obtain ⟨e⟩ := R.nonempty_reducedCohomology_realization_one_zero_equiv S M
    obtain ⟨e'⟩ := R'.nonempty_reducedCohomology_realization_one_zero_equiv S M
    exact ⟨e.trans e'.symm⟩
  by_cases h1 : i = 1
  · subst h1
    obtain ⟨e⟩ := R.nonempty_reducedCohomology_realization_one_one_equiv S M
    obtain ⟨e'⟩ := R'.nonempty_reducedCohomology_realization_one_one_equiv S M
    exact ⟨e.trans e'.symm⟩
  · have := R.subsingleton_reducedCohomology_realization_one_of_ne S M h0 h1
    have := R'.subsingleton_reducedCohomology_realization_one_of_ne S M h0 h1
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- Example. In every dimension `k ≥ 1` there are a merge and a split with a spatial
refinement: a functor on the cube `2^1` whose realisation has the coefficient module as
reduced cohomology in degree `0` only, and another one whose realisation has it in degree `1`
only. -/
theorem exists_reducedCohomology_one_of_merge_of_split (k : ℕ) (hk : 1 ≤ k) :
    (∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{0})
      (R : SpatialRefinement F k), Nonempty (R.realization.reducedCohomology S M 0 ≃ₗ[S] M) ∧
        ∀ i : ℤ, i ≠ 0 → Subsingleton (R.realization.reducedCohomology S M i)) ∧
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{0})
      (R : SpatialRefinement F k), Nonempty (R.realization.reducedCohomology S M 1 ≃ₗ[S] M) ∧
        ∀ i : ℤ, i ≠ 1 → Subsingleton (R.realization.reducedCohomology S M i) := by
  let merge : Correspondence onePoint.{0} ⟨Bool, inferInstance⟩ :=
    ⟨Bool, inferInstance, fun _ => PUnit.unit, id⟩
  let split : Correspondence ⟨Bool, inferInstance⟩ onePoint.{0} :=
    ⟨Bool, inferInstance, id, fun _ => PUnit.unit⟩
  obtain ⟨R⟩ := nonempty_spatialRefinement (chainLengthLE_cube 1) (cubeArrowFunctor merge) k hk
  obtain ⟨R'⟩ := nonempty_spatialRefinement (chainLengthLE_cube 1) (cubeArrowFunctor split) k hk
  have hcard : Nat.card Bool = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  have hu : Unique PUnit.{1} := inferInstance
  refine ⟨⟨_, R, ?_⟩, _, R', ?_⟩
  · exact @nonempty_reducedCohomology_one_of_merge _ _ S _ M _ _ _ R hu hcard
      ((cubeArrowFunctor_map merge _).symm ▸ Function.bijective_id)
  · exact @nonempty_reducedCohomology_one_of_split _ _ S _ M _ _ _ R' hu hcard
      ((cubeArrowFunctor_map split _).symm ▸ Function.bijective_id)

/-- Example. For every `n` and every dimension `k ≥ 1` there are a functor on the cube `2^1`
with one element at each vertex and `n` elements along the edge, and a spatial refinement of
it whose realisation has the integers modulo `n` as reduced cohomology with integer
coefficients in degree `1`. For `n = 2` this group has two elements, so this realisation has
not the cohomology of a wedge of spheres. -/
theorem exists_reducedCohomology_one_linearEquiv_zmod (n k : ℕ) (hk : 1 ≤ k) :
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{0})
      (R : SpatialRefinement F k),
      Nonempty (R.realization.reducedCohomology ℤ ℤ 1 ≃ₗ[ℤ] ZMod n) := by
  let A : Correspondence onePoint.{0} onePoint.{0} :=
    ⟨Fin n, inferInstance, fun _ => PUnit.unit, fun _ => PUnit.unit⟩
  obtain ⟨R⟩ := nonempty_spatialRefinement (chainLengthLE_cube 1) (cubeArrowFunctor A) k hk
  have hu : Unique PUnit.{1} := inferInstance
  have hcard : Nat.card ((cubeArrowFunctor A).map CubePlus.edgeOne.toLoc).carrier = n :=
    (congrArg (fun B : Correspondence onePoint.{0} onePoint.{0} => Nat.card B.carrier)
      (cubeArrowFunctor_map A _)).trans (Nat.card_fin n)
  obtain ⟨e⟩ := @nonempty_reducedCohomology_one_linearEquiv_zmod _ _ R hu hu
  rw [hcard] at e
  exact ⟨_, R, ⟨e⟩⟩

/-- Value. On the cube `2^1`, one element at each vertex and one element along the edge give a
realisation that is stably homotopy equivalent to a point: the map of the diagram is a map of
spheres of degree one, and the spheres at the two vertices cancel. -/
theorem stablyEquivalent_point_of_card_eq_one (R : SpatialRefinement F k)
    [Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier] [Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier]
    (h : Nat.card (F.map CubePlus.edgeOne.toLoc).carrier = 1) (d : ℤ) :
    R.realization.StablyEquivalent ⟨FormalSuspensionSanity.point, d⟩ :=
  haveI := FormalSuspensionSanity.subsingleton_point
  R.stablyEquivalent_realization_one_of_subsingleton CubePlus.edgeOne h
    FormalSuspensionSanity.point d

/-- Non-example. On the cube `2^1`, the realisation for one element at each vertex and one
element along the edge is not stably homotopy equivalent to a formal suspension `(S⁰, m)` of
the sphere spectrum, while the realisations for one element at one vertex only are such. -/
theorem not_stablyEquivalent_sphereSpectrum_of_card_eq_one (R : SpatialRefinement F k)
    [Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier] [Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier]
    (h : Nat.card (F.map CubePlus.edgeOne.toLoc).carrier = 1) (m : ℤ) :
    ¬ R.realization.StablyEquivalent (FormalSuspensionSanity.sphereSpectrum m) := fun hm =>
  FormalSuspensionSanity.not_stablyEquivalent_sphereSpectrum_point m 0
    (hm.symm.trans (stablyEquivalent_point_of_card_eq_one R h 0))

end Edge

end RealizationSanity

end Burnside
