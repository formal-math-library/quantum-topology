/-
The realisation of a spatial refinement on the cube of dimension one, for a correspondence with
one element between sets with one element.
-/
import Canon.Lemmas.BoxMap.Grow
import Canon.Lemmas.Burnside.RealizationOne
import Canon.Lemmas.HomotopyCoherent.HocolimCone
import Canon.Lemmas.Topology.FormalSuspensionContraction

/-!
# The realisation on the cube of dimension one: a contractible mapping cone

The cube `2^1` has the vertices `1` and `0` and a morphism `1 ⟶ 0`. The homotopy colimit over
`2^1_+` of the extension of a diagram on `2^1` is the reduced mapping cone of the map of the
morphism `1 ⟶ 0`. If that map is a homotopy equivalence, compatibly with itself, the mapping
cone is contracted to its base point.

Let `F` be a functor on `2^1` with values in the Burnside category such that `F(1)` and `F(0)`
have one element each and the correspondence of the morphism `1 ⟶ 0` has one element. The map
of a `k`-dimensional spatial refinement of `F` is then the box map of one little box, a map
`S^k → S^k` of degree one, and the space of the realisation is contractible: the realisation
has no reduced cohomology and is stably homotopy equivalent to a point. A homotopy colimit
that forgot the map would give the wedge of a `k`-sphere and a `(k + 1)`-sphere here.

## Main results

* `Burnside.CubePlus.exists_homeomorph_hocolim_extend_one_mappingCone`: the homotopy colimit
  over `2^1_+` is the reduced mapping cone `Topology.MappingCone` of the map
  `Burnside.CubePlus.edgeMap` of the morphism `1 ⟶ 0`.
* `Burnside.CubePlus.exists_contraction_hocolim_extend_one`: the contraction of the homotopy
  colimit over `2^1_+`.
* `Burnside.SpatialRefinement.exists_contraction_realization_one`: the contraction of the
  space of the realisation.
* `Burnside.SpatialRefinement.subsingleton_reducedCohomology_realization_one`,
  `Burnside.SpatialRefinement.nonempty_basedHomotopyEquiv_realization_one`,
  `Burnside.SpatialRefinement.stablyEquivalent_realization_one_of_subsingleton`.
-/

universe u v w

open CategoryTheory Topology AlgebraicTopology HomotopyCoherentDiagram

namespace Burnside

namespace CubePlus

variable {X : Cube 1 → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}
  (G : HomotopyCoherentDiagram X base)

/-- The morphism `1 ⟶ 0` of the cube `2^1`. -/
def edgeOne : (⟨fun _ => true⟩ : Cube 1) ⟶ ⟨fun _ => false⟩ :=
  ⟨⟨fun _ => Bool.false_le _⟩⟩

/-- The map of the diagram along the edge `1 ⟶ 0`. -/
def edgeMap : X ⟨fun _ => true⟩ → X ⟨fun _ => false⟩ := fun a =>
  G.map edgeOne.toPath (fun j => j.elim0, a)

/-- The morphism of `2^1_+` from the vertex `1` to the vertex `0`. -/
def oneToZero : vertex (⟨fun _ => true⟩ : Cube 1) ⟶ vertex ⟨fun _ => false⟩ :=
  ⟨⟨⟨⟨⟨fun _ => Bool.false_le _⟩⟩⟩⟩⟩

/-- The morphism of `2^1_+` from the vertex `1` to the further object `∗`. -/
def oneToStar : vertex (⟨fun _ => true⟩ : Cube 1) ⟶ star :=
  ⟨⟨cube_one_ne⟩⟩

/-- Every morphism of `2^1_+` with source the vertex `1` is an identity, the morphism to the
vertex `0` or the morphism to `∗`. -/
theorem exists_eq_of_one {y : CubePlus 1} (f : vertex (⟨fun _ => true⟩ : Cube 1) ⟶ y) :
    (∃ h : vertex (⟨fun _ => true⟩ : Cube 1) = y, f = eqToHom h) ∨
      (∃ h : vertex (⟨fun _ => false⟩ : Cube 1) = y, f = oneToZero ≫ eqToHom h) ∨
        ∃ h : (star : CubePlus 1) = y, f = oneToStar ≫ eqToHom h := by
  cases y with
  | vertex w =>
    rcases eq_or_eq_of_cube_one w with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | star => exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- The space of the extended diagram at an object of `2^1_+` other than the two vertices of
the cube is a point. -/
theorem subsingleton_space_of_ne (X : Cube 1 → Type w) (c : CubePlus 1)
    (hc : c ≠ vertex ⟨fun _ => true⟩) (hc' : c ≠ vertex ⟨fun _ => false⟩) :
    Subsingleton (Space X c) := by
  cases c with
  | vertex w =>
    rcases eq_or_eq_of_cube_one w with rfl | rfl
    · exact absurd rfl hc
    · exact absurd rfl hc'
  | star => exact inferInstanceAs (Subsingleton PUnit)

/-- The map of the extended diagram for the morphism from the vertex `1` to the vertex `0` is
the map of the diagram for any morphism `1 ⟶ 0` of the cube. -/
theorem extend_map_oneToZero (f : (⟨fun _ => true⟩ : Cube 1) ⟶ ⟨fun _ => false⟩)
    (a : X ⟨fun _ => true⟩) :
    (extend G).map oneToZero.toPath (fun _ => 0, a) = G.map f.toPath (fun _ => 0, a) :=
  rfl

/-- **For `n = 1` the homotopy colimit over `2^1_+` is the reduced mapping cone of the map of
the edge.** The homotopy colimit of the extension to `2^1_+` of a homotopy coherent diagram on
the cube `2^1` is homeomorphic to the reduced mapping cone of the map of the diagram for the
morphism `1 ⟶ 0`, by a homeomorphism that preserves the base points, is the inclusion on the
space at the vertex `0`, and sends the cylinder over the space at the vertex `1` to the
cylinder of the cone; the end `0` of the cylinder is glued to the space at the vertex `0`, and
the end `1` is the point over `∗`. -/
theorem exists_homeomorph_hocolim_extend_one_mappingCone_apply :
    ∃ e : (Hocolim (extend G)).right ≃ₜ
        Topology.MappingCone (edgeMap G) (base ⟨fun _ => true⟩) (base ⟨fun _ => false⟩),
      e (Hocolim (extend G)).pt =
        Topology.MappingCone.base (edgeMap G) (base ⟨fun _ => true⟩) (base ⟨fun _ => false⟩) ∧
      (∀ y : X ⟨fun _ => false⟩,
        e (Hocolim.mk (extend G) (Quiver.Path.nil : Quiver.Path (vertex ⟨fun _ => false⟩) _)
            (fun j => j.elim0) y) =
          Topology.MappingCone.incl (edgeMap G) (base ⟨fun _ => true⟩) (base ⟨fun _ => false⟩)
            y) ∧
      ∀ q : X ⟨fun _ => true⟩ × unitInterval,
        e (Hocolim.fromCylinder (extend G) oneToZero oneToStar q) =
          Topology.MappingCone.cell (edgeMap G) (base ⟨fun _ => true⟩) (base ⟨fun _ => false⟩)
            q :=
  Hocolim.exists_homeomorph_mappingCone (extend G) oneToZero oneToStar exists_eq_of_one
    exists_eq_eqToHom_of_zero exists_eq_eqToHom_of_star
    (fun h => cube_one_ne (Option.some.inj h)) (Option.some_ne_none _) (Option.some_ne_none _)
    (subsingleton_space_of_ne X) (edgeMap G) fun a =>
      congrArg (fun t : Fin 0 → unitInterval => G.map edgeOne.toPath (t, a))
        (funext fun j => j.elim0)

/-- For `n = 1`, the homotopy colimit of the extension to `2^1_+` of a homotopy coherent
diagram on the cube `2^1` is homeomorphic to the reduced mapping cone of the map of the diagram
for the morphism `1 ⟶ 0`, by a homeomorphism that preserves the base points. -/
theorem exists_homeomorph_hocolim_extend_one_mappingCone :
    ∃ e : (Hocolim (extend G)).right ≃ₜ
        Topology.MappingCone (edgeMap G) (base ⟨fun _ => true⟩) (base ⟨fun _ => false⟩),
      e (Hocolim (extend G)).pt =
        Topology.MappingCone.base (edgeMap G) (base ⟨fun _ => true⟩) (base ⟨fun _ => false⟩) := by
  obtain ⟨e, he, -⟩ := exists_homeomorph_hocolim_extend_one_mappingCone_apply G
  exact ⟨e, he⟩

/-- For `n = 1`, let `f` be the map of a homotopy coherent diagram on the cube `2^1` for the
morphism `1 ⟶ 0`. Let `g` be a pointed map in the other direction, and let `G₀` and `L` be
pointed homotopies from the identities of the spaces at `0` and at `1` to `f ∘ g` and to
`g ∘ f` that commute with `f` at every time. Then the homotopy colimit of the extension of the
diagram to `2^1_+`, the reduced mapping cone of `f`, is contracted to its base point by a
homotopy that fixes the base point. -/
theorem exists_contraction_hocolim_extend_one (f : (⟨fun _ => true⟩ : Cube 1) ⟶ ⟨fun _ => false⟩)
    (g : C(X ⟨fun _ => false⟩, X ⟨fun _ => true⟩))
    (hg : g (base ⟨fun _ => false⟩) = base ⟨fun _ => true⟩)
    (G₀ : C(unitInterval × X ⟨fun _ => false⟩, X ⟨fun _ => false⟩))
    (L : C(unitInterval × X ⟨fun _ => true⟩, X ⟨fun _ => true⟩))
    (hG0 : ∀ y, G₀ (0, y) = y) (hL0 : ∀ a, L (0, a) = a)
    (hG1 : ∀ y, G₀ (1, y) = G.map f.toPath (fun _ => 0, g y))
    (hL1 : ∀ a, L (1, a) = g (G.map f.toPath (fun _ => 0, a)))
    (hGpt : ∀ u, G₀ (u, base ⟨fun _ => false⟩) = base ⟨fun _ => false⟩)
    (hLpt : ∀ u, L (u, base ⟨fun _ => true⟩) = base ⟨fun _ => true⟩)
    (hcomm : ∀ u a,
      G.map f.toPath (fun _ => 0, L (u, a)) = G₀ (u, G.map f.toPath (fun _ => 0, a))) :
    ∃ K : C(unitInterval × (Hocolim (extend G)).right, (Hocolim (extend G)).right),
      (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = (Hocolim (extend G)).pt) ∧
        ∀ u, K (u, (Hocolim (extend G)).pt) = (Hocolim (extend G)).pt :=
  Hocolim.exists_contraction_of_span (extend G) oneToZero oneToStar exists_eq_of_one
    exists_eq_eqToHom_of_zero exists_eq_eqToHom_of_star
    (fun h => cube_one_ne (Option.some.inj h)) (Option.some_ne_none _) (Option.some_ne_none _)
    (subsingleton_space_of_ne X) g hg G₀ L hG0 hL0
    (fun y => (hG1 y).trans (extend_map_oneToZero G f _).symm)
    (fun a => (hL1 a).trans (congrArg g (extend_map_oneToZero G f a).symm)) hGpt hLpt
    fun u a => ((extend_map_oneToZero G f _).trans (hcomm u a)).trans
      (congrArg (fun b => G₀ (u, b)) (extend_map_oneToZero G f a).symm)

end CubePlus

namespace SpatialRefinement

variable {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{u}} {k : ℕ}

/-- **The realisation of one element over each vertex of `2^1`, joined by one element.** For
the cube of dimension one, let `F(1)` and `F(0)` have one element each and let the
correspondence of the morphism `1 ⟶ 0` have one element. Then the space of the realisation of
a `k`-dimensional spatial refinement of `F` is contracted to its base point by a homotopy that
fixes the base point: it is the mapping cone of the box map of one little box, and this map is
homotopic to a homeomorphism of spheres through the box maps of the box grown to the unit
box. -/
theorem exists_contraction_realization_one (R : SpatialRefinement F k)
    [Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier] [Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier]
    (f : (⟨fun _ => true⟩ : Cube 1) ⟶ ⟨fun _ => false⟩)
    (hf : Nat.card (F.map f.toLoc).carrier = 1) :
    ∃ K : C(unitInterval × R.realization.space.right, R.realization.space.right),
      (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = R.realization.space.pt) ∧
        ∀ u, K (u, R.realization.space.pt) = R.realization.space.pt := by
  have hA : Nat.card (F.map (composePath f.toPath).toLoc).carrier = 1 := hf
  obtain ⟨hsub, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 hA
  let uA : Unique (F.map (composePath f.toPath).toLoc).carrier := ⟨⟨x⟩, fun y => hsub.elim y x⟩
  obtain ⟨g, G₀, L, hg, hG0, hL0, hG1, hL1, hGpt, hLpt, hcomm⟩ :=
    BoxMap.exists_homotopy_of_unique (F.map (composePath f.toPath).toLoc).source
      (F.map (composePath f.toPath).toLoc).target (R.boxes f.toPath fun _ => 0)
  have hmap : ∀ a, R.diagram.map f.toPath (fun _ => 0, a) =
      BoxMap.induced (F.map (composePath f.toPath).toLoc).source
        (F.map (composePath f.toPath).toLoc).target (R.boxes f.toPath fun _ => 0) a :=
    fun a => R.map_eq f.toPath _ a
  exact CubePlus.exists_contraction_hocolim_extend_one R.diagram f g hg G₀ L hG0 hL0
    (fun y => (hG1 y).trans (hmap _).symm) (fun a => (hL1 a).trans (congrArg g (hmap a).symm))
    hGpt hLpt
    fun u a => ((hmap _).trans (hcomm u a)).trans (congrArg (fun b => G₀ (u, b)) (hmap a).symm)

/-- In the situation of `exists_contraction_realization_one`, the space of the realisation is
homotopy equivalent to a point, as a pointed space. -/
theorem nonempty_basedHomotopyEquiv_realization_one (R : SpatialRefinement F k)
    [Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier] [Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier]
    (f : (⟨fun _ => true⟩ : Cube 1) ⟶ ⟨fun _ => false⟩)
    (hf : Nat.card (F.map f.toLoc).carrier = 1) :
    Nonempty (ContinuousMap.BasedHomotopyEquiv R.realization.space.pt
      (PUnit.unit : PUnit.{u + 1})) := by
  obtain ⟨K, hK0, hK1, hKpt⟩ := exists_contraction_realization_one R f hf
  exact ContinuousMap.nonempty_basedHomotopyEquiv_of_contraction _ _ K hK0 hK1 hKpt

/-- In the situation of `exists_contraction_realization_one`, the realisation is stably
homotopy equivalent to every formal suspension of a one-point space. -/
theorem stablyEquivalent_realization_one_of_subsingleton (R : SpatialRefinement F k)
    [Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier] [Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier]
    (f : (⟨fun _ => true⟩ : Cube 1) ⟶ ⟨fun _ => false⟩)
    (hf : Nat.card (F.map f.toLoc).carrier = 1) (P : PointedTopCat.{v}) [Subsingleton P.right]
    (d : ℤ) : R.realization.StablyEquivalent ⟨P, d⟩ := by
  obtain ⟨K, hK0, hK1, hKpt⟩ := exists_contraction_realization_one R f hf
  exact FormalSuspension.stablyEquivalent_of_contraction R.realization K hK0 hK1 hKpt P d

/-- In the situation of `exists_contraction_realization_one`, the reduced cohomology of the
realisation vanishes in every degree: the one element over the vertex `0` and the one element
over the vertex `1` cancel. -/
theorem subsingleton_reducedCohomology_realization_one (S : Type w) [CommRing S] (A : Type v)
    [AddCommGroup A] [Module S A] (R : SpatialRefinement F k)
    [Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier] [Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier]
    (f : (⟨fun _ => true⟩ : Cube 1) ⟶ ⟨fun _ => false⟩)
    (hf : Nat.card (F.map f.toLoc).carrier = 1) (i : ℤ) :
    Subsingleton (R.realization.reducedCohomology S A i) := by
  obtain ⟨K, hK0, hK1, hKpt⟩ := exists_contraction_realization_one R f hf
  exact FormalSuspension.subsingleton_reducedCohomology_of_contraction S A R.realization K hK0
    hK1 hKpt i

end SpatialRefinement

end Burnside
