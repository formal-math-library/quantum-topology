/-
Maps of the realisations of cube-shaped diagrams induced by strict maps of the diagrams.
-/
import Canon.Burnside.Realization
import Canon.Lemmas.BoxMap.WedgeSuspension
import Canon.Lemmas.HomotopyCoherent.HocolimMap
import Canon.Lemmas.Topology.FormalSuspension

/-!
# Maps of realisations

A strict map between two homotopy coherent diagrams on the cube category `2^n`, a family of
pointed maps of the spaces that commutes with the maps of the diagrams, extends, by the map of
the point at the further object `∗`, to a strict map of the diagrams on `2^n_+`, and so it
induces a map of the homotopy colimits of the extended diagrams. A family of homeomorphisms
induces a homeomorphism.

For two spatial refinements of the same dimension, of two diagrams in the Burnside category of
the shape of the cube `2^n`, whose homotopy coherent diagrams are conjugate by homeomorphisms
of the wedges of spheres that keep the base points, the spaces of the realisations are
homeomorphic, and the realisations are stably homotopy equivalent.

## Main definitions

* `Burnside.CubePlus.Space.map φ`: the maps of the spaces of the extended diagrams.
* `Burnside.CubePlus.extendStrictMap φ`: the strict map of the extended diagrams induced by a
  strict map `φ` of diagrams on the cube.
* `Burnside.CubePlus.hocolimHomeomorph D D' h hpt hmap`: the induced homeomorphism.
* `Burnside.SpatialRefinement.realizationHomeomorph R R' h hpt hmap`: the homeomorphism of the
  spaces of the realisations of two spatial refinements with conjugate diagrams.

## Main results

* `Burnside.CubePlus.extend_map_spaceMap`: the extended family commutes with the maps of the
  extended diagrams.
* `Burnside.SpatialRefinement.realization_stablyEquivalent_of_homeomorph`: spatial refinements
  with conjugate diagrams have stably homotopy equivalent realisations.
-/

universe w w' u

open CategoryTheory HomotopyCoherentDiagram

namespace Burnside

namespace CubePlus

variable {n : ℕ} {X : Cube n → Type w} {X' : Cube n → Type w'}

/-- The maps of the spaces of the extended diagrams given by a family of maps of the spaces at
the vertices of the cube: the given map at a vertex, and the map of the point at `∗`. -/
def Space.map (φ : ∀ v, X v → X' v) : ∀ x : CubePlus n, Space X x → Space X' x
  | vertex v => φ v
  | star => fun _ => PUnit.unit

/-- The maps of the spaces of the extended diagrams keep the base points when the maps at the
vertices do. -/
theorem Space.map_base {φ : ∀ v, X v → X' v} {base : ∀ v, X v} {base' : ∀ v, X' v}
    (hpt : ∀ v, φ v (base v) = base' v) (x : CubePlus n) :
    Space.map φ x (Space.base base x) = Space.base base' x := by
  cases x with
  | vertex v => exact hpt v
  | star => rfl

/-- The maps of the spaces of the extended diagrams are injective when the maps at the
vertices are. -/
theorem Space.map_injective {φ : ∀ v, X v → X' v} (h : ∀ v, Function.Injective (φ v))
    (x : CubePlus n) : Function.Injective (Space.map φ x) := by
  cases x with
  | vertex v => exact h v
  | star => exact fun _ _ _ => rfl

/-- The maps of the spaces of the extended diagrams are surjective when the maps at the
vertices are. -/
theorem Space.map_surjective {φ : ∀ v, X v → X' v} (h : ∀ v, Function.Surjective (φ v))
    (x : CubePlus n) : Function.Surjective (Space.map φ x) := by
  cases x with
  | vertex v => exact h v
  | star => exact fun b => ⟨PUnit.unit, rfl⟩

variable [∀ v, TopologicalSpace (X v)] [∀ v, TopologicalSpace (X' v)]

/-- The maps of the spaces of the extended diagrams are continuous when the maps at the
vertices are. -/
theorem Space.continuous_map {φ : ∀ v, X v → X' v} (hc : ∀ v, Continuous (φ v))
    (x : CubePlus n) : Continuous (Space.map φ x) := by
  cases x with
  | vertex v => exact hc v
  | star => exact continuous_const

/-- The homeomorphisms of the spaces of the extended diagrams given by a family of
homeomorphisms of the spaces at the vertices of the cube. -/
def Space.homeomorph (h : ∀ v, X v ≃ₜ X' v) : ∀ x : CubePlus n, Space X x ≃ₜ Space X' x
  | vertex v => h v
  | star =>
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

/-- The homeomorphisms of the spaces of the extended diagrams are the maps given by the
underlying maps of the homeomorphisms at the vertices. -/
theorem Space.homeomorph_apply (h : ∀ v, X v ≃ₜ X' v) (x : CubePlus n) (a : Space X x) :
    Space.homeomorph h x a = Space.map (fun v => h v) x a := by
  cases x with
  | vertex v => rfl
  | star => rfl

variable {base : ∀ v, X v} {base' : ∀ v, X' v} (D : HomotopyCoherentDiagram X base)
  (D' : HomotopyCoherentDiagram X' base')

section Map

variable {D D'}

/-- A family of pointed maps that commutes with the maps of two diagrams on the cube, extended
by the map of the point at `∗`, commutes with the maps of the extended diagrams. -/
theorem extend_map_spaceMap (φ : StrictMap D D') {x y : CubePlus n} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (a : Space X x) :
    (extend D').map p (t, Space.map (fun v => φ.toFun v) x a) =
      Space.map (fun v => φ.toFun v) y ((extend D).map p (t, a)) := by
  cases y with
  | star => rfl
  | vertex w =>
    cases x with
    | star => exact (φ.map_pt w).symm
    | vertex v => exact φ.map_map _ _ a

/-- The strict map of the extended diagrams on `2^n_+` induced by a strict map of diagrams on
the cube: the given map at a vertex, and the map of the point at `∗`. -/
def extendStrictMap (φ : StrictMap D D') : StrictMap (extend D) (extend D') where
  toFun x := ⟨Space.map (fun v => φ.toFun v) x,
    Space.continuous_map (fun v => (φ.toFun v).continuous) x⟩
  map_pt x := Space.map_base φ.map_pt x
  map_map p t a := extend_map_spaceMap φ p t a

/-- The image of the extended strict map at the further object `∗` is the whole point. -/
theorem range_extendStrictMap_toFun_star (φ : StrictMap D D') :
    Set.range ((extendStrictMap φ).toFun (star : CubePlus n)) = Set.univ :=
  Set.eq_univ_of_forall fun a => ⟨PUnit.unit, Subsingleton.elim (α := PUnit) _ a⟩

end Map

section Homeomorph

variable (h : ∀ v, X v ≃ₜ X' v) (hpt : ∀ v, h v (base v) = base' v)
  (hmap : ∀ {v w : Cube n} (p : Quiver.Path v w) (t : Fin (p.length - 1) → unitInterval)
    (a : X v), D'.map p (t, h v a) = h w (D.map p (t, a)))

/-- The homeomorphism of the homotopy colimits of the extended diagrams induced by a family of
homeomorphisms that keep the base points and commute with the maps of two diagrams on the
cube. -/
def hocolimHomeomorph : (Hocolim (extend D)).right ≃ₜ (Hocolim (extend D')).right :=
  Hocolim.homeomorph (extend D) (extend D') (Space.homeomorph h)
    (fun x => (Space.homeomorph_apply h x _).trans (Space.map_base hpt x))
    (fun {x y} p t a => by
      rw [Space.homeomorph_apply, Space.homeomorph_apply]
      exact extend_map_spaceMap (StrictMap.ofHomeomorph D D' h hpt hmap) p t a)

/-- The induced homeomorphism of the homotopy colimits of the extended diagrams keeps the base
points. -/
theorem hocolimHomeomorph_pt :
    hocolimHomeomorph D D' h hpt hmap (Hocolim (extend D)).pt = (Hocolim (extend D')).pt :=
  rfl

end Homeomorph

end CubePlus

namespace SpatialRefinement

open BoxMap

variable {n : ℕ} {F F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
  {k : ℕ} (R : SpatialRefinement F k) (R' : SpatialRefinement F' k)
  (h : ∀ v : Cube n, Wedge (F.obj ⟨v⟩).carrier k ≃ₜ Wedge (F'.obj ⟨v⟩).carrier k)
  (hpt : ∀ v, h v Wedge.base = Wedge.base)
  (hmap : ∀ {v w : Cube n} (p : Quiver.Path v w) (t : Fin (p.length - 1) → unitInterval)
    (a : Wedge (F.obj ⟨v⟩).carrier k),
    R'.diagram.map p (t, h v a) = h w (R.diagram.map p (t, a)))

/-- **The homeomorphism of the spaces of the realisations of two spatial refinements with
conjugate diagrams**: homeomorphisms of the wedges of spheres at the vertices of the cube that
keep the base points and commute with the maps of the two homotopy coherent diagrams induce a
homeomorphism of the homotopy colimits of the diagrams on `2^n_+`. -/
def realizationHomeomorph : R.realization.space.right ≃ₜ R'.realization.space.right :=
  CubePlus.hocolimHomeomorph R.diagram R'.diagram h hpt hmap

/-- The homeomorphism of the spaces of the realisations keeps the base points. -/
theorem realizationHomeomorph_pt :
    R.realizationHomeomorph R' h hpt hmap R.realization.space.pt = R'.realization.space.pt :=
  rfl

include h hpt hmap in
/-- **Spatial refinements with conjugate diagrams have the same realisation**: if the homotopy
coherent diagrams of two spatial refinements of the same dimension are conjugate by
homeomorphisms of the wedges of spheres that keep the base points, the realisations are stably
homotopy equivalent. -/
theorem realization_stablyEquivalent_of_homeomorph :
    R.realization.StablyEquivalent R'.realization :=
  Topology.FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl
    (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph
      (R.realizationHomeomorph R' h hpt hmap) (R.realizationHomeomorph_pt R' h hpt hmap))

end SpatialRefinement

end Burnside
