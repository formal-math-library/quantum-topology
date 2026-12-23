/-
The realisation of a spatial refinement of a cube-shaped diagram in the Burnside category.
-/
import Canon.Burnside.CubePlus
import Canon.Burnside.SpatialRefinement
import Canon.HomotopyCoherent.Hocolim
import Canon.Topology.StableSpace

/-!
# The realisation of a cube-shaped diagram in the Burnside category

A homotopy coherent diagram of pointed spaces on the cube category `2^n` is extended to the
category `2^n_+` by the one-point space at the further object `∗`. A sequence of composable
morphisms of `2^n_+` that ends at a vertex of the cube runs inside the cube and keeps its maps;
a sequence that ends at `∗` has the constant maps to the point.

Let `F` be a strictly unitary lax 2-functor on the cube category with values in the Burnside
category, and let a `k`-dimensional spatial refinement of `F` be given. The homotopy colimit of the
extension of its diagram to `2^n_+` is a pointed space, an iterated mapping cone of the cube of
wedges of spheres. Its formal `k`-fold desuspension is the realisation.

## Main definitions

* `Burnside.CubePlus.Space X`: the spaces of the extended diagram.
* `Burnside.CubePlus.extend G`: the extended diagram.
* `Burnside.SpatialRefinement.realization R`: the realisation of the spatial refinement `R`.
-/

universe w u

open CategoryTheory

namespace Burnside

namespace CubePlus

variable {n : ℕ}

/-- No sequence of composable morphisms of `2^n_+` leads from `∗` to a vertex of the cube. -/
theorem eq_star_of_path : ∀ {y : CubePlus n}, Quiver.Path (star : CubePlus n) y → y = star
  | _, .nil => rfl
  | y, .cons p e => by
    cases eq_star_of_path p
    cases y with
    | vertex w => exact e.down.down.elim
    | star => rfl

/-- The sequence of morphisms of the cube under a sequence of morphisms of `2^n_+` has the
same length. -/
theorem length_mapPath : ∀ {x y : CubePlus n} (p : Quiver.Path x y),
    ((toCube n).toPrefunctor.mapPath p).length = p.length
  | _, _, .nil => rfl
  | _, _, .cons p _ => congrArg (· + 1) (length_mapPath p)

variable (X : Cube n → Type w)

/-- The spaces of the diagram on `2^n_+` that extends a diagram with the spaces `X v` on the
cube: the space `X v` at a vertex `v`, and the one-point space at `∗`. -/
def Space : CubePlus n → Type w
  | vertex v => X v
  | star => PUnit

/-- The topology of the spaces of the extended diagram. -/
instance Space.topologicalSpace [∀ v, TopologicalSpace (X v)] :
    ∀ x : CubePlus n, TopologicalSpace (Space X x)
  | vertex v => inferInstanceAs (TopologicalSpace (X v))
  | star => inferInstanceAs (TopologicalSpace PUnit)

variable {X}

/-- The base points of the spaces of the extended diagram. -/
def Space.base (base : ∀ v, X v) : ∀ x : CubePlus n, Space X x
  | vertex v => base v
  | star => PUnit.unit

variable [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}

/-- The maps of the extended diagram. A sequence `p` of composable morphisms of `2^n_+` between
two vertices of the cube has the map of the same sequence in the cube, at the same parameters;
a sequence that ends at `∗` has the constant map to the point. No sequence leads from `∗` to a
vertex, and the constant map to the base point stands there. -/
def extendMap (G : HomotopyCoherentDiagram X base) : ∀ {x y : CubePlus n} (p : Quiver.Path x y),
    C((Fin (p.length - 1) → unitInterval) × Space X x, Space X y)
  | vertex _, vertex _, p =>
    (G.map ((toCube n).toPrefunctor.mapPath p)).comp
      ⟨fun q => (fun j => q.1 (Fin.cast (congrArg (· - 1) (length_mapPath p)) j), q.2),
        (continuous_pi fun _ => (continuous_apply _).comp continuous_fst).prodMk continuous_snd⟩
  | star, vertex w, _ => ContinuousMap.const _ (base w)
  | _, star, _ => ContinuousMap.const _ PUnit.unit

variable (G : HomotopyCoherentDiagram X base)

/-- The maps of the extended diagram preserve the base points. -/
theorem extendMap_base {x y : CubePlus n} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) :
    extendMap G p (t, Space.base base x) = Space.base base y := by
  cases y with
  | star => rfl
  | vertex w =>
    cases x with
    | star => rfl
    | vertex v => exact G.map_base _ _

/-- The empty sequence has the identity map in the extended diagram. -/
theorem extendMap_nil (x : CubePlus n)
    (t : Fin ((Quiver.Path.nil : Quiver.Path x x).length - 1) → unitInterval) (a : Space X x) :
    extendMap G Quiver.Path.nil (t, a) = a := by
  cases x with
  | star => rfl
  | vertex v => exact G.map_nil v _ a

/-- The law of a homotopy coherent diagram at a parameter `0`, for the extended diagram. -/
theorem extendMap_zero {x y z : CubePlus n} (p : Quiver.Path x y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) (a : Space X x) (h : t (p.length - 1) = 0) :
    extendMap G (p.comp q) (fun j => t j, a) =
      extendMap G q (fun j => t (p.length + j), extendMap G p (fun j => t j, a)) := by
  cases z with
  | star => rfl
  | vertex w =>
    cases x with
    | star => cases eq_star_of_path (p.comp q)
    | vertex v =>
      cases y with
      | star => cases eq_star_of_path q
      | vertex u =>
        have e := length_mapPath p
        have h₁ := G.map_zero ((toCube n).toPrefunctor.mapPath p)
          ((toCube n).toPrefunctor.mapPath q) t a (by rw [e]; exact h)
        rw [← Prefunctor.mapPath_comp] at h₁
        exact h₁.trans (congrArg
          (fun b : Fin (((toCube n).toPrefunctor.mapPath q).length - 1) → unitInterval =>
            G.map ((toCube n).toPrefunctor.mapPath q)
              (b, G.map ((toCube n).toPrefunctor.mapPath p) (fun j => t j, a)))
          (funext fun j => congrArg t (congrArg (· + j.val) e)))

open HomotopyCoherentDiagram in
/-- The law of a homotopy coherent diagram at a parameter `1`, for the extended diagram. -/
theorem extendMap_one {w x y z z' : CubePlus n} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') (t : ℕ → unitInterval) (a : Space X w) (h : t p.length = 1) :
    extendMap G ((p.cons f).comp (g.toPath.comp q)) (fun j => t j, a) =
      extendMap G ((p.cons (f ≫ g)).comp q) (fun j => skip p.length t j, a) := by
  cases z' with
  | star => rfl
  | vertex w' =>
    cases w with
    | star => cases eq_star_of_path ((p.cons f).comp (g.toPath.comp q))
    | vertex v =>
      have e := length_mapPath p
      have h₁ := G.map_one ((toCube n).toPrefunctor.mapPath p) ((toCube n).map f)
        ((toCube n).map g) ((toCube n).toPrefunctor.mapPath q) t a (by rw [e]; exact h)
      have e₁ : (toCube n).toPrefunctor.mapPath ((p.cons f).comp (g.toPath.comp q)) =
          (((toCube n).toPrefunctor.mapPath p).cons ((toCube n).map f)).comp
            (((toCube n).map g).toPath.comp ((toCube n).toPrefunctor.mapPath q)) := by
        simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons, Prefunctor.mapPath_toPath]
        rfl
      have e₂ : (toCube n).toPrefunctor.mapPath ((p.cons (f ≫ g)).comp q) =
          (((toCube n).toPrefunctor.mapPath p).cons ((toCube n).map f ≫ (toCube n).map g)).comp
            ((toCube n).toPrefunctor.mapPath q) := by
        simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
        rfl
      rw [← e₁, ← e₂, e] at h₁
      exact h₁

open HomotopyCoherentDiagram in
/-- The law of a homotopy coherent diagram for an identity in first place, for the extended
diagram. -/
theorem extendMap_id_first {x y : CubePlus n} (q : Quiver.Path x y) (t : ℕ → unitInterval)
    (a : Space X x) :
    extendMap G ((𝟙 x : x ⟶ x).toPath.comp q) (fun j => t j, a) =
      extendMap G q (fun j => skip 0 t j, a) := by
  cases y with
  | star => rfl
  | vertex w =>
    cases x with
    | star => cases eq_star_of_path q
    | vertex v =>
      have h₁ := G.map_id_first ((toCube n).toPrefunctor.mapPath q) t a
      have e₁ : (toCube n).toPrefunctor.mapPath
            ((𝟙 (vertex v) : vertex v ⟶ vertex v).toPath.comp q) =
          (𝟙 v : v ⟶ v).toPath.comp ((toCube n).toPrefunctor.mapPath q) := by
        simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_toPath]
        rfl
      exact (congrArg (fun P : Quiver.Path v w => G.map P (fun j => t j, a)) e₁).trans h₁

open HomotopyCoherentDiagram in
/-- The law of a homotopy coherent diagram for an identity between two nonempty sequences, for
the extended diagram. -/
theorem extendMap_id_middle {x y z : CubePlus n} (p : Quiver.Path x y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) (a : Space X x) (hp : p.length ≠ 0) (hq : q.length ≠ 0) :
    extendMap G (p.comp ((𝟙 y : y ⟶ y).toPath.comp q)) (fun j => t j, a) =
      extendMap G (p.comp q) (fun j => merge (p.length - 1) t j, a) := by
  cases z with
  | star => rfl
  | vertex w =>
    cases x with
    | star => cases eq_star_of_path (p.comp q)
    | vertex v =>
      have e := length_mapPath p
      have h₁ := G.map_id_middle ((toCube n).toPrefunctor.mapPath p)
        ((toCube n).toPrefunctor.mapPath q) t a (by rw [e]; exact hp)
        (by rw [length_mapPath]; exact hq)
      have e₁ : (toCube n).toPrefunctor.mapPath (p.comp ((𝟙 y : y ⟶ y).toPath.comp q)) =
          ((toCube n).toPrefunctor.mapPath p).comp
            ((𝟙 ((toCube n).obj y) : (toCube n).obj y ⟶ (toCube n).obj y).toPath.comp
              ((toCube n).toPrefunctor.mapPath q)) := by
        simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_toPath]
        rfl
      rw [← Prefunctor.mapPath_comp, e] at h₁
      exact (congrArg (fun P : Quiver.Path v w => G.map P (fun j => t j, a)) e₁).trans h₁

/-- The law of a homotopy coherent diagram for an identity in last place, for the extended
diagram. -/
theorem extendMap_id_last {x y : CubePlus n} (p : Quiver.Path x y) (t : ℕ → unitInterval)
    (a : Space X x) :
    extendMap G (p.cons (𝟙 y)) (fun j => t j, a) = extendMap G p (fun j => t j, a) := by
  cases y with
  | star => rfl
  | vertex w =>
    cases x with
    | star => cases eq_star_of_path p
    | vertex v => exact G.map_id_last ((toCube n).toPrefunctor.mapPath p) t a

/-- The extension of a homotopy coherent diagram `G` of pointed spaces on the cube category
`2^n` to the category `2^n_+`. The extended diagram has the space of `G` at every vertex of the
cube and the one-point space at the further object `∗`. A sequence of composable morphisms
between vertices has the map that it has in `G`; every sequence that ends at `∗` has the
constant map to the point. So the morphisms to `∗` and all the higher maps that involve `∗`
are constant. -/
def extend : HomotopyCoherentDiagram (Space X) (Space.base base) where
  map := extendMap G
  map_base := extendMap_base G
  map_nil := extendMap_nil G
  map_zero := extendMap_zero G
  map_one := extendMap_one G
  map_id_first := extendMap_id_first G
  map_id_middle := extendMap_id_middle G
  map_id_last := extendMap_id_last G

end CubePlus

/-- The **realisation** of a `k`-dimensional spatial refinement `R` of a diagram `F` in the
Burnside category of the shape of the cube `2^n`, a strictly unitary lax 2-functor: the formal
`k`-fold desuspension `(|R|, -k)` of the pointed space `|R|`. The space `|R|` is the homotopy colimit of
the homotopy coherent diagram on `2^n_+` that extends the diagram of `R`: it has the wedges of
spheres of `R` at the vertices of the cube and the one-point space at the further object `∗`,
and the morphisms to `∗` and all the higher maps that involve `∗` are the constant maps. The
base point of `|R|` is the base point of the homotopy colimit.

See more: standard textbooks
See more: lawson-lipshitz-sarkar-burnside p.46
Convention: the realisation is taken of a spatial refinement that is given, with its dimension `k`; that it depends, up to stable homotopy equivalence, only on the functor `F` is a theorem and no part of the definition. -/
def SpatialRefinement.realization {n : ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}} {k : ℕ}
    (R : SpatialRefinement F k) : Topology.FormalSuspension.{u} :=
  ⟨HomotopyCoherentDiagram.Hocolim (CubePlus.extend R.diagram), -(k : ℤ)⟩

end Burnside
