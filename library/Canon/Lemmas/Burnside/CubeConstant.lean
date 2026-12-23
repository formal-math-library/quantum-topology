/-
The identity diagram of a pointed space on the cube, and the maps of a diagram to it.
-/
import Canon.Lemmas.Burnside.CubeLaxIso
import Canon.Lemmas.Burnside.CubeRestrict

/-!
# The identity diagram of a pointed space on the cube

For a pointed space `Y` the *identity diagram* of `Y` on the cube category `2^n` has the space
`Y` at every vertex and the identity of `Y` as the map of every sequence of composable
morphisms, for all parameters.  A pointed map `Y → Y'` is a strict map of the identity
diagrams.

Let `G` be a homotopy coherent diagram on the cube and `v` a vertex.  The maps of the morphisms
with target `v` form a family of maps from the spaces of `G` to the space of `G` at `v`.  This
family is strict, as a map from `G` to the identity diagram of the space at `v`, on every convex
set `S` of vertices in which every morphism between different vertices ends at `v`: on `{v}`,
and on `{v, w}` for an edge from `w` to `v`.

## Main definitions

* `Burnside.Cube.constDiagram n Y y₀`: the identity diagram of the pointed space `(Y, y₀)`.
* `Burnside.Cube.constDiagramMap n f hf`: the strict map of identity diagrams of a pointed map.
* `Burnside.Cube.coneStrictMapOn G v S …`: the maps of the morphisms to `v`, as a strict map
  on `S` from `G` to the identity diagram of the space of `G` at `v`.
-/

universe w

open CategoryTheory HomotopyCoherentDiagram

namespace Burnside

namespace Cube

variable {n : ℕ}

/-- Two vertices of the cube with morphisms in both directions are equal. -/
theorem eq_of_hom {u v : Cube n} (f : u ⟶ v) (g : v ⟶ u) : u = v := by
  obtain ⟨u⟩ := u
  obtain ⟨v⟩ := v
  exact congrArg Cube.mk (funext fun i => le_antisymm (g.down.down i) (f.down.down i))

/-- A morphism of the cube category from a vertex to itself is the identity. -/
theorem hom_eq_eqToHom {u v : Cube n} (f : u ⟶ v) (h : u = v) : f = eqToHom h :=
  Subsingleton.elim _ _

/-- The **identity diagram** of a pointed space `(Y, y₀)` on the cube category `2^n`: the space
`Y` at every vertex, and the identity of `Y` as the map of every sequence of composable
morphisms, for all parameters. -/
def constDiagram (n : ℕ) (Y : Type w) [TopologicalSpace Y] (y₀ : Y) :
    HomotopyCoherentDiagram (fun _ : Cube n => Y) (fun _ => y₀) where
  map _ := ⟨fun q => q.2, continuous_snd⟩
  map_base _ _ := rfl
  map_nil _ _ _ := rfl
  map_zero _ _ _ _ _ := rfl
  map_one _ _ _ _ _ _ _ := rfl
  map_id_first _ _ _ := rfl
  map_id_middle _ _ _ _ _ _ := rfl
  map_id_last _ _ _ := rfl

/-- The strict map between the identity diagrams of two pointed spaces given by a pointed
map. -/
def constDiagramMap (n : ℕ) {Y Y' : Type w} [TopologicalSpace Y] [TopologicalSpace Y'] {y₀ : Y}
    {y₀' : Y'} (f : C(Y, Y')) (hf : f y₀ = y₀') :
    StrictMap (constDiagram n Y y₀) (constDiagram n Y' y₀') where
  toFun _ := f
  map_pt _ := hf
  map_map _ _ _ := rfl

variable {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}
  (G : HomotopyCoherentDiagram X base)

open Classical in
/-- The map from the space of a diagram at the vertex `c` to its space at the vertex `v`: the
map of the morphism from `c` to `v`, if there is one, and the constant map to the base point
otherwise. -/
noncomputable def coneFun (v c : Cube n) : C(X c, X v) :=
  if h : Nonempty (c ⟶ v) then
    (G.map h.some.toPath).comp ⟨fun a => (fun _ => 0, a), by fun_prop⟩
  else ContinuousMap.const _ (base v)

/-- The map to the space at `v` from the space at a vertex with a morphism `f` to `v` is the
map of `f`. -/
theorem coneFun_of_hom {v c : Cube n} (f : c ⟶ v) (t : Fin (f.toPath.length - 1) → unitInterval)
    (a : X c) : coneFun G v c a = G.map f.toPath (t, a) := by
  have h : Nonempty (c ⟶ v) := ⟨f⟩
  rw [coneFun, dif_pos h]
  have hf : h.some = f := Subsingleton.elim _ _
  rw [hf]
  change G.map f.toPath (_, a) = _
  congr 2
  funext j
  exact j.elim0

/-- The map to the space at `v` from the space at `v` is the identity. -/
theorem coneFun_self (v : Cube n) (a : X v) : coneFun G v v a = a := by
  rw [coneFun_of_hom G (𝟙 v) (fun _ => 0) a]
  have h := G.map_id_first (Quiver.Path.nil : Quiver.Path v v) (fun _ => 0) a
  exact h.trans (G.map_nil v _ a)

/-- The maps to the space at `v` keep the base points. -/
theorem coneFun_base (v c : Cube n) : coneFun G v c (base c) = base v := by
  by_cases h : Nonempty (c ⟶ v)
  · obtain ⟨f⟩ := h
    rw [coneFun_of_hom G f (fun _ => 0)]
    exact G.map_base _ _
  · rw [coneFun, dif_neg h]
    rfl

/-- **The maps of a diagram to the identity diagram of its space at a vertex.**  Let `S` be a
convex set of vertices in which every morphism between two different vertices ends at `v`.  The
maps of the morphisms to `v` form a strict map on `S` from the diagram `G` to the identity
diagram of the space of `G` at `v`. -/
noncomputable def coneStrictMapOn (v : Cube n) (S : Set (Cube n)) (hS : IsConvex S)
    (hS' : ∀ x ∈ S, ∀ y ∈ S, Nonempty (x ⟶ y) → x ≠ y → y = v) :
    StrictMapOn S G (constDiagram n (X v) (base v)) where
  toFun c := coneFun G v c
  map_pt c := coneFun_base G v c
  map_map {x y} p hx hy t a := by
    refine map_map_of_noIdentity G (constDiagram n (X v) (base v)) (fun c => coneFun G v c)
      (fun {x y} p hp hx hy t a => ?_) p hx hy t a
    change coneFun G v x a = coneFun G v y (G.map p (t, a))
    cases p with
    | nil => rw [G.map_nil]
    | cons q g =>
      rename_i z
      rw [noIdentity_cons] at hp
      have hz : z ∈ S := hS ⟨composePath q⟩ ⟨g⟩ hx hy
      have hzy : z ≠ y := fun h => hp.2 h (hom_eq_eqToHom g h)
      obtain rfl := hS' z hz y hy ⟨g⟩ hzy
      rw [coneFun_self]
      cases q with
      | nil => exact coneFun_of_hom G g t a
      | cons q' g' =>
        rename_i z'
        exfalso
        rw [noIdentity_cons] at hp
        have hz' : z' ∈ S := hS ⟨composePath q'⟩ ⟨g'⟩ hx hz
        have hz'z : z' ≠ z := fun h => hp.1.2 h (hom_eq_eqToHom g' h)
        exact hzy (hS' z' hz' z hz ⟨g'⟩ hz'z)

end Cube

end Burnside
