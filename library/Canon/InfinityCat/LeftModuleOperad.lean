import Canon.InfinityCat.FinPointed

/-!
# The ∞-operad of left modules

The category `LM^⊗` has as objects the pairs `(⟨n⟩, S)` of a pointed finite set
`⟨n⟩ = {*, 1, …, n}` and a subset `S` of `⟨n⟩° = {1, …, n}`; the points of `S` stand for modules
and the other points for algebras.  A morphism is a map of pointed sets with linearly ordered
fibres, such that the fibre over a module point consists of algebra points followed by one module
point, and the fibre over an algebra point consists of algebra points.  The ∞-operad `LM^⊗` is
the nerve of this category, with its map to the nerve of the category of pointed finite sets.

## Main definitions

* `InfinityCat.leftModuleOperad.Pair`: the objects `(⟨n⟩, S)`, with the category structure of
  `LM^⊗`.
* `InfinityCat.leftModuleOperad.Pair.forget`: the forgetful functor from `LM^⊗` to pointed finite
  sets.
* `InfinityCat.leftModuleOperad`: the ∞-operad `LM^⊗`, as the map from the nerve of `LM^⊗` to
  the nerve of the category of pointed finite sets.
-/

open CategoryTheory

namespace InfinityCat

namespace leftModuleOperad

/-- An object of the category `LM^⊗`: a pair `(⟨n⟩, S)` of a pointed finite set
`⟨n⟩ = {*, 1, …, n}` and a subset `S` of `⟨n⟩° = {1, …, n}`.  The points of `⟨n⟩°` are numbered
from `0`. -/
def Pair : Type :=
  Σ n : ℕ, Set (Fin n)

namespace Pair

/-- The pair `(⟨n⟩, S)`. -/
abbrev mk (n : ℕ) (S : Set (Fin n)) : Pair :=
  ⟨n, S⟩

/-- The conditions on a morphism `(⟨m⟩, S) → (⟨n⟩, T)` of the category `LM^⊗`, for a map
`α : ⟨m⟩ → ⟨n⟩` of pointed sets, stored as a function to `Option` whose value `none` stands for
the base point, and for a list of points of `⟨m⟩°` for every `j` in `⟨n⟩°`: the list over `j`
lists the fibre `α⁻¹{j}` without repetition, so that it is a linear ordering of the fibre, in
increasing order; the map `α` carries `S ∪ {*}` into `T ∪ {*}`; and for every `j` in `T` exactly
one element of `α⁻¹{j}` lies in `S`, and this element is the greatest one of `α⁻¹{j}`. -/
def IsHom (x y : Pair) (f : (Fin x.1 → Option (Fin y.1)) × (Fin y.1 → List (Fin x.1))) :
    Prop :=
  (∀ j, (f.2 j).Nodup) ∧ (∀ i j, i ∈ f.2 j ↔ f.1 i = some j) ∧
    (∀ i ∈ x.2, ∀ j, f.1 i = some j → j ∈ y.2) ∧
      ∀ j ∈ y.2, ∃ l s, f.2 j = l ++ [s] ∧ s ∈ x.2 ∧ ∀ i ∈ l, i ∉ x.2

/-- A morphism `(⟨m⟩, S) → (⟨n⟩, T)` of the category `LM^⊗`: a map `α : ⟨m⟩ → ⟨n⟩` of pointed
sets together with a linear ordering of the fibre `α⁻¹{j}` for every `j` in `⟨n⟩°`, such that
`α` carries `S ∪ {*}` into `T ∪ {*}` and, for every `j` in `T`, exactly one element of `α⁻¹{j}`
lies in `S`, and this element is the greatest one of `α⁻¹{j}`. -/
def Hom (x y : Pair) : Type :=
  {f : (Fin x.1 → Option (Fin y.1)) × (Fin y.1 → List (Fin x.1)) // IsHom x y f}

namespace Hom

variable {x y z : Pair}

/-- The underlying map of pointed sets of a morphism, the value `none` standing for the base
point. -/
def map (f : Hom x y) : Fin x.1 → Option (Fin y.1) :=
  f.1.1

/-- The fibre of a morphism over the point `j`, listed in increasing order. -/
def fibre (f : Hom x y) : Fin y.1 → List (Fin x.1) :=
  f.1.2

/-- No point occurs twice in a fibre. -/
theorem nodup_fibre (f : Hom x y) (j : Fin y.1) : (f.fibre j).Nodup :=
  f.2.1 j

/-- The list over `j` consists of the points that are sent to `j`. -/
theorem mem_fibre (f : Hom x y) (i : Fin x.1) (j : Fin y.1) : i ∈ f.fibre j ↔ f.map i = some j :=
  f.2.2.1 i j

/-- A point of `S` is sent to the base point or into `T`. -/
theorem mem_of_map_eq (f : Hom x y) {i : Fin x.1} (hi : i ∈ x.2) {j : Fin y.1}
    (h : f.map i = some j) : j ∈ y.2 :=
  f.2.2.2.1 i hi j h

/-- The fibre over a point of `T` ends with a point of `S`, and has no other point in `S`. -/
theorem exists_fibre_eq (f : Hom x y) {j : Fin y.1} (hj : j ∈ y.2) :
    ∃ l s, f.fibre j = l ++ [s] ∧ s ∈ x.2 ∧ ∀ i ∈ l, i ∉ x.2 :=
  f.2.2.2.2 j hj

/-- Two morphisms with the same maps and the same ordered fibres are equal. -/
theorem ext {f g : Hom x y} (h₁ : f.map = g.map) (h₂ : f.fibre = g.fibre) : f = g :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The identity map with one-point fibres satisfies the conditions on a morphism. -/
theorem isHom_id (x : Pair) : IsHom x x (some, fun j => [j]) :=
  ⟨fun _ => List.nodup_singleton _, fun i j => by rw [List.mem_singleton, Option.some_inj],
    fun i hi j h => Option.some_inj.1 h ▸ hi,
    fun j hj => ⟨[], j, rfl, hj, fun _ h => absurd h List.not_mem_nil⟩⟩

/-- The composite of the maps of two morphisms, with the fibres ordered lexicographically,
satisfies the conditions on a morphism. -/
theorem isHom_comp (f : Hom x y) (g : Hom y z) :
    IsHom x z (fun i => (f.map i).bind g.map, fun k => (g.fibre k).flatMap f.fibre) := by
  refine ⟨fun k => List.nodup_flatMap.2 ⟨fun j _ => f.nodup_fibre j,
    (g.nodup_fibre k).imp fun hab i h₁ h₂ =>
      hab (Option.some_inj.1 (((f.mem_fibre i _).1 h₁).symm.trans ((f.mem_fibre i _).1 h₂)))⟩,
    fun i k => ?_, fun i hi k h => ?_, fun k hk => ?_⟩
  · simp only [List.mem_flatMap, Option.bind_eq_some_iff]
    exact ⟨fun ⟨j, hj, hi⟩ => ⟨j, (f.mem_fibre i j).1 hi, (g.mem_fibre j k).1 hj⟩,
      fun ⟨j, hi, hj⟩ => ⟨j, (g.mem_fibre j k).2 hj, (f.mem_fibre i j).2 hi⟩⟩
  · obtain ⟨j, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    exact g.mem_of_map_eq (f.mem_of_map_eq hi h₁) h₂
  · obtain ⟨l, t, hl, ht, hlt⟩ := g.exists_fibre_eq hk
    obtain ⟨l', s, hl', hs, hls⟩ := f.exists_fibre_eq ht
    refine ⟨l.flatMap f.fibre ++ l', s, ?_, hs, fun i hi his => ?_⟩
    · show (g.fibre k).flatMap f.fibre = _
      rw [hl, List.flatMap_append, List.flatMap_singleton, hl', List.append_assoc]
    · rcases List.mem_append.1 hi with hi | hi
      · obtain ⟨j, hj, hij⟩ := List.mem_flatMap.1 hi
        exact hlt j hj (f.mem_of_map_eq his ((f.mem_fibre i j).1 hij))
      · exact hls i hi his

/-- The identity morphism: the identity map, every fibre being a single point. -/
def id (x : Pair) : Hom x x :=
  ⟨(some, fun j => [j]), isHom_id x⟩

/-- The composite of two morphisms: the composite of the maps, the fibre over `k` being ordered
lexicographically, first by the images in the fibre of the second morphism over `k` and then
within the fibres of the first morphism. -/
def comp (f : Hom x y) (g : Hom y z) : Hom x z :=
  ⟨(fun i => (f.map i).bind g.map, fun k => (g.fibre k).flatMap f.fibre), isHom_comp f g⟩

end Hom

instance : Category Pair where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext rfl (funext fun _ => List.flatMap_singleton' _)
  comp_id f := Hom.ext (funext fun i => Option.bind_fun_some (f.map i))
    (funext fun _ => List.flatMap_singleton _ _)
  assoc f _ _ := Hom.ext (funext fun i => Option.bind_assoc (f.map i) _ _)
    (funext fun _ => List.flatMap_assoc.symm)

/-- The forgetful functor from `LM^⊗` to the category of pointed finite sets: it sends the pair
`(⟨n⟩, S)` to `⟨n⟩` and a morphism to its underlying map of pointed sets. -/
def forget : Pair ⥤ FinPtd.{0} where
  obj x := FinPtd.of x.1
  map f := Hom.map f

end Pair

end leftModuleOperad

/-- The ∞-operad `LM^⊗`: the nerve of the category `LM^⊗`, whose objects are the pairs `(⟨n⟩, S)`
of a pointed finite set `⟨n⟩` and a subset `S` of `⟨n⟩°`, together with the map to the nerve of
the category of pointed finite sets which makes it an ∞-operad, the nerve of the forgetful
functor `(⟨n⟩, S) ↦ ⟨n⟩`.  It is given as this map; the simplicial set `LM^⊗` is its source.

See more: lurie-ha p.506
See more: lurie-ha p.506
Convention: a pointed map is stored as a function to `Option` (`none` is the base point), a linearly ordered fibre as the list of its elements in increasing order, and the points of `⟨n⟩°` are numbered from `0`. -/
def leftModuleOperad : nerve leftModuleOperad.Pair ⟶ NFin.{0} :=
  nerveMap leftModuleOperad.Pair.forget

end InfinityCat
