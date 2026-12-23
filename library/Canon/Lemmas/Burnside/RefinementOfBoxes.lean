/-
The spatial refinement of a compatible family of collections of little boxes.
-/
import Canon.Burnside.SpatialRefinement
import Canon.Lemmas.BoxMap.Continuity
import Canon.Lemmas.Burnside.Boxes

/-!
# Spatial refinements from families of little boxes

Let `F` be a strictly unitary lax 2-functor from a category `C` to the Burnside category. The
homotopy coherent diagram of a spatial refinement of `F` is determined by its collections of
little boxes: the map of a sequence of composable morphisms is the disjoint box map of its
collections. Conversely, a family of collections of little boxes on all sequences that
satisfies the rules of a spatial refinement is the family of one: the laws of a homotopy
coherent diagram for the disjoint box maps follow from the rules for the little boxes.

## Main definitions

* `Burnside.SpatialRefinement.ofBoxes`: the spatial refinement of a family of collections of
  little boxes that satisfies the rules.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory BoxMap HomotopyCoherentDiagram

namespace Burnside

variable {C : Type u₁} [Category.{v₁} C]

/-- A sequence of composable morphisms with at least one morphism is its first morphism
followed by a sequence. -/
theorem exists_eq_toPath_comp : ∀ {x z : C} (q : Quiver.Path x z), q.length ≠ 0 →
    ∃ (y : C) (g : x ⟶ y) (q' : Quiver.Path y z), q = g.toPath.comp q'
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons q f, _ => by
    by_cases h0 : q.length = 0
    · obtain rfl := Quiver.Path.eq_of_length_zero q h0
      obtain rfl := Quiver.Path.eq_nil_of_length_zero q h0
      exact ⟨_, f, Quiver.Path.nil, rfl⟩
    · obtain ⟨y, g, q', rfl⟩ := exists_eq_toPath_comp q h0
      exact ⟨y, g, q'.cons f, rfl⟩

variable {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}

namespace SpatialRefinement

section OfBoxes

variable (B : LittleBoxes F k)

/-- The disjoint box map of the collections of little boxes of a sequence of composable
morphisms, as a map that is continuous in the parameters and the point together. -/
noncomputable def boxMap {x y : C} (p : Quiver.Path x y) :
    C((Fin (p.length - 1) → unitInterval) × Wedge (F.obj ⟨x⟩).carrier k,
      Wedge (F.obj ⟨y⟩).carrier k) :=
  ⟨fun q => induced (F.map (composePath p).toLoc).source (F.map (composePath p).toLoc).target
      (B p q.1) q.2,
    have := (F.map (composePath p).toLoc).finite
    continuous_induced _ _ (fun s => B p s) (B p).continuous⟩

/-- The value of `boxMap` at the parameters `t` and the point `a`: the disjoint box map of the
collection at `t`, at `a`. -/
theorem boxMap_apply {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval)
    (a : Wedge (F.obj ⟨x⟩).carrier k) :
    boxMap B p (t, a) =
      induced (F.map (composePath p).toLoc).source (F.map (composePath p).toLoc).target
        (B p t) a :=
  rfl

/-- The disjoint box maps of two equal sequences at the same parameters are equal. -/
theorem boxMap_congr {x y : C} {p p' : Quiver.Path x y} (h : p = p') (t : ℕ → unitInterval)
    (a : Wedge (F.obj ⟨x⟩).carrier k) :
    boxMap B p (fun j => t j, a) = boxMap B p' (fun j => t j, a) := by
  subst h
  rfl

variable
  (hnil : ∀ (x : C)
    (t : Fin ((Quiver.Path.nil : Quiver.Path x x).length - 1) → unitInterval),
    B (Quiver.Path.nil : Quiver.Path x x) t = relabel (F.mapId ⟨x⟩) (unitBox k (F.obj ⟨x⟩)))
  (hzero : ∀ {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') (t : ℕ → unitInterval), t p.length = 0 →
      B ((p.cons f).comp (g.toPath.comp q)) (fun j => t j) =
        relabel (compHom F (composePath (p.cons f)) (composePath (g.toPath.comp q))
            (composePath ((p.cons f).comp (g.toPath.comp q))) (composePath_split p f g q))
          (boxComp (B (g.toPath.comp q) fun j => t ((p.cons f).length + j))
            (B (p.cons f) fun j => t j)))
  (hone : ∀ {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') (t : ℕ → unitInterval), t p.length = 1 →
      B ((p.cons f).comp (g.toPath.comp q)) (fun j => t j) =
        relabel (castHom F (composePath_contract p f g q))
          (B ((p.cons (f ≫ g)).comp q) fun j => skip p.length t j))
  (hfirst : ∀ {x y : C} (q : Quiver.Path x y) (t : ℕ → unitInterval),
    B ((𝟙 x : x ⟶ x).toPath.comp q) (fun j => t j) =
      relabel (castHom F (composePath_id_first q)) (B q fun j => skip 0 t j))
  (hmiddle : ∀ {x y z : C} (p : Quiver.Path x y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval), p.length ≠ 0 → q.length ≠ 0 →
      B (p.comp ((𝟙 y : y ⟶ y).toPath.comp q)) (fun j => t j) =
        relabel (castHom F (composePath_id_middle p q))
          (B (p.comp q) fun j => merge (p.length - 1) t j))
  (hlast : ∀ {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval),
    B (p.cons (𝟙 y)) (fun j => t j) =
      relabel (castHom F (composePath_id_last p)) (B p fun j => t j))

include hnil in
/-- The disjoint box map of the empty sequence is the identity. -/
theorem boxMap_nil (x : C)
    (t : Fin ((Quiver.Path.nil : Quiver.Path x x).length - 1) → unitInterval)
    (a : Wedge (F.obj ⟨x⟩).carrier k) : boxMap B Quiver.Path.nil (t, a) = a :=
  (congrArg (fun e => induced (F.map (𝟙 (⟨x⟩ : LocallyDiscrete C))).source
      (F.map (𝟙 (⟨x⟩ : LocallyDiscrete C))).target e a) (hnil x t)).trans
    ((induced_relabel (F.mapId ⟨x⟩) (unitBox k (F.obj ⟨x⟩)) a).trans (induced_unitBox _ a))

include hnil hzero in
/-- The law of a homotopy coherent diagram at a parameter `0`, for the disjoint box maps. -/
theorem boxMap_zero {x y z : C} (p : Quiver.Path x y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) (a : Wedge (F.obj ⟨x⟩).carrier k) (ht : t (p.length - 1) = 0) :
    boxMap B (p.comp q) (fun j => t j, a) =
      boxMap B q (fun j => t (p.length + j), boxMap B p (fun j => t j, a)) := by
  by_cases hq : q.length = 0
  · obtain rfl := Quiver.Path.eq_of_length_zero q hq
    obtain rfl := Quiver.Path.eq_nil_of_length_zero q hq
    exact (boxMap_nil B hnil y _ _).symm
  · cases p with
    | nil =>
      have hfun : (fun j : Fin (q.length - 1) =>
          t ((Quiver.Path.nil : Quiver.Path x x).length + j)) =
          fun j : Fin (q.length - 1) => t j :=
        funext fun j => congrArg t (Nat.zero_add _)
      rw [hfun, boxMap_nil B hnil x _ a]
      exact boxMap_congr B (Quiver.Path.nil_comp q) t a
    | cons p f =>
      obtain ⟨y', g, q', rfl⟩ := exists_eq_toPath_comp q hq
      rw [boxMap_apply, hzero p f g q' t ht, induced_relabel, induced_boxComp]
      rfl

/-- The spatial refinement of a family of collections of little boxes on all sequences of
composable morphisms that satisfies the rules of a spatial refinement: its maps are the
disjoint box maps of the collections. -/
noncomputable def ofBoxes : SpatialRefinement F k where
  diagram :=
    { map := fun p => boxMap B p
      map_base := fun p t => induced_base (F.map (composePath p).toLoc).source
        (F.map (composePath p).toLoc).target (B p t)
      map_nil := fun x t a => boxMap_nil B hnil x t a
      map_zero := fun p q t a ht => boxMap_zero B hnil hzero p q t a ht
      map_one := fun p f g q t a ht => by
        rw [boxMap_apply, hone p f g q t ht, induced_relabel]
        rfl
      map_id_first := fun q t a => by
        rw [boxMap_apply, hfirst q t, induced_relabel]
        rfl
      map_id_middle := fun p q t a hp hq => by
        rw [boxMap_apply, hmiddle p q t hp hq, induced_relabel]
        rfl
      map_id_last := fun p t a => by
        rw [boxMap_apply, hlast p t, induced_relabel]
        rfl }
  boxes := B
  map_eq := fun _ _ _ => rfl
  boxes_nil := hnil
  boxes_zero := hzero
  boxes_one := hone
  boxes_id_first := hfirst
  boxes_id_middle := hmiddle
  boxes_id_last := hlast

end OfBoxes

end SpatialRefinement

end Burnside
