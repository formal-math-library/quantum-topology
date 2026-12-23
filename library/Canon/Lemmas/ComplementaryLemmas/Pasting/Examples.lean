import Canon.Lemmas.ComplementaryLemmas.Pasting.Through
import Mathlib.Algebra.Group.PUnit
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs

/-!
# Examples of pasting diagrams

Two diagrams with three vertices `a`, `m`, `z`, two edges from `a` to `m` and two from `m` to `z`.
In the first one two cells lie side by side, and everything that is asked of a plane pasting diagram
holds. In the second one a cell lies on the point `m`, and a cell runs across it: its cells can be
applied in either order, with different composites.

## Main results

* `ComplementaryLemmas.Pasting.sideBySide`: two cells side by side.
* `ComplementaryLemmas.Pasting.exists_composite_ne`: if cells may lie on points, two sequences of steps with
  the same cells between the same paths can have different composites.
-/

open CategoryTheory Bicategory

universe w v u

namespace ComplementaryLemmas.Pasting

/-- Three vertices. -/
inductive Vertex
  /-- The first vertex. -/
  | a
  /-- The middle vertex. -/
  | m
  /-- The last vertex. -/
  | z

/-- Two edges from the first vertex to the middle one, and two from there to the last. -/
inductive Edge : Vertex → Vertex → Type
  /-- The source of a cell on the first part. -/
  | f : Edge .a .m
  /-- The target of a cell on the first part. -/
  | f' : Edge .a .m
  /-- The source of a cell on the second part. -/
  | g : Edge .m .z
  /-- The target of a cell on the second part. -/
  | g' : Edge .m .z

instance : Quiver Vertex := ⟨Edge⟩

instance : Finite Vertex := by
  refine Finite.of_injective (β := Fin 3) (fun | .a => 0 | .m => 1 | .z => 2) ?_
  rintro (_ | _ | _) (_ | _ | _) <;> simp

instance (x y : Vertex) : Finite (x ⟶ y) := by
  refine Finite.of_injective (β := Fin 4) (fun | .f => 0 | .f' => 1 | .g => 2 | .g' => 3) ?_
  rintro (_ | _ | _ | _) e <;> cases e <;> simp

/-- If every edge goes up, there is no cycle. -/
theorem length_eq_zero_of_lt {V : Type*} [Quiver V] (r : V → ℕ)
    (hr : ∀ {x y : V}, (x ⟶ y) → r x < r y) (x : V) (p : Quiver.Path x x) : p.length = 0 := by
  have key : ∀ {x y : V} (p : Quiver.Path x y), r x + p.length ≤ r y := by
    intro x y p
    induction p with
    | nil => simp
    | cons p e ih =>
      have := hr e
      rw [Quiver.Path.length_cons]
      omega
  have := key p
  omega

/-- The four edges form no cycle. -/
theorem vertex_length_eq_zero (x : Vertex) (p : Quiver.Path x x) : p.length = 0 :=
  length_eq_zero_of_lt (fun | .a => 0 | .m => 1 | .z => 2)
    (by rintro _ _ (_ | _ | _ | _) <;> simp) x p

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- The four edges as four 1-cells. -/
def labels {x y z : B} (f f' : x ⟶ y) (g g' : y ⟶ z) : Vertex ⥤q B where
  obj
    | .a => x
    | .m => y
    | .z => z
  map
    | .f => f
    | .f' => f'
    | .g => g
    | .g' => g'

/-- Two cells side by side. -/
def sideBySide {x y z : B} {f f' : x ⟶ y} {g g' : y ⟶ z} (α : f ⟶ f') (β : g ⟶ g') :
    PastingDiagram B where
  V := Vertex
  label := labels f f' g g'
  n := 2
  cellSrc := ![.a, .m]
  cellTgt := ![.m, .z]
  dom
    | 0 => Quiver.Hom.toPath (V := Vertex) Edge.f
    | 1 => Quiver.Hom.toPath (V := Vertex) Edge.g
  cod
    | 0 => Quiver.Hom.toPath (V := Vertex) Edge.f'
    | 1 => Quiver.Hom.toPath (V := Vertex) Edge.g'
  cell
    | 0 => eqToHom (composePath_toPath _) ≫ α ≫ eqToHom (composePath_toPath _).symm
    | 1 => eqToHom (composePath_toPath _) ≫ β ≫ eqToHom (composePath_toPath _).symm

/-- A cell on the middle point and a cell that runs across it. -/
def onPoint {x y z : B} {f f' : x ⟶ y} {g g' : y ⟶ z} (α : 𝟙 y ⟶ 𝟙 y) (β : f ≫ g ⟶ f' ≫ g') :
    PastingDiagram B where
  V := Vertex
  label := labels f f' g g'
  n := 2
  cellSrc := ![.m, .a]
  cellTgt := ![.m, .z]
  dom
    | 0 => .nil
    | 1 => .cons (.cons .nil Edge.f) Edge.g
  cod
    | 0 => .nil
    | 1 => .cons (.cons .nil Edge.f') Edge.g'
  cell
    | 0 => α
    | 1 => eqToHom (by simp [composePath, labels]) ≫ β ≫ eqToHom (by simp [composePath, labels])

section Composites

/-- The group with two elements as a category. -/
abbrev GroupTwo : Cat.{0, 0} := Cat.of (SingleObj (Multiplicative (ZMod 2)))

/-- The inclusion of the point. -/
def pointInclusion : Cat.of (SingleObj PUnit.{1}) ⟶ GroupTwo :=
  (SingleObj.mapHom _ _ (1 : PUnit →* Multiplicative (ZMod 2))).toCatHom

/-- The functor that sends the group to its unit. -/
def collapse : GroupTwo ⟶ GroupTwo :=
  (SingleObj.mapHom _ _ (1 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2))).toCatHom

/-- The generator of the group as an endomorphism of the identity functor. -/
def generator : 𝟙 GroupTwo ⟶ 𝟙 GroupTwo :=
  NatTrans.toCatHom₂ (C := SingleObj (Multiplicative (ZMod 2)))
    (D := SingleObj (Multiplicative (ZMod 2))) (F := 𝟭 _) (G := 𝟭 _)
    { app := fun _ => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))
      naturality := fun _ _ _ => mul_comm (G := Multiplicative (ZMod 2)) _ _ }

/-- On the point the identity functor and `collapse` agree. -/
def comparison : pointInclusion ≫ 𝟙 GroupTwo ⟶ pointInclusion ≫ collapse :=
  ⟨{ app := fun _ => (1 : Multiplicative (ZMod 2))
     naturality := fun _ _ _ => rfl }⟩

/-- If cells may lie on points, two sequences of steps that apply every cell once between the same
two paths can have different composites. -/
theorem exists_composite_ne :
    ∃ (D : PastingDiagram Cat.{0, 0}) (a z : D.V) (src tgt : Quiver.Path a z)
      (l l' : List (Fin D.n)) (S : D.Sweep src tgt l) (S' : D.Sweep src tgt l'),
        (∀ (x : D.V) (p : Quiver.Path x x), p.length = 0) ∧
        (∀ i j, ∀ e ∈ D.edges (D.cod i), e ∈ D.edges (D.cod j) → i = j) ∧
        (∀ i, ∀ e ∈ D.edges src, e ∉ D.edges (D.cod i)) ∧
        l.Perm (List.finRange D.n) ∧ l'.Perm (List.finRange D.n) ∧ S.composite ≠ S'.composite := by
  let D := onPoint (f := pointInclusion) (f' := pointInclusion) (g := 𝟙 GroupTwo) (g' := collapse)
    generator comparison
  let src : Quiver.Path (V := Vertex) .a .z := .cons (.cons .nil Edge.f) Edge.g
  let tgt : Quiver.Path (V := Vertex) .a .z := .cons (.cons .nil Edge.f') Edge.g'
  let S := PastingDiagram.Sweep.cons (D := D) (0 : Fin 2)
    (Quiver.Hom.toPath (V := Vertex) Edge.f) (Quiver.Hom.toPath (V := Vertex) Edge.g)
    (PastingDiagram.Sweep.cons (D := D) (q := tgt) (l := []) (1 : Fin 2)
      (.nil : Quiver.Path (V := Vertex) .a .a) (.nil : Quiver.Path (V := Vertex) .z .z)
      (PastingDiagram.Sweep.nil (D := D) tgt))
  let S' := PastingDiagram.Sweep.cons (D := D) (1 : Fin 2)
    (.nil : Quiver.Path (V := Vertex) .a .a) (.nil : Quiver.Path (V := Vertex) .z .z)
    (PastingDiagram.Sweep.cons (D := D) (q := tgt) (l := []) (0 : Fin 2)
      (Quiver.Hom.toPath (V := Vertex) Edge.f') (Quiver.Hom.toPath (V := Vertex) Edge.g')
      (PastingDiagram.Sweep.nil (D := D) tgt))
  refine ⟨D, .a, .z, src, tgt, _, _, S, S', vertex_length_eq_zero, ?_, ?_, .refl _,
    List.Perm.swap _ _ _, ?_⟩
  · change ∀ i j : Fin 2, ∀ e ∈ D.edges (D.cod i), e ∈ D.edges (D.cod j) → i = j
    intro i j e hi hj
    match i, j with
    | 0, _ => exact absurd hi List.not_mem_nil
    | 1, 0 => exact absurd hj List.not_mem_nil
    | 1, 1 => rfl
  · change ∀ i : Fin 2, ∀ e ∈ D.edges src, e ∉ D.edges (D.cod i)
    intro i e he hi
    match i with
    | 0 => exact List.not_mem_nil hi
    | 1 =>
      change e ∈ [⟨_, _, Edge.f⟩, ⟨_, _, Edge.g⟩] at he
      change e ∈ [⟨_, _, Edge.f'⟩, ⟨_, _, Edge.g'⟩] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he hi
      rcases he with rfl | rfl <;> rcases hi with hi | hi <;> cases hi
  · intro h
    let ev : (D.pathComp src ⟶ D.pathComp tgt) → Multiplicative (ZMod 2) :=
      fun η => η.toNatTrans.app (SingleObj.star PUnit.{1})
    have h₁ : ev S.composite = Multiplicative.ofAdd 1 := rfl
    have h₂ : ev S'.composite = Multiplicative.ofAdd 0 := rfl
    exact absurd (h₁.symm.trans ((congrArg ev h).trans h₂)) (by decide)

end Composites

section SideBySide

variable {x y z : B} {f f' : x ⟶ y} {g g' : y ⟶ z} (α : f ⟶ f') (β : g ⟶ g')

/-- The source path of the diagram with two cells side by side. -/
abbrev source : Quiver.Path (V := Vertex) .a .z := .cons (.cons .nil Edge.f) Edge.g

/-- The target path of the diagram with two cells side by side. -/
abbrev target : Quiver.Path (V := Vertex) .a .z := .cons (.cons .nil Edge.f') Edge.g'

/-- The left cell first. -/
def leftFirst : (sideBySide α β).Sweep source target [(0 : Fin 2), (1 : Fin 2)] :=
  let S := PastingDiagram.Sweep.cons (D := sideBySide α β) (q := target) (0 : Fin 2)
    (.nil : Quiver.Path (V := Vertex) .a .a) (Quiver.Hom.toPath (V := Vertex) Edge.g)
    (PastingDiagram.Sweep.cons (D := sideBySide α β) (q := target) (l := []) (1 : Fin 2)
      (Quiver.Hom.toPath (V := Vertex) Edge.f') (.nil : Quiver.Path (V := Vertex) .z .z)
      (PastingDiagram.Sweep.nil (D := sideBySide α β) target))
  S

/-- No cell lies on a point. -/
theorem dom_pos_sideBySide : ∀ i, 0 < ((sideBySide α β).dom i).length := by
  change ∀ i : Fin 2, _
  intro i
  match i with
  | 0 => exact Nat.one_pos
  | 1 => exact Nat.one_pos

/-- Every edge is in the target of one cell at most. -/
theorem cod_unique_sideBySide : ∀ i j, ∀ e ∈ (sideBySide α β).edges ((sideBySide α β).cod i),
    e ∈ (sideBySide α β).edges ((sideBySide α β).cod j) → i = j := by
  change ∀ i j : Fin 2, _
  intro i j e hi hj
  match i, j with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | 0, 1 => cases (List.mem_singleton.1 hi).symm.trans (List.mem_singleton.1 hj)
  | 1, 0 => cases (List.mem_singleton.1 hi).symm.trans (List.mem_singleton.1 hj)

/-- No edge of the source path is in the target of a cell. -/
theorem notMem_cod_sideBySide : ∀ i, ∀ e ∈ (sideBySide α β).edges source,
    e ∉ (sideBySide α β).edges ((sideBySide α β).cod i) := by
  change ∀ i : Fin 2, _
  intro i e he hi
  change e ∈ [⟨_, _, Edge.f⟩, ⟨_, _, Edge.g⟩] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  match i with
  | 0 => rcases he with rfl | rfl <;> cases List.mem_singleton.1 hi
  | 1 => rcases he with rfl | rfl <;> cases List.mem_singleton.1 hi

/-- Every edge is on the source path or in the target of a cell. -/
theorem mem_or_exists_sideBySide (e : Σ u v : Vertex, u ⟶ v) :
    e ∈ (sideBySide α β).edges source ∨
      ∃ i, e ∈ (sideBySide α β).edges ((sideBySide α β).cod i) := by
  obtain ⟨_, _, _ | _ | _ | _⟩ := e
  · exact Or.inl List.mem_cons_self
  · exact Or.inr ⟨(0 : Fin 2), List.mem_cons_self⟩
  · exact Or.inl (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact Or.inr ⟨(1 : Fin 2), List.mem_cons_self⟩

/-- The targets of the cells have no inner vertices. -/
theorem not_inner_sideBySide : ∀ i v, ¬ Inner ((sideBySide α β).cod i) v := by
  change ∀ i : Fin 2, _
  rintro i v ⟨q, r, h, hq, hr⟩
  have h := congrArg Quiver.Path.length h
  rw [Quiver.Path.length_comp] at h
  have h₁ : ((sideBySide α β).cod i).length = 1 :=
    match i with
    | 0 => rfl
    | 1 => rfl
  omega

end SideBySide

end ComplementaryLemmas.Pasting
