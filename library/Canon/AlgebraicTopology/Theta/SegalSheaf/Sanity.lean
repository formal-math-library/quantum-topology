import Canon.AlgebraicTopology.Theta.Delooping.Widening.FurtherChecks3
import Canon.AlgebraicTopology.Theta.SegalSheaf
import Canon.Models.NatDeloopingTheta
import Canon.Lemmas.Topology.DeltaGeneratedCircle
import Canon.Lemmas.Topology.HomotopyGroupTrivial
import Canon.Topology.Category.DeltaGenerated.Quillen.TwoOfThree

/-!
# Tests for the cells of `Θ_n` and for presheaves of spaces on `Θ_n`

The `k`-cell `c_k`: the `0`-cell is terminal, a cell of positive dimension has exactly two
objects, and maps of presheaves out of the `k`-cell are the `k`-morphisms.  The faces
`c_k → c_{k+1}` and the degeneracy `c_{k+1} → c_k`: the faces are sections of the degeneracy,
they satisfy the globular identities, the two faces of a cell are different in every dimension,
and the faces of the `1`-cell are its two objects.  The `1`-morphisms of the `(k+1)`-cell: none
from the object `1` to the object `0`, one endomorphism of each object, and those from `0` to
`1` are the suspensions of the objects of the `k`-cell, so one in the `1`-cell and two in the
`2`-cell.
Maps that are surjective on path components: surjections and the inclusion of the origin into
the line are, the inclusion of a point into a discrete space of two points is not.  The boundary
of a cell: it is empty for the `0`-cell, it contains the two faces and it does not contain the
`1`-cell itself.  The spaces of boundaries: a point for `0`-cells, pairs of objects for
`1`-cells, and the boundary of a morphism is its source and its target.  For `2`-cells the
space of boundaries is a homotopy pullback: in a constant presheaf two `1`-cells bound exactly
when a path joins them, so `0` and `1` bound in the unit interval and `false` and `true` do not
in the discrete space of truth values.

Segal sheaves: for a presheaf of discrete spaces the Segal condition is the sheaf condition for
the Segal coverings, and it gives unique composites of edges on `Θ_1`.  Representable presheaves,
constant presheaves and the nerve of the monoid of natural numbers are Segal sheaves; the
presheaf of binary relations on the vertices is not.  Univalent Segal sheaves: representable
presheaves, constant presheaves and the nerve of the monoid of natural numbers are univalent;
the nerve of a category with two objects that are isomorphic and not equal is a Segal sheaf that
is not univalent.

The comparison maps of the cells against their boundaries: that of an identity is surjective on
path components in every dimension, on `0`-cells it is the map on objects, and on `1`-cells it
asks for lifts with given ends, which the map from two discrete objects to a point does not
have.  Strict maps out of the boundary of a cell: there is exactly one from the boundary of the
`0`-cell, and those from the boundary of the `1`-cell are the points of the space of boundaries
of `1`-cells, restriction to the boundary being precomposition with the boundary inclusion; in
every dimension the boundary of a cell depends only on its restriction to the boundary; so
for presheaves of discrete spaces the comparison map on `0`-cells and on `1`-cells is surjective
on path components exactly when every square from the boundary inclusion has a diagonal.
Flagged `(∞,n)`-categories: a constant sequence at a space is flagged; a sequence of two
spaces is flagged exactly when the map is surjective on path components (two points over a
point yes, a point in two points no); the one object in the nerve of the natural numbers is
flagged and the constant sequence at that nerve is not; with two steps, two objects over a point
over a point is flagged and two objects, twice, over a point is not; a sequence of two sheaves
of discrete spaces on `Θ_1` is flagged exactly when the first has only identity `1`-morphisms
and the squares from the boundary inclusions have diagonals.  The category of flagged
`(∞,n)`-categories: every space gives an object, its morphisms are all the maps of sequences,
and the constant sequence at the nerve and the point in two points are sequences of no object.
Levelwise weak homotopy equivalences: between presheaves of discrete spaces they are the
levelwise bijections, the maps between a point and two points are none in either direction, and
the origin in the line is one that is not bijective.  The map from the circle to a point is
none, although it is a bijection on path components.  They are closed under composition and have
the two-out-of-three property.
-/

namespace CategoryTheory.Theta.SegalSheafSanity

universe u

open CategoryTheory Limits Opposite Simplicial unitInterval
open Canon.Models.NatDeloopingTheta

variable {n : ℕ}

/-! ### The `0`-cell -/

/-- The pointed set of intervals of `[0]` modulo boundary has no point but the base
point. -/
theorem isEmpty_nonbase_zero :
    IsEmpty (SimplexCategory.intervalModBoundary.obj (op ⦋0⦌)).obj.Nonbase :=
  ⟨fun ⟨x, hx⟩ => by
    rcases x with _ | ⟨g, hg⟩
    exacts [hx rfl, absurd (Fintype.card_le_of_surjective _ hg) (by
      simp only [Nat.reduceAdd, Fintype.card_fin, zero_add, Fintype.card_unique,
        Nat.not_ofNat_le_one, not_false_eq_true])]⟩

/-- Any two morphisms of `Θ_n` into the `0`-cell are equal. -/
theorem hom_cell_zero_ext (n : ℕ) {T : Theta n} (f g : T ⟶ cell n 0 (Nat.zero_le n)) : f = g := by
  cases n with
  | zero =>
    rcases T with ⟨⟨⟨⟩⟩⟩
    exact Quiver.Hom.unop_inj
      (Subsingleton.elim (α := (⟨PUnit.unit⟩ : Discrete PUnit) ⟶ ⟨PUnit.unit⟩) _ _)
  | succ n =>
    exact Quiver.Hom.unop_inj
      (Wreath.Hom.ext' (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
        fun i _ _ _ => (isEmpty_nonbase_zero.false i).elim)

/-- Every object of `Θ_n` has a morphism to the `0`-cell. -/
def toCellZero (n : ℕ) (T : Theta n) : T ⟶ cell n 0 (Nat.zero_le n) :=
  match n, T with
  | 0, T => Quiver.Hom.op (eqToHom (by rcases T with ⟨⟨⟨⟩⟩⟩; rfl))
  | _ + 1, T => Quiver.Hom.op
      ⟨(SimplexCategory.isTerminalZero.from T.unop.base.unop).op,
        fun i _ _ => (isEmpty_nonbase_zero.false i).elim⟩

/-- The `0`-cell is a terminal object of `Θ_n`. -/
def isTerminalCellZero (n : ℕ) : IsTerminal (cell n 0 (Nat.zero_le n)) :=
  IsTerminal.ofUniqueHom (toCellZero n) fun _ _ => hom_cell_zero_ext n _ _

/-- The `0`-cell is the terminal presheaf: each of its values is a one-point space. -/
theorem card_cellPresheaf_zero (T : Theta n) :
    Nat.card ((cellPresheaf.{u} n 0 (Nat.zero_le n)).obj (op T)) = 1 := by
  have : Unique (ULift.{u} (T ⟶ cell n 0 (Nat.zero_le n))) :=
    ⟨⟨⟨toCellZero n T⟩⟩, fun f => ULift.ext _ _ (hom_cell_zero_ext n _ _)⟩
  exact Nat.card_unique (α := ULift.{u} (T ⟶ cell n 0 (Nat.zero_le n)))

/-! ### The two objects of a cell of positive dimension -/

/-- The two objects `0` and `1` of a cell of positive dimension, as morphisms from the
`0`-cell. -/
def cellVertex (n k : ℕ) (h : k + 1 ≤ n + 1) (b : Fin 2) :
    cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) (k + 1) h :=
  Quiver.Hom.op ⟨(SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op,
    fun _ j _ => (isEmpty_nonbase_zero.false j).elim⟩

/-- Every morphism from the `0`-cell to a cell of positive dimension is one of its two objects,
and the two objects are different. -/
theorem cellVertex_bijective (n k : ℕ) (h : k + 1 ≤ n + 1) :
    Function.Bijective (cellVertex n k h) := by
  constructor
  · intro b b' e
    exact congrArg (fun f : cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) (k + 1) h =>
      f.unop.base.unop.toOrderHom 0) e
  · intro f
    refine ⟨f.unop.base.unop.toOrderHom 0, Quiver.Hom.unop_inj (Wreath.Hom.ext'
      (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))))
      fun _ j _ _ => (isEmpty_nonbase_zero.false j).elim)⟩
    obtain rfl : x = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- A cell of positive dimension has exactly two objects. -/
theorem card_cellPresheaf_succ_zero (n k : ℕ) (h : k + 1 ≤ n + 1) :
    Nat.card ((cellPresheaf.{u} (n + 1) (k + 1) h).obj
      (op (cell (n + 1) 0 (Nat.zero_le _)))) = 2 := by
  have e : Fin 2 ≃ ULift.{u} (cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) (k + 1) h) :=
    (Equiv.ofBijective _ (cellVertex_bijective n k h)).trans Equiv.ulift.symm
  exact (Nat.card_congr e).symm.trans (Nat.card_fin 2)

/-- A cell of positive dimension is not the `0`-cell: it has two different objects, the `0`-cell
has one. -/
theorem cellPresheaf_succ_ne_zero (n k : ℕ) (h : k + 1 ≤ n + 1) :
    cellPresheaf.{u} (n + 1) (k + 1) h ≠ cellPresheaf.{u} (n + 1) 0 (Nat.zero_le _) := fun e => by
  have h2 := card_cellPresheaf_succ_zero.{u} n k h
  rw [e, card_cellPresheaf_zero] at h2
  exact absurd h2 (by decide)

/-! ### The `k`-cell corepresents `k`-morphisms -/

/-- The `k`-cell is a presheaf of discrete spaces: each of its values, a set of morphisms of
`Θ_n`, carries the discrete topology. -/
theorem discreteTopology_cellPresheaf (k : ℕ) (h : k ≤ n) (T : (Theta n)ᵒᵖ) :
    DiscreteTopology ((cellPresheaf.{u} n k h).obj T) :=
  inferInstanceAs (DiscreteTopology (TopCat.discrete.obj (ULift.{u} (T.unop ⟶ cell n k h))))

/-- A function from a set to a space, as a map from the discrete space on the set. -/
def ofDiscrete {X : Type u} (Y : TopCat.{u}) (f : X → Y) : TopCat.discrete.obj X ⟶ Y :=
  TopCat.ofHom (X := TopCat.discrete.obj X) ⟨f, continuous_of_discreteTopology⟩

/-- The tautological `k`-morphism of the `k`-cell: the identity of `c_k`. -/
def cellPoint (k : ℕ) (h : k ≤ n) : (cellPresheaf.{u} n k h).obj (op (cell n k h)) :=
  ULift.up (𝟙 (cell n k h))

/-- The map of presheaves from the `k`-cell that classifies a `k`-morphism `x` of `C`. -/
def cellClassifying (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k ≤ n)
    (x : C.obj (op (cell n k h))) : cellPresheaf.{u} n k h ⟶ C where
  app T := ofDiscrete (X := ULift.{u} (T.unop ⟶ cell n k h)) (C.obj T) fun f => C.map f.down.op x
  naturality S T g := by
    ext f
    change C.map (g.unop ≫ (show ULift.{u} (S.unop ⟶ cell n k h) from f).down).op x =
      C.map g (C.map (show ULift.{u} (S.unop ⟶ cell n k h) from f).down.op x)
    rw [op_comp, C.map_comp]
    rfl

/-- The `k`-cell corepresents `k`-morphisms, strictly: the maps of presheaves from the `k`-cell
to a presheaf of spaces `C` are the points of `C(c_k)`, a map corresponding to its value at the
identity of `c_k`. -/
def cellPresheafHomEquiv (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k ≤ n) :
    (cellPresheaf.{u} n k h ⟶ C) ≃ C.obj (op (cell n k h)) where
  toFun α := α.app (op (cell n k h)) (cellPoint k h)
  invFun := cellClassifying C k h
  left_inv α := by
    ext T f
    have e := congrArg (fun φ : (cellPresheaf.{u} n k h).obj (op (cell n k h)) ⟶ C.obj T =>
      φ (cellPoint k h)) (α.naturality (show ULift.{u} (T.unop ⟶ cell n k h) from f).down.op)
    exact e.symm.trans (congrArg (α.app T) (ULift.ext _ _
      (Category.comp_id (show ULift.{u} (T.unop ⟶ cell n k h) from f).down)))
  right_inv x := by
    change C.map (𝟙 (cell n k h)).op x = x
    rw [op_id, C.map_id]
    rfl

/-- The classifying map of a `k`-morphism carries the identity of `c_k` to it. -/
theorem cellClassifying_app_cellPoint (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k ≤ n)
    (x : C.obj (op (cell n k h))) :
    (cellClassifying C k h x).app (op (cell n k h)) (cellPoint k h) = x :=
  (cellPresheafHomEquiv C k h).right_inv x

/-! ### The faces and the degeneracy of the cells -/

/-- Each face `c_k → c_{k+1}` is a section of the degeneracy `c_{k+1} → c_k`. -/
theorem cellFace_comp_cellDegeneracy (n k : ℕ) (h : k + 1 ≤ n) (b : Bool) :
    cellFace n k h b ≫ cellDegeneracy n k h = 𝟙 (cell n k (Nat.le_of_succ_le h)) := by
  induction n generalizing k with
  | zero => exact absurd h (Nat.not_succ_le_zero _)
  | succ n ih =>
    cases k with
    | zero => exact hom_cell_zero_ext (n + 1) _ _
    | succ k =>
      change (suspend n).map (cellFace n k (Nat.le_of_succ_le_succ h) b) ≫
        (suspend n).map (cellDegeneracy n k (Nat.le_of_succ_le_succ h)) = _
      rw [← Functor.map_comp, ih k (Nat.le_of_succ_le_succ h), Functor.map_id]
      rfl

/-- The faces of the `1`-cell are its two objects: the source face is the object `0` and the
target face is the object `1`. -/
theorem cellFace_zero_apply (n : ℕ) (h : 0 + 1 ≤ n + 1) :
    (cellFace (n + 1) 0 h false).unop.base.unop.toOrderHom 0 = 0 ∧
      (cellFace (n + 1) 0 h true).unop.base.unop.toOrderHom 0 = 1 :=
  ⟨rfl, rfl⟩

/-- The source and the target face of the `1`-cell are different. -/
theorem cellFace_zero_false_ne_true (n : ℕ) (h : 0 + 1 ≤ n + 1) :
    cellFace (n + 1) 0 h false ≠ cellFace (n + 1) 0 h true := fun e =>
  absurd (show (0 : Fin 2) = 1 from
    congrArg (fun f : cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) (0 + 1) h =>
      f.unop.base.unop.toOrderHom 0) e) (by decide)

/-- The suspension functor `Θ_n → Θ_{n+1}` is faithful. -/
theorem suspend_map_injective (n : ℕ) {S T : Theta n} :
    Function.Injective ((suspend n).map : (S ⟶ T) → ((suspend n).obj S ⟶ (suspend n).obj T)) := by
  intro f g e
  have i : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase :=
    ⟨some ⟨𝟙 ⦋1⦌, Function.surjective_id⟩, fun h => nomatch h⟩
  have hi : (SimplexCategory.intervalModBoundary.map (𝟙 (op ⦋1⦌))).hom.toFun i.1 = i.1 :=
    congrArg (fun φ => φ.hom.toFun i.1) (SimplexCategory.intervalModBoundary.map_id (op ⦋1⦌))
  exact Quiver.Hom.unop_inj (congrFun (congrFun (congrFun
    (eq_of_heq (Wreath.Hom.mk.inj (congrArg Quiver.Hom.unop e)).2) i) i) hi)

/-- The source and the target face of a cell are different in every dimension, not only for the
`1`-cell. -/
theorem cellFace_false_ne_true (n k : ℕ) (h : k + 1 ≤ n) :
    cellFace n k h false ≠ cellFace n k h true := by
  induction n generalizing k with
  | zero => exact absurd h (Nat.not_succ_le_zero _)
  | succ n ih =>
    cases k with
    | zero => exact cellFace_zero_false_ne_true n h
    | succ k => exact fun e => ih k (Nat.le_of_succ_le_succ h) (suspend_map_injective n e)

/-- The faces of the `2`-cell: over the interval of the underlying `[1]`, the source face is the
object `0` of the inner `1`-cell and the target face is its object `1`. -/
theorem cellFace_one_fiber_apply (n : ℕ) (h : 1 + 1 ≤ n + 2) (b : Bool)
    (i : (SimplexCategory.intervalModBoundary.obj (cell (n + 2) (1 + 1) h).unop.base).obj.Nonbase)
    (j : (SimplexCategory.intervalModBoundary.obj
      (cell (n + 2) 1 (Nat.le_of_succ_le h)).unop.base).obj.Nonbase)
    (hij : (SimplexCategory.intervalModBoundary.map
      (cellFace (n + 2) 1 h b).unop.base).hom.toFun i.1 = j.1) :
    ((cellFace (n + 2) 1 h b).unop.fiber i j hij).base.unop.toOrderHom 0 = cond b 1 0 := by
  cases b <;> rfl

/-- The globular identities: the source and the target `(k+1)`-cell of a `(k+2)`-cell have the
same source and the same target `k`-cell. -/
theorem cellFace_comp_cellFace (n k : ℕ) (h : k + 2 ≤ n) (b : Bool) :
    cellFace n k (Nat.le_of_succ_le h) b ≫ cellFace n (k + 1) h false =
      cellFace n k (Nat.le_of_succ_le h) b ≫ cellFace n (k + 1) h true := by
  induction n generalizing k with
  | zero => exact absurd h (Nat.not_succ_le_zero _)
  | succ n ih =>
    cases k with
    | zero =>
      cases n with
      | zero => exact absurd h (by decide)
      | succ n =>
        exact Quiver.Hom.unop_inj (Wreath.Hom.ext' rfl
          fun _ j _ _ => (isEmpty_nonbase_zero.false j).elim)
    | succ k =>
      change (suspend n).map (cellFace n k _ b) ≫ (suspend n).map (cellFace n (k + 1) _ false) =
        (suspend n).map (cellFace n k _ b) ≫ (suspend n).map (cellFace n (k + 1) _ true)
      rw [← Functor.map_comp, ← Functor.map_comp, ih k (Nat.le_of_succ_le_succ h)]

/-- The `1`-cell has at most one `1`-morphism with given source and target: restriction to the
two objects is injective on its `1`-morphisms. -/
theorem injective_cellPresheaf_one_vertices (n : ℕ) (h : 0 + 1 ≤ n + 1) :
    Function.Injective fun (x : (cellPresheaf.{u} (n + 1) (0 + 1) h).obj
        (op (cell (n + 1) (0 + 1) h))) (b : Bool) =>
      (cellPresheaf.{u} (n + 1) (0 + 1) h).map (cellFace (n + 1) 0 h b).op x := by
  rintro ⟨f⟩ ⟨g⟩ e
  have e' : ∀ b, cellFace (n + 1) 0 h b ≫ f = cellFace (n + 1) 0 h b ≫ g := fun b =>
    congrArg ULift.down (congrFun e b)
  refine congrArg ULift.up (Quiver.Hom.unop_inj (Wreath.Hom.ext'
    (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))))
    fun i j _ _ => Quiver.Hom.op_inj (hom_cell_zero_ext n _ _)))
  have h0 := congrArg (fun φ : cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) (0 + 1) h =>
    φ.unop.base.unop.toOrderHom 0) (e' false)
  have h1 := congrArg (fun φ : cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) (0 + 1) h =>
    φ.unop.base.unop.toOrderHom 0) (e' true)
  fin_cases x
  · exact h0
  · exact h1

/-- The `2`-cell has two different parallel `1`-morphisms: restriction to the two objects is not
injective on its `1`-morphisms. So the `1`-morphisms of the `2`-cell from its object `0` to its
object `1` are not one morphism, as in the `1`-cell, but two: they form the `1`-cell. -/
theorem not_injective_cellPresheaf_two_vertices (n : ℕ) (h : 0 + 2 ≤ n + 2) :
    ¬ Function.Injective fun (x : (cellPresheaf.{u} (n + 2) (0 + 1 + 1) h).obj
        (op (cell (n + 2) (0 + 1) (Nat.le_of_succ_le h)))) (b : Bool) =>
      (cellPresheaf.{u} (n + 2) (0 + 1 + 1) h).map
        (cellFace (n + 2) 0 (Nat.le_of_succ_le h) b).op x := fun hinj => by
  have e := @hinj (ULift.up (cellFace (n + 2) (0 + 1) h false))
    (ULift.up (cellFace (n + 2) (0 + 1) h true))
    (funext fun b => ULift.ext _ _ (cellFace_comp_cellFace (n + 2) 0 h b))
  exact cellFace_false_ne_true (n + 2) (0 + 1) h (congrArg ULift.down e)

/-- The degeneracy is a split epimorphism: it has the source face as a section. -/
theorem isSplitEpi_cellDegeneracy (n k : ℕ) (h : k + 1 ≤ n) :
    IsSplitEpi (cellDegeneracy n k h) :=
  IsSplitEpi.mk' ⟨cellFace n k h false, cellFace_comp_cellDegeneracy n k h false⟩

/-- The degeneracy `c_1 → c_0` is not a monomorphism: it identifies the two objects of the
`1`-cell. -/
theorem not_mono_cellDegeneracy_zero (n : ℕ) (h : 0 + 1 ≤ n + 1) :
    ¬ Mono (cellDegeneracy (n + 1) 0 h) := fun _ =>
  cellFace_zero_false_ne_true n h ((cancel_mono (cellDegeneracy (n + 1) 0 h)).1
    ((cellFace_comp_cellDegeneracy (n + 1) 0 h false).trans
      (cellFace_comp_cellDegeneracy (n + 1) 0 h true).symm))

/-- The degeneracy `c_{k+2} → c_{k+1}` keeps the two objects apart: on the underlying interval
`[1]` it is the identity, so it collapses only the top cell. -/
theorem cellDegeneracy_succ_apply (n k : ℕ) (h : k + 1 + 1 ≤ n + 1) (i : Fin 2) :
    (cellDegeneracy (n + 1) (k + 1) h).unop.base.unop.toOrderHom i = i :=
  rfl

/-! ### The `1`-morphisms of a cell -/

/-- A morphism from the `0`-cell to a cell of positive dimension is the object that it
sends the point to. -/
theorem eq_cellVertex (n k : ℕ) (h : k + 1 ≤ n + 1)
    (g : cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) (k + 1) h) :
    g = cellVertex n k h (g.unop.base.unop.toOrderHom 0) := by
  obtain ⟨v, rfl⟩ := (cellVertex_bijective n k h).2 g
  rfl

/-- The interval `[1]` has one interval modulo boundary, the identity. -/
theorem subsingleton_nonbase_one :
    Subsingleton (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  have key : ∀ c : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase,
      c.1 = some ⟨𝟙 ⦋1⦌, Function.surjective_id⟩ := by
    rintro ⟨c, hc⟩
    rcases c with _ | ⟨g, hg⟩
    · exact absurd rfl hc
    · refine congrArg some (Subtype.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun x => ?_))))
      have hm : g.toOrderHom 0 ≤ g.toOrderHom 1 := g.toOrderHom.monotone (by decide)
      obtain ⟨a₀, ha₀⟩ := hg 0
      obtain ⟨a₁, ha₁⟩ := hg 1
      have h0 : g.toOrderHom 0 = 0 := by
        fin_cases a₀
        · exact ha₀
        · exact le_antisymm (hm.trans ha₀.le) (Fin.zero_le _)
      have h1 : g.toOrderHom 1 = 1 := by
        fin_cases a₁
        · exact le_antisymm (Fin.le_last _) (ha₁.ge.trans hm)
        · exact ha₁
      fin_cases x
      · exact h0
      · exact h1
  exact (key a).trans (key b).symm

/-- No `1`-morphism of a cell goes from its object `1` to its object `0`. -/
theorem cellPresheaf_not_one_zero (n k : ℕ) (h : k + 1 ≤ n + 1) (h1 : 0 + 1 ≤ n + 1)
    (x : (cellPresheaf.{u} (n + 1) (k + 1) h).obj (op (cell (n + 1) (0 + 1) h1))) :
    ¬ ((cellPresheaf.{u} (n + 1) (k + 1) h).map (cellFace (n + 1) 0 h1 false).op x =
          ULift.up (cellVertex n k h 1) ∧
        (cellPresheaf.{u} (n + 1) (k + 1) h).map (cellFace (n + 1) 0 h1 true).op x =
          ULift.up (cellVertex n k h 0)) := by
  obtain ⟨f⟩ := x
  rintro ⟨e0, e1⟩
  have h0 : f.unop.base.unop.toOrderHom 0 = 1 :=
    congrArg (fun φ : cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) (k + 1) h =>
      φ.unop.base.unop.toOrderHom 0) (congrArg ULift.down e0)
  have h1' : f.unop.base.unop.toOrderHom 1 = 0 :=
    congrArg (fun φ : cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) (k + 1) h =>
      φ.unop.base.unop.toOrderHom 0) (congrArg ULift.down e1)
  have hm : f.unop.base.unop.toOrderHom 0 ≤ f.unop.base.unop.toOrderHom 1 :=
    f.unop.base.unop.toOrderHom.monotone (Fin.zero_le _)
  rw [h0, h1'] at hm
  exact absurd (show (1 : Fin 2) ≤ 0 from hm) (by decide)

/-- A morphism from the `1`-cell that sends its two objects to the same object has no
component over the interval. -/
theorem fiber_false_of_base_const (n k : ℕ) (h : k + 1 ≤ n + 1) (h1 : 0 + 1 ≤ n + 1)
    (f : cell (n + 1) (0 + 1) h1 ⟶ cell (n + 1) (k + 1) h)
    (hc : f.unop.base.unop.toOrderHom 0 = f.unop.base.unop.toOrderHom 1)
    (i : (SimplexCategory.intervalModBoundary.obj (cell (n + 1) (k + 1) h).unop.base).obj.Nonbase)
    (j : (SimplexCategory.intervalModBoundary.obj
      (cell (n + 1) (0 + 1) h1).unop.base).obj.Nonbase) :
    (SimplexCategory.intervalModBoundary.map f.unop.base).hom.toFun i.1 ≠ j.1 := by
  intro e
  rcases i with ⟨x, hi⟩
  rcases x with _ | ⟨g, hg⟩
  · exact hi rfl
  · refine j.2 (e.symm.trans (dif_neg fun hs => ?_))
    obtain ⟨a₀, ha₀⟩ := hs 0
    obtain ⟨a₁, ha₁⟩ := hs 1
    have hconst : f.unop.base.unop.toOrderHom a₀ = f.unop.base.unop.toOrderHom a₁ := by
      fin_cases a₀ <;> fin_cases a₁
      · rfl
      · exact hc
      · exact hc.symm
      · rfl
    exact absurd (ha₀.symm.trans ((congrArg g.toOrderHom hconst).trans ha₁)) (by decide)

/-- Each object of a cell has exactly one endomorphism among the `1`-morphisms of the cell, its
identity. -/
theorem existsUnique_cellPresheaf_endo (n k : ℕ) (h : k + 1 ≤ n + 1) (h1 : 0 + 1 ≤ n + 1)
    (a : Fin 2) :
    ∃! x : (cellPresheaf.{u} (n + 1) (k + 1) h).obj (op (cell (n + 1) (0 + 1) h1)),
      ∀ b, (cellPresheaf.{u} (n + 1) (k + 1) h).map (cellFace (n + 1) 0 h1 b).op x =
        ULift.up (cellVertex n k h a) := by
  refine ⟨ULift.up (toCellZero (n + 1) _ ≫ cellVertex n k h a), fun b => ?_, fun y hy => ?_⟩
  · refine congrArg ULift.up ?_
    change cellFace (n + 1) 0 h1 b ≫ toCellZero (n + 1) _ ≫ cellVertex n k h a = _
    rw [← Category.assoc, hom_cell_zero_ext (n + 1) (cellFace (n + 1) 0 h1 b ≫ toCellZero (n + 1) _)
      (𝟙 _), Category.id_comp]
  · obtain ⟨g⟩ := y
    have hg : ∀ b, (cellFace (n + 1) 0 h1 b ≫ g).unop.base.unop.toOrderHom 0 = a := fun b =>
      congrArg (fun φ : cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) (k + 1) h =>
        φ.unop.base.unop.toOrderHom 0) (congrArg ULift.down (hy b))
    have g0 : g.unop.base.unop.toOrderHom 0 = a := hg false
    have g1 : g.unop.base.unop.toOrderHom 1 = a := hg true
    refine congrArg ULift.up (Quiver.Hom.unop_inj (Wreath.Hom.ext'
      (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => ?_))))
      fun i j hh _ => absurd hh (fiber_false_of_base_const n k h h1 g (g0.trans g1.symm) i j)))
    fin_cases t
    · exact g0
    · exact g1

/-- The suspension of an object of the `k`-cell, a `1`-morphism of the `(k+1)`-cell. -/
def cellSuspend (n k : ℕ) (h : k + 1 ≤ n + 1) (h1 : 0 + 1 ≤ n + 1)
    (v : cell n 0 (Nat.zero_le n) ⟶ cell n k (Nat.le_of_succ_le_succ h)) :
    cell (n + 1) (0 + 1) h1 ⟶ cell (n + 1) (k + 1) h :=
  (suspend n).map v

/-- The suspension of an object of the `k`-cell goes from the object `0` to the object `1` of
the `(k+1)`-cell. -/
theorem cellFace_comp_cellSuspend (n k : ℕ) (h : k + 1 ≤ n + 1) (h1 : 0 + 1 ≤ n + 1)
    (v : cell n 0 (Nat.zero_le n) ⟶ cell n k (Nat.le_of_succ_le_succ h)) (b : Bool) :
    cellFace (n + 1) 0 h1 b ≫ cellSuspend n k h h1 v = cellVertex n k h (cond b 1 0) :=
  (eq_cellVertex n k h _).trans (congrArg (cellVertex n k h) (by cases b <;> rfl))

/-- The `1`-morphisms of the `(k+1)`-cell from its object `0` to its object `1` form the
`k`-cell: each of them is the suspension of exactly one object of the `k`-cell. -/
theorem existsUnique_cellSuspend (n k : ℕ) (h : k + 1 ≤ n + 1) (h1 : 0 + 1 ≤ n + 1)
    (x : (cellPresheaf.{u} (n + 1) (k + 1) h).obj (op (cell (n + 1) (0 + 1) h1)))
    (hx0 : (cellPresheaf.{u} (n + 1) (k + 1) h).map (cellFace (n + 1) 0 h1 false).op x =
      ULift.up (cellVertex n k h 0))
    (hx1 : (cellPresheaf.{u} (n + 1) (k + 1) h).map (cellFace (n + 1) 0 h1 true).op x =
      ULift.up (cellVertex n k h 1)) :
    ∃! v : (cellPresheaf.{u} n k (Nat.le_of_succ_le_succ h)).obj (op (cell n 0 (Nat.zero_le n))),
      x = ULift.up (cellSuspend n k h h1 v.down) := by
  obtain ⟨f⟩ := x
  have f0 : f.unop.base.unop.toOrderHom 0 = 0 :=
    congrArg (fun φ : cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) (k + 1) h =>
      φ.unop.base.unop.toOrderHom 0) (congrArg ULift.down hx0)
  have f1 : f.unop.base.unop.toOrderHom 1 = 1 :=
    congrArg (fun φ : cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) (k + 1) h =>
      φ.unop.base.unop.toOrderHom 0) (congrArg ULift.down hx1)
  have hb : f.unop.base = 𝟙 (op ⦋1⦌) :=
    Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => by
      fin_cases t
      · exact f0
      · exact f1)))
  let i₀ : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase :=
    ⟨some ⟨𝟙 ⦋1⦌, Function.surjective_id⟩, fun h => nomatch h⟩
  have hi : (SimplexCategory.intervalModBoundary.map f.unop.base).hom.toFun i₀.1 = i₀.1 :=
    (congrArg (fun β => (SimplexCategory.intervalModBoundary.map β).hom.toFun i₀.1) hb).trans
      (congrArg (fun φ => φ.hom.toFun i₀.1) (SimplexCategory.intervalModBoundary.map_id (op ⦋1⦌)))
  refine ⟨ULift.up (f.unop.fiber i₀ i₀ hi).op, congrArg ULift.up (Quiver.Hom.unop_inj
    (Wreath.Hom.ext' hb fun i j hh _ => ?_)), fun w hw => ?_⟩
  · obtain rfl : i = i₀ := subsingleton_nonbase_one.elim i i₀
    obtain rfl : j = i₀ := subsingleton_nonbase_one.elim j i₀
    rfl
  · obtain ⟨w⟩ := w
    refine congrArg ULift.up (suspend_map_injective n ?_)
    exact (congrArg ULift.down hw).symm.trans (congrArg ULift.down
      (show (ULift.up f : ULift.{u} _) = ULift.up (cellSuspend n k h h1 (f.unop.fiber i₀ i₀ hi).op)
        from congrArg ULift.up (Quiver.Hom.unop_inj (Wreath.Hom.ext' hb fun i j hh _ => by
          obtain rfl : i = i₀ := subsingleton_nonbase_one.elim i i₀
          obtain rfl : j = i₀ := subsingleton_nonbase_one.elim j i₀
          rfl))))

/-- The morphisms of the `(k+1)`-cell from its object `0` to its object `1` form the `k`-cell
in every shape, not only on objects: for every object `T` of `Θ_n`, suspension is a bijection
from the `T`-shaped cells of the `k`-cell onto the cells of the `(k+1)`-cell of the shape of the
suspension of `T` that send the two objects of the suspension to `0` and to `1`. -/
theorem bijective_cellPresheaf_suspend (n k : ℕ) (h : k + 1 ≤ n + 1) (T : Theta n) :
    Function.Bijective
      fun g : (cellPresheaf.{u} n k (Nat.le_of_succ_le_succ h)).obj (op T) =>
        (⟨ULift.up ((suspend n).map g.down), rfl, rfl⟩ :
          {x : (cellPresheaf.{u} (n + 1) (k + 1) h).obj (op ((suspend n).obj T)) //
            x.down.unop.base.unop.toOrderHom 0 = 0 ∧ x.down.unop.base.unop.toOrderHom 1 = 1}) := by
  refine ⟨fun g g' e => ?_, ?_⟩
  · obtain ⟨g⟩ := g
    obtain ⟨g'⟩ := g'
    exact congrArg ULift.up (suspend_map_injective n
      (congrArg ULift.down (congrArg Subtype.val e)))
  · rintro ⟨⟨f⟩, f0, f1⟩
    have hb : f.unop.base = 𝟙 (op ⦋1⦌) :=
      Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => by
        fin_cases t
        · exact f0
        · exact f1)))
    let i₀ : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase :=
      ⟨some ⟨𝟙 ⦋1⦌, Function.surjective_id⟩, fun h => nomatch h⟩
    have hi : (SimplexCategory.intervalModBoundary.map f.unop.base).hom.toFun i₀.1 = i₀.1 :=
      (congrArg (fun β => (SimplexCategory.intervalModBoundary.map β).hom.toFun i₀.1) hb).trans
        (congrArg (fun φ => φ.hom.toFun i₀.1)
          (SimplexCategory.intervalModBoundary.map_id (op ⦋1⦌)))
    exact ⟨ULift.up (f.unop.fiber i₀ i₀ hi).op, Subtype.ext (congrArg ULift.up
      (Quiver.Hom.unop_inj (Wreath.Hom.ext' hb.symm fun i j hh _ => by
        obtain rfl : i = i₀ := subsingleton_nonbase_one.elim i i₀
        obtain rfl : j = i₀ := subsingleton_nonbase_one.elim j i₀
        rfl)))⟩

/-- The `(k+1)`-cell has as many `1`-morphisms from its object `0` to its object `1` as the
`k`-cell has objects. -/
theorem card_cellPresheaf_zero_one (n k : ℕ) (h : k + 1 ≤ n + 1) (h1 : 0 + 1 ≤ n + 1) :
    Nat.card {x : (cellPresheaf.{u} (n + 1) (k + 1) h).obj (op (cell (n + 1) (0 + 1) h1)) //
        (cellPresheaf.{u} (n + 1) (k + 1) h).map (cellFace (n + 1) 0 h1 false).op x =
            ULift.up (cellVertex n k h 0) ∧
          (cellPresheaf.{u} (n + 1) (k + 1) h).map (cellFace (n + 1) 0 h1 true).op x =
            ULift.up (cellVertex n k h 1)} =
      Nat.card ((cellPresheaf.{u} n k (Nat.le_of_succ_le_succ h)).obj
        (op (cell n 0 (Nat.zero_le n)))) := by
  refine (Nat.card_congr (Equiv.ofBijective (fun v : (cellPresheaf.{u} n k
    (Nat.le_of_succ_le_succ h)).obj (op (cell n 0 (Nat.zero_le n))) =>
      (⟨ULift.up (cellSuspend n k h h1 v.down),
        congrArg ULift.up (cellFace_comp_cellSuspend n k h h1 v.down false),
        congrArg ULift.up (cellFace_comp_cellSuspend n k h h1 v.down true)⟩ : {x //
          (cellPresheaf.{u} (n + 1) (k + 1) h).map (cellFace (n + 1) 0 h1 false).op x =
              ULift.up (cellVertex n k h 0) ∧
            (cellPresheaf.{u} (n + 1) (k + 1) h).map (cellFace (n + 1) 0 h1 true).op x =
              ULift.up (cellVertex n k h 1)})) ⟨fun v w e => ?_, fun x => ?_⟩)).symm
  · obtain ⟨v⟩ := v
    obtain ⟨w⟩ := w
    exact congrArg ULift.up (suspend_map_injective n (congrArg ULift.down (congrArg Subtype.val e)))
  · obtain ⟨v, hv, -⟩ := existsUnique_cellSuspend n k h h1 x.1 x.2.1 x.2.2
    exact ⟨v, Subtype.ext hv.symm⟩

/-- The `1`-cell has one `1`-morphism from its object `0` to its object `1`, and the `2`-cell
has two, its source and its target. -/
theorem card_cellPresheaf_zero_one_one_two (n : ℕ) (h1 : 0 + 1 ≤ n + 2) (h2 : 1 + 1 ≤ n + 2) :
    Nat.card {x : (cellPresheaf.{u} (n + 2) (0 + 1) h1).obj (op (cell (n + 2) (0 + 1) h1)) //
        (cellPresheaf.{u} (n + 2) (0 + 1) h1).map (cellFace (n + 2) 0 h1 false).op x =
            ULift.up (cellVertex (n + 1) 0 h1 0) ∧
          (cellPresheaf.{u} (n + 2) (0 + 1) h1).map (cellFace (n + 2) 0 h1 true).op x =
            ULift.up (cellVertex (n + 1) 0 h1 1)} = 1 ∧
      Nat.card {x : (cellPresheaf.{u} (n + 2) (1 + 1) h2).obj (op (cell (n + 2) (0 + 1) h1)) //
        (cellPresheaf.{u} (n + 2) (1 + 1) h2).map (cellFace (n + 2) 0 h1 false).op x =
            ULift.up (cellVertex (n + 1) 1 h2 0) ∧
          (cellPresheaf.{u} (n + 2) (1 + 1) h2).map (cellFace (n + 2) 0 h1 true).op x =
            ULift.up (cellVertex (n + 1) 1 h2 1)} = 2 :=
  ⟨(card_cellPresheaf_zero_one (n + 1) 0 h1 h1).trans (card_cellPresheaf_zero _),
    (card_cellPresheaf_zero_one (n + 1) 1 h2 h1).trans (card_cellPresheaf_succ_zero n 0 _)⟩

/-! ### Maps that are surjective on path components -/

/-- A surjective map of spaces is `π₀`-surjective. -/
theorem isPiZeroSurjective_of_surjective {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : Function.Surjective f) : IsPiZeroSurjective f := by
  intro c
  induction c using ZerothHomotopy.rec with
  | mk y =>
    obtain ⟨x, hx⟩ := hf (Topology.WithGeneratedByTopology.equiv
      (X := fun n : ℕ ↦ Fin n → ℝ) (Y := Y) y)
    refine ⟨ZerothHomotopy.mk ((Topology.WithGeneratedByTopology.equiv
      (X := fun n : ℕ ↦ Fin n → ℝ) (Y := X)).symm x), ?_⟩
    exact congrArg (fun z : Y => ZerothHomotopy.mk ((Topology.WithGeneratedByTopology.equiv
      (X := fun n : ℕ ↦ Fin n → ℝ) (Y := Y)).symm z)) hx

/-- The identity map is `π₀`-surjective. -/
theorem isPiZeroSurjective_id (X : TopCat.{u}) : IsPiZeroSurjective (𝟙 X) :=
  isPiZeroSurjective_of_surjective _ fun x => ⟨x, rfl⟩

/-- A map of spaces is `π₀`-surjective exactly when every point of the target is joined by a
path to a point of the image: the coreflection in the definition does not change the path
components. -/
theorem isPiZeroSurjective_iff_joined {X Y : TopCat.{u}} (f : X ⟶ Y) :
    IsPiZeroSurjective f ↔ ∀ y : Y, ∃ x : X, Joined (f x) y := by
  constructor
  · intro hs y
    obtain ⟨c, hc⟩ := hs (ZerothHomotopy.mk ((Topology.WithGeneratedByTopology.equiv
      (X := fun n : ℕ ↦ Fin n → ℝ) (Y := Y)).symm y))
    induction c using ZerothHomotopy.rec with
    | mk x =>
      obtain ⟨γ⟩ := (Quotient.exact hc : Joined _ _)
      exact ⟨Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ ↦ Fin n → ℝ) (Y := X) x,
        ⟨⟨⟨fun t => Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ ↦ Fin n → ℝ) (Y := Y)
          (γ.toContinuousMap t), Topology.WithGeneratedByTopology.continuous_equiv.comp
            γ.toContinuousMap.continuous⟩,
          congrArg (Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ ↦ Fin n → ℝ) (Y := Y))
            γ.source',
          congrArg (Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ ↦ Fin n → ℝ) (Y := Y))
            γ.target'⟩⟩⟩
  · intro h c
    induction c using ZerothHomotopy.rec with
    | mk y =>
      obtain ⟨x, ⟨γ⟩⟩ := h (Topology.WithGeneratedByTopology.equiv
        (X := fun n : ℕ ↦ Fin n → ℝ) (Y := Y) y)
      have hI : DeltaGeneratedSpace I :=
        ((isQuotientMap_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
          (Homeomorph.funUnique (Fin 1) ℝ).isQuotientMap).isGeneratedBy
      have hγ : Continuous ((Topology.WithGeneratedByTopology.equiv
          (X := fun n : ℕ ↦ Fin n → ℝ) (Y := Y)).symm ∘ γ) :=
        (Topology.IsGeneratedBy.equiv_symm_comp_continuous_iff (X := fun n : ℕ ↦ Fin n → ℝ)
          (Y := I) γ).2 γ.continuous
      exact ⟨ZerothHomotopy.mk ((Topology.WithGeneratedByTopology.equiv
        (X := fun n : ℕ ↦ Fin n → ℝ) (Y := X)).symm x), ZerothHomotopy.sound
          ⟨⟨_, hγ⟩,
            congrArg (Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ ↦ Fin n → ℝ)
              (Y := Y)).symm γ.source,
            congrArg (Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ ↦ Fin n → ℝ)
              (Y := Y)).symm γ.target⟩⟩

/-- A map whose image meets every path component is `π₀`-surjective without being surjective:
the inclusion of the origin into the real line `ℝ¹`. -/
theorem isPiZeroSurjective_const_zero :
    IsPiZeroSurjective (TopCat.ofHom (ContinuousMap.const PUnit (0 : Fin 1 → ℝ)) :
      TopCat.of PUnit ⟶ TopCat.of (Fin 1 → ℝ)) ∧
    ¬ Function.Surjective (ContinuousMap.const PUnit (0 : Fin 1 → ℝ)) := by
  refine ⟨fun c => ?_, fun h => ?_⟩
  · induction c using ZerothHomotopy.rec with
    | mk y =>
      refine ⟨ZerothHomotopy.mk ((Topology.WithGeneratedByTopology.equiv
        (X := fun n : ℕ ↦ Fin n → ℝ) (Y := TopCat.of PUnit)).symm PUnit.unit), ?_⟩
      have hc : Continuous (Topology.WithGeneratedByTopology.equiv
          (X := fun n : ℕ ↦ Fin n → ℝ) (Y := Fin 1 → ℝ)).symm :=
        Topology.IsGeneratedBy.continuous_equiv_symm
      exact ZerothHomotopy.sound ((PathConnectedSpace.somePath (0 : Fin 1 → ℝ)
        (Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ ↦ Fin n → ℝ) y)).map hc)
  · obtain ⟨x, hx⟩ := h 1
    exact zero_ne_one (α := ℝ) (congrFun hx 0)

/-- A map that is not `π₀`-surjective: the inclusion of the point `true` into the discrete space
of the two truth values misses the path component of `false`. -/
theorem not_isPiZeroSurjective_const :
    ¬ IsPiZeroSurjective (TopCat.ofHom (ContinuousMap.const PUnit true) :
      TopCat.of PUnit ⟶ TopCat.of Bool) := by
  intro h
  obtain ⟨c, hc⟩ := h (ZerothHomotopy.mk ((Topology.WithGeneratedByTopology.equiv
    (X := fun n : ℕ ↦ Fin n → ℝ) (Y := TopCat.of Bool)).symm false))
  induction c using ZerothHomotopy.rec with
  | mk x =>
    obtain ⟨γ⟩ := (Quotient.exact hc : Joined _ _)
    have e := path_const (D := TopCat.toDeltaGenerated.obj (TopCat.of Bool)) γ.toContinuousMap 1
    have key : false = true := congrArg (Topology.WithGeneratedByTopology.equiv
      (X := fun n : ℕ ↦ Fin n → ℝ) (Y := TopCat.of Bool))
        ((γ.target'.symm.trans e).trans γ.source')
    exact absurd key (by decide)

/-! ### The boundary of a cell -/

/-- The `k`-cell has dimension at most `k`. -/
theorem dimLE_cell (n k : ℕ) (h : k ≤ n) : dimLE n k (cell n k h) :=
  match n, k, h with
  | 0, _, _ => trivial
  | _ + 1, 0, _ => rfl
  | n + 1, k + 1, h => fun _ => dimLE_cell n k (Nat.le_of_succ_le_succ h)

/-- The boundary inclusion is injective on every value: the boundary is a part of the cell. -/
theorem cellBoundaryι_injective (k : ℕ) (h : k ≤ n) (T : (Theta n)ᵒᵖ) :
    Function.Injective ((cellBoundaryι.{u} n k h).app T) := fun _ _ e =>
  ULift.ext _ _ (Subtype.ext (congrArg ULift.down e))

/-- The boundary of the `0`-cell is empty. -/
theorem range_cellBoundaryι_zero (n : ℕ) (T : (Theta n)ᵒᵖ) :
    Set.range ((cellBoundaryι.{u} n 0 (Nat.zero_le n)).app T) = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨x, rfl⟩
  exact (show ULift.{u} ((cellBoundary n 0 (Nat.zero_le n)).toFunctor.obj T) from x).down.2.1 rfl

/-- Both faces of a cell lie in its boundary. -/
theorem cellFace_mem_range_cellBoundaryι (n k : ℕ) (h : k + 1 ≤ n) (b : Bool) :
    ULift.up.{u} (cellFace n k h b) ∈
      Set.range ((cellBoundaryι.{u} n (k + 1) h).app (op (cell n k (Nat.le_of_succ_le h)))) :=
  ⟨ULift.up ⟨cellFace n k h b, Nat.succ_ne_zero k, cell n k _, 𝟙 _, cellFace n k h b,
    dimLE_cell n k _, Category.id_comp _⟩, rfl⟩

/-- The identity of a cell does not factor through an object of smaller dimension. -/
theorem id_notMem_cellBoundary (n k : ℕ) (h : k ≤ n) :
    𝟙 (cell n k h) ∉ (cellBoundary n k h).obj (op (cell n k h)) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.1 h
    exact fun hg => hg.1 rfl
  | succ n ih =>
    cases k with
    | zero => exact fun hg => hg.1 rfl
    | succ k =>
      rintro ⟨-, S, a, b, hS, e⟩
      cases k with
      | zero =>
        rcases S with ⟨⟨sb, sf⟩⟩
        change sb = op ⦋0⦌ at hS
        subst hS
        have h0 : (a ≫ b).unop.base.unop.toOrderHom 0 = (a ≫ b).unop.base.unop.toOrderHom 1 :=
          congrArg b.unop.base.unop.toOrderHom
            (Subsingleton.elim (α := Fin 1) (a.unop.base.unop.toOrderHom 0)
              (a.unop.base.unop.toOrderHom 1))
        rw [e] at h0
        exact absurd (show (0 : Fin 2) = 1 from h0) (by decide)
      | succ k =>
        have key : ∀ (f g : Wreath.Hom (cell (n + 1) (k + 1 + 1) h).unop
            (cell (n + 1) (k + 1 + 1) h).unop), f = g → ∀ i j hf hg,
            f.fiber i j hf = g.fiber i j hg := by
          rintro f _ rfl i j hf hg
          rfl
        let i₀ : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase :=
          ⟨some ⟨𝟙 ⦋1⦌, Function.surjective_id⟩, fun h => nomatch h⟩
        have hi : (SimplexCategory.intervalModBoundary.map (𝟙 (op ⦋1⦌))).hom.toFun i₀.1 = i₀.1 :=
          congrArg (fun φ => φ.hom.toFun i₀.1)
            (SimplexCategory.intervalModBoundary.map_id (op ⦋1⦌))
        have e' : b.unop ≫ a.unop = 𝟙 (cell (n + 1) (k + 1 + 1) h).unop :=
          congrArg Quiver.Hom.unop e
        have hi' : (SimplexCategory.intervalModBoundary.map (b.unop ≫ a.unop).base).hom.toFun
            i₀.1 = i₀.1 := by
          rw [e']
          exact hi
        have E := key _ _ e' i₀ i₀ hi' hi
        have hid : (𝟙 (cell (n + 1) (k + 1 + 1) h).unop : Wreath.Hom _ _).fiber i₀ i₀ hi = 𝟙 _ :=
          rfl
        have E' := (E.trans hid : b.unop.fiber i₀ _ rfl ≫ a.unop.fiber _ i₀ _ = 𝟙 _)
        obtain ⟨j, β, α, hβα⟩ : ∃ (j : (SimplexCategory.intervalModBoundary.obj
            S.unop.base).obj.Nonbase)
            (β : (cell n (k + 1) (Nat.le_of_succ_le_succ h)).unop ⟶ S.unop.fiber j)
            (α : S.unop.fiber j ⟶ (cell n (k + 1) (Nat.le_of_succ_le_succ h)).unop),
            β ≫ α = 𝟙 _ := ⟨_, _, _, E'⟩
        exact ih (k + 1) (Nat.le_of_succ_le_succ h) ⟨Nat.succ_ne_zero k, op (S.unop.fiber j),
          α.op, β.op, hS j, congrArg Quiver.Hom.op hβα⟩

/-- No cell lies in its own boundary, in any dimension: the identity of `c_k` does not factor
through an object of smaller dimension. -/
theorem id_notMem_range_cellBoundaryι (k : ℕ) (h : k ≤ n) :
    ULift.up.{u} (𝟙 (cell n k h)) ∉
      Set.range ((cellBoundaryι.{u} n k h).app (op (cell n k h))) := by
  rintro ⟨x, hx⟩
  have hm := (show ULift.{u} ((cellBoundary n k h).toFunctor.obj (op (cell n k h))) from x).down.2
  rw [show (show ULift.{u} ((cellBoundary n k h).toFunctor.obj (op (cell n k h))) from x).down.1 =
    𝟙 (cell n k h) from congrArg ULift.down hx] at hm
  exact id_notMem_cellBoundary n k h hm

/-- The `1`-cell does not lie in its own boundary: the identity of `c_1` does not factor through
an object of dimension `0`. -/
theorem id_notMem_range_cellBoundaryι_one (n : ℕ) (h : 1 ≤ n + 1) :
    ULift.up.{u} (𝟙 (cell (n + 1) 1 h)) ∉
      Set.range ((cellBoundaryι.{u} (n + 1) 1 h).app (op (cell (n + 1) 1 h))) :=
  id_notMem_range_cellBoundaryι 1 h

/-! ### The spaces of boundaries of cells -/

/-- The space of boundaries of `0`-cells is a point: the boundary of the `0`-cell is empty. -/
theorem cellBoundarySpace_zero_obj (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) :
    (cellBoundarySpace.{u} n 0 (Nat.zero_le n)).obj.obj C = TopCat.of PUnit :=
  rfl

/-- The boundary of a `1`-morphism is its source and its target. -/
theorem cellBoundarySpace_one_restrict (n : ℕ) (h : 0 + 1 ≤ n) (C : (Theta n)ᵒᵖ ⥤ TopCat.{u})
    (x : C.obj (op (cell n (0 + 1) h))) :
    (((cellBoundarySpace.{u} n (0 + 1) h).restrict.app C x).1.2.1 =
        C.map (cellFace n 0 h false).op x) ∧
      (((cellBoundarySpace.{u} n (0 + 1) h).restrict.app C x).1.2.2 =
        C.map (cellFace n 0 h true).op x) :=
  ⟨rfl, rfl⟩

/-- A boundary of a `1`-cell is a pair of objects, and every pair of objects is one. -/
theorem cellBoundarySpace_one_bijective (n : ℕ) (h : 0 + 1 ≤ n) (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) :
    Function.Bijective
      (fun z : (cellBoundarySpace.{u} n (0 + 1) h).obj.obj C => z.1.2) := by
  constructor
  · intro z w e
    exact Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl) e)
  · intro y
    exact ⟨⟨(ContinuousMap.const _ PUnit.unit, y), rfl, rfl⟩, rfl⟩

/-- The boundary of a `(k+2)`-morphism is its source and its target `(k+1)`-morphism, which have
the same boundary. -/
theorem cellBoundarySpace_succ_restrict (n k : ℕ) (h : k + 1 + 1 ≤ n)
    (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (x : C.obj (op (cell n (k + 1 + 1) h))) :
    (((cellBoundarySpace.{u} n (k + 1 + 1) h).restrict.app C x).1.2.1 =
        C.map (cellFace n (k + 1) h false).op x) ∧
      (((cellBoundarySpace.{u} n (k + 1 + 1) h).restrict.app C x).1.2.2 =
        C.map (cellFace n (k + 1) h true).op x) ∧
      (cellBoundarySpace.{u} n (k + 1) (Nat.le_of_succ_le h)).restrict.app C
          (C.map (cellFace n (k + 1) h false).op x) =
        (cellBoundarySpace.{u} n (k + 1) (Nat.le_of_succ_le h)).restrict.app C
          (C.map (cellFace n (k + 1) h true).op x) :=
  ⟨rfl, rfl, ConcreteCategory.congr_hom (NatTrans.congr_app
    ((cellBoundarySpace.{u} n (k + 1) (Nat.le_of_succ_le h)).restrict_face h) C) x⟩

/-- In the `1`-cell, the tautological `1`-morphism has two different ends: its boundary is the
pair of the two objects of the `1`-cell. -/
theorem cellBoundarySpace_one_restrict_cellPoint (n : ℕ) (h : 0 + 1 ≤ n + 1) :
    ((cellBoundarySpace.{u} (n + 1) (0 + 1) h).restrict.app (cellPresheaf (n + 1) (0 + 1) h)
        (cellPoint (0 + 1) h)).1.2.1 ≠
      ((cellBoundarySpace.{u} (n + 1) (0 + 1) h).restrict.app (cellPresheaf (n + 1) (0 + 1) h)
        (cellPoint (0 + 1) h)).1.2.2 := fun e => by
  have e' : (ULift.up (cellFace (n + 1) 0 h false ≫ 𝟙 _) :
      ULift.{u} (cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) (0 + 1) h)) =
        ULift.up (cellFace (n + 1) 0 h true ≫ 𝟙 _) := e
  exact cellFace_zero_false_ne_true n h (((Category.comp_id _).symm.trans
    (congrArg ULift.down e')).trans (Category.comp_id _))

/-- The space of boundaries of `2`-cells is the homotopy pullback of the space of `1`-cells with
itself over the space of boundaries of `1`-cells: `C(∂c_2) = C(c_1) ×ʰ_{C(∂c_1)} C(c_1)`. -/
theorem cellBoundarySpace_two_obj (h : 1 + 1 ≤ n) (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) :
    (cellBoundarySpace.{u} n (1 + 1) h).obj.obj C =
      TopCat.of (ContinuousMap.HomotopyPullback
        ((cellBoundarySpace.{u} n 1 (Nat.le_of_succ_le h)).restrict.app C).hom
        ((cellBoundarySpace.{u} n 1 (Nat.le_of_succ_le h)).restrict.app C).hom) :=
  rfl

/-- In a constant presheaf, two `1`-cells are the source and the target of a boundary of a
`2`-cell exactly when a path joins them: the pullback is a homotopy pullback, where a strict
pullback would ask for equal `1`-cells and a product would ask for nothing. -/
theorem exists_cellBoundarySpace_two_const_iff (h : 1 + 1 ≤ n) (X : TopCat.{u}) (x y : X) :
    (∃ z : (cellBoundarySpace.{u} n (1 + 1) h).obj.obj ((Functor.const (Theta n)ᵒᵖ).obj X),
      z.1.2 = (x, y)) ↔ Joined x y := by
  constructor
  · rintro ⟨z, hz⟩
    have h0 := congrArg (fun w : (cellBoundarySpace.{u} n 1 (Nat.le_of_succ_le h)).obj.obj
      ((Functor.const (Theta n)ᵒᵖ).obj X) => w.1.2.1) z.2.1
    have h1 := congrArg (fun w : (cellBoundarySpace.{u} n 1 (Nat.le_of_succ_le h)).obj.obj
      ((Functor.const (Theta n)ᵒᵖ).obj X) => w.1.2.1) z.2.2
    rw [hz] at h0 h1
    exact ⟨⟨⟨fun t => (z.1.1 t).1.2.1, (continuous_fst.comp (continuous_snd.comp
      continuous_subtype_val)).comp z.1.1.continuous⟩, h0, h1⟩⟩
  · rintro ⟨p⟩
    refine ⟨⟨(⟨fun t => ⟨(ContinuousMap.const _ PUnit.unit, p t, p t), rfl, rfl⟩,
      Continuous.subtype_mk (continuous_const.prodMk (p.continuous.prodMk p.continuous)) _⟩,
      x, y), ?_, ?_⟩, rfl⟩
    · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl) (Prod.ext p.source p.source))
    · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl) (Prod.ext p.target p.target))

/-- Example: in the constant presheaf at the unit interval, the `1`-cells `0` and `1` are the
source and the target of a boundary of a `2`-cell, although they are different. -/
theorem exists_cellBoundarySpace_two_const_unitInterval (h : 1 + 1 ≤ n) :
    ∃ z : (cellBoundarySpace.{0} n (1 + 1) h).obj.obj
        ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of unitInterval)),
      z.1.2 = ((0 : unitInterval), (1 : unitInterval)) :=
  (exists_cellBoundarySpace_two_const_iff h (TopCat.of unitInterval) 0 1).2
    ⟨⟨ContinuousMap.id unitInterval, rfl, rfl⟩⟩

/-- Non-example: in the constant presheaf at the discrete space of the two truth values, no
boundary of a `2`-cell has source `false` and target `true`. -/
theorem not_exists_cellBoundarySpace_two_const_bool (h : 1 + 1 ≤ n) :
    ¬ ∃ z : (cellBoundarySpace.{0} n (1 + 1) h).obj.obj
        ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of Bool)),
      z.1.2 = (false, true) := fun hz => by
  obtain ⟨p⟩ := (exists_cellBoundarySpace_two_const_iff h (TopCat.of Bool) false true).1 hz
  exact absurd ((p.source.symm.trans (path_const p.toContinuousMap 1).symm).trans p.target)
    (by decide)

/-- In the constant presheaf at the discrete space of the two truth values, every boundary of a
`2`-cell is the boundary of a `2`-cell: the two `1`-cells of a boundary are joined by a path,
so they are equal, where a product of the space of `1`-cells with itself would have the
boundary from `false` to `true`. -/
theorem surjective_cellBoundarySpace_two_restrict_const_bool (h : 1 + 1 ≤ n) :
    Function.Surjective ((cellBoundarySpace.{0} n (1 + 1) h).restrict.app
      ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of Bool))) := by
  intro z
  have hc : ∀ t, (z.1.1 t).1.2 = (z.1.1 0).1.2 := fun t =>
    path_const (D := Bool × Bool) ⟨fun s => (z.1.1 s).1.2,
      (continuous_snd.comp continuous_subtype_val).comp z.1.1.continuous⟩ t
  have h0 : (z.1.1 0).1.2 = (z.1.2.1, z.1.2.1) := congrArg (fun w :
    (cellBoundarySpace.{0} n 1 (Nat.le_of_succ_le h)).obj.obj
      ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of Bool)) => w.1.2) z.2.1
  have h1 : (z.1.1 1).1.2 = (z.1.2.2, z.1.2.2) := congrArg (fun w :
    (cellBoundarySpace.{0} n 1 (Nat.le_of_succ_le h)).obj.obj
      ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of Bool)) => w.1.2) z.2.2
  have e : z.1.2.1 = z.1.2.2 :=
    (Prod.ext_iff.1 ((h0.symm.trans (hc 1).symm).trans h1)).1
  refine ⟨z.1.2.1, Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) (Prod.ext rfl e))⟩
  exact Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl) (h0.symm.trans (hc t).symm))

/-- In a constant presheaf at a space with two different points joined by a path, some boundary
of a `2`-cell is not the boundary of a `2`-morphism: the two `1`-morphisms of a boundary may be
different points joined by a path, and the two ends of a `2`-morphism are equal.  With the
pullback of spaces in place of the homotopy pullback every boundary would be one. -/
theorem not_surjective_cellBoundarySpace_two_restrict_const (h : 1 + 1 ≤ n) (X : TopCat.{u})
    {x y : X} (hxy : x ≠ y) (hj : Joined x y) :
    ¬ Function.Surjective ((cellBoundarySpace.{u} n (1 + 1) h).restrict.app
      ((Functor.const (Theta n)ᵒᵖ).obj X)) := fun hs => by
  obtain ⟨z, hz⟩ := (exists_cellBoundarySpace_two_const_iff h X x y).2 hj
  obtain ⟨w, hw⟩ := hs z
  have e := (congrArg (fun v : (cellBoundarySpace.{u} n (1 + 1) h).obj.obj
    ((Functor.const (Theta n)ᵒᵖ).obj X) => v.1.2) hw).trans hz
  exact hxy ((Prod.ext_iff.1 e).1.symm.trans (Prod.ext_iff.1 e).2)

/-! ### Segal sheaves -/

/-- For a presheaf of discrete spaces the Segal condition is the sheaf condition: the presheaf
is a Segal sheaf if and only if, for every Segal covering, two elements on the sides with the
same restriction to the base are the restrictions of exactly one element on the corner. -/
theorem isSegalSheaf_iff_existsUnique (F : (Theta n)ᵒᵖ ⥤ TopCat.{u})
    [∀ T, DiscreteTopology (F.obj T)] :
    IsSegalSheaf F ↔ ∀ sq : Square (Theta n), IsSegalCovering sq →
      ∀ (a : F.obj (op sq.X₂)) (b : F.obj (op sq.X₃)), F.map sq.f₁₂.op a = F.map sq.f₁₃.op b →
        ∃! x : F.obj (op sq.X₄), F.map sq.f₂₄.op x = a ∧ F.map sq.f₃₄.op x = b :=
  ⟨fun h sq hsq => (bijective_toHomotopyPullback_iff _ _ _).1 (bijective_of_weq _ (h sq hsq)),
    fun h sq hsq => weq_of_bijective _ ((bijective_toHomotopyPullback_iff _ _ _).2 (h sq hsq))⟩

/-- The values of a representable presheaf are discrete. -/
theorem discreteTopology_representable (T : Theta n) (S : (Theta n)ᵒᵖ) :
    DiscreteTopology ((yoneda.obj T ⋙ discreteULift.{u}).obj S) :=
  inferInstanceAs (DiscreteTopology (TopCat.discrete.obj (ULift.{u} (S.unop ⟶ T))))

/-- Every representable presheaf is a Segal sheaf: a Segal covering is a pushout square, so a
pair of morphisms from its sides that agree on the base comes from exactly one morphism from its
corner. -/
theorem isSegalSheaf_representable (T : Theta n) :
    IsSegalSheaf (yoneda.obj T ⋙ discreteULift.{u}) := by
  have := discreteTopology_representable.{u} T
  refine (isSegalSheaf_iff_existsUnique _).2 fun sq hsq a b w => ?_
  have w' : sq.f₁₂ ≫ (show ULift.{u} (sq.X₂ ⟶ T) from a).down =
      sq.f₁₃ ≫ (show ULift.{u} (sq.X₃ ⟶ T) from b).down := congrArg ULift.down w
  refine ⟨ULift.up (hsq.1.desc _ _ w'), ⟨ULift.ext _ _ (hsq.1.inl_desc _ _ w'),
    ULift.ext _ _ (hsq.1.inr_desc _ _ w')⟩, fun y hy => ULift.ext _ _ (hsq.1.hom_ext ?_ ?_)⟩
  · exact (congrArg ULift.down hy.1).trans (hsq.1.inl_desc _ _ w').symm
  · exact (congrArg ULift.down hy.2).trans (hsq.1.inr_desc _ _ w').symm

/-- The nerve `Bℕ` of the monoid of natural numbers is a Segal sheaf on `Θ₁`. -/
theorem isSegalSheaf_natNerve : IsSegalSheaf natNerve :=
  natNerve_isSegalSheaf

/-- A constant presheaf, at any space, is a Segal sheaf: the comparison is the inclusion of the
space as the constant paths of its space of paths, a weak homotopy equivalence that is not
bijective when the space has a path that is not constant. -/
theorem isSegalSheaf_const (X : TopCat.{u}) :
    IsSegalSheaf ((Functor.const (Theta n)ᵒᵖ).obj X) :=
  DeloopingFurtherChecks.isSegalSheaf_const X

/-- In a Segal sheaf of discrete spaces on `Θ₁`, two edges of which the first ends where the
second starts are the two short edges of exactly one triangle: composites exist and are
unique. -/
theorem existsUnique_triangle (F : (Theta 1)ᵒᵖ ⥤ TopCat.{u}) [∀ T, DiscreteTopology (F.obj T)]
    (hF : IsSegalSheaf F) (a b : F.obj (op (simplex 1)))
    (hab : F.map (vertexHom 1 1).op a = F.map (vertexHom 1 0).op b) :
    ∃! x : F.obj (op (simplex 2)), F.map firstEdge.op x = a ∧ F.map lastEdge.op x = b :=
  (isSegalSheaf_iff_existsUnique F).1 hF spineSquare isSegalCovering_spineSquare a b hab

/-- The presheaf of binary relations on the vertices is not a Segal sheaf: a relation on the
vertices `0, 1, 2` is not determined by its restrictions to `0, 1` and to `1, 2`. -/
theorem not_isSegalSheaf_relationNerve : ¬ IsSegalSheaf relationNerve := fun h => by
  obtain ⟨x, -, hx⟩ := existsUnique_triangle relationNerve h (emptyRelation _) (emptyRelation _) rfl
  exact farRelation_ne ((hx farRelation ⟨map_firstEdge_farRelation, map_lastEdge_farRelation⟩).trans
    (hx (emptyRelation _) ⟨rfl, rfl⟩).symm)

/-! ### Univalent Segal sheaves -/

/-- A univalence diagram is a colimit diagram. -/
theorem nonempty_isColimit_of_isUnivalenceDiagram
    {G : WithTerminal (WalkingMultispan Theta.univalenceShape) ⥤ Theta n}
    (hG : Theta.IsUnivalenceDiagram n G) : Nonempty (IsColimit (WithTerminal.cocone G)) := by
  cases n with
  | zero => exact hG.elim
  | succ n => exact hG.1

/-- The cocone under the diagram without its cone point that a compatible family of
morphisms to `T` defines. -/
def coconeOfFamily {T : Theta n}
    (G : WithTerminal (WalkingMultispan Theta.univalenceShape) ⥤ Theta n)
    (x : ∀ r : Option Bool, G.obj (.of (.right r)) ⟶ T)
    (h : ∀ b : Bool, G.map (WithTerminal.incl.map (WalkingMultispan.Hom.snd b)) ≫ x (some b) =
      G.map (WithTerminal.incl.map (WalkingMultispan.Hom.fst b)) ≫ x none) :
    Cocone (WithTerminal.incl ⋙ G) where
  pt := T
  ι :=
    { app := fun j => match j with
        | .left b => G.map (WithTerminal.incl.map (WalkingMultispan.Hom.fst b)) ≫ x none
        | .right r => x r
      naturality := fun j j' f => by
        cases f with
        | id => simp
        | fst b => exact (Category.comp_id _).symm
        | snd b => exact (h b).trans (Category.comp_id _).symm }

/-- Every representable presheaf is a univalent Segal sheaf: a univalence diagram is a colimit
diagram, so a compatible family of morphisms from its objects comes from exactly one morphism
from its cone point. -/
theorem isUnivalentSegalSheaf_representable (T : Theta n) :
    IsUnivalentSegalSheaf (yoneda.obj T ⋙ discreteULift.{u}) := by
  have := discreteTopology_representable.{u} T
  refine ⟨isSegalSheaf_representable T, fun G hG => ?_⟩
  obtain ⟨hc⟩ := nonempty_isColimit_of_isUnivalenceDiagram hG
  refine weq_of_bijective _ ⟨fun x y hxy => ?_, fun p => ?_⟩
  · have hr : ∀ r, G.map (WithTerminal.homFrom (.right r)) ≫
        (show ULift.{u} (G.obj .star ⟶ T) from x).down =
          G.map (WithTerminal.homFrom (.right r)) ≫
            (show ULift.{u} (G.obj .star ⟶ T) from y).down := fun r =>
      congrArg ULift.down (congrFun (congrArg (fun p => p.1.1) hxy) r)
    refine ULift.ext _ _ (hc.hom_ext fun j => ?_)
    rcases j with b | r
    · have e : WithTerminal.homFrom (WalkingMultispan.left (J := Theta.univalenceShape) b) =
          WithTerminal.incl.map (WalkingMultispan.Hom.fst (J := Theta.univalenceShape) b) ≫
            WithTerminal.homFrom (.right none) := Subsingleton.elim _ _
      change G.map (WithTerminal.homFrom _) ≫ _ = G.map (WithTerminal.homFrom _) ≫ _
      rw [e, G.map_comp, Category.assoc, Category.assoc, hr none]
    · exact hr r
  · obtain ⟨⟨x, γ⟩, hγ⟩ := p
    let s := coconeOfFamily G (fun r => (show ULift.{u} (G.obj (.of (.right r)) ⟶ T) from x r).down)
      fun b => congrArg ULift.down ((hγ b).2.symm.trans ((path_const (γ b) 1).trans (hγ b).1))
    refine ⟨ULift.up (hc.desc s), Subtype.ext (Prod.ext (funext fun r => ?_)
      (funext fun b => ContinuousMap.ext fun t => ?_))⟩
    · exact ULift.ext _ _ (hc.fac s (.right r))
    · refine Eq.trans ?_ ((hγ b).1.symm.trans (path_const (γ b) t).symm)
      exact ULift.ext _ _ (congrArg (G.map (WithTerminal.incl.map
        (WalkingMultispan.Hom.fst (J := Theta.univalenceShape) b)) ≫ ·) (hc.fac s (.right none)))

/-- The nerve `Bℕ` of the monoid of natural numbers is a univalent Segal sheaf on `Θ₁`: its
only invertible morphism is the identity. -/
theorem isUnivalentSegalSheaf_natNerve : IsUnivalentSegalSheaf natNerve :=
  natNerve_isUnivalentSegalSheaf

/-- A constant presheaf, at any space, is a univalent Segal sheaf. -/
theorem isUnivalentSegalSheaf_const (X : TopCat.{u}) :
    IsUnivalentSegalSheaf ((Functor.const (Theta n)ᵒᵖ).obj X) :=
  DeloopingFurtherChecks.isUnivalentSegalSheaf_const X

/-- The presheaf of colourings of the vertices is a Segal sheaf, for any set of colours. -/
theorem isSegalSheaf_colourNerve (B : Type) : IsSegalSheaf (colourNerve B) :=
  (isSegalSheaf_iff_existsUnique _).2 fun _ hsq a b w => colourNerve_existsUnique B hsq a b w

/-- The colouring of the vertices `0, 1, 2, 3` that alternates, with the two constant
colourings of a vertex, as a point of the limit at the univalence diagram. -/
def alternating : UnivalenceLimit (colourNerve Bool) univalenceDiagramOne :=
  ⟨(fun r => match r with
      | none => fun v : Fin 4 => decide (v.val % 2 = 1)
      | some b => fun _ : Fin 1 => b,
    fun b => ContinuousMap.const _ (fun _ : Fin 2 => b)), fun b => ⟨by
      funext (i : Fin 2)
      cases b <;> fin_cases i <;> rfl, rfl⟩⟩

/-- A Segal sheaf that is not univalent: the presheaf of colourings of the vertices by two
colours, the nerve of a category with two objects that are isomorphic and not equal.  The
colouring of `0, 1, 2, 3` that alternates is constant on `0, 2` and on `1, 3`, and it is not
constant. -/
theorem not_isUnivalentSegalSheaf_colourNerve : ¬ IsUnivalentSegalSheaf (colourNerve Bool) :=
  fun h => by
    obtain ⟨z, hz⟩ := (bijective_of_weq _ (h.2 univalenceDiagramOne isUnivalenceDiagram_one)).2
      alternating
    have e := congrFun (congrArg (fun q => q.1.1) hz) none
    have e0 := congrFun e (0 : Fin 4)
    have e1 := congrFun e (1 : Fin 4)
    exact absurd (e0.symm.trans e1) (by decide)

/-! ### The comparison maps of the cells against their boundaries -/

/-- A composite of maps that are surjective on path components is surjective on path
components. -/
theorem isPiZeroSurjective_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsPiZeroSurjective f) (hg : IsPiZeroSurjective g) : IsPiZeroSurjective (f ≫ g) := by
  intro c
  obtain ⟨b, rfl⟩ := hg c
  obtain ⟨a, rfl⟩ := hf b
  refine ⟨a, ?_⟩
  induction a using ZerothHomotopy.rec with
  | mk x => rfl

/-- If a composite is surjective on path components, so is its second map. -/
theorem isPiZeroSurjective_of_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : IsPiZeroSurjective (f ≫ g)) : IsPiZeroSurjective g := by
  intro c
  obtain ⟨a, rfl⟩ := h c
  induction a using ZerothHomotopy.rec with
  | mk x => exact ⟨ZerothHomotopy.mk ((TopCat.toDeltaGenerated.map f).hom.hom x), rfl⟩

/-- The comparison map of the identity of a presheaf is surjective on path components: a point
of its target is a boundary, a cell and a path from the boundary to the boundary of the cell,
and the path slides the boundary to that of the cell. -/
theorem isPiZeroSurjective_cellLiftComparison_id (F : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (i : ℕ)
    (h : i ≤ n) : IsPiZeroSurjective (TopCat.ofHom (cellLiftComparison (𝟙 F) i h)) := by
  have hp : ∀ y, (cellBoundarySpace.{u} n i h).obj.map (𝟙 F) y = y := fun y => by
    rw [CategoryTheory.Functor.map_id]
    rfl
  intro c
  induction c using ZerothHomotopy.rec with
  | mk z =>
    let w : ContinuousMap.HomotopyPullback ((cellBoundarySpace.{u} n i h).obj.map (𝟙 F)).hom
        ((cellBoundarySpace.{u} n i h).restrict.app F).hom :=
      Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ ↦ Fin n → ℝ) z
    have hev : Continuous fun q : I × I =>
        w.1.1 ⟨1 - (q.1 : ℝ) * (1 - (q.2 : ℝ)), by
          have h1 := q.1.2
          have h2 := q.2.2
          constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]⟩ :=
      w.1.1.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
    let Φ : C(I, C(I, (cellBoundarySpace.{u} n i h).obj.obj F)) := (ContinuousMap.mk _ hev).curry
    let g : I → ContinuousMap.HomotopyPullback ((cellBoundarySpace.{u} n i h).obj.map (𝟙 F)).hom
        ((cellBoundarySpace.{u} n i h).restrict.app F).hom := fun t =>
      ⟨(Φ t, w.1.1 (σ t), w.1.2.2), (congrArg w.1.1 (Subtype.ext (by simp))).trans (hp _).symm,
        (congrArg w.1.1 (Subtype.ext (by simp))).trans w.2.2⟩
    have hg : Continuous g := Continuous.subtype_mk
      (Φ.continuous.prodMk ((w.1.1.continuous.comp continuous_symm).prodMk continuous_const)) _
    refine ⟨ZerothHomotopy.mk ((Topology.WithGeneratedByTopology.equiv
      (X := fun n : ℕ ↦ Fin n → ℝ)).symm w.1.2.2), ?_⟩
    refine ZerothHomotopy.sound
      { toFun := g
        continuous_toFun := DeloopingFurtherChecks.continuous_toDeltaGenerated (Z := I)
          (B := ContinuousMap.HomotopyPullback ((cellBoundarySpace.{u} n i h).obj.map (𝟙 F)).hom
            ((cellBoundarySpace.{u} n i h).restrict.app F).hom) (g := g) hg
        source' := ?_
        target' := ?_ }
    · refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_) (Prod.ext ?_ rfl))
      · exact (congrArg w.1.1 (Subtype.ext (by simp))).trans (w.2.2.trans (hp _).symm)
      · exact (congrArg w.1.1 symm_zero).trans w.2.2
    · refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_) (Prod.ext ?_ rfl))
      · exact congrArg w.1.1 (Subtype.ext (by simp))
      · exact (congrArg w.1.1 symm_one).trans (w.2.1.trans (hp _))

/-- The space of boundaries of `0`-cells is a point, so a point of the target of the
comparison map on `0`-cells is an object of the target presheaf. -/
def cellLiftSection {F G : (Theta n)ᵒᵖ ⥤ TopCat.{u}} (α : F ⟶ G) :
    C(G.obj (op (cell n 0 (Nat.zero_le n))), ContinuousMap.HomotopyPullback
      ((cellBoundarySpace.{u} n 0 (Nat.zero_le n)).obj.map α).hom
      ((cellBoundarySpace.{u} n 0 (Nat.zero_le n)).restrict.app G).hom) where
  toFun y := ⟨(ContinuousMap.const I PUnit.unit, PUnit.unit, y), rfl, rfl⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)) _

/-- On `0`-cells the comparison map is the map on objects: it is surjective on path components
if and only if the map on objects is. -/
theorem isPiZeroSurjective_cellLiftComparison_zero_iff {F G : (Theta n)ᵒᵖ ⥤ TopCat.{u}}
    (α : F ⟶ G) :
    IsPiZeroSurjective (TopCat.ofHom (cellLiftComparison α 0 (Nat.zero_le n))) ↔
      IsPiZeroSurjective (α.app (op (cell n 0 (Nat.zero_le n)))) := by
  have e1 : TopCat.ofHom (cellLiftComparison α 0 (Nat.zero_le n)) =
      α.app (op (cell n 0 (Nat.zero_le n))) ≫ TopCat.ofHom (cellLiftSection α) := rfl
  have e2 : α.app (op (cell n 0 (Nat.zero_le n))) =
      TopCat.ofHom (cellLiftComparison α 0 (Nat.zero_le n)) ≫
        TopCat.ofHom (⟨fun z => z.1.2.2, continuous_snd.comp (continuous_snd.comp
          continuous_subtype_val)⟩ : C(ContinuousMap.HomotopyPullback
            ((cellBoundarySpace.{u} n 0 (Nat.zero_le n)).obj.map α).hom
            ((cellBoundarySpace.{u} n 0 (Nat.zero_le n)).restrict.app G).hom, _)) := rfl
  constructor
  · intro h
    rw [e2]
    exact isPiZeroSurjective_comp _ _ h (isPiZeroSurjective_of_surjective _ fun y =>
      ⟨cellLiftSection α y, rfl⟩)
  · intro h
    rw [e1]
    exact isPiZeroSurjective_comp _ _ h (isPiZeroSurjective_of_surjective _ fun z =>
      ⟨z.1.2.2, rfl⟩)

/-- A map that is surjective on path components is onto after any continuous map from its
target to a discrete space. -/
theorem exists_apply_eq_of_isPiZeroSurjective {A B : TopCat.{u}} {f : A ⟶ B}
    (hf : IsPiZeroSurjective f) {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    (pr : C(B, D)) (b : B) : ∃ a : A, pr (f a) = pr b := by
  obtain ⟨c, hc⟩ := hf (ZerothHomotopy.mk ((Topology.WithGeneratedByTopology.equiv
    (X := fun n : ℕ ↦ Fin n → ℝ) (Y := B)).symm b))
  induction c using ZerothHomotopy.rec with
  | mk x =>
    obtain ⟨γ⟩ := (Quotient.exact hc : Joined _ _)
    have e := path_const (D := D) ⟨fun t => pr (Topology.WithGeneratedByTopology.equiv
      (X := fun n : ℕ ↦ Fin n → ℝ) (Y := B) (γ.toContinuousMap t)),
      pr.continuous.comp (Topology.WithGeneratedByTopology.continuous_equiv.comp
        γ.toContinuousMap.continuous)⟩ 1
    exact ⟨Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ ↦ Fin n → ℝ) (Y := A) x,
      ((congrArg (fun z => pr (Topology.WithGeneratedByTopology.equiv
        (X := fun n : ℕ ↦ Fin n → ℝ) (Y := B) z)) γ.source').symm.trans e.symm).trans
        (congrArg (fun z => pr (Topology.WithGeneratedByTopology.equiv
          (X := fun n : ℕ ↦ Fin n → ℝ) (Y := B) z)) γ.target')⟩

/-- The comparison map on `1`-cells asks for lifts with given ends: for the map from the set of
the two truth values to a point, the `1`-morphism of the point with the ends `false` and `true`
has no lift, since a `1`-morphism of the set has equal ends. The map on `1`-cells itself is
onto. -/
theorem not_isPiZeroSurjective_cellLiftComparison_one_const_bool (h : 0 + 1 ≤ n) :
    ¬ IsPiZeroSurjective (TopCat.ofHom (cellLiftComparison
      ((Functor.const (Theta n)ᵒᵖ).map (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit)))
      (0 + 1) h)) := fun hs => by
  obtain ⟨x, hx⟩ := exists_apply_eq_of_isPiZeroSurjective hs (D := Bool × Bool)
    ⟨fun z => z.1.2.1.1.2, continuous_snd.comp (continuous_subtype_val.comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))⟩
    ⟨(ContinuousMap.const I ⟨(ContinuousMap.const I PUnit.unit, PUnit.unit, PUnit.unit),
      rfl, rfl⟩, ⟨(ContinuousMap.const I PUnit.unit, false, true), rfl, rfl⟩, PUnit.unit),
      rfl, rfl⟩
  have e1 : x = false := (Prod.ext_iff.1 hx).1
  have e2 : x = true := (Prod.ext_iff.1 hx).2
  exact Bool.false_ne_true (e1.symm.trans e2)

/-- The comparison map on `1`-cells lands in a homotopy pullback, not in the strict one: for
the map from the set of the two truth values to the unit interval that sends `false` to `0` and
`true` to `1`, the ends `false` and `true` and the `1`-morphism `0` of the interval are joined
by a path from the pair `(0, 1)` to the pair `(0, 0)`, a point of the target with ends that no
`1`-morphism of the set has. So the map is not surjective on path components; into the strict
pullback, where the pairs would have to be equal, it would be a bijection. -/
theorem not_isPiZeroSurjective_cellLiftComparison_one_const_bool_unitInterval (h : 0 + 1 ≤ n) :
    ¬ IsPiZeroSurjective (TopCat.ofHom (cellLiftComparison
      ((Functor.const (Theta n)ᵒᵖ).map (TopCat.ofHom
        (⟨fun b => cond b 1 0, continuous_of_discreteTopology⟩ : C(Bool, unitInterval))))
      (0 + 1) h)) := fun hs => by
  obtain ⟨x, hx⟩ := exists_apply_eq_of_isPiZeroSurjective hs (D := Bool × Bool)
    ⟨fun z => z.1.2.1.1.2, continuous_snd.comp (continuous_subtype_val.comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))⟩
    ⟨(⟨fun t => ⟨(ContinuousMap.const I PUnit.unit, (0 : unitInterval), σ t), rfl, rfl⟩,
        Continuous.subtype_mk (continuous_const.prodMk
          (continuous_const.prodMk unitInterval.continuous_symm)) _⟩,
      ⟨(ContinuousMap.const I PUnit.unit, false, true), rfl, rfl⟩, (0 : unitInterval)),
      Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl)
        (Prod.ext rfl unitInterval.symm_zero)),
      Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl)
        (Prod.ext rfl unitInterval.symm_one))⟩
  have e1 : x = false := (Prod.ext_iff.1 hx).1
  have e2 : x = true := (Prod.ext_iff.1 hx).2
  exact Bool.false_ne_true (e1.symm.trans e2)

/-! ### Strict maps out of the boundary of a cell, and the lifting property -/

/-- Every morphism from the `0`-cell to the `1`-cell is one of its two faces. -/
theorem eq_cellFace_zero (n : ℕ) (h : 0 + 1 ≤ n + 1)
    (f : cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) (0 + 1) h) :
    f = cellFace (n + 1) 0 h false ∨ f = cellFace (n + 1) 0 h true := by
  have key : ∀ g : cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) (0 + 1) h,
      g = cellVertex n 0 h (g.unop.base.unop.toOrderHom 0) := fun g => by
    obtain ⟨v, rfl⟩ := (cellVertex_bijective n 0 h).2 g
    rfl
  have hv : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
  rcases hv (f.unop.base.unop.toOrderHom 0) with e | e
  · exact Or.inl ((key f).trans ((congrArg (cellVertex n 0 h)
      (e.trans (cellFace_zero_apply n h).1.symm)).trans (key (cellFace (n + 1) 0 h false)).symm))
  · exact Or.inr ((key f).trans ((congrArg (cellVertex n 0 h)
      (e.trans (cellFace_zero_apply n h).2.symm)).trans (key (cellFace (n + 1) 0 h true)).symm))

/-- The face `c_0 → c_1`, as a point of the boundary of the `1`-cell. -/
def boundaryFace (n : ℕ) (h : 0 + 1 ≤ n + 1) (b : Bool) :
    (cellBoundaryPresheaf.{u} (n + 1) (0 + 1) h).obj (op (cell (n + 1) 0 (Nat.zero_le _))) :=
  ULift.up ⟨cellFace (n + 1) 0 h b, Nat.succ_ne_zero 0, cell (n + 1) 0 _, 𝟙 _,
    cellFace (n + 1) 0 h b, dimLE_cell (n + 1) 0 _, Category.id_comp _⟩

/-- The boundary of the `1`-cell is two points: each of its elements over an object `T` is one
of the two faces, restricted along the morphism from `T` to the `0`-cell. -/
theorem exists_eq_map_boundaryFace (n : ℕ) (h : 0 + 1 ≤ n + 1) (T : (Theta (n + 1))ᵒᵖ)
    (e : (cellBoundaryPresheaf.{u} (n + 1) (0 + 1) h).obj T) :
    ∃ b : Bool, e = (cellBoundaryPresheaf.{u} (n + 1) (0 + 1) h).map
      (toCellZero (n + 1) T.unop).op (boundaryFace n h b) := by
  obtain ⟨⟨g, -, S, a, b', hS, rfl⟩⟩ :=
    (show ULift.{u} ((cellBoundary (n + 1) (0 + 1) h).toFunctor.obj T) from e)
  rcases S with ⟨⟨sb, sf⟩⟩
  change sb = op ⦋0⦌ at hS
  subst hS
  obtain rfl : sf = fun _ => (cell n 0 n.zero_le).unop :=
    funext fun i => (isEmpty_nonbase_zero.false i).elim
  have ha : a = toCellZero (n + 1) T.unop := hom_cell_zero_ext (n + 1) _ _
  rcases eq_cellFace_zero n h b' with rfl | rfl
  · exact ⟨false, ULift.ext _ _ (Subtype.ext (congrArg (· ≫ cellFace (n + 1) 0 h false) ha))⟩
  · exact ⟨true, ULift.ext _ _ (Subtype.ext (congrArg (· ≫ cellFace (n + 1) 0 h true) ha))⟩

/-- The two ends of a strict map from the boundary of the `1`-cell to a presheaf of spaces `C`:
the point of the space `C(∂c_1)` of boundaries of `1`-cells made of its values at the two
faces. -/
def boundaryEnds (C : (Theta (n + 1))ᵒᵖ ⥤ TopCat.{u}) (h : 0 + 1 ≤ n + 1)
    (β : cellBoundaryPresheaf.{u} (n + 1) (0 + 1) h ⟶ C) :
    (cellBoundarySpace.{u} (n + 1) (0 + 1) h).obj.obj C :=
  ⟨(ContinuousMap.const _ PUnit.unit, β.app _ (boundaryFace n h false),
    β.app _ (boundaryFace n h true)), rfl, rfl⟩

/-- The object of the `1`-cell that a morphism to the `1`-cell sends the first object of
its source to. -/
def firstEnd (h : 0 + 1 ≤ n + 1) {T : Theta (n + 1)} (g : T ⟶ cell (n + 1) (0 + 1) h) : Fin 2 :=
  g.unop.base.unop.toOrderHom 0

/-- The strict map from the boundary of the `1`-cell with given ends: an element of the boundary
over `T` goes to the restriction to `T` of the end that it lies over. -/
def boundaryClassifying (C : (Theta (n + 1))ᵒᵖ ⥤ TopCat.{u}) (h : 0 + 1 ≤ n + 1)
    (y : C.obj (op (cell (n + 1) 0 (Nat.zero_le _))) ×
      C.obj (op (cell (n + 1) 0 (Nat.zero_le _)))) :
    cellBoundaryPresheaf.{u} (n + 1) (0 + 1) h ⟶ C where
  app T := ofDiscrete (X := ULift.{u} ((cellBoundary (n + 1) (0 + 1) h).toFunctor.obj T))
    (C.obj T) fun e => C.map (toCellZero (n + 1) T.unop).op
      (if firstEnd h e.down.1 = 0 then y.1 else y.2)
  naturality S T f := by
    ext e
    obtain ⟨b, rfl⟩ := exists_eq_map_boundaryFace n h S e
    have e1 : (toCellZero (n + 1) S.unop).op ≫ f = (toCellZero (n + 1) T.unop).op :=
      Quiver.Hom.unop_inj (hom_cell_zero_ext (n + 1) _ _)
    change C.map (toCellZero (n + 1) T.unop).op _ =
      C.map f (C.map (toCellZero (n + 1) S.unop).op _)
    rw [← ConcreteCategory.comp_apply, ← C.map_comp, e1]
    rfl

/-- The strict maps from the boundary of the `1`-cell to a presheaf of spaces `C` are the points
of the space `C(∂c_1)` of boundaries of `1`-cells: a map corresponds to its two ends. -/
theorem boundaryEnds_bijective (C : (Theta (n + 1))ᵒᵖ ⥤ TopCat.{u}) (h : 0 + 1 ≤ n + 1) :
    Function.Bijective (boundaryEnds C h) := by
  constructor
  · intro β β' hβ
    have e := congrArg (fun z : (cellBoundarySpace.{u} (n + 1) (0 + 1) h).obj.obj C => z.1.2) hβ
    ext T x
    obtain ⟨b, rfl⟩ := exists_eq_map_boundaryFace n h T x
    have h1 := ConcreteCategory.congr_hom (β.naturality (toCellZero (n + 1) T.unop).op)
      (boundaryFace n h b)
    have h2 := ConcreteCategory.congr_hom (β'.naturality (toCellZero (n + 1) T.unop).op)
      (boundaryFace n h b)
    refine h1.trans (Eq.trans ?_ h2.symm)
    cases b
    · exact congrArg (C.map (toCellZero (n + 1) T.unop).op) (Prod.ext_iff.1 e).1
    · exact congrArg (C.map (toCellZero (n + 1) T.unop).op) (Prod.ext_iff.1 e).2
  · intro z
    refine ⟨boundaryClassifying C h z.1.2, Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl)
      (Prod.ext ?_ ?_))⟩
    · have e0 : toCellZero (n + 1) (cell (n + 1) 0 (Nat.zero_le _)) = 𝟙 _ :=
        hom_cell_zero_ext (n + 1) _ _
      change C.map (toCellZero (n + 1) (cell (n + 1) 0 (Nat.zero_le _))).op z.1.2.1 = z.1.2.1
      rw [e0, op_id, C.map_id]
      rfl
    · have e0 : toCellZero (n + 1) (cell (n + 1) 0 (Nat.zero_le _)) = 𝟙 _ :=
        hom_cell_zero_ext (n + 1) _ _
      change C.map (toCellZero (n + 1) (cell (n + 1) 0 (Nat.zero_le _))).op z.1.2.2 = z.1.2.2
      rw [e0, op_id, C.map_id]
      rfl

/-- Restriction to the boundary is precomposition with the boundary inclusion: the ends of the
classifying map of a `1`-morphism, restricted along `∂c_1 → c_1`, are the boundary of the
`1`-morphism in the space `C(∂c_1)`. -/
theorem boundaryEnds_cellBoundaryι_comp (C : (Theta (n + 1))ᵒᵖ ⥤ TopCat.{u}) (h : 0 + 1 ≤ n + 1)
    (x : C.obj (op (cell (n + 1) (0 + 1) h))) :
    boundaryEnds C h (cellBoundaryι.{u} (n + 1) (0 + 1) h ≫ cellClassifying C (0 + 1) h x) =
      (cellBoundarySpace.{u} (n + 1) (0 + 1) h).restrict.app C x :=
  rfl

/-- The ends of a strict map from the boundary of the `1`-cell are natural in the presheaf. -/
theorem boundaryEnds_comp {F G : (Theta (n + 1))ᵒᵖ ⥤ TopCat.{u}} (h : 0 + 1 ≤ n + 1)
    (β : cellBoundaryPresheaf.{u} (n + 1) (0 + 1) h ⟶ F) (α : F ⟶ G) :
    boundaryEnds G h (β ≫ α) =
      (cellBoundarySpace.{u} (n + 1) (0 + 1) h).obj.map α (boundaryEnds F h β) :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl) rfl)

/-- The map from the boundary of the `0`-cell, the empty presheaf, to a presheaf of spaces. -/
def boundaryZeroHom (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) :
    cellBoundaryPresheaf.{u} n 0 (Nat.zero_le n) ⟶ C where
  app T := ofDiscrete (X := ULift.{u} ((cellBoundary n 0 (Nat.zero_le n)).toFunctor.obj T))
    (C.obj T) fun x => absurd rfl x.down.2.1
  naturality S T f := by
    ext x
    exact absurd rfl
      (show ULift.{u} ((cellBoundary n 0 (Nat.zero_le n)).toFunctor.obj S) from x).down.2.1

/-- The boundary of the `0`-cell is the empty presheaf, and the space `C(∂c_0)` is a point:
there is exactly one strict map from the boundary of the `0`-cell to a presheaf of spaces. -/
theorem boundaryZero_bijective (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) :
    Function.Bijective (fun _ : cellBoundaryPresheaf.{u} n 0 (Nat.zero_le n) ⟶ C =>
      (PUnit.unit : (cellBoundarySpace.{u} n 0 (Nat.zero_le n)).obj.obj C)) := by
  refine ⟨fun β β' _ => ?_, fun _ => ⟨boundaryZeroHom C, rfl⟩⟩
  ext T x
  exact absurd rfl
    (show ULift.{u} ((cellBoundary n 0 (Nat.zero_le n)).toFunctor.obj T) from x).down.2.1

/-- In every dimension the boundary of a cell in the space `C(∂c_i)` depends only on its
restriction to the boundary presheaf: two `i`-morphisms whose classifying maps agree on `∂c_i`
have the same boundary. -/
theorem restrict_eq_of_cellBoundaryι_comp_eq (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (i : ℕ) (h : i ≤ n)
    (x y : C.obj (op (cell n i h)))
    (e : cellBoundaryι.{u} n i h ≫ cellClassifying C i h x =
      cellBoundaryι.{u} n i h ≫ cellClassifying C i h y) :
    (cellBoundarySpace.{u} n i h).restrict.app C x =
      (cellBoundarySpace.{u} n i h).restrict.app C y := by
  cases i with
  | zero => rfl
  | succ k =>
    have key : ∀ b, C.map (cellFace n k h b).op x = C.map (cellFace n k h b).op y := fun b => by
      obtain ⟨z, hz⟩ := cellFace_mem_range_cellBoundaryι.{u} n k h b
      have e' := congrArg (fun φ : cellBoundaryPresheaf.{u} n (k + 1) h ⟶ C => φ.app _ z) e
      have hx : ∀ w : C.obj (op (cell n (k + 1) h)),
          (cellBoundaryι.{u} n (k + 1) h ≫ cellClassifying C (k + 1) h w).app _ z =
            C.map (cellFace n k h b).op w := fun w =>
        congrArg (fun f : (cellPresheaf.{u} n (k + 1) h).obj _ =>
          (cellClassifying C (k + 1) h w).app _ f) hz
      exact (hx x).symm.trans (e'.trans (hx y))
    exact Subtype.ext (Prod.ext (congrArg (fun w => ContinuousMap.const I
      ((cellBoundarySpace.{u} n k (Nat.le_of_succ_le h)).restrict.app C w)) (key false))
        (Prod.ext (key false) (key true)))

/-- A morphism to the `(k+1)`-cell from an object of dimension at most `k` has the same
composite with the source and with the target face. -/
theorem comp_cellFace_of_dimLE (n k : ℕ) (h : k + 1 + 1 ≤ n) {S : Theta n} (hS : dimLE n k S)
    (b : S ⟶ cell n (k + 1) (Nat.le_of_succ_le h)) :
    b ≫ cellFace n (k + 1) h false = b ≫ cellFace n (k + 1) h true := by
  induction n generalizing k with
  | zero => exact absurd h (Nat.not_succ_le_zero _)
  | succ n ih =>
    cases k with
    | zero =>
      rcases S with ⟨⟨sb, sf⟩⟩
      change sb = op ⦋0⦌ at hS
      subst hS
      exact Quiver.Hom.unop_inj (Wreath.Hom.ext' rfl
        fun _ j _ _ => (isEmpty_nonbase_zero.false j).elim)
    | succ k =>
      refine Quiver.Hom.unop_inj (Wreath.Hom.ext' rfl fun i j hij hij' => ?_)
      exact congrArg Quiver.Hom.unop
        (ih k (Nat.le_of_succ_le_succ h) (hS j) (b.unop.fiber _ j _).op)

/-- The square (1) of Ayala–Francis for the boundary presheaves, in every dimension: the source
and the target face `c_k → c_{k+1}` agree on the boundary `∂c_k` of the `k`-cell. -/
theorem cellBoundaryι_comp_cellFace (n k : ℕ) (h : k + 1 ≤ n) :
    cellBoundaryι.{u} n k (Nat.le_of_succ_le h) ≫
        Functor.whiskerRight (yoneda.map (cellFace n k h false)) discreteULift.{u} =
      cellBoundaryι.{u} n k (Nat.le_of_succ_le h) ≫
        Functor.whiskerRight (yoneda.map (cellFace n k h true)) discreteULift.{u} := by
  ext T x
  cases k with
  | zero =>
    exact absurd rfl
      (show ULift.{u} ((cellBoundary n 0 (Nat.zero_le n)).toFunctor.obj T) from x).down.2.1
  | succ k =>
    obtain ⟨⟨g, -, S, a, b, hS, rfl⟩⟩ :=
      (show ULift.{u} ((cellBoundary n (k + 1) (Nat.le_of_succ_le h)).toFunctor.obj T) from x)
    exact congrArg ULift.up (((Category.assoc a b _).trans
      (congrArg (a ≫ ·) (comp_cellFace_of_dimLE n k h hS b))).trans (Category.assoc a b _).symm)

/-- The face `c_k → c_{k+1}`, as an element of the boundary of the `(k+1)`-cell. -/
def cellBoundaryFace (n k : ℕ) (h : k + 1 ≤ n) (b : Bool) :
    (cellBoundaryPresheaf.{u} n (k + 1) h).obj (op (cell n k (Nat.le_of_succ_le h))) :=
  ULift.up ⟨cellFace n k h b, Nat.succ_ne_zero k, cell n k _, 𝟙 _, cellFace n k h b,
    dimLE_cell n k _, Category.id_comp _⟩

/-- In every dimension, the values of a strict map from the boundary presheaf `∂c_{k+1}` at the
two faces are two `k`-morphisms whose classifying maps agree on the boundary `∂c_k`. -/
theorem cellBoundaryι_comp_cellClassifying_app_cellBoundaryFace
    (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n)
    (β : cellBoundaryPresheaf.{u} n (k + 1) h ⟶ C) :
    cellBoundaryι.{u} n k (Nat.le_of_succ_le h) ≫
        cellClassifying C k _ (β.app _ (cellBoundaryFace n k h false)) =
      cellBoundaryι.{u} n k (Nat.le_of_succ_le h) ≫
        cellClassifying C k _ (β.app _ (cellBoundaryFace n k h true)) := by
  ext T x
  have key : ∀ b : Bool, (cellBoundaryι.{u} n k (Nat.le_of_succ_le h) ≫
      cellClassifying C k _ (β.app _ (cellBoundaryFace n k h b))).app T x =
        β.app T ((cellBoundaryPresheaf.{u} n (k + 1) h).map
          ((cellBoundaryι.{u} n k (Nat.le_of_succ_le h)).app T x).down.op
            (cellBoundaryFace n k h b)) := fun b =>
    (ConcreteCategory.congr_hom (β.naturality
      ((cellBoundaryι.{u} n k (Nat.le_of_succ_le h)).app T x).down.op)
        (cellBoundaryFace n k h b)).symm
  refine (key false).trans (Eq.trans (congrArg (β.app T) ?_) (key true).symm)
  exact ULift.ext _ _ (Subtype.ext (congrArg ULift.down
    (ConcreteCategory.congr_hom (NatTrans.congr_app (cellBoundaryι_comp_cellFace.{u} n k h) T) x)))

/-- In every dimension, the values of a strict map from the boundary presheaf `∂c_{k+1}` at the
two faces have the same boundary in the space `C(∂c_k)`. -/
theorem restrict_app_cellBoundaryFace (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n)
    (β : cellBoundaryPresheaf.{u} n (k + 1) h ⟶ C) :
    (cellBoundarySpace.{u} n k (Nat.le_of_succ_le h)).restrict.app C
        (β.app _ (cellBoundaryFace n k h false)) =
      (cellBoundarySpace.{u} n k (Nat.le_of_succ_le h)).restrict.app C
        (β.app _ (cellBoundaryFace n k h true)) :=
  restrict_eq_of_cellBoundaryι_comp_eq C k _ _ _
    (cellBoundaryι_comp_cellClassifying_app_cellBoundaryFace C k h β)

/-- The boundary of a strict map from the boundary presheaf `∂c_{k+1}` to a presheaf of spaces
`C`, in every dimension: the point of the space `C(∂c_{k+1})` made of its values at the two
faces, joined by the constant path. -/
def boundaryPoint (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n)
    (β : cellBoundaryPresheaf.{u} n (k + 1) h ⟶ C) :
    (cellBoundarySpace.{u} n (k + 1) h).obj.obj C :=
  ⟨(ContinuousMap.const I ((cellBoundarySpace.{u} n k (Nat.le_of_succ_le h)).restrict.app C
      (β.app _ (cellBoundaryFace n k h false))),
    β.app _ (cellBoundaryFace n k h false), β.app _ (cellBoundaryFace n k h true)), rfl,
    restrict_app_cellBoundaryFace C k h β⟩

/-- Restriction to the boundary is precomposition with the boundary inclusion, in every
dimension: the boundary of the classifying map of a `(k+1)`-morphism, restricted along
`∂c_{k+1} → c_{k+1}`, is the boundary of the `(k+1)`-morphism in the space `C(∂c_{k+1})`. -/
theorem boundaryPoint_cellBoundaryι_comp (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n)
    (x : C.obj (op (cell n (k + 1) h))) :
    boundaryPoint C k h (cellBoundaryι.{u} n (k + 1) h ≫ cellClassifying C (k + 1) h x) =
      (cellBoundarySpace.{u} n (k + 1) h).restrict.app C x :=
  rfl

/-- The boundary of a strict map from the boundary presheaf is natural in the presheaf. -/
theorem boundaryPoint_comp {F G : (Theta n)ᵒᵖ ⥤ TopCat.{u}} (k : ℕ) (h : k + 1 ≤ n)
    (β : cellBoundaryPresheaf.{u} n (k + 1) h ⟶ F) (α : F ⟶ G) :
    boundaryPoint G k h (β ≫ α) =
      (cellBoundarySpace.{u} n (k + 1) h).obj.map α (boundaryPoint F k h β) :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun _ =>
    (ConcreteCategory.congr_hom ((cellBoundarySpace.{u} n k
      (Nat.le_of_succ_le h)).restrict.naturality α) _)) rfl)

/-- On the boundary of the `1`-cell the boundary of a strict map is its pair of ends. -/
theorem boundaryPoint_zero (C : (Theta (n + 1))ᵒᵖ ⥤ TopCat.{u}) (h : 0 + 1 ≤ n + 1)
    (β : cellBoundaryPresheaf.{u} (n + 1) (0 + 1) h ⟶ C) :
    boundaryPoint C 0 h β = boundaryEnds C h β :=
  rfl

/-- A morphism to the `(k+1)`-cell from an object of dimension at most `k` factors
through the source or through the target face: collapsing the top cell and including back along
one of the two faces does not change it. -/
theorem exists_comp_cellDegeneracy_comp_cellFace (n k : ℕ) (h : k + 1 ≤ n) {S : Theta n}
    (hS : dimLE n k S) (b : S ⟶ cell n (k + 1) h) :
    ∃ c : Bool, (b ≫ cellDegeneracy n k h) ≫ cellFace n k h c = b := by
  induction n generalizing k with
  | zero => exact absurd h (Nat.not_succ_le_zero _)
  | succ n ih =>
    cases k with
    | zero =>
      rcases S with ⟨⟨sb, sf⟩⟩
      change sb = op ⦋0⦌ at hS
      subst hS
      obtain rfl : sf = fun _ => (cell n 0 n.zero_le).unop :=
        funext fun i => (isEmpty_nonbase_zero.false i).elim
      rcases eq_cellFace_zero n h b with rfl | rfl
      · exact ⟨false, (congrArg (· ≫ cellFace (n + 1) 0 h false)
          (cellFace_comp_cellDegeneracy (n + 1) 0 h false)).trans (Category.id_comp _)⟩
      · exact ⟨true, (congrArg (· ≫ cellFace (n + 1) 0 h true)
          (cellFace_comp_cellDegeneracy (n + 1) 0 h true)).trans (Category.id_comp _)⟩
    | succ k =>
      by_cases hne : ∃ (i : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase)
          (j : (SimplexCategory.intervalModBoundary.obj S.unop.base).obj.Nonbase),
          (SimplexCategory.intervalModBoundary.map b.unop.base).hom.toFun i.1 = j.1
      · obtain ⟨i₀, j₀, h₀⟩ := hne
        obtain ⟨c, hc⟩ := ih k (Nat.le_of_succ_le_succ h) (hS j₀) (b.unop.fiber i₀ j₀ h₀).op
        have key : ∀ (i' : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase) hi',
            b.unop.fiber i' j₀ hi' = b.unop.fiber i₀ j₀ h₀ := fun i' hi' => by
          obtain rfl : i' = i₀ := subsingleton_nonbase_one.elim _ _
          rfl
        refine ⟨c, Quiver.Hom.unop_inj (Wreath.Hom.ext'
          ((Category.id_comp _).trans (Category.id_comp _)) fun i j hij hij' => ?_)⟩
        obtain rfl : i = i₀ := subsingleton_nonbase_one.elim _ _
        obtain rfl : j = j₀ := Subtype.ext (hij'.symm.trans h₀)
        refine (?_ : (cellFace n k (Nat.le_of_succ_le_succ h) c).unop ≫
          (cellDegeneracy n k (Nat.le_of_succ_le_succ h)).unop ≫ b.unop.fiber _ j _ = _)
        exact (congrArg (fun β => (cellFace n k (Nat.le_of_succ_le_succ h) c).unop ≫
          (cellDegeneracy n k (Nat.le_of_succ_le_succ h)).unop ≫ β) (key _ _)).trans
            (congrArg Quiver.Hom.unop hc)
      · exact ⟨false, Quiver.Hom.unop_inj (Wreath.Hom.ext'
          ((Category.id_comp _).trans (Category.id_comp _))
            fun i j _ hij' => absurd ⟨i, j, hij'⟩ hne)⟩

/-- The boundary of the `(k+1)`-cell is covered by its two faces, in every dimension: each of
its elements over an object `T` is the source or the target face, restricted along a morphism
from `T` to the `k`-cell. -/
theorem exists_eq_map_cellBoundaryFace (n k : ℕ) (h : k + 1 ≤ n) (T : (Theta n)ᵒᵖ)
    (e : (cellBoundaryPresheaf.{u} n (k + 1) h).obj T) :
    ∃ (c : Bool) (g : T.unop ⟶ cell n k (Nat.le_of_succ_le h)),
      e = (cellBoundaryPresheaf.{u} n (k + 1) h).map g.op (cellBoundaryFace n k h c) := by
  obtain ⟨⟨g, -, S, a, b, hS, rfl⟩⟩ :=
    (show ULift.{u} ((cellBoundary n (k + 1) h).toFunctor.obj T) from e)
  obtain ⟨c, hc⟩ := exists_comp_cellDegeneracy_comp_cellFace n k h hS b
  exact ⟨c, a ≫ b ≫ cellDegeneracy n k h, ULift.ext _ _ (Subtype.ext
    ((congrArg (a ≫ ·) hc.symm).trans (Category.assoc a _ _).symm))⟩

/-- In every dimension a strict map from the boundary presheaf `∂c_{k+1}` to a presheaf of
spaces is determined by its boundary in the space `C(∂c_{k+1})`, that is, by its values at the
two faces. -/
theorem boundaryPoint_injective (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n) :
    Function.Injective (boundaryPoint C k h) := by
  intro β β' hβ
  have e := congrArg (fun z : (cellBoundarySpace.{u} n (k + 1) h).obj.obj C => z.1.2) hβ
  ext T x
  obtain ⟨c, g, rfl⟩ := exists_eq_map_cellBoundaryFace n k h T x
  have h1 := ConcreteCategory.congr_hom (β.naturality g.op) (cellBoundaryFace n k h c)
  have h2 := ConcreteCategory.congr_hom (β'.naturality g.op) (cellBoundaryFace n k h c)
  refine h1.trans (Eq.trans ?_ h2.symm)
  cases c
  · exact congrArg (C.map g.op) (Prod.ext_iff.1 e).1
  · exact congrArg (C.map g.op) (Prod.ext_iff.1 e).2

/-- The `0`-cell has dimension at most `k` for every `k`. -/
theorem dimLE_cell_zero (n k : ℕ) : dimLE n k (cell n 0 (Nat.zero_le n)) :=
  match n, k with
  | 0, _ => trivial
  | _ + 1, 0 => rfl
  | _ + 1, _ + 1 => fun i => (isEmpty_nonbase_zero.false i).elim

/-- A morphism to the `k`-cell that has the same composite with the source and with the
target face lies in the boundary of the `k`-cell: `k` is positive and the morphism factors
through an object of dimension less than `k`. -/
theorem exists_dimLE_of_comp_cellFace_eq (n k : ℕ) (h : k + 1 ≤ n) {T : Theta n}
    (g : T ⟶ cell n k (Nat.le_of_succ_le h))
    (e : g ≫ cellFace n k h false = g ≫ cellFace n k h true) :
    k ≠ 0 ∧ ∃ (S : Theta n) (a : T ⟶ S) (b : S ⟶ cell n k (Nat.le_of_succ_le h)),
      dimLE n (k - 1) S ∧ a ≫ b = g := by
  induction n generalizing k with
  | zero => exact absurd h (Nat.not_succ_le_zero _)
  | succ n ih =>
    cases k with
    | zero =>
      exact absurd (show (0 : Fin 2) = 1 from congrArg
        (fun φ : T ⟶ cell (n + 1) (0 + 1) h => φ.unop.base.unop.toOrderHom 0) e) (by decide)
    | succ k =>
      refine ⟨Nat.succ_ne_zero k, ?_⟩
      by_cases hne : ∃ (i : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase)
          (j : (SimplexCategory.intervalModBoundary.obj T.unop.base).obj.Nonbase),
          (SimplexCategory.intervalModBoundary.map g.unop.base).hom.toFun i.1 = j.1
      · obtain ⟨i₀, j₀, h₀⟩ := hne
        have key : ∀ (i' : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase) hi',
            g.unop.fiber i' j₀ hi' = g.unop.fiber i₀ j₀ h₀ := fun i' hi' => by
          obtain rfl : i' = i₀ := subsingleton_nonbase_one.elim _ _
          rfl
        have hi : (SimplexCategory.intervalModBoundary.map (𝟙 (op ⦋1⦌) ≫ g.unop.base)).hom.toFun
            i₀.1 = j₀.1 :=
          (congrArg (fun β => (SimplexCategory.intervalModBoundary.map β).hom.toFun i₀.1)
            (Category.id_comp g.unop.base)).trans h₀
        have E := congrFun (congrFun (congrFun
          (eq_of_heq (Wreath.Hom.mk.inj (congrArg Quiver.Hom.unop e)).2) i₀) j₀) hi
        have e' : (cellFace n k (Nat.le_of_succ_le_succ h) false).unop ≫ g.unop.fiber i₀ j₀ h₀ =
            (cellFace n k (Nat.le_of_succ_le_succ h) true).unop ≫ g.unop.fiber i₀ j₀ h₀ :=
          (congrArg ((cellFace n k (Nat.le_of_succ_le_succ h) false).unop ≫ ·) (key _ _)).symm.trans
            (E.trans (congrArg ((cellFace n k (Nat.le_of_succ_le_succ h) true).unop ≫ ·)
              (key _ _)))
        obtain ⟨hk, S₀, a₀, b₀, hS₀, hab⟩ := ih k (Nat.le_of_succ_le_succ h)
          (g.unop.fiber i₀ j₀ h₀).op (congrArg Quiver.Hom.op e')
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        refine ⟨(suspend n).obj S₀, Quiver.Hom.op (⟨g.unop.base, fun i j hij => a₀.unop ≫
          eqToHom (congrArg T.unop.fiber (Subtype.ext (h₀.symm.trans ((congrArg
            (fun i' : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase =>
              (SimplexCategory.intervalModBoundary.map g.unop.base).hom.toFun i'.1)
            (subsingleton_nonbase_one.elim i₀ i)).trans hij))))⟩ :
            Wreath.Hom ((suspend n).obj S₀).unop T.unop),
          (suspend n).map b₀, fun _ => hS₀, Quiver.Hom.unop_inj (Wreath.Hom.ext'
            (Category.id_comp _) fun i j hij hij' => ?_)⟩
        obtain rfl : i = i₀ := subsingleton_nonbase_one.elim _ _
        obtain rfl : j = j₀ := Subtype.ext (hij'.symm.trans h₀)
        exact (congrArg (b₀.unop ≫ ·) ((congrArg (a₀.unop ≫ ·) (eqToHom_refl _ _)).trans
          (Category.comp_id _))).trans (congrArg Quiver.Hom.unop hab)
      · have two : ∀ a b y : Fin 2, a ≠ b → y = a ∨ y = b := by decide
        have hc : ∀ x, g.unop.base.unop.toOrderHom x = g.unop.base.unop.toOrderHom 0 := by
          intro x
          by_contra hx
          have hs : Function.Surjective (g.unop.base.unop ≫ 𝟙 ⦋1⦌).toOrderHom := fun y => by
            rcases two _ _ y hx with rfl | rfl
            exacts [⟨x, rfl⟩, ⟨0, rfl⟩]
          exact hne ⟨⟨some ⟨𝟙 ⦋1⦌, Function.surjective_id⟩, fun h => nomatch h⟩,
            ⟨some ⟨_, hs⟩, fun h => nomatch h⟩, dif_pos hs⟩
        exact ⟨cell (n + 1) 0 (Nat.zero_le _), toCellZero (n + 1) T,
          cellVertex n k (Nat.le_of_succ_le h) (g.unop.base.unop.toOrderHom 0),
          dimLE_cell_zero (n + 1) _,
          Quiver.Hom.unop_inj (Wreath.Hom.ext' (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ (funext fun x => (hc x).symm))))
              fun i j _ hij' => absurd ⟨i, j, hij'⟩ hne)⟩

/-- The boundary of the `k`-cell is the part of the `k`-cell on which its two faces
`c_k → c_{k+1}` agree, in every dimension. -/
theorem mem_cellBoundary_iff (n k : ℕ) (h : k + 1 ≤ n) {T : Theta n}
    (g : T ⟶ cell n k (Nat.le_of_succ_le h)) :
    g ∈ (cellBoundary n k (Nat.le_of_succ_le h)).obj (op T) ↔
      g ≫ cellFace n k h false = g ≫ cellFace n k h true := by
  refine ⟨fun hg => ?_, exists_dimLE_of_comp_cellFace_eq n k h g⟩
  cases k with
  | zero => exact absurd rfl hg.1
  | succ k =>
    obtain ⟨-, S, a, b, hS, rfl⟩ := hg
    exact ((Category.assoc a b _).trans
      (congrArg (a ≫ ·) (comp_cellFace_of_dimLE n k h hS b))).trans (Category.assoc a b _).symm

/-- The value on a morphism `g` to the `(k+1)`-cell of the map glued from two
`k`-morphisms `x` and `y`: the restriction of `x` along the collapse of `g` if `g` is a
restriction of the source face, and that of `y` otherwise. -/
noncomputable def glueValue (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n)
    (x y : C.obj (op (cell n k (Nat.le_of_succ_le h)))) {T : Theta n}
    (g : T ⟶ cell n (k + 1) h) : C.obj (op T) :=
  @ite _ ((g ≫ cellDegeneracy n k h) ≫ cellFace n k h false = g) (Classical.propDecidable _)
    (C.map (g ≫ cellDegeneracy n k h).op x) (C.map (g ≫ cellDegeneracy n k h).op y)

/-- The glued values are compatible with restriction, for two `k`-morphisms whose
classifying maps agree on the boundary of the `k`-cell. -/
theorem glueValue_comp (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n)
    (x y : C.obj (op (cell n k (Nat.le_of_succ_le h))))
    (e : cellBoundaryι.{u} n k (Nat.le_of_succ_le h) ≫ cellClassifying C k _ x =
      cellBoundaryι.{u} n k (Nat.le_of_succ_le h) ≫ cellClassifying C k _ y)
    {S T : Theta n} (f : T ⟶ S) (g : S ⟶ cell n (k + 1) h)
    (hg : g ∈ (cellBoundary n (k + 1) h).obj (op S)) :
    glueValue C k h x y (f ≫ g) = C.map f.op (glueValue C k h x y g) := by
  have hmap : ∀ w : C.obj (op (cell n k (Nat.le_of_succ_le h))),
      C.map ((f ≫ g) ≫ cellDegeneracy n k h).op w =
        C.map f.op (C.map (g ≫ cellDegeneracy n k h).op w) := fun w => by
    rw [Category.assoc, op_comp, C.map_comp]
    rfl
  by_cases hP : (g ≫ cellDegeneracy n k h) ≫ cellFace n k h false = g
  · have hP' : ((f ≫ g) ≫ cellDegeneracy n k h) ≫ cellFace n k h false = f ≫ g := by
      rw [Category.assoc, Category.assoc, ← Category.assoc g, hP]
    exact (if_pos hP').trans ((hmap x).trans (congrArg (C.map f.op) (if_pos hP).symm))
  · have hQ : (g ≫ cellDegeneracy n k h) ≫ cellFace n k h true = g := by
      obtain ⟨-, S', a, b, hS', rfl⟩ := hg
      obtain ⟨c, hc⟩ := exists_comp_cellDegeneracy_comp_cellFace n k h hS' b
      have hc' : ((a ≫ b) ≫ cellDegeneracy n k h) ≫ cellFace n k h c = a ≫ b := by
        rw [Category.assoc, Category.assoc, ← Category.assoc b, hc]
      cases c
      · exact absurd hc' hP
      · exact hc'
    by_cases hP' : ((f ≫ g) ≫ cellDegeneracy n k h) ≫ cellFace n k h false = f ≫ g
    · have hmem : (f ≫ g) ≫ cellDegeneracy n k h ∈
          (cellBoundary n k (Nat.le_of_succ_le h)).obj (op T) :=
        (mem_cellBoundary_iff n k h _).2 (hP'.trans (by
          rw [Category.assoc, Category.assoc, ← Category.assoc g, hQ]))
      have e' := congrArg (fun φ : cellBoundaryPresheaf.{u} n k (Nat.le_of_succ_le h) ⟶ C =>
        φ.app (op T) (ULift.up ⟨(f ≫ g) ≫ cellDegeneracy n k h, hmem⟩)) e
      exact (if_pos hP').trans (e'.trans ((hmap y).trans
        (congrArg (C.map f.op) (if_neg hP).symm)))
    · exact (if_neg hP').trans ((hmap y).trans (congrArg (C.map f.op) (if_neg hP).symm))

/-- The strict map from the boundary presheaf `∂c_{k+1}` glued from two `k`-morphisms `x`, `y`
of `C` whose classifying maps agree on the boundary `∂c_k`: the restrictions of the source face
go to the restrictions of `x`, those of the target face to the restrictions of `y`. -/
noncomputable def boundaryGlue (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n)
    (x y : C.obj (op (cell n k (Nat.le_of_succ_le h))))
    (e : cellBoundaryι.{u} n k (Nat.le_of_succ_le h) ≫ cellClassifying C k _ x =
      cellBoundaryι.{u} n k (Nat.le_of_succ_le h) ≫ cellClassifying C k _ y) :
    cellBoundaryPresheaf.{u} n (k + 1) h ⟶ C where
  app T := ofDiscrete (X := ULift.{u} ((cellBoundary n (k + 1) h).toFunctor.obj T)) (C.obj T)
    fun z => glueValue C k h x y z.down.1
  naturality S T f := by
    ext z
    exact glueValue_comp C k h x y e f.unop _
      (show ULift.{u} ((cellBoundary n (k + 1) h).toFunctor.obj S) from z).down.2

/-- The glued map has the two given `k`-morphisms as its values at the two faces. -/
theorem boundaryGlue_app_cellBoundaryFace (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n)
    (x y : C.obj (op (cell n k (Nat.le_of_succ_le h))))
    (e : cellBoundaryι.{u} n k (Nat.le_of_succ_le h) ≫ cellClassifying C k _ x =
      cellBoundaryι.{u} n k (Nat.le_of_succ_le h) ≫ cellClassifying C k _ y) :
    (boundaryGlue C k h x y e).app _ (cellBoundaryFace n k h false) = x ∧
      (boundaryGlue C k h x y e).app _ (cellBoundaryFace n k h true) = y := by
  have hid : ∀ (c : Bool) (w : C.obj (op (cell n k (Nat.le_of_succ_le h)))),
      C.map (cellFace n k h c ≫ cellDegeneracy n k h).op w = w := fun c w => by
    rw [cellFace_comp_cellDegeneracy, op_id, C.map_id]
    rfl
  have hf : ∀ c : Bool, (cellFace n k h c ≫ cellDegeneracy n k h) ≫ cellFace n k h false =
      cellFace n k h false := fun c => by
    rw [cellFace_comp_cellDegeneracy, Category.id_comp]
  exact ⟨(if_pos (hf false)).trans (hid false x),
    (if_neg fun e' => cellFace_false_ne_true n k h ((hf true).symm.trans e')).trans (hid true y)⟩

/-- Square (1) of Ayala–Francis is a pushout of presheaves in every dimension, the boundary of
the `(k+1)`-cell being two `k`-cells glued along the boundary of the `k`-cell: two
`k`-morphisms `x`, `y` of a presheaf of spaces `C` are the values at the two faces of exactly
one strict map from the boundary presheaf `∂c_{k+1}` if their classifying maps agree on `∂c_k`,
and of none otherwise. -/
theorem existsUnique_app_cellBoundaryFace_iff (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ)
    (h : k + 1 ≤ n) (x y : C.obj (op (cell n k (Nat.le_of_succ_le h)))) :
    (∃! β : cellBoundaryPresheaf.{u} n (k + 1) h ⟶ C,
        β.app _ (cellBoundaryFace n k h false) = x ∧ β.app _ (cellBoundaryFace n k h true) = y) ↔
      cellBoundaryι.{u} n k (Nat.le_of_succ_le h) ≫ cellClassifying C k _ x =
        cellBoundaryι.{u} n k (Nat.le_of_succ_le h) ≫ cellClassifying C k _ y := by
  constructor
  · rintro ⟨β, ⟨rfl, rfl⟩, -⟩
    exact cellBoundaryι_comp_cellClassifying_app_cellBoundaryFace C k h β
  · intro e
    refine ⟨boundaryGlue C k h x y e, boundaryGlue_app_cellBoundaryFace C k h x y e,
      fun β hβ => boundaryPoint_injective C k h (Subtype.ext ?_)⟩
    obtain ⟨h1, h2⟩ := boundaryGlue_app_cellBoundaryFace C k h x y e
    exact Prod.ext (congrArg (fun w => ContinuousMap.const I
      ((cellBoundarySpace.{u} n k (Nat.le_of_succ_le h)).restrict.app C w)) (hβ.1.trans h1.symm))
        (Prod.ext (hβ.1.trans h1.symm) (hβ.2.trans h2.symm))

/-- The strict maps from the boundary presheaf `∂c_{k+1}` are, in every dimension, the points of
the space `C(∂c_{k+1})` whose path is constant and whose two `k`-morphisms have classifying maps
that agree on `∂c_k`. -/
theorem mem_range_boundaryPoint_iff (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n)
    (z : (cellBoundarySpace.{u} n (k + 1) h).obj.obj C) :
    z ∈ Set.range (boundaryPoint C k h) ↔
      z.1.1 = ContinuousMap.const I
          ((cellBoundarySpace.{u} n k (Nat.le_of_succ_le h)).restrict.app C z.1.2.1) ∧
        cellBoundaryι.{u} n k (Nat.le_of_succ_le h) ≫ cellClassifying C k _ z.1.2.1 =
          cellBoundaryι.{u} n k (Nat.le_of_succ_le h) ≫ cellClassifying C k _ z.1.2.2 := by
  constructor
  · rintro ⟨β, rfl⟩
    exact ⟨rfl, cellBoundaryι_comp_cellClassifying_app_cellBoundaryFace C k h β⟩
  · rintro ⟨hz, e⟩
    obtain ⟨h1, h2⟩ := boundaryGlue_app_cellBoundaryFace C k h z.1.2.1 z.1.2.2 e
    exact ⟨boundaryGlue C k h z.1.2.1 z.1.2.2 e, Subtype.ext (Prod.ext
      ((congrArg (fun w => ContinuousMap.const I
        ((cellBoundarySpace.{u} n k (Nat.le_of_succ_le h)).restrict.app C w)) h1).trans hz.symm)
      (Prod.ext h1 h2))⟩

/-- For a presheaf of discrete spaces, every path in the space `C(∂c_k)` of boundaries
of `k`-cells is constant. -/
theorem cellBoundarySpace_path_const (C : (Theta n)ᵒᵖ ⥤ TopCat.{u})
    [∀ T, DiscreteTopology (C.obj T)] (k : ℕ) (h : k ≤ n)
    (γ : C(I, (cellBoundarySpace.{u} n k h).obj.obj C)) (t : I) : γ t = γ 0 := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have hx : (γ t).1.2 = (γ 0).1.2 :=
      path_const (D := C.obj (op (cell n k (Nat.le_of_succ_le h))) ×
        C.obj (op (cell n k (Nat.le_of_succ_le h))))
        ⟨fun s => (γ s).1.2, continuous_snd.comp (continuous_subtype_val.comp γ.continuous)⟩ t
    refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_) hx)
    exact ((ih _ (γ t).1.1 s).trans (γ t).2.1).trans
      ((congrArg (fun w => (cellBoundarySpace.{u} n k (Nat.le_of_succ_le h)).restrict.app C w)
        (Prod.ext_iff.1 hx).1).trans ((ih _ (γ 0).1.1 s).trans (γ 0).2.1).symm)

/-- For a presheaf of discrete spaces, the points of the space `C(∂c_{k+1})` are the strict maps
from the boundary presheaf `∂c_{k+1}`, in every dimension. -/
theorem boundaryPoint_bijective (C : (Theta n)ᵒᵖ ⥤ TopCat.{u})
    [∀ T, DiscreteTopology (C.obj T)] (k : ℕ) (h : k + 1 ≤ n) :
    Function.Bijective (boundaryPoint C k h) := by
  refine ⟨boundaryPoint_injective C k h, fun z =>
    (mem_range_boundaryPoint_iff C k h z).2 ⟨ContinuousMap.ext fun s =>
      (cellBoundarySpace_path_const C k _ z.1.1 s).trans z.2.1, ?_⟩⟩
  have hr : (cellBoundarySpace.{u} n k (Nat.le_of_succ_le h)).restrict.app C z.1.2.1 =
      (cellBoundarySpace.{u} n k (Nat.le_of_succ_le h)).restrict.app C z.1.2.2 :=
    z.2.1.symm.trans ((cellBoundarySpace_path_const C k _ z.1.1 1).symm.trans z.2.2)
  cases k with
  | zero => exact (boundaryZero_bijective C).1 rfl
  | succ k => exact boundaryPoint_injective C k _ hr

/-- For presheaves of discrete spaces, the connectivity condition of a flagged category on
cells of every positive dimension is the lifting property of the source against the boundary
inclusion `∂c_{k+1} → c_{k+1}`: the comparison map of `α : F → G` on `(k+1)`-cells is surjective
on path components if and only if every square of strict maps from `∂c_{k+1} → c_{k+1}` to `α`
has a diagonal `c_{k+1} → F` that restricts to the given map on the boundary and is carried by
`α` to the given `(k+1)`-morphism. -/
theorem isPiZeroSurjective_cellLiftComparison_succ_iff_lift
    {F G : (Theta n)ᵒᵖ ⥤ TopCat.{u}} [∀ T, DiscreteTopology (F.obj T)]
    [∀ T, DiscreteTopology (G.obj T)] (α : F ⟶ G) (k : ℕ) (h : k + 1 ≤ n) :
    IsPiZeroSurjective (TopCat.ofHom (cellLiftComparison α (k + 1) h)) ↔
      ∀ (β : cellBoundaryPresheaf.{u} n (k + 1) h ⟶ F) (g : cellPresheaf.{u} n (k + 1) h ⟶ G),
        β ≫ α = cellBoundaryι n (k + 1) h ≫ g →
          ∃ l : cellPresheaf.{u} n (k + 1) h ⟶ F,
            cellBoundaryι n (k + 1) h ≫ l = β ∧ l ≫ α = g := by
  constructor
  · intro hs β g sq
    have hg : cellClassifying G (k + 1) h (g.app _ (cellPoint (k + 1) h)) = g :=
      (cellPresheafHomEquiv G (k + 1) h).left_inv g
    have hb : (cellBoundarySpace.{u} n (k + 1) h).obj.map α (boundaryPoint F k h β) =
        (cellBoundarySpace.{u} n (k + 1) h).restrict.app G (g.app _ (cellPoint (k + 1) h)) := by
      rw [← boundaryPoint_comp, sq, ← boundaryPoint_cellBoundaryι_comp, hg]
    obtain ⟨x, hx⟩ := exists_apply_eq_of_isPiZeroSurjective hs
      (D := (F.obj (op (cell n k (Nat.le_of_succ_le h))) ×
        F.obj (op (cell n k (Nat.le_of_succ_le h)))) × G.obj (op (cell n (k + 1) h)))
      ⟨fun z => (z.1.2.1.1.2, z.1.2.2), Continuous.prodMk (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp
          continuous_subtype_val)))) (continuous_snd.comp (continuous_snd.comp
            continuous_subtype_val))⟩
      ⟨(ContinuousMap.const I ((cellBoundarySpace.{u} n (k + 1) h).obj.map α
        (boundaryPoint F k h β)), boundaryPoint F k h β, g.app _ (cellPoint (k + 1) h)), rfl, hb⟩
    have hx1 : boundaryPoint F k h (cellBoundaryι.{u} n (k + 1) h ≫ cellClassifying F (k + 1) h x) =
        boundaryPoint F k h β :=
      Subtype.ext (Prod.ext (congrArg (fun w => ContinuousMap.const I
        ((cellBoundarySpace.{u} n k (Nat.le_of_succ_le h)).restrict.app F w))
          (Prod.ext_iff.1 (Prod.ext_iff.1 hx).1).1) (Prod.ext_iff.1 hx).1)
    have hx2 : α.app _ x = g.app _ (cellPoint (k + 1) h) := (Prod.ext_iff.1 hx).2
    refine ⟨cellClassifying F (k + 1) h x, boundaryPoint_injective F k h hx1,
      (cellPresheafHomEquiv G (k + 1) h).injective ?_⟩
    exact (congrArg (α.app _) (cellClassifying_app_cellPoint F (k + 1) h x)).trans hx2
  · intro hl
    refine isPiZeroSurjective_of_surjective _ fun z => ?_
    obtain ⟨⟨γ, b, y⟩, h0, h1⟩ := z
    obtain ⟨β, rfl⟩ := (boundaryPoint_bijective F k h).2 b
    have hγ : ∀ t, γ t = γ 0 := cellBoundarySpace_path_const G (k + 1) h γ
    have sq : β ≫ α = cellBoundaryι n (k + 1) h ≫ cellClassifying G (k + 1) h y :=
      boundaryPoint_injective G k h ((boundaryPoint_comp k h β α).trans
        (h0.symm.trans ((hγ 1).symm.trans h1)))
    obtain ⟨l, hl1, hl2⟩ := hl β (cellClassifying G (k + 1) h y) sq
    have hl' : cellClassifying F (k + 1) h (l.app _ (cellPoint (k + 1) h)) = l :=
      (cellPresheafHomEquiv F (k + 1) h).left_inv l
    have hx1 : (cellBoundarySpace.{u} n (k + 1) h).restrict.app F
        (l.app _ (cellPoint (k + 1) h)) = boundaryPoint F k h β := by
      rw [← boundaryPoint_cellBoundaryι_comp, hl', hl1]
    have hx2 : α.app _ (l.app _ (cellPoint (k + 1) h)) = y :=
      (congrArg (fun φ : cellPresheaf.{u} n (k + 1) h ⟶ G =>
        φ.app _ (cellPoint (k + 1) h)) hl2).trans (cellClassifying_app_cellPoint G (k + 1) h y)
    refine ⟨l.app _ (cellPoint (k + 1) h), Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_)
      (Prod.ext hx1 hx2))⟩
    exact ((congrArg ((cellBoundarySpace.{u} n (k + 1) h).obj.map α) hx1).trans
      h0.symm).trans (hγ t).symm

/-- For presheaves of discrete spaces, the connectivity condition of a flagged category on
`1`-cells is the lifting property of the source against the boundary inclusion `∂c_1 → c_1`:
the comparison map of `α : F → G` on `1`-cells is surjective on path components if and only if
every square of strict maps from `∂c_1 → c_1` to `α` has a diagonal `c_1 → F` that restricts to
the given map on the boundary and is carried by `α` to the given `1`-morphism. -/
theorem isPiZeroSurjective_cellLiftComparison_one_iff_lift
    {F G : (Theta (n + 1))ᵒᵖ ⥤ TopCat.{u}} [∀ T, DiscreteTopology (F.obj T)]
    [∀ T, DiscreteTopology (G.obj T)] (α : F ⟶ G) (h : 0 + 1 ≤ n + 1) :
    IsPiZeroSurjective (TopCat.ofHom (cellLiftComparison α (0 + 1) h)) ↔
      ∀ (β : cellBoundaryPresheaf.{u} (n + 1) (0 + 1) h ⟶ F)
        (g : cellPresheaf.{u} (n + 1) (0 + 1) h ⟶ G),
        β ≫ α = cellBoundaryι (n + 1) (0 + 1) h ≫ g →
          ∃ l : cellPresheaf.{u} (n + 1) (0 + 1) h ⟶ F,
            cellBoundaryι (n + 1) (0 + 1) h ≫ l = β ∧ l ≫ α = g :=
  isPiZeroSurjective_cellLiftComparison_succ_iff_lift α 0 h

/-- For presheaves of discrete spaces, the connectivity condition on `0`-cells is the lifting
property against `∂c_0 → c_0`, the inclusion of the empty presheaf: every object of the target
is the image of an object of the source. -/
theorem isPiZeroSurjective_cellLiftComparison_zero_iff_lift
    {F G : (Theta n)ᵒᵖ ⥤ TopCat.{u}} [∀ T, DiscreteTopology (G.obj T)] (α : F ⟶ G) :
    IsPiZeroSurjective (TopCat.ofHom (cellLiftComparison α 0 (Nat.zero_le n))) ↔
      ∀ (β : cellBoundaryPresheaf.{u} n 0 (Nat.zero_le n) ⟶ F)
        (g : cellPresheaf.{u} n 0 (Nat.zero_le n) ⟶ G),
        β ≫ α = cellBoundaryι n 0 (Nat.zero_le n) ≫ g →
          ∃ l : cellPresheaf.{u} n 0 (Nat.zero_le n) ⟶ F,
            cellBoundaryι n 0 (Nat.zero_le n) ≫ l = β ∧ l ≫ α = g := by
  rw [isPiZeroSurjective_cellLiftComparison_zero_iff]
  constructor
  · intro hs β g _
    obtain ⟨x, hx⟩ := exists_apply_eq_of_isPiZeroSurjective hs
      (ContinuousMap.id (G.obj (op (cell n 0 (Nat.zero_le n)))))
      (g.app _ (cellPoint 0 (Nat.zero_le n)))
    refine ⟨cellClassifying F 0 (Nat.zero_le n) x, (boundaryZero_bijective F).1 rfl,
      (cellPresheafHomEquiv G 0 (Nat.zero_le n)).injective ?_⟩
    exact (congrArg (α.app _) (cellClassifying_app_cellPoint F 0 (Nat.zero_le n) x)).trans hx
  · intro hl
    refine isPiZeroSurjective_of_surjective _ fun y => ?_
    obtain ⟨l, -, hl2⟩ := hl (boundaryZeroHom F) (cellClassifying G 0 (Nat.zero_le n) y)
      ((boundaryZero_bijective G).1 rfl)
    exact ⟨l.app _ (cellPoint 0 (Nat.zero_le n)),
      (congrArg (fun φ : cellPresheaf.{u} n 0 (Nat.zero_le n) ⟶ G =>
        φ.app _ (cellPoint 0 (Nat.zero_le n))) hl2).trans
          (cellClassifying_app_cellPoint G 0 (Nat.zero_le n) y)⟩

/-! ### Flagged `(∞,n)`-categories -/

/-- Every space, as the constant sequence at the constant presheaf, is a flagged
`(∞,n)`-category: its cells of all dimensions are its points, and the identity is connective. -/
theorem isFlagged_const (X : TopCat.{u})
    (hX : IsUnivalentSegalSheaf ((Functor.const (Theta n)ᵒᵖ).obj X)) :
    IsFlagged ((Functor.const (Fin (n + 1))).obj
      (⟨(Functor.const (Theta n)ᵒᵖ).obj X, hX⟩ : UnivalentSegalSheaf.{u} n)) :=
  ⟨fun _ _ _ _ => weq_of_isIso (TopCat.toDeltaGenerated.map (𝟙 X)),
    fun i _ _ _ _ => isPiZeroSurjective_cellLiftComparison_id _ i _⟩

/-- A flagged `(∞,1)`-category of spaces: for a map `f : X → Y` of spaces, the sequence of
constant presheaves `X → Y` is flagged if and only if `f` is surjective on path components. -/
theorem isFlagged_mk₁_const_iff {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hX : IsUnivalentSegalSheaf ((Functor.const (Theta 1)ᵒᵖ).obj X))
    (hY : IsUnivalentSegalSheaf ((Functor.const (Theta 1)ᵒᵖ).obj Y)) :
    IsFlagged (n := 1) (ComposableArrows.mk₁
      (X₀ := (⟨(Functor.const (Theta 1)ᵒᵖ).obj X, hX⟩ : UnivalentSegalSheaf.{u} 1))
      (X₁ := ⟨(Functor.const (Theta 1)ᵒᵖ).obj Y, hY⟩)
      (ObjectProperty.homMk ((Functor.const (Theta 1)ᵒᵖ).map f))) ↔ IsPiZeroSurjective f := by
  constructor
  · intro h
    exact (isPiZeroSurjective_cellLiftComparison_zero_iff _).1
      (h.2 0 0 1 le_rfl (by decide))
  · intro hf
    refine ⟨fun k i h hk => ?_, fun i j k hij hjk => ?_⟩
    · fin_cases k
      · exact weq_of_isIso (TopCat.toDeltaGenerated.map (𝟙 X))
      · exact weq_of_isIso (TopCat.toDeltaGenerated.map (𝟙 Y))
    · fin_cases j <;> fin_cases k
      · exact isPiZeroSurjective_cellLiftComparison_id _ i _
      · obtain rfl : i = 0 := Nat.le_zero.1 hij
        exact (isPiZeroSurjective_cellLiftComparison_zero_iff _).2 hf
      · exact absurd hjk (by decide)
      · exact isPiZeroSurjective_cellLiftComparison_id _ i _

/-- Example: the map from the discrete space of the two truth values to a point is a flagged
`(∞,1)`-category, with two objects over the one object of the point. -/
theorem isFlagged_mk₁_const_bool_punit
    (hB : IsUnivalentSegalSheaf ((Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of Bool)))
    (hP : IsUnivalentSegalSheaf ((Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of PUnit))) :
    IsFlagged (n := 1) (ComposableArrows.mk₁
      (X₀ := (⟨(Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of Bool), hB⟩ : UnivalentSegalSheaf.{0} 1))
      (X₁ := ⟨(Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of PUnit), hP⟩)
      (ObjectProperty.homMk ((Functor.const (Theta 1)ᵒᵖ).map
        (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit))))) :=
  (isFlagged_mk₁_const_iff _ hB hP).2
    (isPiZeroSurjective_of_surjective _ fun _ => ⟨true, rfl⟩)

/-- Non-example: the inclusion of a point into the discrete space of the two truth values is
not a flagged `(∞,1)`-category: the object `false` is not reached. -/
theorem not_isFlagged_mk₁_const_punit_bool
    (hP : IsUnivalentSegalSheaf ((Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of PUnit)))
    (hB : IsUnivalentSegalSheaf ((Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of Bool))) :
    ¬ IsFlagged (n := 1) (ComposableArrows.mk₁
      (X₀ := (⟨(Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of PUnit), hP⟩ :
        UnivalentSegalSheaf.{0} 1))
      (X₁ := ⟨(Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of Bool), hB⟩)
      (ObjectProperty.homMk ((Functor.const (Theta 1)ᵒᵖ).map
        (TopCat.ofHom (ContinuousMap.const PUnit true))))) := fun h =>
  not_isPiZeroSurjective_const ((isFlagged_mk₁_const_iff _ hP hB).1 h)

/-- The inclusion of the one object into the nerve `Bℕ` of the monoid of natural numbers is a
flagged `(∞,1)`-category: the point is an `∞`-groupoid and the inclusion is onto the objects. -/
theorem isFlagged_mk₁_natNerve
    (hP : IsUnivalentSegalSheaf ((Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of PUnit)))
    (hN : IsUnivalentSegalSheaf natNerve)
    (f : (⟨(Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of PUnit), hP⟩ : UnivalentSegalSheaf.{0} 1) ⟶
      ⟨natNerve, hN⟩) :
    IsFlagged (n := 1) (ComposableArrows.mk₁ f) := by
  refine ⟨fun k i h hk => ?_, fun i j k hij hjk => ?_⟩
  · obtain rfl : i = 0 := by omega
    obtain rfl : k = 0 := Fin.ext (Nat.le_zero.1 hk)
    exact weq_of_isIso (TopCat.toDeltaGenerated.map (𝟙 (TopCat.of PUnit)))
  · fin_cases j <;> fin_cases k
    · exact isPiZeroSurjective_cellLiftComparison_id _ i _
    · obtain rfl : i = 0 := Nat.le_zero.1 hij
      exact (isPiZeroSurjective_cellLiftComparison_zero_iff _).2
        (isPiZeroSurjective_of_surjective _ fun _ =>
          ⟨PUnit.unit, objects_subsingleton.elim _ _⟩)
    · exact absurd hjk (by decide)
    · exact isPiZeroSurjective_cellLiftComparison_id _ i _

/-- Non-example: the constant sequence at the nerve `Bℕ` is not a flagged `(∞,1)`-category:
its first term has to be an `∞`-groupoid, and `Bℕ` has one object and more than one
morphism. -/
theorem not_isFlagged_const_natNerve (hN : IsUnivalentSegalSheaf natNerve) :
    ¬ IsFlagged (n := 1) ((Functor.const (Fin (1 + 1))).obj
      (⟨natNerve, hN⟩ : UnivalentSegalSheaf.{0} 1)) := fun h => by
  have hb := bijective_of_weq (natNerve.map (cellDegeneracy 1 0 le_rfl).op)
    (h.1 0 0 le_rfl le_rfl)
  obtain ⟨a, ha⟩ := hb.2 (natEdge 0)
  obtain ⟨b, hb'⟩ := hb.2 (natEdge 1)
  have e : natEdge 0 = natEdge 1 :=
    ha.symm.trans ((congrArg _ (objects_subsingleton.elim a b)).trans hb')
  have e' := congrArg (fun d : NatSimplex (Fin 2) => d.1 0 1) e
  simp [natEdge] at e'

/-- Example with two steps: a set of two objects over a point, and the point again, is a flagged
`(∞,2)`-category. -/
theorem isFlagged_mk₂_const_bool_punit_punit
    (hB : IsUnivalentSegalSheaf ((Functor.const (Theta 2)ᵒᵖ).obj (TopCat.of Bool)))
    (hP : IsUnivalentSegalSheaf ((Functor.const (Theta 2)ᵒᵖ).obj (TopCat.of PUnit))) :
    IsFlagged (n := 2) (ComposableArrows.mk₂
      (X₀ := (⟨(Functor.const (Theta 2)ᵒᵖ).obj (TopCat.of Bool), hB⟩ : UnivalentSegalSheaf.{0} 2))
      (X₁ := ⟨(Functor.const (Theta 2)ᵒᵖ).obj (TopCat.of PUnit), hP⟩)
      (ObjectProperty.homMk ((Functor.const (Theta 2)ᵒᵖ).map
        (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit))))
      (𝟙 (⟨(Functor.const (Theta 2)ᵒᵖ).obj (TopCat.of PUnit), hP⟩ :
        UnivalentSegalSheaf.{0} 2))) := by
  refine ⟨fun k i h hk => ?_, fun i j k hij hjk => ?_⟩
  · fin_cases k
    · exact weq_of_isIso (TopCat.toDeltaGenerated.map (𝟙 (TopCat.of Bool)))
    · exact weq_of_isIso (TopCat.toDeltaGenerated.map (𝟙 (TopCat.of PUnit)))
    · exact weq_of_isIso (TopCat.toDeltaGenerated.map (𝟙 (TopCat.of PUnit)))
  · fin_cases j <;> fin_cases k
    · exact isPiZeroSurjective_cellLiftComparison_id _ i _
    · obtain rfl : i = 0 := Nat.le_zero.1 hij
      exact (isPiZeroSurjective_cellLiftComparison_zero_iff _).2
        (isPiZeroSurjective_of_surjective _ fun _ => ⟨true, rfl⟩)
    · obtain rfl : i = 0 := Nat.le_zero.1 hij
      exact (isPiZeroSurjective_cellLiftComparison_zero_iff _).2
        (isPiZeroSurjective_of_surjective _ fun _ => ⟨true, rfl⟩)
    · exact absurd hjk (by decide)
    · exact isPiZeroSurjective_cellLiftComparison_id _ i _
    · exact isPiZeroSurjective_cellLiftComparison_id _ i _
    · exact absurd hjk (by decide)
    · exact absurd hjk (by decide)
    · exact isPiZeroSurjective_cellLiftComparison_id _ i _

/-- Non-example with two steps: the set of two objects, twice, over a point is not a flagged
`(∞,2)`-category, although each of its maps is onto the objects. The second map has to be full
on `1`-morphisms with given ends: the pair of the objects `false` and `true`, over the one
`1`-morphism of the point, is the boundary of no `1`-morphism of the set. -/
theorem not_isFlagged_mk₂_const_bool_bool_punit
    (hB : IsUnivalentSegalSheaf ((Functor.const (Theta 2)ᵒᵖ).obj (TopCat.of Bool)))
    (hP : IsUnivalentSegalSheaf ((Functor.const (Theta 2)ᵒᵖ).obj (TopCat.of PUnit))) :
    ¬ IsFlagged (n := 2) (ComposableArrows.mk₂
      (𝟙 (⟨(Functor.const (Theta 2)ᵒᵖ).obj (TopCat.of Bool), hB⟩ : UnivalentSegalSheaf.{0} 2))
      (ObjectProperty.homMk
        (Y := (⟨(Functor.const (Theta 2)ᵒᵖ).obj (TopCat.of PUnit), hP⟩ :
          UnivalentSegalSheaf.{0} 2))
        ((Functor.const (Theta 2)ᵒᵖ).map
          (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit))))) := fun h =>
  not_isPiZeroSurjective_cellLiftComparison_one_const_bool (n := 2) (by decide)
    (h.2 1 1 2 le_rfl (by decide))

/-- Non-example with two steps whose last term is not discrete: the set of two objects, twice,
over the unit interval, with `false` over `0` and `true` over `1`, is not a flagged
`(∞,2)`-category, no more than over a point. The objects `false` and `true` are the ends of a
`1`-morphism of the interval up to a path of pairs of points, and of no `1`-morphism of the set;
a strict pullback in place of the homotopy pullback would not see this. -/
theorem not_isFlagged_mk₂_const_bool_bool_unitInterval
    (hB : IsUnivalentSegalSheaf ((Functor.const (Theta 2)ᵒᵖ).obj (TopCat.of Bool)))
    (hI : IsUnivalentSegalSheaf ((Functor.const (Theta 2)ᵒᵖ).obj (TopCat.of unitInterval))) :
    ¬ IsFlagged (n := 2) (ComposableArrows.mk₂
      (𝟙 (⟨(Functor.const (Theta 2)ᵒᵖ).obj (TopCat.of Bool), hB⟩ : UnivalentSegalSheaf.{0} 2))
      (ObjectProperty.homMk
        (Y := (⟨(Functor.const (Theta 2)ᵒᵖ).obj (TopCat.of unitInterval), hI⟩ :
          UnivalentSegalSheaf.{0} 2))
        ((Functor.const (Theta 2)ᵒᵖ).map (TopCat.ofHom
          (⟨fun b => cond b 1 0, continuous_of_discreteTopology⟩ : C(Bool, unitInterval)))))) :=
  fun h => not_isPiZeroSurjective_cellLiftComparison_one_const_bool_unitInterval (n := 2)
    (by decide) (h.2 1 1 2 le_rfl (by decide))

/-- The flagged `(∞,n)`-categories of sets are those of the source, for every `n`: a sequence
`C_0 → ⋯ → C_n` of univalent Segal sheaves of discrete spaces on `Θ_n` is flagged if and only if
the `(i+1)`-morphisms of `C_k` are the identities of its `i`-morphisms for `k ≤ i` and, for
`i ≤ j ≤ k`, every square of strict maps from the boundary inclusion `∂c_i → c_i` to `C_j → C_k`
has a diagonal `c_i → C_j` making both triangles commute. -/
theorem isFlagged_iff_lift (C : Fin (n + 1) ⥤ UnivalentSegalSheaf.{u} n)
    [∀ k T, DiscreteTopology ((C.obj k).obj.obj T)] :
    IsFlagged C ↔
      (∀ (k : Fin (n + 1)) (i : ℕ) (h : i + 1 ≤ n), k.val ≤ i →
        Function.Bijective ((C.obj k).obj.map (cellDegeneracy n i h).op)) ∧
      ∀ (i : ℕ) (j k : Fin (n + 1)) (hij : i ≤ j.val) (hjk : j ≤ k)
        (β : cellBoundaryPresheaf.{u} n i (hij.trans (Nat.le_of_lt_succ j.isLt)) ⟶ (C.obj j).obj)
        (g : cellPresheaf.{u} n i (hij.trans (Nat.le_of_lt_succ j.isLt)) ⟶ (C.obj k).obj),
        β ≫ (C.map (homOfLE hjk)).hom =
            cellBoundaryι n i (hij.trans (Nat.le_of_lt_succ j.isLt)) ≫ g →
          ∃ l : cellPresheaf.{u} n i (hij.trans (Nat.le_of_lt_succ j.isLt)) ⟶ (C.obj j).obj,
            cellBoundaryι n i (hij.trans (Nat.le_of_lt_succ j.isLt)) ≫ l = β ∧
              l ≫ (C.map (homOfLE hjk)).hom = g := by
  have key : ∀ (i : ℕ) (j k : Fin (n + 1)) (hij : i ≤ j.val) (hjk : j ≤ k),
      IsPiZeroSurjective (TopCat.ofHom (cellLiftComparison (C.map (homOfLE hjk)).hom i
        (hij.trans (Nat.le_of_lt_succ j.isLt)))) ↔
      ∀ (β : cellBoundaryPresheaf.{u} n i (hij.trans (Nat.le_of_lt_succ j.isLt)) ⟶ (C.obj j).obj)
        (g : cellPresheaf.{u} n i (hij.trans (Nat.le_of_lt_succ j.isLt)) ⟶ (C.obj k).obj),
        β ≫ (C.map (homOfLE hjk)).hom =
            cellBoundaryι n i (hij.trans (Nat.le_of_lt_succ j.isLt)) ≫ g →
          ∃ l : cellPresheaf.{u} n i (hij.trans (Nat.le_of_lt_succ j.isLt)) ⟶ (C.obj j).obj,
            cellBoundaryι n i (hij.trans (Nat.le_of_lt_succ j.isLt)) ≫ l = β ∧
              l ≫ (C.map (homOfLE hjk)).hom = g := by
    intro i j k hij hjk
    cases i with
    | zero => exact isPiZeroSurjective_cellLiftComparison_zero_iff_lift _
    | succ i => exact isPiZeroSurjective_cellLiftComparison_succ_iff_lift _ i _
  exact ⟨fun hC => ⟨fun k i h hk => bijective_of_weq _ (hC.1 k i h hk), fun i j k hij hjk =>
    (key i j k hij hjk).1 (hC.2 i j k hij hjk)⟩, fun hC => ⟨fun k i h hk =>
      weq_of_bijective _ (hC.1 k i h hk), fun i j k hij hjk =>
        (key i j k hij hjk).2 (hC.2 i j k hij hjk)⟩⟩

/-- The flagged `(∞,1)`-categories of sets are those of the source: a sequence `C_0 → C_1` of
univalent Segal sheaves of discrete spaces on `Θ_1` is flagged if and only if every
`1`-morphism of `C_0` is an identity and, for `i ≤ j ≤ k`, every square of strict maps from the
boundary inclusion `∂c_i → c_i` to `C_j → C_k` has a diagonal `c_i → C_j` making both triangles
commute. -/
theorem isFlagged_one_iff_lift (C : Fin (1 + 1) ⥤ UnivalentSegalSheaf.{u} 1)
    [∀ k T, DiscreteTopology ((C.obj k).obj.obj T)] :
    IsFlagged C ↔
      Function.Bijective ((C.obj 0).obj.map (cellDegeneracy 1 0 le_rfl).op) ∧
      ∀ (i : ℕ) (j k : Fin (1 + 1)) (hij : i ≤ j.val) (hjk : j ≤ k)
        (β : cellBoundaryPresheaf.{u} 1 i (hij.trans (Nat.le_of_lt_succ j.isLt)) ⟶ (C.obj j).obj)
        (g : cellPresheaf.{u} 1 i (hij.trans (Nat.le_of_lt_succ j.isLt)) ⟶ (C.obj k).obj),
        β ≫ (C.map (homOfLE hjk)).hom =
            cellBoundaryι 1 i (hij.trans (Nat.le_of_lt_succ j.isLt)) ≫ g →
          ∃ l : cellPresheaf.{u} 1 i (hij.trans (Nat.le_of_lt_succ j.isLt)) ⟶ (C.obj j).obj,
            cellBoundaryι 1 i (hij.trans (Nat.le_of_lt_succ j.isLt)) ≫ l = β ∧
              l ≫ (C.map (homOfLE hjk)).hom = g := by
  rw [isFlagged_iff_lift]
  refine and_congr ⟨fun hd => hd 0 0 le_rfl le_rfl, fun hd k i h hk => ?_⟩ Iff.rfl
  obtain rfl : i = 0 := by omega
  obtain rfl : k = 0 := Fin.ext (Nat.le_zero.1 hk)
  exact hd

/-! ### Levelwise weak homotopy equivalences -/

/-- Between presheaves of discrete spaces, the levelwise weak homotopy equivalences are the
maps that are bijective on every value. -/
theorem levelwiseWeakEquivalences_iff_bijective {F G : (Theta n)ᵒᵖ ⥤ TopCat.{u}}
    [∀ T, DiscreteTopology (F.obj T)] [∀ T, DiscreteTopology (G.obj T)] (α : F ⟶ G) :
    levelwiseWeakEquivalences.{u} n α ↔ ∀ T, Function.Bijective (α.app T) :=
  ⟨fun h T => bijective_of_weq _ (h T), fun h T => weq_of_bijective _ (h T)⟩

/-- The inclusion of a point into the discrete space of the two truth values, as a map of
constant presheaves, is not a levelwise weak homotopy equivalence. -/
theorem not_levelwiseWeakEquivalences_const_bool :
    ¬ levelwiseWeakEquivalences.{0} n ((Functor.const (Theta n)ᵒᵖ).map
      (TopCat.ofHom (ContinuousMap.const PUnit true) : TopCat.of PUnit ⟶ TopCat.of Bool)) :=
  fun h => by
    obtain ⟨x, hx⟩ := (bijective_of_weq (TopCat.ofHom (ContinuousMap.const PUnit true) :
      TopCat.of PUnit ⟶ TopCat.of Bool) (h (op (cell n 0 (Nat.zero_le n))))).2 false
    exact Bool.false_ne_true hx.symm

/-- The map from the discrete space of the two truth values onto a point, as a map of constant
presheaves, is not a levelwise weak homotopy equivalence: it is onto, and it joins two path
components. -/
theorem not_levelwiseWeakEquivalences_const_bool_punit :
    ¬ levelwiseWeakEquivalences.{0} n ((Functor.const (Theta n)ᵒᵖ).map
      (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit) : TopCat.of Bool ⟶ TopCat.of PUnit)) :=
  fun h => Bool.false_ne_true ((bijective_of_weq (TopCat.ofHom
    (ContinuousMap.const Bool PUnit.unit) : TopCat.of Bool ⟶ TopCat.of PUnit)
    (h (op (cell n 0 (Nat.zero_le n))))).1 rfl)

/-- A levelwise weak homotopy equivalence need not be bijective: the inclusion of the origin
into the line `ℝ¹`, as a map of constant presheaves, is one. -/
theorem levelwiseWeakEquivalences_const_zero :
    levelwiseWeakEquivalences.{0} n ((Functor.const (Theta n)ᵒᵖ).map
      (TopCat.ofHom (ContinuousMap.const PUnit (0 : Fin 1 → ℝ)) :
        TopCat.of PUnit ⟶ TopCat.of (Fin 1 → ℝ))) := fun _ =>
  DeloopingFurtherChecks.weq_of_deformationRetract (ContinuousMap.const PUnit (0 : Fin 1 → ℝ))
    (ContinuousMap.const _ PUnit.unit) (fun _ => rfl)
    ⟨fun q => (1 - (q.1 : ℝ)) • q.2, by fun_prop⟩ (fun b => by simp) (fun b => by simp)
    (fun t a => by simp)

/-- Bijectivity on path components is not enough: the map from the circle to a point, as a map
of constant presheaves, is not a levelwise weak homotopy equivalence, although the circle is
path connected, since the fundamental group of the circle is not trivial. -/
theorem not_levelwiseWeakEquivalences_const_circle :
    PathConnectedSpace Circle ∧
      ¬ levelwiseWeakEquivalences.{0} n ((Functor.const (Theta n)ᵒᵖ).map
        (TopCat.ofHom (ContinuousMap.const Circle PUnit.unit) :
          TopCat.of Circle ⟶ TopCat.of PUnit)) := by
  refine ⟨Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous, fun h => ?_⟩
  have hw := h (op (cell n 0 (Nat.zero_le n)))
  let e : DeltaGenerated.of Circle ≅ TopCat.toDeltaGenerated.obj (TopCat.of Circle) :=
    DeltaGenerated.fullyFaithfulDeltaGeneratedToTop.preimageIso
      (TopCat.isoOfHomeo (Topology.IsGeneratedBy.homeomorph
        (X := fun m : ℕ => Fin m → ℝ) (Y := Circle)).symm)
  have hf : DeltaGenerated.weakHomotopyEquivalences (e.hom ≫ TopCat.toDeltaGenerated.map
      (TopCat.ofHom (ContinuousMap.const Circle PUnit.unit) :
        TopCat.of Circle ⟶ TopCat.of PUnit)) :=
    DeltaGeneratedQuillen.h5.comp_mem _ _
      (DeltaGeneratedQuillen.p1_weq_iso _ (MorphismProperty.isomorphisms.infer_property _)) hw
  have hY : Subsingleton (TopCat.toDeltaGenerated.obj (TopCat.of PUnit.{1})) :=
    (Topology.WithGeneratedByTopology.equiv (X := fun m : ℕ => Fin m → ℝ)
      (Y := PUnit.{1})).subsingleton
  have hπ := HomotopyGroup.subsingleton_of_subsingleton (Fin 1)
    ((e.hom ≫ TopCat.toDeltaGenerated.map (TopCat.ofHom (ContinuousMap.const Circle PUnit.unit) :
      TopCat.of Circle ⟶ TopCat.of PUnit)).hom.hom (1 : Circle))
  have hC : Subsingleton (FundamentalGroup Circle 1) :=
    (HomotopyGroup.pi1EquivFundamentalGroup.symm.trans
      (Equiv.ofBijective _ (hf.2 1 (1 : Circle)))).subsingleton
  have := Circle.infinite_fundamentalGroup 1
  exact not_finite (FundamentalGroup Circle 1)

/-- A composite of levelwise weak homotopy equivalences is one, and so is a map whose composite
with one on either side is one. -/
theorem levelwiseWeakEquivalences_hasTwoOutOfThreeProperty :
    (levelwiseWeakEquivalences.{u} n).HasTwoOutOfThreeProperty := by
  have h5 := DeltaGeneratedQuillen.h5.{u}
  exact
    { comp_mem := fun f g hf hg T => by
        show DeltaGenerated.weakHomotopyEquivalences
          (TopCat.toDeltaGenerated.map ((f ≫ g).app T))
        rw [NatTrans.comp_app, Functor.map_comp]
        exact h5.comp_mem _ _ (hf T) (hg T)
      of_postcomp := fun f g hg hfg T => by
        have h : DeltaGenerated.weakHomotopyEquivalences
          (TopCat.toDeltaGenerated.map ((f ≫ g).app T)) := hfg T
        rw [NatTrans.comp_app, Functor.map_comp] at h
        exact h5.of_postcomp _ _ (hg T) h
      of_precomp := fun f g hf hfg T => by
        have h : DeltaGenerated.weakHomotopyEquivalences
          (TopCat.toDeltaGenerated.map ((f ≫ g).app T)) := hfg T
        rw [NatTrans.comp_app, Functor.map_comp] at h
        exact h5.of_precomp _ _ (hf T) h }

end CategoryTheory.Theta.SegalSheafSanity
