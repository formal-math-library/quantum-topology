import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-! # The codiscrete simplicial set on a type

Fixtures for tests about simplices with collapsed edges: the codiscrete simplicial set on a type
(every tuple of vertices is a simplex, so every edge is invertible), its simplicial subset of the
tuples of booleans whose `true` entries are consecutive (in which the edge `(false, true)` has only
a one-sided inverse), and the end vertices of an edge that factors through a point. -/

universe u

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace SSet

/-- The codiscrete simplicial set on a type `S`: an `n`-simplex is an arbitrary `(n + 1)`-tuple of
elements of `S`, and a simplicial operator acts by reindexing the tuple. -/
def codisc (S : Type u) : SSet.{u} where
  obj n := Fin (n.unop.len + 1) → S
  map f := ↾fun x => x ∘ f.unop.toOrderHom

/-- The simplex of the codiscrete simplicial set with a given tuple of vertices. -/
def codisc.mk {S : Type u} {n : ℕ} (x : Fin (n + 1) → S) : codisc S _⦋n⦌ := x

/-- The tuple of vertices of a simplex of the codiscrete simplicial set. -/
def codisc.vertices {S : Type u} {n : ℕ} (x : codisc S _⦋n⦌) : Fin (n + 1) → S := x

/-- A simplicial operator acts on a simplex of the codiscrete simplicial set by reindexing. -/
theorem codisc_map_mk {S : Type u} {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (x : Fin (m + 1) → S) :
    (codisc S).map f.op (codisc.mk x) = codisc.mk (x ∘ f.toOrderHom) := rfl

/-- The simplex of the codiscrete simplicial set with the given tuple of vertices, as a map from
the standard simplex. -/
def codiscSimplex {S : Type u} {n : ℕ} (x : Fin (n + 1) → S) : Δ[n] ⟶ codisc S :=
  yonedaEquiv.symm (codisc.mk x)

/-- Restricting a simplex of the codiscrete simplicial set along a simplicial operator reindexes
its vertices. -/
theorem map_comp_codiscSimplex {S : Type u} {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (x : Fin (m + 1) → S) :
    stdSimplex.map f ≫ codiscSimplex x = codiscSimplex (x ∘ f.toOrderHom) :=
  yonedaEquiv_symm_naturality_left _ _

/-- A simplex of the codiscrete simplicial set is determined by its tuple of vertices. -/
theorem codiscSimplex_injective {S : Type u} {n : ℕ} :
    Function.Injective (codiscSimplex (S := S) (n := n)) :=
  fun _ _ h => yonedaEquiv.symm.injective h

/-- Every map from a standard simplex to the codiscrete simplicial set is the simplex of its
tuple of vertices. -/
theorem exists_eq_codiscSimplex {S : Type u} {n : ℕ} (q : Δ[n] ⟶ codisc S) :
    ∃ x, q = codiscSimplex x :=
  ⟨codisc.vertices (yonedaEquiv q), (yonedaEquiv.symm_apply_apply q).symm⟩

/-- A simplex of the codiscrete simplicial set whose vertices are all equal to that of a
0-simplex `y` is the constant map at `y`. -/
theorem codiscSimplex_const {S : Type u} {n : ℕ} (y : Fin 1 → S) :
    codiscSimplex (fun _ : Fin (n + 1) => y 0) = const (codisc.mk y) :=
  yonedaEquiv.symm_apply_eq.mpr rfl

/-- The `true` entries of a tuple of booleans are consecutive. -/
def IsConsecutive {m : ℕ} (x : Fin m → Bool) : Prop :=
  ∀ i j k : Fin m, i ≤ j → j ≤ k → x i = true → x k = true → x j = true

/-- The simplicial set of the tuples of booleans whose `true` entries are consecutive, a
simplicial subset of the codiscrete simplicial set on `Bool`.  Its edge `(false, true)` has a left
inverse, the edge `(true, false)`: the tuple `(false, true, false)` is a 2-simplex whose long edge
is degenerate.  It has no right inverse: `(true, false, true)` is not a simplex. -/
def consecutive : SSet.{0} where
  obj n := {x : Fin (n.unop.len + 1) → Bool // IsConsecutive x}
  map f := ↾fun x => ⟨x.1 ∘ f.unop.toOrderHom, fun _ _ _ hij hjk hi hk =>
    x.2 _ _ _ (f.unop.toOrderHom.monotone hij) (f.unop.toOrderHom.monotone hjk) hi hk⟩

/-- The simplex of `consecutive` with a given tuple of vertices. -/
def consecutive.mk {n : ℕ} (x : Fin (n + 1) → Bool) (h : IsConsecutive x) : consecutive _⦋n⦌ :=
  ⟨x, h⟩

/-- The tuple of vertices of a simplex of `consecutive`. -/
def consecutive.vertices {n : ℕ} (x : consecutive _⦋n⦌) : Fin (n + 1) → Bool := x.1

/-- A constant tuple of booleans has consecutive `true` entries. -/
theorem isConsecutive_const {m : ℕ} (b : Bool) : IsConsecutive fun _ : Fin m => b :=
  fun _ _ _ _ _ h _ => h

/-- Reindexing a tuple with consecutive `true` entries along a monotone map gives such a tuple. -/
theorem IsConsecutive.comp {m n : ℕ} {x : Fin m → Bool} (h : IsConsecutive x) (f : Fin n →o Fin m) :
    IsConsecutive (x ∘ f) :=
  fun _ _ _ hij hjk hi hk => h _ _ _ (f.monotone hij) (f.monotone hjk) hi hk

/-- The simplex of `consecutive` with the given tuple of vertices, as a map from the standard
simplex. -/
def consecutiveSimplex {n : ℕ} (x : Fin (n + 1) → Bool) (h : IsConsecutive x) :
    Δ[n] ⟶ consecutive :=
  yonedaEquiv.symm (consecutive.mk x h)

/-- Every map from a standard simplex to `consecutive` is the simplex of its tuple of vertices. -/
theorem exists_eq_consecutiveSimplex {n : ℕ} (q : Δ[n] ⟶ consecutive) :
    ∃ x h, q = consecutiveSimplex x h :=
  ⟨(yonedaEquiv q).1, (yonedaEquiv q).2, (yonedaEquiv.symm_apply_apply q).symm⟩

/-- Restricting a simplex of `consecutive` along a simplicial operator reindexes its vertices. -/
theorem map_comp_consecutiveSimplex {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (x : Fin (m + 1) → Bool)
    (h : IsConsecutive x) :
    stdSimplex.map f ≫ consecutiveSimplex x h =
      consecutiveSimplex (x ∘ f.toOrderHom) (h.comp f.toOrderHom) :=
  yonedaEquiv_symm_naturality_left _ _

/-- A simplex of `consecutive` is determined by its tuple of vertices. -/
theorem consecutiveSimplex_injective {n : ℕ} {x x' : Fin (n + 1) → Bool} {h : IsConsecutive x}
    {h' : IsConsecutive x'} (e : consecutiveSimplex x h = consecutiveSimplex x' h') : x = x' :=
  congrArg Subtype.val (yonedaEquiv.symm.injective e)

/-- A simplex of `consecutive` whose vertices are all equal to that of a 0-simplex `y` is the
constant map at `y`. -/
theorem consecutiveSimplex_const {n : ℕ} (b : Bool) :
    consecutiveSimplex (fun _ : Fin (n + 1) => b) (isConsecutive_const b) =
      const (consecutive.mk (fun _ : Fin 1 => b) (isConsecutive_const b)) :=
  yonedaEquiv.symm_apply_eq.mpr rfl

/-- If a simplex of `consecutive` is the constant map at a 0-simplex `y`, all its vertices are
that of `y`. -/
theorem consecutiveSimplex_eq_const {n : ℕ} {x : Fin (n + 1) → Bool} {h : IsConsecutive x}
    {y : consecutive _⦋0⦌} (e : consecutiveSimplex x h = const y) (k : Fin (n + 1)) :
    x k = consecutive.vertices y 0 := by
  have hy : y = consecutive.mk (fun _ => consecutive.vertices y 0) (isConsecutive_const _) :=
    Subtype.ext (funext fun (i : Fin 1) => by rw [Subsingleton.elim i 0]; rfl)
  rw [hy, ← consecutiveSimplex_const] at e
  exact congrFun (consecutiveSimplex_injective e) k

/-- The tuple `(false, false, true, false)` has consecutive `true` entries. -/
theorem isConsecutive_skew : IsConsecutive ![false, false, true, false] := by
  unfold IsConsecutive
  decide

/-- A 3-simplex of `consecutive` whose vertices `0`, `2` are equal and whose vertices `1`, `3`
are equal is constant: the `true` entries cannot alternate with the `false` ones. -/
theorem IsConsecutive.eq_const {x : Fin 4 → Bool} (h : IsConsecutive x) (h02 : x 0 = x 2)
    (h13 : x 1 = x 3) : x = fun _ => x 0 := by
  have h1 : x 1 = x 0 := by
    cases h0 : x 0 with
    | true => exact h 0 1 2 (by decide) (by decide) h0 (h02 ▸ h0)
    | false =>
      cases h1 : x 1 with
      | false => rfl
      | true =>
        exact absurd (h 1 2 3 (by decide) (by decide) h1 (h13 ▸ h1)) (by rw [← h02, h0]; decide)
  funext k
  fin_cases k
  · rfl
  · exact h1
  · exact h02.symm
  · exact h13.symm.trans h1

/-- If the edge `{i, j}` of an `n`-simplex `p` of a simplicial set factors through a point `t`,
then both end vertices of the edge are `t`. -/
theorem vertex_eq_of_edge_collapsed {Y : SSet.{u}} {n : ℕ} (p : Δ[n] ⟶ Y) (t : Δ[0] ⟶ Y)
    (i j : Fin (n + 1)) (h : i ≤ j)
    (he : stdSimplex.map (mkOfLe i j h) ≫ p =
      stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ t) :
    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫ p = t ∧
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) ≫ p = t := by
  have key : ∀ k : Fin 2, stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌
      ((mkOfLe i j h).toOrderHom k)) ≫ p = t := fun k => by
    have h1 : stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ ((mkOfLe i j h).toOrderHom k)) =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) ≫ stdSimplex.map (mkOfLe i j h) :=
      CategoryTheory.Functor.map_comp stdSimplex.{u} (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)
        (mkOfLe i j h)
    have h2 : stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) ≫
        stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = 𝟙 _ :=
      (CategoryTheory.Functor.map_comp stdSimplex.{u} _ _).symm.trans
        ((congrArg stdSimplex.{u}.map SimplexCategory.const_eq_id).trans
          (CategoryTheory.Functor.map_id stdSimplex.{u} _))
    rw [h1, Category.assoc, he, ← Category.assoc, h2, Category.id_comp]
  exact ⟨key 0, key 1⟩

end SSet
