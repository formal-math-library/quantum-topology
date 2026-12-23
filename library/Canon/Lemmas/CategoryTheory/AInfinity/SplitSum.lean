import Canon.CategoryTheory.Linear.DifferentialGraded.AInfinity

/-!
# Sums over the ways to cut a path

The relations of an A∞-category are sums over the ways to cut a path of a graded quiver in three.
Here they are written as iterated sums over the ways to cut a path in two.
-/

universe w u

open Quiver

namespace CategoryTheory.GradedLinearQuiver

variable {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u} k}

theorem pathDeg_comp {X Y : Q.Obj} (p : Path X Y) : ∀ {Z : Q.Obj} (q : Path Y Z),
    pathDeg (p.comp q) = pathDeg p + pathDeg q
  | _, .nil => (add_zero _).symm
  | _, .cons q e => (congrArg (· + e.1) (pathDeg_comp p q)).trans (add_assoc _ _ _)

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- The sum of `H` over all ways to cut a path in two. -/
def splitSum {X Y : Q.Obj} (H : ∀ Z, Path X Z → Path Z Y → M) (t : Path X Y) : M :=
  ((splits t).map fun a => H a.1 a.2.1 a.2.2).sum

@[simp]
theorem splitSum_nil {X : Q.Obj} (H : ∀ Z, Path X Z → Path Z X → M) :
    splitSum H (.nil : Path X X) = H X .nil .nil := by
  simp [splitSum, splits]

theorem splitSum_cons {X Y Z : Q.Obj} (H : ∀ W, Path X W → Path W Z → M) (t : Path X Y)
    (e : Y ⟶ Z) :
    splitSum H (t.cons e) = splitSum (fun W p q => H W p (q.cons e)) t + H Z (t.cons e) .nil := by
  simp [splitSum, splits, Function.comp_def]

/-- A path through an arrow `e` is cut before or after `e`. -/
theorem splitSum_comp {X Y Z W : Q.Obj} (H : ∀ V, Path X V → Path V W → M) (p : Path X Y)
    (e : Y ⟶ Z) (s : Path Z W) :
    splitSum H ((p.cons e).comp s) = splitSum (fun V x y => H V x ((y.cons e).comp s)) p +
      splitSum (fun V x y => H V ((p.cons e).comp x) y) s := by
  induction s with
  | nil => simp [splitSum_cons]
  | cons s f ih =>
    rw [Path.comp_cons, splitSum_cons, ih, splitSum_cons, add_assoc]
    rfl

variable {X Y : Q.Obj}

theorem map_splitSum (f : M →+ N) (H : ∀ Z, Path X Z → Path Z Y → M) (t : Path X Y) :
    f (splitSum H t) = splitSum (fun Z p q => f (H Z p q)) t := by
  simp [splitSum, map_list_sum, Function.comp_def]

theorem splitSum_add (H H' : ∀ Z, Path X Z → Path Z Y → M) (t : Path X Y) :
    splitSum (fun Z p q => H Z p q + H' Z p q) t = splitSum H t + splitSum H' t :=
  List.sum_map_add

theorem splitSum_sum {ι : Type*} (s : Finset ι) (H : ι → ∀ Z, Path X Z → Path Z Y → M)
    (t : Path X Y) :
    splitSum (fun Z p q => ∑ a ∈ s, H a Z p q) t = ∑ a ∈ s, splitSum (H a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [splitSum]
  | insert a s ha ih => simp [ha, splitSum_add, ih]

theorem splitSum_congr {H H' : ∀ Z, Path X Z → Path Z Y → M} {t : Path X Y}
    (h : ∀ Z p q, p.comp q = t → H Z p q = H' Z p q) : splitSum H t = splitSum H' t := by
  induction t with
  | nil => simpa using h _ .nil .nil rfl
  | cons t e ih =>
    rw [splitSum_cons, splitSum_cons, h _ (t.cons e) .nil rfl,
      ih fun Z p q hpq => h Z p (q.cons e) (congrArg (Path.cons · e) hpq)]

theorem insertionSum_eq_splitSum {M : Type*} [AddCommGroup M]
    (ins : ∀ {Z W : Q.Obj}, Path Z W → (Z ⟶ W)) (φ : Path X Y → M) (t : Path X Y) :
    insertionSum ins φ t = splitSum (fun _ p => splitSum fun _ r s =>
      ((pathDeg p - p.length).negOnePow : ℤ) • φ ((p.cons (ins r)).comp s)) t :=
  rfl

end CategoryTheory.GradedLinearQuiver
