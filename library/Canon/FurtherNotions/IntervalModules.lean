import Canon.FactorizationHomology.IntervalAlgebra.ModulePairs
import Canon.FactorizationHomology.IntervalLocallyConstant
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.RelativeTensor

/-!
# The algebra and the two modules of a pair on an interval

A symmetric monoidal functor on the disc-like open subsets of `[-1, 1]` that is locally constant
yields an associative algebra `A`, its value on an open interval, a right `A`-module `M`, its value
on `[-1, 1)`, and a left `A`-module `N`, its value on `(-1, 1]`.  The multiplication and the actions
come from the inclusions of intervals that lie side by side.

Such a triple `(M, A, N)` is an algebra over the monotone maps `[a] → [2]` without jumps, whose `a`
steps carry a copy of `M`, of `A` or of `N`.  Intervals side by side form a row, with a half-open
or an open interval of `[-1, 1]` for every step, and the algebra is compared with the functor on the
rows.

## Main definitions

* `ComparisonTheorems.IntervalModules.ModuleShape`: the category of monotone maps to `[2]` without jumps,
  the shape of a right and a left module over one algebra.
* `ComparisonTheorems.IntervalModules.IntervalRow`: the category of rows of intervals of `[-1, 1]`.
* `ComparisonTheorems.IntervalModules.IsModulesOf q T E B`: the algebra `E` over `AssocRL` and the algebra
  `B` of this shape are the algebra `A` with its modules `M` and `N` that `T` yields.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat FactorizationHomology
  ComparisonTheorems.IntervalAlgebra

namespace ComparisonTheorems.IntervalModules

/-- The *shape of two modules over one algebra*.  An object is a monotone map `φ : [a] → [2]`
without jumps, `φ (i + 1) ≤ φ i + 1`, and a morphism from `φ : [a] → [2]` to `ψ : [b] → [2]` is a
monotone map from `[b]` to `[a]` that composes with `φ` to `ψ`.

A step of `φ` from `0` to `1` stands for a right module `M`, a step inside `1` for its algebra `A`,
and a step from `1` to `2` for a left module `N` over `A`; the steps inside `0` and inside `2` stand
for two outer algebras, which act on `M` from the left and on `N` from the right.

See more: lurie-ha p.560 ; lurie-ha p.574
Convention: the fibre over [2] of the source's category of such maps to all [k]; the objects are lifted to the universe u. -/
def ModuleShape : Cat.{0, u} :=
  Cat.of (DeltaN.CellOver.{u} DeltaN.two)ᵒᵖ

/-- The subset `U` of `[-1, 1]` is a *part for a step from `i` to `j`*, for `i ≤ j ≤ i + 1` in
`{0, 1, 2}`: it is an interval `[-1, x)` for the step from `0` to `1`, an open interval `(x, y)` for
a step inside `1`, an interval `(x, 1]` for the step from `1` to `2`, and it is empty for a step
inside `0` or inside `2`. -/
def IntervalRow.IsPart (i j : Fin 3) (U : Set ℝ) : Prop :=
  if i = j ∧ i ≠ 1 then U = ∅
  else IntervalOp.IsBasic (Set.Icc (-1) 1) U ∧ (-1 ∈ U ↔ i = 0) ∧ (1 ∈ U ↔ j = 2)

/-- A *row of intervals* of `[-1, 1]`: a monotone map `φ` from `[a]` to `[2]` without jumps, with a
subset of `[-1, 1]` for each step `{l, l + 1}` of `[a]` that is a part for the step from `φ l` to
`φ (l + 1)`, so that the parts are in increasing order along the line.  So from left to right there
are at most one interval `[-1, x)`, then open intervals, and at most one interval `(x, 1]`, with
empty parts at the two ends. -/
def IntervalRow : Type (u + 1) :=
  {r : Σ X : DeltaN.CellOver.{u + 1} DeltaN.two, DeltaN.Cell X.obj.left.shape → Set ℝ //
    (∀ c, IntervalRow.IsPart ((r.1.obj.hom 0).toOrderHom (c 0).castSucc)
      ((r.1.obj.hom 0).toOrderHom (c 0).succ) (r.2 c)) ∧
    ∀ c c', c 0 < c' 0 → ∀ x ∈ r.2 c, ∀ y ∈ r.2 c', x < y}

namespace IntervalRow

/-- The monotone map of a row, as a cellular object over `[2]`. -/
abbrev cells (r : IntervalRow.{u}) : DeltaN.CellOver.{u + 1} DeltaN.two := r.1.1

/-- The object `[a]` of the simplex category whose steps carry the parts of a row. -/
abbrev shape (r : IntervalRow.{u}) : Fin 1 → SimplexCategory := r.cells.obj.left.shape

/-- The part of a row for a step. -/
abbrev part (r : IntervalRow.{u}) (c : DeltaN.Cell r.shape) : Set ℝ := r.1.2 c

theorem isDiscLike_part (r : IntervalRow.{u}) (c : DeltaN.Cell r.shape) :
    IntervalOp.IsDiscLike (Set.Icc (-1) 1) (r.part c) := by
  have h := r.2.1 c
  rw [IsPart] at h
  split_ifs at h
  · exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simpa using h⟩
  · exact ⟨1, fun _ => r.part c, fun _ => h.1, fun i j hij => absurd (Subsingleton.elim i j) hij,
      (Set.iUnion_const _).symm⟩

theorem disjoint_part (r : IntervalRow.{u}) {c c' : DeltaN.Cell r.shape} (h : c ≠ c') :
    Disjoint (r.part c) (r.part c') := by
  have h0 : c 0 ≠ c' 0 := fun h0 => h (funext fun k => by rw [Subsingleton.elim k 0, h0])
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  rcases lt_or_gt_of_ne h0 with hlt | hlt
  · exact lt_irrefl x (r.2.2 c c' hlt x hx x hx')
  · exact lt_irrefl x (r.2.2 c' c hlt x hx' x hx)

/-- A morphism from a row `r` over `[a]` to a row `s` over `[b]`: a monotone map from `[b]` to `[a]`
over `[2]` such that each part of `r` lies in the part of `s` for the step that covers it, if there
is one. -/
def Hom (r s : IntervalRow.{u}) : Type :=
  {f : s.cells ⟶ r.cells //
    ∀ c d, DeltaN.cutCell f.hom.left c = some d → r.part c ⊆ s.part d}

/-- The category of rows of intervals of `[-1, 1]`. -/
instance category : Category.{0} IntervalRow.{u} where
  Hom := Hom
  id r := ⟨𝟙 _, fun c d h => by
    obtain rfl : c = d := Option.some.inj ((DeltaN.cutCell_id _ c).symm.trans h)
    exact subset_rfl⟩
  comp {r s w} f g := ⟨g.1 ≫ f.1, fun c d h => by
    obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1
      ((DeltaN.cutCell_comp g.1.hom.left f.1.hom.left c).symm.trans h)
    exact (f.2 c e he).trans (g.2 e d hd)⟩
  id_comp _ := Subtype.ext (Category.comp_id _)
  comp_id _ := Subtype.ext (Category.id_comp _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _).symm

/-- The functor from rows to monotone maps to `[2]` that forgets the parts. -/
def toCells : IntervalRow.{u} ⥤ (DeltaN.CellOver.{u + 1} DeltaN.two)ᵒᵖ where
  obj r := op r.cells
  map f := f.1.op

/-- The functor from rows to families of disc-like open subsets of `[-1, 1]` that sends a row to
the family of its parts, and a morphism to the inclusions of the parts in those that cover them. -/
def toFam : IntervalRow.{u} ⥤ IntervalOp.Fam.{u} (Set.Icc (-1) 1) where
  obj r := IntervalOp.Fam.of fun i =>
    ⟨r.part ((DeltaN.cellEquiv r.shape).symm i), r.isDiscLike_part _⟩
  map {r s} f := IntervalOp.Fam.homMk ((DeltaN.cut 1).map f.1.hom.left.op)
    ⟨fun i i' _ _ _ hne =>
        r.disjoint_part fun h => hne ((DeltaN.cellEquiv r.shape).symm.injective h),
      fun i j h => by
        obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
        have := f.2 _ d hd
        rwa [← (DeltaN.cellEquiv s.shape).symm_apply_apply d] at this⟩
  map_id r := IntervalOp.Fam.hom_ext ((DeltaN.cut 1).map_id (op r.cells.obj.left))
  map_comp f g := IntervalOp.Fam.hom_ext
    ((DeltaN.cut 1).map_comp f.1.hom.left.op g.1.hom.left.op)

/-- The map from the nerve of the rows to the simplicial set of families of disc-like open subsets
of `[-1, 1]` given by the families of the parts. -/
def famMap : nerve IntervalRow.{u} ⟶ (IntervalOp.{u} (Set.Icc (-1) 1)).1 where
  app _ := ↾fun X => (toFam.mapComposableArrows _).obj X

end IntervalRow

/-- Let `q` be a symmetric monoidal ∞-category, and let `T` be a symmetric monoidal functor with
values in `q` on the finite families of disc-like open subsets of `[-1, 1]` that is locally
constant.  The algebras `E` and `B` *are the algebra with two modules that `T` yields*.

* `E` is an algebra over `AssocRL`: an associative algebra `A` with a unital right module `M` and a
  unital left module `N`.  On the finite families of intervals `T` is naturally equivalent to the
  composite of `E` with the functor that sends disjoint intervals to their linear order along
  `[-1, 1]`.
* `B` is the triple `(M, A, N)`, without the units of `M` and `N`, as an algebra in the monoidal
  ∞-category that `q` is.  Its value at a monotone map `[a] → [2]` without jumps is the family of a
  copy of `M`, `A` or `N` for each step.  On the rows of intervals of `[-1, 1]` this family and the
  family of the values of `T` on the intervals are naturally equivalent.

So `A` is the value of `T` on an open interval, `M` is the value on an interval `[-1, x)`, and `N`
is the value on an interval `(x, 1]`.  The multiplication of `A` and its actions on `M` and `N` are
the values of `T` on the inclusion of two intervals side by side in a third, where the left one of
the two intervals gives the first factor.  The outer algebras of `M` and `N` in `B` are the value of
`T` on the empty set, the unit.

See more: ayala-francis-factorization-homology p.17 ; ayala-francis-factorization-homology p.18
Convention: the source's equivalence (5) from right to left, as a relation that fixes `E` and `B` up to equivalence; `T` lives on the ordinary category of the disks over the closed interval, given by their images; `B` has trivial outer algebras and leaves out the points of `M` and `N`, which `E` has. -/
def IsModulesOf {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1})
    (T : (IntervalOp.{u} (Set.Icc (-1 : ℝ) 1)).1 ⟶ V) (E : assocRL.{u + 1}.1 ⟶ V)
    (B : nerve ModuleShape.{u + 1} ⟶ associativeMonoidalTotal q) : Prop :=
  InfinityCat.IsSymmetricMonoidal q ∧
    IsSymMonFunctor (IntervalOp (Set.Icc (-1 : ℝ) 1)).2 q T ∧
    IntervalOp.IsLocallyConstant (Set.Icc (-1 : ℝ) 1) T ∧
    IsOperadMap assocRL.2 q E ∧
    AreNaturallyEquivalentOver q (nerveMap (IntervalFam.toOperators (Set.Icc (-1) 1)) ≫ E)
      (IntervalFam.discs (Set.Icc (-1) 1) ≫ T) ∧
    IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (associativeMonoidal q) B ∧
    AreNaturallyEquivalentOver q (nerveMap IntervalRow.toCells ≫ B ≫ pullback.fst q (NDelta.cut 1))
      (IntervalRow.famMap ≫ T)

end ComparisonTheorems.IntervalModules
