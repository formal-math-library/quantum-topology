import Canon.FactorizationHomology.Grid
import Canon.FactorizationHomology.OpenFamilies
import Mathlib.CategoryTheory.Elements
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Grids for a flag of subspaces

Let `K` be an object of `Δⁿ`.  A cell of shape `K` in an `n`-fold category has, in the first
direction in which a morphism `J → K` is constant, a degenerate face, so that the later components
of the morphism do not matter.  We call the classes of morphisms to `K` that agree as far as the
first constant component the *globular* morphisms to `K`.  The grids of boxes over the globular
morphisms are subordinate to the intervals `(a d j, b d j)` only as far as the first constant
direction: their values under a factorization algebra that is constructible for a flag of subspaces
are locally constant.

## Main definitions

* `FactorizationHomology.Globular K`: the objects of `Δⁿ` with a globular morphism to `K`.
* `FactorizationHomology.toGlobular`: the class of a morphism to `K`.
* `FactorizationHomology.FlagGrid K a b`: the category of grids over globular morphisms to `K`.
* `FactorizationHomology.FlagGrid.toBase`, `FactorizationHomology.FlagGrid.toFam`.
-/

universe u

open CategoryTheory Opposite TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} (K : Fin n → SimplexCategory)

/-- The component of a morphism in the direction `d` is constant. -/
def IsConstantAt {K} {J : DeltaN.{u} n} (f : J ⟶ DeltaN.of.{u} K) (d : Fin n) : Prop :=
  ∃ v, f d = SimplexCategory.const _ _ v

/-- Two morphisms to `K` give the same globular morphism if they agree as far as the first direction
in which they are constant. -/
def globularSetoid (J : DeltaN.{u} n) : Setoid (J ⟶ DeltaN.of.{u} K) where
  r f g := f = g ∨ ∃ d, (∀ i ≤ d, f i = g i) ∧ IsConstantAt f d
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := fun {f g} h => h.imp Eq.symm fun ⟨d, h, h'⟩ =>
        ⟨d, fun i hi => (h i hi).symm, h'.imp fun _ e => (h d le_rfl).symm.trans e⟩
      trans := fun {f g k} h h' => by
        obtain rfl | ⟨d, h, hd⟩ := h
        · exact h'
        obtain rfl | ⟨e, h', he⟩ := h'
        · exact .inr ⟨d, h, hd⟩
        refine .inr ⟨min d e, fun i hi => (h i (hi.trans (min_le_left _ _))).trans
          (h' i (hi.trans (min_le_right _ _))), ?_⟩
        rcases le_total d e with hde | hde
        · rwa [min_eq_left hde]
        · rw [min_eq_right hde]
          exact he.imp fun _ => (h e hde).trans }

/-- The globular morphisms to `K`, as a presheaf on `Δⁿ`. -/
def globularMaps : (DeltaN.{u} n)ᵒᵖ ⥤ Type where
  obj J := Quotient (globularSetoid K J.unop)
  map f := ↾Quotient.map (f.unop ≫ ·) fun g h e => e.imp (congrArg _) fun ⟨d, h, v, hv⟩ =>
    ⟨d, fun i hi => congrArg (f.unop i ≫ ·) (h i hi), v, (congrArg (f.unop d ≫ ·) hv).trans rfl⟩
  map_id J := by
    ext x
    induction x using Quotient.ind with | _ f =>
    exact congrArg (Quotient.mk _) (Category.id_comp f)
  map_comp f g := by
    ext x
    induction x using Quotient.ind with | _ k =>
    exact congrArg (Quotient.mk _) (Category.assoc _ _ _)

/-- The opposite of the category of objects of `Δⁿ` with a globular morphism to `K`. -/
abbrev Globular : Type u :=
  (globularMaps.{u} K).Elements

/-- The functor that sends a morphism to `K` to its globular morphism. -/
def toGlobular : (Over (DeltaN.of.{u} K))ᵒᵖ ⥤ Globular.{u} K where
  obj X := ⟨op X.unop.left, Quotient.mk _ X.unop.hom⟩
  map f := ⟨f.unop.left.op, congrArg (Quotient.mk _) (Over.w f.unop)⟩

variable {K}

/-- The ends `lo` and `hi` of the intervals of a grid of shape `J` *fit* the morphism `f` from `J`
to `K` if, as far as the first direction in which `f` is constant, the interval from `l` to `l + 1`
starts in the interval `(a d (f l), b d (f l))` and ends in `(a d (f (l + 1)), b d (f (l + 1)))`. -/
def FitsFlag (a b : ∀ d, Fin ((K d).len + 1) → ℝ) {J : DeltaN.{u} n}
    (lo hi : ∀ d, Fin (J.shape d).len → ℝ) (f : J ⟶ DeltaN.of.{u} K) : Prop :=
  ∀ d, (∀ e < d, ¬ IsConstantAt f e) → ∀ l,
    a d ((f d).toOrderHom l.castSucc) < lo d l ∧ lo d l < b d ((f d).toOrderHom l.castSucc) ∧
      a d ((f d).toOrderHom l.succ) < hi d l ∧ hi d l < b d ((f d).toOrderHom l.succ)

/-- A *flag grid* over `K`, subordinate to the intervals `(a d j, b d j)`: an object of `Δⁿ` with a
globular morphism to `K` and, in every direction, pairwise disjoint intervals in increasing order,
one for each elementary interval, that fit the globular morphism. -/
structure FlagGrid (K : Fin n → SimplexCategory) (a b : ∀ d, Fin ((K d).len + 1) → ℝ) : Type u where
  /-- The shape with its globular morphism to `K`. -/
  base : Globular.{u} K
  /-- The lower end of an interval. -/
  lo : ∀ d, Fin (base.1.unop.shape d).len → ℝ
  /-- The upper end of an interval. -/
  hi : ∀ d, Fin (base.1.unop.shape d).len → ℝ
  lo_lt_hi : ∀ d l, lo d l < hi d l
  hi_lt_lo : ∀ d l l', l < l' → hi d l < lo d l'
  fits : ∃ f, Quotient.mk _ f = base.2 ∧ FitsFlag a b lo hi f

namespace FlagGrid

variable {a b : ∀ d, Fin ((K d).len + 1) → ℝ}

/-- A morphism of flag grids: a morphism of shapes, in the opposite direction, over `K` such that in
every direction each interval of the first grid lies in the interval of the second grid that covers
it, if there is one. -/
def Hom (g g' : FlagGrid.{u} K a b) : Type :=
  {f : g.base ⟶ g'.base // ∀ d l l',
    HigherCat.cutIndex (f.1.unop d).toOrderHom l.succ = l'.succ →
      g'.lo d l' ≤ g.lo d l ∧ g.hi d l ≤ g'.hi d l'}

/-- The category of flag grids. -/
instance category : Category.{0} (FlagGrid.{u} K a b) where
  Hom := Hom
  id g := ⟨𝟙 _, fun d l l' h => by
    obtain rfl : l = l' := Fin.succ_injective _ ((HigherCat.cutIndex_id _).symm.trans h)
    exact ⟨le_rfl, le_rfl⟩⟩
  comp {g g' g''} f f' := ⟨f.1 ≫ f'.1, fun d l l'' h => by
    have h' := (HigherCat.cutIndex_comp (f'.1.1.unop d).toOrderHom (f.1.1.unop d).toOrderHom
      l.succ).symm.trans h
    obtain ⟨l', hl'⟩ : ∃ l', Fin.succ l' = HigherCat.cutIndex (f.1.1.unop d).toOrderHom l.succ :=
      Fin.exists_succ_eq.2 fun h₀ => by
        rw [h₀, HigherCat.cutIndex_zero] at h'
        exact Fin.succ_ne_zero _ h'.symm
    rw [← hl'] at h'
    exact ⟨(f'.2 d l' l'' h').1.trans (f.2 d l l' hl'.symm).1,
      (f.2 d l l' hl'.symm).2.trans (f'.2 d l' l'' h').2⟩⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- The functor that forgets the intervals of a flag grid. -/
def toBase : FlagGrid.{u} K a b ⥤ Globular.{u} K where
  obj g := g.base
  map f := f.1

/-- In every coordinate the covering cell is given by Segal's functor. -/
theorem cutIndex_of_cutCell {X Y : DeltaN.{u} n} {f : X ⟶ Y} {c : DeltaN.Cell Y.shape}
    {c' : DeltaN.Cell X.shape} (h : DeltaN.cutCell f c = some c') (d : Fin n) :
    HigherCat.cutIndex (f d).toOrderHom (c d).succ = (c' d).succ := by
  rw [DeltaN.cutCell] at h
  split_ifs at h with h'
  rw [← congrFun (Option.some.inj h) d, Fin.succ_pred]

/-- The box of a cell: the product of its intervals. -/
def box (g : FlagGrid.{u} K a b) (c : DeltaN.Cell g.base.1.unop.shape) :
    Opens (ULift.{u} (Fin n → ℝ)) :=
  ⟨ULift.down ⁻¹' Set.univ.pi fun d => Set.Ioo (g.lo d (c d)) (g.hi d (c d)),
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage continuous_uliftDown⟩

theorem disjoint_box (g : FlagGrid.{u} K a b) {c c' : DeltaN.Cell g.base.1.unop.shape}
    (h : c ≠ c') : Disjoint (g.box c : Set (ULift.{u} (Fin n → ℝ))) (g.box c') := by
  obtain ⟨d, hd⟩ := Function.ne_iff.1 h
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  have h₁ := hx d trivial
  have h₂ := hx' d trivial
  rcases lt_or_gt_of_ne hd with hlt | hlt
  · exact (h₁.2.trans (g.hi_lt_lo d _ _ hlt)).not_gt h₂.1
  · exact (h₂.2.trans (g.hi_lt_lo d _ _ hlt)).not_gt h₁.1

/-- The functor from flag grids to families of open subsets of `ℝⁿ` that sends a grid to the family
of its boxes. -/
def toFam : FlagGrid.{u} K a b ⥤ OpenFam (ULift.{u} (Fin n → ℝ)) where
  obj g := ⟨DeltaN.numCells g.base.1.unop.shape,
    fun i => g.box ((DeltaN.cellEquiv g.base.1.unop.shape).symm i)⟩
  map {g g'} f := ⟨(DeltaN.cut n).map f.1.1, fun i j h x hx d _ => by
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
      have := f.2 d _ _ (cutIndex_of_cutCell hc d)
      rw [Equiv.symm_apply_apply]
      exact ⟨this.1.trans_lt (hx d trivial).1, (hx d trivial).2.trans_le this.2⟩,
    fun i i' _ _ _ hne =>
      g.disjoint_box fun h => hne ((DeltaN.cellEquiv g.base.1.unop.shape).symm.injective h)⟩
  map_id g := Subtype.ext ((DeltaN.cut n).map_id g.base.1)
  map_comp f g := Subtype.ext ((DeltaN.cut n).map_comp f.1.1 g.1.1)

end FlagGrid

end FactorizationHomology
