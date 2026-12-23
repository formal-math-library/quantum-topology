import Canon.HigherFusion.FusionTwo.Classification.CentralAction
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.HigherFusion.FusionTwo.Classification.WittEquivalence
import Canon.TensorCat.SuperVec
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Widesubcategory

/-!
# The 4-groupoid of braided fusion categories over super vector spaces

The 4-groupoid `Witt(sVect)` of braided fusion categories whose Müger centre is identified with
`sVect` and `sVect`-Witt equivalences is given as a simplicial category.  A simplex has `n + 1` such
categories and all the Witt equivalences between them with their composites: it is a linear Gray
category on `n + 1` objects with a central functor from `sVect`.

## Main definitions

* `HigherFusion.CentralCat.reindex`: restriction along a map of sets of objects.
* `HigherFusion.CentralCat.IsWittEquivalence`: Witt equivalences in a linear Gray category.
* `HigherFusion.WittContext k`: the 4-groupoid `Witt(sVect)`.
* `HigherFusion.WittContext.parityAction`: the parity of super vector spaces acts on it.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory Limits TensorCat Simplicial

namespace HigherFusion

set_option linter.checkUnivs false in
/-- Simplicial categories: a simplicial object in categories, applied to `n`, is the category of its
`n`-simplices. -/
def SimplicialCat := SimplicialObject Cat.{v₁, u₁}

instance : CoeFun SimplicialCat.{v₁, u₁} fun _ => ℕ → Cat.{v₁, u₁} :=
  ⟨fun X n => X.obj (.op ⦋n⦌)⟩

variable {k : Type w} [Field k] {ι ι' : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

namespace CentralCat

/-- The restriction of a linear Gray category with a central functor along a map of sets of
objects. -/
def reindex (f : ι' → ι) (X : CentralCat.{w, u} k ι E) : CentralCat.{w, u} k ι' E where
  toGrayCat := X.toGrayCat.reindex f
  central :=
    { fn := fun a => X.central.fn (f a)
      braided := fun a => X.central.braided (f a)
      linear := fun a => X.central.linear (f a)
      halfBraiding := fun e _ _ x => X.central.halfBraiding e x
      natural := fun e _ _ _ _ g => X.central.natural e g
      tensor := fun e _ _ _ x y => X.central.tensor e x y
      natural_hom := fun a _ _ x => X.central.natural_hom a x
      monoidal := fun e e' _ _ x => X.central.monoidal e e' x }

/-- Restriction along a map of sets of objects, on morphisms. -/
def reindexHom (f : ι' → ι) {X Y : CentralCat.{w, u} k ι E} (Φ : X ⟶ Y) :
    reindex f X ⟶ reindex f Y where
  functor := (LinearGrayCat.reindexFunctor f).map Φ.functor
  compat :=
    { iso := fun a => Φ.compat.iso (f a)
      isMonoidal := fun a => Φ.compat.isMonoidal (f a)
      halfBraiding := fun e _ _ x => Φ.compat.halfBraiding e x }

/-- The *weak equivalences*: morphisms that are equivalences on the braided categories of
endomorphisms of the units. -/
def weakEquivalences : MorphismProperty (CentralCat.{w, u} k ι E) :=
  fun _ _ Φ => ∀ i, (LinearGrayCat.Functor.endMap Φ.functor i).IsEquivalence

instance : (weakEquivalences (k := k) (ι := ι) (E := E)).IsMultiplicative where
  id_mem X i := inferInstanceAs (𝟭 (X.toGrayCat.EndUnit i)).IsEquivalence
  comp_mem Φ Ψ h h' i := by
    have := h i
    have := h' i
    exact Functor.isEquivalence_of_iso (endMapCompIso Φ Ψ i).symm

/-- Let `X` be a linear Gray category with a central functor from `E`, and `B i` the braided
category of endomorphisms of the unit of its object `i`.  A morphism `x` from `i` to `j` is an
*`E`-Witt equivalence* from `B j` to `B i` when the central functor makes both nondegenerate over
`E` and the category of endomorphisms of `x` is an `E`-Witt equivalence between them: the two act on
it by the tensor product with `x`, and the central functor identifies the two functors from `E`.
Over an algebraically closed field of characteristic zero, two braided fusion categories whose Müger
centre is `sVect` are the endomorphisms at the ends of one, for `E` the category `sVect`, exactly
when they are Witt equivalent over it:
`HigherFusion.WittContextSanity.exists_isWittEquivalence_iff`.

See more: dhjnppry-classification-fusion-2 p.55
See more: dhjnppry-classification-fusion-2 p.31
Convention: the source's 1-equivalence between two braided multifusion categories is a morphism `x` of a 3-category in which these are the endomorphisms of units, and its multifusion category is that of the endomorphisms of `x`; `x : hom i j` runs from `B j` to `B i`; any field and any `E`. -/
structure IsWittEquivalence (X : CentralCat.{w, u} k ι E) {i j : ι} (x : X.toGrayCat.hom i j) :
    Prop where
  /-- The target is nondegenerate over `E`. -/
  isNondegenerateOver_left : IsNondegenerateOver k (X.central.fn i)
  /-- The source is nondegenerate over `E`. -/
  isNondegenerateOver_right : IsNondegenerateOver k (X.central.fn j)
  /-- The endomorphisms of `x` are a Witt equivalence between them. -/
  isWittEquivalenceOver : IsWittEquivalenceOver k (X.central.fn j) (X.central.fn i)
    (X.toGrayCat.centralLeft x) (X.toGrayCat.centralRight x) (X.central.centreIso x)

end CentralCat

variable (k)

/-- **The 4-groupoid `Witt(sVect)`** of braided fusion categories with an equivalence of `sVect`
with their Müger centre, and of `sVect`-Witt equivalences, as a simplicial category.  An
`n`-simplex, with `n + 1` such categories `B 0, …, B n`, is a linear Gray category on the objects
`0, …, n` with a central functor from `sVect`, such that

* the unit of each object `i` generates the 2-category of endomorphisms of `i`, that of the modules
  over the braided category `B i` of endomorphisms of the unit;
* there are morphisms from each `i` to each `j`, all `sVect`-Witt equivalences from `B j` to `B i`,
  so the functor from `sVect` to `B i` is an equivalence with its Müger centre;
* the 2-categories of morphisms have semisimple categories of 1-morphisms, adjoints and duals.

The simplices with given `n` (objects if `n = 0`, 1-morphisms if `n = 1`) form a category.  Its
morphisms, the weak equivalences, are the functors compatible with those from `sVect` that are
braided equivalences on `B 0, …, B n`; as every morphism from `i` to `j` generates the others, they
are then equivalences on all 2-categories of morphisms, up to sums and condensations.

The source defines `Witt(sVect)` as the fibre at `sVect` of the Müger centre `Z_2` on the 4-groupoid
of objects of the Morita 4-category of braided multifusion categories.  The realisation of this
simplicial category is that homotopy fibre.  This is proved for `k : Type 1`, although the
Convention line still calls it cited:
`HigherFusion.WittContext.isHomotopyPullback_moritaObjects`.  Over algebraically closed fields of
characteristic zero, what the source says of the objects and 1-morphisms holds:

* two braided fusion categories with Müger centre `sVect` are the ends of a 1-simplex exactly when
  there is an `sVect`-Witt equivalence between them
  (`WittEnds.exists_ends_iff_isWittEquivalenceOver`);
* two 1-simplices with a common end have a composite (`WittEnds.exists_composite`);
* the simplicial category is the Čech nerve of the map `[-]` from its objects to its realisation
  (`RefinedNotions.WittSpace.isWeakEquivalence_toLifts_wittClass`), so the paths of the realisation
  between two objects are the Witt equivalences between them
  (`RefinedNotions.WittSpace.exists_isWeakEquivalence_wittEquivalences`).

See more: dhjnppry-classification-fusion-2 p.9
See more: dhjnppry-classification-fusion-2 p.45
See more: dhjnppry-classification-fusion-2 p.55
See more: dhjnppry-classification-fusion-2 p.31
Convention: for the fibre of `Z_2` a simplicial category with that realisation (cited, not proved): the Čech nerve of `[-]` from `BMF1C^ndeg(sVect)` (p.9), onto components; semistrict, 2-morphisms invertible or not, up to sums and condensations, no zero objects; `x ⊗ y` is `y`, then `x`; any field; level `n` has `n + 1` braided categories with all Witt equivalences between them, and weak equivalences (functors that are equivalences on the braided categories); a path from `B 0` to `B 1` is a Witt equivalence, up to Morita equivalence; categories stand for their 2-categories of modules. -/
def WittContext : SimplicialCat.{max 1 u, max (u + 1) w} where
  obj n := .of <| InducedWideCategory (CentralCat.{w, u} k (Fin (n.unop.len + 1)) (SuperVec k).1)
    (fun X : {X : CentralCat.{w, u} k (Fin (n.unop.len + 1)) (SuperVec k).1 //
      (∀ i, (X.toGrayCat.hom i i).Generates fun _ : PUnit.{1} => X.toGrayCat.unit i) ∧
      (∀ i j, Nonempty (X.toGrayCat.hom i j) ∧ ∀ x y : X.toGrayCat.hom i j,
        X.IsWittEquivalence x ∧ Linear.IsFiniteSemisimple k (x ⟶ y) ∧
          ∀ f : x ⟶ y, HasAdjoints f) ∧
      X.toGrayCat.HasDuals} => X.1) CentralCat.weakEquivalences
  map φ :=
    let f := φ.unop.toOrderHom
    Functor.toCatHom
      { obj X := ⟨X.1.reindex f, fun i => X.2.1 (f i),
          fun i j => ⟨(X.2.2.1 (f i) (f j)).1, fun x y =>
            let h := (X.2.2.1 (f i) (f j)).2 x y
            ⟨⟨h.1.1, h.1.2, h.1.3⟩, h.2⟩⟩, fun x => X.2.2.2 x⟩
        map Φ := ⟨CentralCat.reindexHom f Φ.1, fun i => Φ.2 (f i)⟩ }
  map_id _ := rfl
  map_comp _ _ := rfl

namespace WittContext

variable {k} {m n : ℕ}

/-- The linear Gray category of a simplex, with its central functor from super vector spaces. -/
abbrev toCentralCat (X : WittContext.{w, u} k n) :
    CentralCat.{w, u} k (Fin (n + 1)) (SuperVec k).1 := X.1

/-- Restriction along any map of sets of objects. -/
def reindex (f : Fin (m + 1) → Fin (n + 1)) : WittContext.{w, u} k n ⥤ WittContext.{w, u} k m where
  obj X := ⟨(toCentralCat X).reindex f, fun i => X.2.1 (f i),
    fun i j => ⟨(X.2.2.1 (f i) (f j)).1, fun x y =>
      let h := (X.2.2.1 (f i) (f j)).2 x y
      ⟨⟨h.1.1, h.1.2, h.1.3⟩, h.2⟩⟩, fun x => X.2.2.2 x⟩
  map Φ := ⟨CentralCat.reindexHom f Φ.1, fun i => Φ.2 (f i)⟩

/-- Precomposition of the central functors with the parity of super vector spaces. -/
def parityAction (n : ℕ) : IdInvolution (WittContext.{w, u} k n) where
  app X := ⟨(CentralCat.twist (parity k)).app (toCentralCat X), fun i =>
    inferInstanceAs (𝟭 ((toCentralCat X).toGrayCat.EndUnit i)).IsEquivalence⟩
  naturality Φ := InducedWideCategory.Hom.ext ((CentralCat.twist (parity k)).naturality Φ.1)
  square X := InducedWideCategory.Hom.ext ((CentralCat.twist (parity k)).square (toCentralCat X))

end WittContext

end HigherFusion
