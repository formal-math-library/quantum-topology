import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechImage
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.Labelled
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.InfinityCat.Replacement.Pullback

/-!
# Descent along the tuples of maps out of a family of objects

Let `a i` be objects of a category `B` and `r : K ⟶ N B` a map from a quasicategory.  For a
simplex with a label `i` at each position the simplices of `K` with maps from the objects of its
labels form a diagram over `K`.  CoCartesian sections over the vertices whose image receives a map
from some `a i` descend along its replacement: locally one of these maps prepends to every tuple.

## Main definitions and results

* `DerivedGeometry.elementTuples a`, `DerivedGeometry.tupleSlices r a`.
* `DerivedGeometry.tupleSlicesMap`: base change.
* `DerivedGeometry.descends_lift_tupleSlices`, `DerivedGeometry.descends_tupleSlices`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat Limits
open MonoidalCategory CartesianMonoidalCategory
open InfinityCat.MarkedPair (Descends)
open InfinityCat.MappingFamily (toBase)

namespace DerivedGeometry

variable {B Λ : Type (u + 1)} [Category.{u} B] (a : Λ → B)

/-- Simplices with a label at each position. -/
abbrev LabelledSimplex (Λ : Type (u + 1)) : Type (u + 1) :=
  LabelledIndex.{u + 1} (AsSmall.down : AsSmall.{u + 1} SimplexCategory ⥤ SimplexCategory) Λ

/-- The tuples of maps from the objects of the labels of a simplex. -/
def elementTuplesAt (j : LabelledSimplex Λ) : B ⥤ Type (u + 1) where
  obj x := {t : Fin ((AsSmall.down.obj j.obj).len + 1) → Σ i, (a i ⟶ x) //
    ∀ p, (t p).1 = j.label p}
  map f := ↾fun t => ⟨fun p => ⟨(t.1 p).1, (t.1 p).2 ≫ f⟩, t.2⟩
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun t => Subtype.ext (funext fun p => ?_)
    exact congrArg (Sigma.mk (t.1 p).1) (Category.comp_id (t.1 p).2)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun t => Subtype.ext (funext fun p => ?_)
    exact congrArg (Sigma.mk (t.1 p).1) (Category.assoc (t.1 p).2 f g).symm

/-- The tuples are contravariant in the labelled simplex. -/
def elementTuples : (LabelledSimplex Λ)ᵒᵖ ⥤ B ⥤ Type (u + 1) where
  obj j := elementTuplesAt a j.unop
  map g :=
    { app := fun _ => ↾fun t => ⟨fun p => t.1 ((AsSmall.down.map g.unop.1).toOrderHom p),
        fun p => (t.2 _).trans (g.unop.2 p)⟩
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A new position with a given label, before the others. -/
def shiftLabel (l : Λ) : LabelledSimplex Λ ⥤ LabelledSimplex Λ where
  obj j := ⟨AsSmall.up.obj (shiftSimplex.obj (AsSmall.down.obj j.obj)),
    Fin.cases (motive := fun _ => Λ) l j.label⟩
  map {j k} g := ⟨AsSmall.up.map (shiftSimplex.map (AsSmall.down.map g.1)), fun p => by
    induction p using Fin.cases with
    | zero => rfl
    | succ p => exact g.2 p⟩
  map_id j := Subtype.ext (by
    change AsSmall.up.map (shiftSimplex.map (AsSmall.down.map (𝟙 j.obj))) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact AsSmall.up.map_id _)
  map_comp f g := Subtype.ext (by
    change AsSmall.up.map (shiftSimplex.map (AsSmall.down.map (f.1 ≫ g.1))) = _
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    exact AsSmall.up.map_comp _ _)

/-- The simplex with one label. -/
def singleLabel (l : Λ) : LabelledSimplex Λ := ⟨AsSmall.up.obj ⦋0⦌, fun _ => l⟩

/-- The old positions. -/
def shiftLabelSucc (l : Λ) : 𝟭 (LabelledSimplex Λ) ⟶ shiftLabel l where
  app j := ⟨AsSmall.up.map (shiftSimplexSucc.app (AsSmall.down.obj j.obj)), fun _ => rfl⟩
  naturality _ _ _ := Subtype.ext (ULift.ext _ _ rfl)

/-- The new position. -/
def shiftLabelZero (l : Λ) :
    (Functor.const (LabelledSimplex Λ)).obj (singleLabel l) ⟶ shiftLabel l where
  app j := ⟨AsSmall.up.map (shiftSimplexZero.app (AsSmall.down.obj j.obj)), fun _ => rfl⟩
  naturality _ _ _ := Subtype.ext (ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun _ => rfl))))

variable {K K' X S : SSet.{u + 1}} (r : K ⟶ nerve B)

/-- The simplices of `K` with tuples of maps to their images, as a diagram. -/
def tupleSlices : (LabelledSimplex Λ)ᵒᵖ ⥤ SSet.{u + 1} where
  obj j := (nerveElements r ((elementTuples a).obj j)).left
  map g := (elementsOverMap r ((elementTuples a).map g)).left
  map_id j := by rw [CategoryTheory.Functor.map_id, elementsOverMap_id]; rfl
  map_comp g h := by rw [CategoryTheory.Functor.map_comp, elementsOverMap_comp]; rfl

/-- The underlying simplices. -/
def tupleSlicesBase : tupleSlices a r ⟶ (Functor.const _).obj K where
  app j := (nerveElements r ((elementTuples a).obj j)).hom
  naturality _ _ g := (Over.w (elementsOverMap r ((elementTuples a).map g))).trans
    (Category.comp_id _).symm

/-- Base change of the tuples along a map to `K`. -/
def tupleSlicesMap (p : K' ⟶ K) (r' : K' ⟶ nerve B) (h : p ≫ r = r') :
    tupleSlices a r' ⟶ tupleSlices a r where
  app j := pullback.lift (pullback.fst _ _ ≫ p) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans pullback.condition))
  naturality i j g := by
    refine pullback.hom_ext ?_ ?_
    · simp only [tupleSlices, elementsOverMap, Over.homMk_left, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
    · simp only [tupleSlices, elementsOverMap, Over.homMk_left, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc]

/-- Base change lies over the map of the bases. -/
theorem tupleSlicesMap_base (p : K' ⟶ K) (r' : K' ⟶ nerve B) (h : p ≫ r = r')
    (j : (LabelledSimplex Λ)ᵒᵖ) :
    (tupleSlicesMap a r p r' h).app j ≫ (tupleSlicesBase a r).app j =
      (tupleSlicesBase a r').app j ≫ p :=
  pullback.lift_fst _ _ _

section Prepend

variable (l : Λ) (σ : K ⟶ (nerveElements r (elementTuplesAt a (singleLabel l))).left)
  (hσ : σ ≫ (nerveElements r (elementTuplesAt a (singleLabel l))).hom = 𝟙 K)

/-- The unique map to the elements of a point. -/
def toPointElements (F : B ⥤ Type (u + 1)) : F ⟶ (Functor.const B).obj PUnit.{u + 2} where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := rfl

/-- Prepending a map to a tuple. -/
def consTuple (j : LabelledSimplex Λ) :
    elementPairs (toPointElements (elementTuplesAt a j))
        (toPointElements (elementTuplesAt a (singleLabel l))) ⟶
      elementTuplesAt a ((shiftLabel l).obj j) where
  app x := ↾fun t =>
    ⟨Fin.cases (motive := fun _ => Σ i, (a i ⟶ x)) (t.1.2.1 0) t.1.1.1, fun p => by
      induction p using Fin.cases with
      | zero => exact t.1.2.2 0
      | succ p => exact t.1.1.2 p⟩
  naturality x y f := ConcreteCategory.hom_ext _ _ fun t => Subtype.ext (funext fun p => by
    induction p using Fin.cases <;> rfl)

include hσ in
/-- A section over `K` gives a point over every tuple. -/
theorem prepend_condition (j : LabelledSimplex Λ) :
    𝟙 _ ≫ (elementsOverMap r (toPointElements (elementTuplesAt a j))).left =
      ((nerveElements r (elementTuplesAt a j)).hom ≫ σ) ≫
        (elementsOverMap r (toPointElements (elementTuplesAt a (singleLabel l)))).left := by
  refine (Category.id_comp _).trans ?_
  ext ⟨n⟩ z
  obtain ⟨s, x, rfl⟩ := exists_elementsOverMk r z
  obtain ⟨s', y, hy⟩ := exists_elementsOverMk r (σ.app (op n) s)
  obtain rfl : s' = s := by
    rw [← fst_elementsOverMk r s' y, ← hy]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op n)) s
  refine (elementsOverMap_mk r _ s' x).trans (Eq.trans ?_ (congrArg
    ((elementsOverMap r (toPointElements (elementTuplesAt a (singleLabel l)))).left.app (op n))
    ((congrArg (σ.app (op n)) (fst_elementsOverMk r s' x)).trans hy)).symm)
  exact (elementsOverMap_mk r _ s' y).symm

/-- Tuples with the chosen map prepended. -/
def prependAt (j : LabelledSimplex Λ) : (nerveElements r (elementTuplesAt a j)).left ⟶
    (nerveElements r (elementTuplesAt a ((shiftLabel l).obj j))).left :=
  pullback.lift (𝟙 _) ((nerveElements r (elementTuplesAt a j)).hom ≫ σ)
      (prepend_condition a r l σ hσ j) ≫
    elementsOverPair r _ _ (consTuple a l j)

/-- Its value at a tuple. -/
theorem prependAt_mk (j : LabelledSimplex Λ) {n : SimplexCategory} (s : K.obj (op n))
    (x : (elementTuplesAt a j).obj ((r.app (op n) s).obj 0))
    (y : (elementTuplesAt a (singleLabel l)).obj ((r.app (op n) s).obj 0))
    (hy : σ.app (op n) s = elementsOverMk r _ s y) :
    (prependAt a r l σ hσ j).app (op n) (elementsOverMk r _ s x) =
      elementsOverMk r _ s ((consTuple a l j).app _ ⟨(x, y), rfl⟩) := by
  have h : (pullback.lift (𝟙 _) ((nerveElements r (elementTuplesAt a j)).hom ≫ σ)
      (prepend_condition a r l σ hσ j)).app (op n) (elementsOverMk r _ s x) =
        (elementPairsComparison r _ _).app (op n)
          (elementsOverMk r (elementPairs _ _) s ⟨(x, y), rfl⟩) := by
    refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext
      (SSet.yonedaEquiv.injective ?_) (SSet.yonedaEquiv.injective ?_)) <;>
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    · refine Eq.trans ?_ (comparison_fst r _ _ s _).symm
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_fst _ _ (prepend_condition a r l σ hσ j)) (op n))
        (elementsOverMk r _ s x) :)
    · refine Eq.trans ?_ (comparison_snd r _ _ s _).symm
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_snd _ _ (prepend_condition a r l σ hσ j)) (op n))
        (elementsOverMk r _ s x) :).trans ?_
      exact (congrArg (σ.app (op n)) (fst_elementsOverMk r s x)).trans hy
  refine (congrArg ((elementsOverPair r _ _ _).app (op n)) h).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (elementPairsComparison_elementsOverPair r _ _ (consTuple a l j)) (op n)) _).trans ?_
  exact elementsOverMap_mk r _ s _

include hσ in
/-- The element of the section at a simplex. -/
theorem exists_section_mk {n : SimplexCategory} (s : K.obj (op n)) :
    ∃ y, σ.app (op n) s = elementsOverMk r (elementTuplesAt a (singleLabel l)) s y := by
  obtain ⟨s', y, hy⟩ := exists_elementsOverMk r (σ.app (op n) s)
  obtain rfl : s' = s := by
    rw [← fst_elementsOverMk r s' y, ← hy]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op n)) s
  exact ⟨y, hy⟩

/-- Prepending the chosen map, as a map of diagrams. -/
def prepend : tupleSlices a r ⟶ (shiftLabel l).op ⋙ tupleSlices a r where
  app j := prependAt a r l σ hσ j.unop
  naturality i j g := by
    ext ⟨n⟩ z
    obtain ⟨s, x, rfl⟩ := exists_elementsOverMk r z
    obtain ⟨y, hy⟩ := exists_section_mk a r l σ hσ s
    change (prependAt a r l σ hσ j.unop).app (op n)
        ((elementsOverMap r ((elementTuples a).map g)).left.app (op n) (elementsOverMk r _ s x)) =
      (elementsOverMap r ((elementTuples a).map ((shiftLabel l).op.map g))).left.app (op n)
        ((prependAt a r l σ hσ i.unop).app (op n) (elementsOverMk r _ s x))
    refine (congrArg ((prependAt a r l σ hσ j.unop).app (op n))
      (elementsOverMap_mk r _ s x)).trans ((prependAt_mk a r l σ hσ j.unop s _ y hy).trans ?_)
    refine Eq.trans ?_ ((congrArg ((elementsOverMap r _).left.app (op n))
      (prependAt_mk a r l σ hσ i.unop s x y hy)).trans (elementsOverMap_mk r _ s _)).symm
    refine congrArg (elementsOverMk r _ s) (Subtype.ext (funext fun p => ?_))
    induction p using Fin.cases <;> rfl

variable [Quasicategory S] {q : X ⟶ S}

include hσ in
/-- With a section, sections descend along the tuples. -/
theorem descends_tupleSlices_of_section (hq : InnerFibration q) (v : K ⟶ S) :
    Descends q v (replacement.desc (tupleSlicesBase a r)) := by
  refine replacement.descends_of_shift hq v _ (shiftLabel l) (shiftLabelSucc l)
    (shiftLabelZero l) (prepend a r l σ hσ) σ hσ ?_ ?_ ?_
  · intro j
    ext ⟨n⟩ z
    obtain ⟨s, x, rfl⟩ := exists_elementsOverMk r z
    obtain ⟨y, hy⟩ := exists_section_mk a r l σ hσ s
    change (elementsOverMap r ((elementTuples a).map ((shiftLabelSucc l).app j.unop).op)).left.app
      (op n) ((prependAt a r l σ hσ j.unop).app (op n) (elementsOverMk r _ s x)) =
        elementsOverMk r _ s x
    refine (congrArg ((elementsOverMap r _).left.app (op n))
      (prependAt_mk a r l σ hσ j.unop s x y hy)).trans ((elementsOverMap_mk r _ s _).trans ?_)
    rfl
  · intro j
    ext ⟨n⟩ z
    obtain ⟨s, x, rfl⟩ := exists_elementsOverMk r z
    obtain ⟨y, hy⟩ := exists_section_mk a r l σ hσ s
    change (elementsOverMap r ((elementTuples a).map ((shiftLabelZero l).app j.unop).op)).left.app
      (op n) ((prependAt a r l σ hσ j.unop).app (op n) (elementsOverMk r _ s x)) =
        σ.app (op n) ((pullback.fst r _).app (op n) (elementsOverMk r _ s x))
    refine (congrArg ((elementsOverMap r _).left.app (op n))
      (prependAt_mk a r l σ hσ j.unop s x y hy)).trans ((elementsOverMap_mk r _ s _).trans ?_)
    refine Eq.trans ?_ ((congrArg (σ.app (op n)) (fst_elementsOverMk r s x)).trans hy).symm
    refine congrArg (elementsOverMk r _ s) (Subtype.ext (funext fun p => ?_))
    obtain rfl : p = 0 := Fin.eq_zero p
    rfl
  · intro j
    refine (Category.assoc _ _ _).trans ((congrArg (pullback.lift _ _ _ ≫ ·)
      (elementsOverPair_hom r _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_))
    exact (congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans (Category.id_comp _)

end Prepend

variable [Quasicategory K] [Quasicategory S] {q : X ⟶ S}

/-- The vertices whose image receives a map from one of the objects. -/
abbrev receivingVertices : Set (K _⦋0⦌) :=
  {z | ∃ i, Nonempty (a i ⟶ ((r.app (op ⦋0⦌) z : ComposableArrows B 0).obj 0))}

omit [Quasicategory K] in
/-- The underlying simplices of tuples are over receiving vertices. -/
theorem range_desc_tupleSlices_le :
    Subcomplex.range (replacement.desc (tupleSlicesBase a r)) ≤
      InfinityCat.fullSubcomplex K (receivingVertices a r) := by
  rintro n _ ⟨t, rfl⟩ v
  let t' : ReplacementSimplex (tupleSlices a r) n.unop := t
  obtain ⟨s, x, hx⟩ := exists_elementsOverMk r
    (((tupleSlices a r).obj _).map v.op t'.value :
      (nerveElements r (elementTuplesAt a (t'.chain.obj (Fin.last _)))).left.obj (op ⦋0⦌))
  have hs : K.map v.op ((replacement.desc (tupleSlicesBase a r)).app n t) = s := by
    refine (NatTrans.naturality_apply ((tupleSlicesBase a r).app _) v.op t'.value).symm.trans ?_
    exact (congrArg ((pullback.fst r _).app (op ⦋0⦌)) hx).trans (fst_elementsOverMk r s x)
  change K.map v.op _ ∈ receivingVertices a r
  rw [hs]
  exact ⟨(x.1 0).1, ⟨(x.1 0).2⟩⟩

/-- **CoCartesian sections over the receiving vertices descend along the tuples.** -/
theorem descends_lift_tupleSlices (hq : IsCoCartesianFibration q)
    (v : (InfinityCat.fullSubcomplex K (receivingVertices a r) : SSet.{u + 1}) ⟶ S) :
    Descends q v (Subcomplex.lift (replacement.desc (tupleSlicesBase a r))
      (range_desc_tupleSlices_le a r)) := by
  let W := InfinityCat.fullSubcomplex K (receivingVertices a r)
  refine MarkedPair.descends_of_forall_slice hq _ fun z => descends_toBase_lift _ _ _ _ hq.1 _ ?_
  obtain ⟨i, ⟨f⟩⟩ : z.1 ∈ receivingVertices a r := by simpa using z.2 (𝟙 _)
  let p : altSlice (const z : Δ[0] ⟶ (W : SSet.{u + 1})) ⟶ K := altSlice.forget _ ≫ W.ι
  obtain ⟨x, hx⟩ : ∃ x : (nerveElements r (elementTuplesAt a (singleLabel i))).left _⦋0⦌,
      (nerveElements r (elementTuplesAt a (singleLabel i))).hom.app _ x = z.1 :=
    ⟨elementsOverMk r _ z.1 ⟨fun _ => ⟨i, f⟩, fun _ => rfl⟩, fst_elementsOverMk r _ _⟩
  obtain ⟨τ, hτ⟩ := exists_lift_of_isStronglyInitial (leftFibrations_elementsOver r _) p
    (HomInitial.isStronglyInitial_identity z) x
    (hx.trans (congrArg Subtype.val (SSet.yonedaEquiv_const z)).symm)
  refine replacement.descends_toBase p hq.1 _ (tupleSlicesMap a r p (p ≫ r) rfl)
    (fun j => tupleSlicesMap_base a r p _ rfl j) ?_ ?_ ?_
  · intro j n s t hs ht
    refine elementsOver_ext (p ≫ r) ht ?_
    have h := fun w => ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_snd (pullback.fst (p ≫ r) (nerveMap (CategoryOfElements.π
        ((elementTuples a).obj j))) ≫ p) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans pullback.condition)) n) w
    exact (h s).symm.trans ((congrArg _ hs).trans (h t))
  · rintro j ⟨n⟩ w y hy
    obtain ⟨s, x, rfl⟩ := exists_elementsOverMk r w
    obtain rfl : s = p.app (op n) y := (fst_elementsOverMk r s x).symm.trans hy
    refine ⟨elementsOverMk (p ≫ r) _ y x, ?_, fst_elementsOverMk (p ≫ r) y x⟩
    refine elementsOver_ext r ?_ ?_
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
        (pullback.fst (p ≫ r) (nerveMap (CategoryOfElements.π ((elementTuples a).obj j))) ≫ p)
        (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition)) (op n))
        (elementsOverMk (p ≫ r) _ y x) :).trans ?_
      exact (congrArg (p.app (op n)) (fst_elementsOverMk (p ≫ r) y x)).trans
        (fst_elementsOverMk r _ _).symm
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd
        (pullback.fst (p ≫ r) (nerveMap (CategoryOfElements.π ((elementTuples a).obj j))) ≫ p)
        (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition)) (op n))
        (elementsOverMk (p ≫ r) _ y x) :).trans ?_
      exact (snd_elementsOverMk (p ≫ r) y x).trans (snd_elementsOverMk r _ _).symm
  · refine descends_tupleSlices_of_section a (p ≫ r) i
      (pullback.lift (𝟙 _) (τ ≫ pullback.snd _ _) ?_) (pullback.lift_fst _ _ _) hq.1 _
    refine (Category.id_comp _).trans ((congrArg (· ≫ r) hτ.symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (τ ≫ ·) pullback.condition).trans
      (Category.assoc _ _ _).symm)

/-- **Descent along the tuples** when sections descend from the receiving vertices. -/
theorem descends_tupleSlices (hq : IsCoCartesianFibration q) (v : K ⟶ S)
    (h : Descends q v (InfinityCat.fullSubcomplex K (receivingVertices a r)).ι) :
    Descends q v (replacement.desc (tupleSlicesBase a r)) := by
  have h' := MarkedPair.Descends.comp h (descends_lift_tupleSlices a r hq
    ((InfinityCat.fullSubcomplex K (receivingVertices a r)).ι ≫ v))
  rwa [Subcomplex.lift_ι] at h'

end DerivedGeometry

end
