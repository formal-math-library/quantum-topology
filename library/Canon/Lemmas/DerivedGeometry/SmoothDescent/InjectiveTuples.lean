import Canon.Lemmas.DerivedGeometry.SmoothDescent.ElementTuples
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Descent along the tuples of maps out of a family of objects, with injective maps

The tuples of maps out of a family of objects form a diagram on the simplices with labels.  Sections
that descend along it descend along its restriction to the injective maps of simplices, so no
restriction to a diagonal is needed.

## Main definitions and results

* `DerivedGeometry.injectiveLabels`: the injective maps of labelled simplices.
* `DerivedGeometry.injectiveSlices`: the diagram on them.
* `DerivedGeometry.descends_injectiveSlices`: descent.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat Limits
open MonoidalCategory CartesianMonoidalCategory
open InfinityCat.MarkedPair (Descends)
open InfinityCat.MappingFamily (toBase)

namespace DerivedGeometry

variable {B Λ : Type (u + 1)} [Category.{u} B] (a : Λ → B)

variable (Λ) in
/-- The injective maps of labelled simplices. -/
def injectiveLabels : MorphismProperty (LabelledSimplex Λ) := fun _ _ g =>
  Function.Injective (AsSmall.down.map g.1).toOrderHom

instance isMultiplicative_injectiveLabels : (injectiveLabels Λ).IsMultiplicative where
  id_mem _ _ _ h := h
  comp_mem _ _ hf hg _ _ h := hf (hg h)

/-- A new position with a given label keeps injective maps. -/
theorem injectiveLabels_shiftLabel {l : Λ} {i j : LabelledSimplex Λ} {g : i ⟶ j}
    (hg : injectiveLabels Λ g) : injectiveLabels Λ ((shiftLabel l).map g) := by
  intro p p' h
  induction p using Fin.cases with
  | zero =>
    induction p' using Fin.cases with
    | zero => rfl
    | succ p' => exact absurd h.symm (Fin.succ_ne_zero _)
  | succ p =>
    induction p' using Fin.cases with
    | zero => exact absurd h (Fin.succ_ne_zero _)
    | succ p' => exact congrArg Fin.succ (hg (Fin.succ_injective _ h))

/-- The diagram of labelled simplices and injective maps. -/
abbrev InjectiveSimplex (Λ : Type (u + 1)) : Type (u + 1) :=
  WideSubcategory (injectiveLabels Λ)

/-- A new position with a given label, for injective maps. -/
def injectiveShift (l : Λ) : InjectiveSimplex Λ ⥤ InjectiveSimplex Λ where
  obj j := ⟨(shiftLabel l).obj j.obj⟩
  map g := ⟨(shiftLabel l).map g.1, injectiveLabels_shiftLabel g.2⟩
  map_id j := WideSubcategory.hom_ext _ ((shiftLabel l).map_id j.obj)
  map_comp g h := WideSubcategory.hom_ext _ ((shiftLabel l).map_comp g.1 h.1)

/-- The old positions. -/
def injectiveShiftSucc (l : Λ) : 𝟭 (InjectiveSimplex Λ) ⟶ injectiveShift l where
  app j := ⟨(shiftLabelSucc l).app j.obj, fun _ _ h => Fin.succ_injective _ h⟩
  naturality _ _ g := WideSubcategory.hom_ext _ ((shiftLabelSucc l).naturality g.1)

/-- The new position. -/
def injectiveShiftZero (l : Λ) : (Functor.const (InjectiveSimplex Λ)).obj ⟨singleLabel l⟩ ⟶
    injectiveShift l where
  app j := ⟨(shiftLabelZero l).app j.obj, fun p p' _ => Subsingleton.elim (α := Fin 1) p p'⟩
  naturality _ _ g := WideSubcategory.hom_ext _ ((shiftLabelZero l).naturality g.1)

variable {K K' X S : SSet.{u + 1}} (r : K ⟶ nerve B)

/-- The simplices of `K` with tuples of maps to their images, and injective maps. -/
abbrev injectiveSlices : (InjectiveSimplex Λ)ᵒᵖ ⥤ SSet.{u + 1} :=
  (wideSubcategoryInclusion (injectiveLabels Λ)).op ⋙ tupleSlices a r

/-- The underlying simplices. -/
abbrev injectiveSlicesBase : injectiveSlices a r ⟶ (Functor.const _).obj K where
  app j := (tupleSlicesBase a r).app (op j.unop.obj)
  naturality _ _ g := (tupleSlicesBase a r).naturality g.unop.1.op

section Prepend

variable (l : Λ) (σ : K ⟶ (nerveElements r (elementTuplesAt a (singleLabel l))).left)
  (hσ : σ ≫ (nerveElements r (elementTuplesAt a (singleLabel l))).hom = 𝟙 K)

/-- Without its first map a tuple with a map prepended is the tuple. -/
theorem prependAt_succ (j : LabelledSimplex Λ) :
    prependAt a r l σ hσ j ≫ (tupleSlices a r).map ((shiftLabelSucc l).app j).op = 𝟙 _ := by
  ext ⟨n⟩ z
  obtain ⟨s, x, rfl⟩ := exists_elementsOverMk r z
  obtain ⟨y, hy⟩ := exists_section_mk a r l σ hσ s
  exact (congrArg
    ((elementsOverMap r ((elementTuples a).map ((shiftLabelSucc l).app j).op)).left.app (op n))
      (prependAt_mk a r l σ hσ j s x y hy)).trans (elementsOverMap_mk r _ s _)

/-- Its first map is the chosen one. -/
theorem prependAt_zero (j : LabelledSimplex Λ) :
    prependAt a r l σ hσ j ≫ (tupleSlices a r).map ((shiftLabelZero l).app j).op =
      (tupleSlicesBase a r).app (op j) ≫ σ := by
  ext ⟨n⟩ z
  obtain ⟨s, x, rfl⟩ := exists_elementsOverMk r z
  obtain ⟨y, hy⟩ := exists_section_mk a r l σ hσ s
  refine ((congrArg ((elementsOverMap r ((elementTuples a).map
    ((shiftLabelZero l).app j).op)).left.app (op n)) (prependAt_mk a r l σ hσ j s x y hy)).trans
      (elementsOverMap_mk r _ s _)).trans
        (Eq.trans ?_ ((congrArg (σ.app (op n)) (fst_elementsOverMk r s x)).trans hy).symm)
  refine congrArg (elementsOverMk r _ s) (Subtype.ext (funext fun p => ?_))
  obtain rfl : p = 0 := Fin.eq_zero p
  rfl

/-- Prepending keeps the underlying simplices. -/
theorem prependAt_base (j : LabelledSimplex Λ) :
    prependAt a r l σ hσ j ≫ (tupleSlicesBase a r).app (op ((shiftLabel l).obj j)) =
      (tupleSlicesBase a r).app (op j) := by
  refine (Category.assoc _ _ _).trans ((congrArg (pullback.lift _ _ _ ≫ ·)
    (elementsOverPair_hom r _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_))
  exact (congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans (Category.id_comp _)

variable [Quasicategory S] {q : X ⟶ S}

include hσ in
/-- With a section, sections descend along the tuples and injective maps. -/
theorem descends_injectiveSlices_of_section (hq : InnerFibration q) (v : K ⟶ S) :
    Descends q v (replacement.desc (injectiveSlicesBase a r)) :=
  replacement.descends_of_shift hq v _ (injectiveShift l) (injectiveShiftSucc l)
    (injectiveShiftZero l)
    { app j := (prepend a r l σ hσ).app (op j.unop.obj)
      naturality _ _ g := (prepend a r l σ hσ).naturality g.unop.1.op } σ hσ
    (fun j => prependAt_succ a r l σ hσ j.unop.obj) (fun j => prependAt_zero a r l σ hσ j.unop.obj)
    fun j => prependAt_base a r l σ hσ j.unop.obj

end Prepend

/-- Base change of tuples is a pullback. -/
theorem isPullback_tupleSlicesMap (p : K' ⟶ K) (r' : K' ⟶ nerve B) (h : p ≫ r = r')
    (j : (LabelledSimplex Λ)ᵒᵖ) :
    IsPullback ((tupleSlicesMap a r p r' h).app j) ((tupleSlicesBase a r').app j)
      ((tupleSlicesBase a r).app j) p := by
  have e : (tupleSlicesMap a r p r' h).app j ≫ pullback.snd r _ = pullback.snd r' _ :=
    pullback.lift_snd _ _ _
  refine IsPullback.of_right (h₁₂ := pullback.snd r _) (h₂₂ := r) (v₁₃ := nerveMap
    (CategoryOfElements.π ((elementTuples a).obj j))) ?_ (tupleSlicesMap_base a r p r' h j)
    (IsPullback.of_hasPullback r _).flip
  subst h
  exact Eq.mpr (congrArg (IsPullback · _ _ _) e) (IsPullback.of_hasPullback (p ≫ r) _).flip

variable [Quasicategory K] [Quasicategory S] {q : X ⟶ S}

omit [Quasicategory K] [Quasicategory S] in
/-- The underlying simplices of tuples are over receiving vertices. -/
theorem range_desc_injectiveSlices_le :
    Subcomplex.range (replacement.desc (injectiveSlicesBase a r)) ≤
      InfinityCat.fullSubcomplex K (receivingVertices a r) := by
  rintro n _ ⟨t, rfl⟩
  let t' : ReplacementSimplex (injectiveSlices a r) n.unop := t
  exact range_desc_tupleSlices_le a r n ⟨({ chain := t'.chain ⋙ wideSubcategoryInclusion _
                                            value := t'.value } :
    ReplacementSimplex (tupleSlices a r) n.unop), rfl⟩

/-- **CoCartesian sections over the receiving vertices descend along the tuples and injective
maps.** -/
theorem descends_lift_injectiveSlices (hq : IsCoCartesianFibration q)
    (v : (InfinityCat.fullSubcomplex K (receivingVertices a r) : SSet.{u + 1}) ⟶ S) :
    Descends q v (Subcomplex.lift (replacement.desc (injectiveSlicesBase a r))
      (range_desc_injectiveSlices_le a r)) := by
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
  have hpb (j : (InjectiveSimplex Λ)ᵒᵖ) := isPullback_tupleSlicesMap a r p (p ≫ r) rfl
    (op j.unop.obj)
  refine replacement.descends_toBase p hq.1 _ (P := injectiveSlices a r)
    (ε' := injectiveSlicesBase a (p ≫ r)) (Functor.whiskerLeft _ (tupleSlicesMap a r p (p ≫ r) rfl))
    (fun j => (hpb j).w) (fun j n s t hs ht => app_ext_of_isPullback (hpb j) hs ht)
    (fun j n w y hy => exists_app_of_isPullback (hpb j) w y hy)
    (descends_injectiveSlices_of_section a (p ≫ r) i
      (pullback.lift (𝟙 _) (τ ≫ pullback.snd _ _) ?_) (pullback.lift_fst _ _ _) hq.1 _)
  refine (Category.id_comp _).trans ((congrArg (· ≫ r) hτ.symm).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (τ ≫ ·) pullback.condition).trans
    (Category.assoc _ _ _).symm)

/-- **Descent along the tuples and injective maps** when sections descend from the receiving
vertices. -/
theorem descends_injectiveSlices (hq : IsCoCartesianFibration q) (v : K ⟶ S)
    (h : Descends q v (InfinityCat.fullSubcomplex K (receivingVertices a r)).ι) :
    Descends q v (replacement.desc (injectiveSlicesBase a r)) := by
  have h' := MarkedPair.Descends.comp h (descends_lift_injectiveSlices a r hq
    ((InfinityCat.fullSubcomplex K (receivingVertices a r)).ι ≫ v))
  rwa [Subcomplex.lift_ι] at h'

end DerivedGeometry

end
