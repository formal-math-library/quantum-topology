/-
Isomorphism classes of 1-morphisms over labels.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport
import Canon.FusionFieldTheory.Proofs.LaxCoslice.LabelMonoidal
import Canon.CategoryTheory.Bicategory.Quotient

/-!
# The homotopy categories of a symmetric monoidal target

The homotopy categories of the bicategories over the labels of a symmetric monoidal complete
twofold Segal space form a diagram over Segal's category with invertible Segal functors, so the
one over one label is a symmetric monoidal category.

## Main results

* `FusionFieldTheory.LabelClasses.diagram`, `segalDiagram`
* `FusionFieldTheory.LabelClasses.map_cls`: the image of the class of a 1-morphism.
* `FusionFieldTheory.LabelClasses.isInvertible_of_isIso_cls`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.LabelClasses

open Bicategory (Ho)

/-- A pseudofunctor on classes of 1-morphisms. -/
def hoMap {B D : Type*} [Bicategory B] [Bicategory D] (F : Pseudofunctor B D) : Ho B ⥤ Ho D where
  obj a := ⟨F.obj a.as⟩
  map {a b} := Quotient.map (fun f => F.map f) fun _ _ ⟨i⟩ => ⟨(F.mapFunctor a.as b.as).mapIso i⟩
  map_id a := Quotient.sound ⟨F.mapId a.as⟩
  map_comp f g := Quotient.inductionOn₂ f g fun f g => Quotient.sound ⟨F.mapComp f g⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hC : IsSymmetricMonoidalComplete C)

variable {hC} in
/-- 1-morphisms with one edge have one class. -/
theorem heq_homMk {k : SegalGamma} {a b a' b' : LabelBicat hC k} (f : a ⟶ b) (f' : a' ⟶ b')
    (ha : a = a') (hb : b = b') (he : f.edge = f'.edge) :
    HEq (Ho.homMk f) (Ho.homMk f') := by
  subst ha hb
  rw [show f = f' from MarkedArr.ext' he]

/-- The homotopy categories over the labels, as a diagram over Segal's category. -/
def diagram : SegalGamma ⥤ Cat.{u, u} where
  obj k := Cat.of (Ho (LabelBicat hC k))
  map g := (hoMap (labelMap hC g)).toCatHom
  map_id k := Cat.ext (Functor.hext (fun X => Ho.ext (obj_idLabel X.as)) fun X Y f => by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep f
    refine heq_homMk _ f (obj_idLabel X.as) (obj_idLabel Y.as) ?_
    refine (edge_labelHom hC (𝟙 k) rfl rfl f).trans ?_
    rw [C.map_id]
    exact congrArg (fun φ => mapPoint φ f.edge) (pinnedMap_id _))
  map_comp g g' := Cat.ext (Functor.hext (fun X => Ho.ext (labelMap_obj_comp hC rfl X.as))
    fun X Y f => by
      obtain ⟨f, rfl⟩ := Quotient.exists_rep f
      refine heq_homMk _ ((labelMap hC g').map ((labelMap hC g).map f))
        (labelMap_obj_comp hC rfl X.as) (labelMap_obj_comp hC rfl Y.as) ?_
      refine (edge_labelHom hC (g ≫ g') rfl rfl f).trans ?_
      rw [pinnedMap_cellsMap_comp (C := C) (g := g) (g' := g') rfl]
      rfl)

variable {hC} in
/-- An image with named ends has the class of the image. -/
theorem map_homMk {m m' : SegalGamma} (g : m ⟶ m') {x y : LabelBicat hC m}
    {a b : LabelBicat hC m'} (ha : (labelMap hC g).obj x = a) (hb : (labelMap hC g).obj y = b)
    (f : x ⟶ y) : ((diagram hC).map g).toFunctor.map (Ho.homMk f) =
      eqToHom (Ho.ext ha) ≫ Ho.homMk ((labelHom hC g ha hb).obj f) ≫
        eqToHom (Ho.ext hb.symm) := by
  subst ha hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- 1-morphisms over no labels have one class. -/
theorem homMk_noLabel {a b : LabelBicat hC noLabel} (f f' : a ⟶ b) :
    Ho.homMk f = Ho.homMk f' :=
  Quotient.sound ⟨(unique_cell_gammaZero hC f f').1.some⟩

/-- Conjugation by equalities of objects can be cancelled. -/
private theorem eqToHom_conj_cancel {D : Type*} [Category D] {A B A' B' : D} {f g : A' ⟶ B'}
    (p : A = A') (q : B' = B) (h : eqToHom p ≫ f ≫ eqToHom q = eqToHom p ≫ g ≫ eqToHom q) :
    f = g := by
  subst p q
  simpa using h

/-- Conjugating twice by equalities of objects cancels. -/
private theorem eqToHom_conj_conj {D : Type*} [Category D] {A B A' B' : D} {f : A ⟶ B}
    (p : A = A') (p' : A' = A) (q : B = B') (q' : B' = B) :
    eqToHom p ≫ (eqToHom p' ≫ f ≫ eqToHom q) ≫ eqToHom q' = f := by
  subst p q
  simp

/-- **The Segal functors of the homotopy categories are equivalences.** -/
theorem segalDiagram (o : LabelBicat hC noLabel) : SegalDiagram (diagram hC) := by
  intro m
  induction m with
  | zero =>
    exact
      { faithful := ⟨fun {X Y f g} _ => by
          obtain ⟨f, rfl⟩ := Quotient.exists_rep f
          obtain ⟨g, rfl⟩ := Quotient.exists_rep g
          exact homMk_noLabel hC f g⟩
        full := ⟨fun {X Y} u => ⟨Ho.homMk (exists_invertible_of_π₀_eq (a := X.as) (b := Y.as)
          (π₀_eq_of_noLabel X.as Y.as)).choose, funext fun i => i.elim0⟩⟩
        essSurj := ⟨fun X => ⟨⟨o⟩, ⟨Pi.isoMk fun i => i.elim0⟩⟩⟩ }
  | succ m ih =>
    have := ih
    let p := UnderUnits.initLabels m
    let q := SegalGamma.segalMorphism (m + 1) (Fin.last m)
    let P := diagram hC
    have hS : ∀ β : Fin m, p ≫ SegalGamma.segalMorphism m β =
        SegalGamma.segalMorphism (m + 1) β.castSucc := UnderUnits.initLabels_comp m
    have hpair := fun x y => isEquivalence_mapFunctor_pairing hC p q
      (UnderUnits.isWeakEquivalence_lift_initLabels hC m) x y
    refine { faithful := ⟨fun {X Y f g} h => ?_⟩, full := ⟨fun {X Y} u => ?_⟩,
             essSurj := ⟨fun X => ?_⟩ }
    · have hp : (gammaPr P p).map f = (gammaPr P p).map g :=
        (gammaSegal P m).map_injective (funext fun β => by
          have e := congrFun h β.castSucc
          change (gammaPr P _).map f = (gammaPr P _).map g at e
          rw [Functor.congr_hom (SegalDiagram.pr_comp p _ (hS β)) f,
            Functor.congr_hom (SegalDiagram.pr_comp p _ (hS β)) g] at e
          exact eqToHom_conj_cancel _ _ e)
      have hq := congrFun h (Fin.last m)
      obtain ⟨f, rfl⟩ := Quotient.exists_rep f
      obtain ⟨g, rfl⟩ := Quotient.exists_rep g
      obtain ⟨i⟩ := Quotient.exact hp
      obtain ⟨j⟩ := Quotient.exact hq
      have := hpair X.as Y.as
      exact Quotient.sound
        ⟨(((labelMap hC p).pairing (labelMap hC q)).mapFunctor X.as Y.as).preimageIso
          (Iso.prod i j)⟩
    · obtain ⟨v, hv⟩ := (gammaSegal P m).map_surjective
        (X := (gammaPr P p).obj X) (Y := (gammaPr P p).obj Y)
        (fun β => eqToHom (Functor.congr_obj (SegalDiagram.pr_comp p _ (hS β)) X).symm ≫
          u β.castSucc ≫ eqToHom (Functor.congr_obj (SegalDiagram.pr_comp p _ (hS β)) Y))
      obtain ⟨v, rfl⟩ := Quotient.exists_rep v
      obtain ⟨w, hw⟩ := Quotient.exists_rep (u (Fin.last m))
      have := hpair X.as Y.as
      let F := ((labelMap hC p).pairing (labelMap hC q)).mapFunctor X.as Y.as
      let t := F.objPreimage (v, w)
      let i : F.obj t ≅ (v, w) := F.objObjPreimageIso (v, w)
      refine ⟨Ho.homMk t, funext fun β => ?_⟩
      induction β using Fin.lastCases with
      | last =>
        refine Eq.trans ?_ hw
        exact Quotient.sound ⟨(CategoryTheory.Prod.snd _ _).mapIso i⟩
      | cast β =>
        refine (Functor.congr_hom (SegalDiagram.pr_comp (P := P) p _ (hS β)) (Ho.homMk t)).trans ?_
        have e : (gammaPr P p).map (Ho.homMk t) = Ho.homMk v :=
          Quotient.sound ⟨(CategoryTheory.Prod.fst _ _).mapIso i⟩
        change eqToHom _ ≫ (gammaPr P (SegalGamma.segalMorphism m β)).map
          ((gammaPr P p).map (Ho.homMk t)) ≫ eqToHom _ = _
        rw [e]
        exact (congrArg (fun s => eqToHom _ ≫ s ≫ eqToHom _) (congrFun hv β)).trans
          (eqToHom_conj_conj _ _ _ _)
    · obtain ⟨T, ⟨e⟩⟩ := (inferInstance : (gammaSegal P m).EssSurj).mem_essImage
        (fun β => X β.castSucc)
      obtain ⟨s, hs₁, hs₂⟩ := exists_components (cellsMap 1 (C.map p)) (cellsMap 1 (C.map q))
        (UnderUnits.isWeakEquivalence_lift_initLabels hC m) T.as.mark (X (Fin.last m)).as.mark
      let W : LabelBicat hC ((m + 1 : ℕ) : SegalGamma) := ⟨s⟩
      obtain ⟨r₁, h₁⟩ := exists_invertible_of_π₀_eq (a := (labelMap hC p).obj W) (b := T.as) hs₁
      obtain ⟨r₂, h₂⟩ := exists_invertible_of_π₀_eq (a := (labelMap hC q).obj W)
        (b := (X (Fin.last m)).as) hs₂
      refine ⟨⟨W⟩, ⟨Pi.isoMk fun β => ?_⟩⟩
      induction β using Fin.lastCases with
      | last =>
        exact ⟨Ho.homMk r₂, Ho.homMk h₂.choose, Quotient.sound ⟨h₂.choose_spec.1.some.symm⟩,
          Quotient.sound ⟨h₂.choose_spec.2.some⟩⟩
      | cast β =>
        exact eqToIso (Functor.congr_obj (SegalDiagram.pr_comp (P := P) p _ (hS β))
          (⟨W⟩ : Ho (LabelBicat hC ((m + 1 : ℕ) : SegalGamma)))) ≪≫
          (gammaPr P (SegalGamma.segalMorphism m β)).mapIso
            (⟨Ho.homMk r₁, Ho.homMk h₁.choose, Quotient.sound ⟨h₁.choose_spec.1.some.symm⟩,
              Quotient.sound ⟨h₁.choose_spec.2.some⟩⟩ :
              (gammaPr P p).obj ⟨W⟩ ≅ T) ≪≫
          Pi.isoApp e β

/-- An object over labels, as an object of the homotopy category. -/
def lbl {m : ℕ} (x : LabelBicat hC (m : SegalGamma)) : gammaLevel (diagram hC) m :=
  (⟨x⟩ : Ho (LabelBicat hC (m : SegalGamma)))

/-- The class of a 1-morphism. -/
def cls {m : ℕ} {x y : LabelBicat hC (m : SegalGamma)} (f : x ⟶ y) : lbl hC x ⟶ lbl hC y :=
  Ho.homMk f

variable {hC}

/-- The image of an object over labels. -/
theorem pr_lbl {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m')
    {x : LabelBicat hC (m : SegalGamma)} {a : LabelBicat hC (m' : SegalGamma)}
    (ha : (labelMap hC g).obj x = a) :
    (gammaPr (diagram hC) g).obj (lbl hC x) = lbl hC a :=
  Ho.ext ha

/-- The image of the class of a 1-morphism. -/
theorem map_cls {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m')
    {x y : LabelBicat hC (m : SegalGamma)} {a b : LabelBicat hC (m' : SegalGamma)}
    (ha : (labelMap hC g).obj x = a) (hb : (labelMap hC g).obj y = b) (f : x ⟶ y) :
    (gammaPr (diagram hC) g).map (cls hC f) =
      eqToHom (pr_lbl g ha) ≫ cls hC ((labelHom hC g ha hb).obj f) ≫
        eqToHom (pr_lbl g hb).symm :=
  map_homMk g ha hb f

/-- Composites have composite classes. -/
theorem cls_comp {m : ℕ} {x y z : LabelBicat hC (m : SegalGamma)} (f : x ⟶ y) (g : y ⟶ z) :
    cls hC (f ≫ g) = cls hC f ≫ cls hC g :=
  Ho.homMk_comp f g

/-- Identities have identity classes. -/
theorem cls_id {m : ℕ} (x : LabelBicat hC (m : SegalGamma)) : cls hC (𝟙 x) = 𝟙 (lbl hC x) :=
  Ho.homMk_id x

/-- Isomorphic 1-morphisms have one class. -/
theorem cls_congr {m : ℕ} {x y : LabelBicat hC (m : SegalGamma)} {f g : x ⟶ y} (i : f ≅ g) :
    cls hC f = cls hC g :=
  Quotient.sound ⟨i⟩

/-- 1-morphisms with one class are isomorphic. -/
theorem nonempty_iso_of_cls_eq {m : ℕ} {x y : LabelBicat hC (m : SegalGamma)} {f g : x ⟶ y}
    (h : cls hC f = cls hC g) : Nonempty (f ≅ g) :=
  Quotient.exact h

/-- Every morphism between objects over labels is a class. -/
theorem exists_cls_eq {m : ℕ} {x y : LabelBicat hC (m : SegalGamma)}
    (φ : lbl hC x ⟶ lbl hC y) : ∃ f : x ⟶ y, cls hC f = φ :=
  Quotient.exists_rep φ

/-- A 1-morphism with invertible class is invertible. -/
theorem isInvertible_of_isIso_cls {m : ℕ} {x y : LabelBicat hC (m : SegalGamma)} {f : x ⟶ y}
    (h : IsIso (cls hC f)) : IsInvertible f := by
  obtain ⟨g, hg⟩ := exists_cls_eq (inv (cls hC f))
  exact ⟨g, nonempty_iso_of_cls_eq (by rw [cls_comp, hg, IsIso.hom_inv_id, cls_id]),
    nonempty_iso_of_cls_eq (by rw [cls_comp, hg, IsIso.inv_hom_id, cls_id])⟩

end FusionFieldTheory.LabelClasses
