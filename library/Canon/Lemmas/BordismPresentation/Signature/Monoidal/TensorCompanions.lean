/-
The disjoint union on the companion system of the signature bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Companions

/-!
# Disjoint unions of companions with bounding manifolds

The companion system is compatible with the disjoint union: the comparison of a disjoint union of
companions with the companion of a disjoint union is the 2-morphism of weight zero over that of
the oriented bordism bicategory, and the laws follow from the laws below.

## Main definitions

* `BordismPresentation.Signature.tensorCompanions hP hS`: the companion system with the disjoint
  union.
-/

open CategoryTheory Bicategory BordismB BordismB.CSig
open BordismB.TwoBordism (Class)
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

variable {O : Operations} {hO : OperationLaws O} {T : CompanionData O}
  {P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop}
  (hP : IsClosedCompanion O T P) (hS : SumLaws O)

/-- The disjoint union on the bicategory indexed by the laws. -/
abbrev sumFun : SigCat hO × SigCat hO ⥤ᵖ SigCat hO :=
  tensor hO hP.toIsClosedMonoidal hS

variable {a a' a'' b b' b'' : SigCat hO}

@[simp]
theorem baseCell_map₂ {p q : SigCat hO × SigCat hO} {f g : p ⟶ q} (η : f ⟶ g) :
    baseCell ((sumFun hP hS).map₂ η) =
      (Oriented.CobBicat.tensor 1).map₂ (a := (base p.1, base p.2)) (b := (base q.1, base q.2))
        (f := baseHom f.1 ×ₘ baseHom f.2) (g := baseHom g.1 ×ₘ baseHom g.2)
        (baseCell η.1 ×ₘ baseCell η.2) :=
  bordismClass_classSum η.1 η.2

@[simp]
theorem baseCell_mapId_hom (a b : SigCat hO) :
    baseCell ((sumFun hP hS).mapId (a, b)).hom =
      ((Oriented.CobBicat.tensor 1).mapId (base a, base b)).hom :=
  O.bordismClass_tensorIdHom a.as b.as

@[simp]
theorem baseCell_mapComp_hom (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    baseCell ((sumFun hP hS).mapComp (f ×ₘ g) (f' ×ₘ g')).hom =
      ((Oriented.CobBicat.tensor 1).mapComp (a := (base a, base b)) (b := (base a', base b'))
        (c := (base a'', base b'')) (baseHom f ×ₘ baseHom g) (baseHom f' ×ₘ baseHom g')).hom :=
  O.bordismClass_tensorCompHom f f' g g'

@[simp]
theorem baseCell_mapComp_inv (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    baseCell ((sumFun hP hS).mapComp (f ×ₘ g) (f' ×ₘ g')).inv =
      ((Oriented.CobBicat.tensor 1).mapComp (a := (base a, base b)) (b := (base a', base b'))
        (c := (base a'', base b'')) (baseHom f ×ₘ baseHom g) (baseHom f' ×ₘ baseHom g')).inv :=
  O.bordismClass_tensorCompInv f f' g g'

/-- The tensorator is structural. -/
theorem isStructuralIso_tensorator (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    IsStructuralIso P (tensorator (sumFun hP hS) f f' g g') :=
  ⟨hP.tensorCompInv f f' g g', hP.tensorCompHom f f' g g'⟩

/-- A disjoint union of structural isomorphisms is structural. -/
theorem IsStructuralIso.sum {f f' : a ⟶ a'} {g g' : b ⟶ b'} {e : f ≅ f'} {e' : g ≅ g'}
    (he : IsStructuralIso P e) (he' : IsStructuralIso P e') :
    IsStructuralIso P ((sumFun hP hS).map₂Iso
      (Iso.prod e e' : (f ×ₘ g : (a, b) ⟶ (a', b')) ≅ f' ×ₘ g')) :=
  ⟨hP.classSum he.1 he'.1, hP.classSum he.2 he'.2⟩

/-- The comparison of a disjoint union of companions with a companion. -/
abbrev sumCell (φ : TightMap a.as a'.as) (ψ : TightMap b.as b'.as) :
    (sumFun hP hS).map (companionHom T φ ×ₘ companionHom T ψ) ≅
      companionHom (a := (sumFun hP hS).obj (a, b)) (b := (sumFun hP hS).obj (a', b')) T
        (φ.sum ψ) :=
  liftIso hP.toIsClosedStructural (Oriented.CobBicat.companionSum (baseTight φ) (baseTight ψ))
    (hP.sum φ ψ)

@[simp]
theorem baseCell_sumCell_hom (φ : TightMap a.as a'.as) (ψ : TightMap b.as b'.as) :
    baseCell (sumCell hP hS φ ψ).hom =
      (Oriented.CobBicat.companionSum (baseTight φ) (baseTight ψ)).hom :=
  baseCell_liftIso_hom hP.toIsClosedStructural _ _

@[simp]
theorem baseCell_sumCell_inv (φ : TightMap a.as a'.as) (ψ : TightMap b.as b'.as) :
    baseCell (sumCell hP hS φ ψ).inv =
      (Oriented.CobBicat.companionSum (baseTight φ) (baseTight ψ)).inv :=
  baseCell_liftIso_inv hP.toIsClosedStructural _ _

variable {c c' d d' : SigCat hO}

/-- Maps over diffeomorphisms have disjoint unions. -/
theorem isOverMap_sum {f : a ⟶ b} {f' : a' ⟶ b'} {g : c ⟶ d} {g' : c' ⟶ d'}
    {φ : TightMap a.as a'.as} {ψ : TightMap b.as b'.as} {φ' : TightMap c.as c'.as}
    {ψ' : TightMap d.as d'.as} {p : (baseHom f).carrier → (baseHom f').carrier}
    {q : (baseHom g).carrier → (baseHom g').carrier} (hp : IsOverMap T P φ ψ p)
    (hq : IsOverMap T P φ' ψ' q) :
    IsOverMap T P (f := (sumFun hP hS).map (f ×ₘ g)) (g := (sumFun hP hS).map (f' ×ₘ g'))
      (φ.sum φ') (ψ.sum ψ') (Sum.map p q) := by
  have s := hP.toIsClosedStructural
  refine isOverMap_of_iso hP
    ((Oriented.CobBicat.tensorCompanions 1).isOver_sumCore hp.choose hq.choose)
    (whiskerLeftIso _ (sumCell hP hS ψ ψ').symm ≪≫ tensorator (sumFun hP hS) f _ g _ ≪≫
      (sumFun hP hS).map₂Iso (Iso.prod (overCell hP hp) (overCell hP hq) :
        ((f ≫ companionHom T ψ) ×ₘ (g ≫ companionHom T ψ') : (a, c) ⟶ (b', d')) ≅
          (companionHom T φ ≫ f') ×ₘ (companionHom T φ' ≫ g')) ≪≫
      (tensorator (sumFun hP hS) _ f' _ g').symm ≪≫ whiskerRightIso (sumCell hP hS φ φ') _)
    (.trans s (.whiskerLeft s _ (.symm s (isStructuralIso_liftIso s _ _)))
      (.trans s (isStructuralIso_tensorator hP hS _ _ _ _)
        (.trans s (.sum hP hS (isStructuralIso_overCell hP hp) (isStructuralIso_overCell hP hq))
          (.trans s (.symm s (isStructuralIso_tensorator hP hS _ _ _ _))
            (.whiskerRight s (isStructuralIso_liftIso s _ _) _))))) ?_
  refine (cancel_epi (whiskerLeftIso (baseHom ((sumFun hP hS).map (f ×ₘ g)))
    (Oriented.CobBicat.companionSum (baseTight ψ) (baseTight ψ'))).hom).1 ?_
  refine Eq.trans ?_
    ((Oriented.CobBicat.tensorCompanions 1).cell_sumCore hp.choose hq.choose).symm
  simp [tensorator]
  erw [Bicategory.whiskerLeft_hom_inv_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The companion system with the disjoint union. -/
def tensorCompanions : TensorCompanions.{0, 0} (SigCat hO) where
  toCompanions := companions hP
  tensor := sumFun hP hS
  sumTight φ ψ := φ.sum ψ
  sumTight_refl a b := TightMap.sum_refl a.as b.as
  sumTight_trans := TightMap.sum_trans
  sumIso := sumCell hP hS
  sumIso_id a b := by
    have s := hP.toIsClosedStructural
    refine IsStructuralIso.hom_ext s
      (s.vcomp (hP.tensorIdHom a.as b.as) (hP.unit _).1)
      (s.vcomp (hP.classSum (hP.unit a.as).1 (hP.unit b.as).1)
        (s.vcomp (hP.sum _ _).1 (structural_eqToHom s _))) ?_
    simp [companions]
    exact (Oriented.CobBicat.tensorCompanions 1).sumIso_id (base a) (base b)
  sumIso_comp {a a' a'' b b' b''} φ φ' ψ ψ' := by
    have s := hP.toIsClosedStructural
    refine IsStructuralIso.hom_ext s
      (s.vcomp (hP.tensorCompHom _ _ _ _) (s.vcomp (s.hcomp (hP.sum φ ψ).1 (s.idCell _))
        (s.vcomp (s.hcomp (s.idCell _) (hP.sum φ' ψ').1) (hP.comp _ _).1)))
      (s.vcomp (hP.classSum (hP.comp φ φ').1 (hP.comp ψ ψ').1)
        (s.vcomp (hP.sum _ _).1 (structural_eqToHom s _))) ?_
    simp [companions]
    exact (Oriented.CobBicat.tensorCompanions 1).sumIso_comp (baseTight φ) (baseTight φ')
      (baseTight ψ) (baseTight ψ')
  sumCore p q := Sum.map p q
  isOver_sumCore := isOverMap_sum hP hS
  cell_sumCore {a b a' b' c d c' d'} {f f' g g'} {φ ψ φ' ψ' p q} hp hq := by
    have s := hP.toIsClosedStructural
    refine IsStructuralIso.hom_ext s
      (s.vcomp (s.hcomp (s.idCell _) (hP.sum ψ ψ').1)
        (isStructuralIso_overCell hP (isOverMap_sum hP hS hp hq)).1)
      (s.vcomp (isStructuralIso_tensorator hP hS _ _ _ _).1
        (s.vcomp (hP.classSum (isStructuralIso_overCell hP hp).1 (isStructuralIso_overCell hP hq).1)
          (s.vcomp (isStructuralIso_tensorator hP hS _ _ _ _).2
            (s.hcomp (hP.sum φ φ').1 (s.idCell _))))) ?_
    simp [companions, tensorator]
    exact (Oriented.CobBicat.tensorCompanions 1).cell_sumCore hp.choose hq.choose

end BordismPresentation.Signature

end
