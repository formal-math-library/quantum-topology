/-
The cells of Table 2.5 which are built from the structure of a bicategory of bordisms, forwarded.
-/
import Canon.Lemmas.BordismPresentation.Signature.Forget.Naturality

/-!
# Derived cells, forwarded

A mate of a forwarded square along forwarded units and counits is forwarded.  So the naturality
cells of the inverse right unitor and the forms of the 2-unitors and of the syllepsis used by the
evaluation of paragraphs are forwarded to those of `BordismB.BordismBicat m`.

## Main results

* `BordismB.MonoidalCells.Forwards.mateNatIso`: mates.
* `BordismB.MonoidalCells.Forwards.rightUnitorInvNat`, `forwards_middleUnitorIso`,
  `forwards_rightUnitorIso₂`, `forwards_fullTwistIso`: the derived cells.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismB

namespace MonoidalCells

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a a' b b' : M.carrier}
  {X X' Y Y' : (BordismBicat m).carrier}

include K

variable {K} in
/-- The mate of a forwarded square along forwarded units and counits is forwarded. -/
theorem Forwards.mateNatIso {hx : obj a = X} {hx' : obj a' = X'} {hy : obj b = Y}
    {hy' : obj b' = Y'} {u : a ⟶ a'} {u' : a' ⟶ a} {v : b ⟶ b'} {v' : b' ⟶ b} {p : a ⟶ b}
    {q : a' ⟶ b'} {ε : u' ≫ u ≅ 𝟙 a'} {η : 𝟙 b ≅ v ≫ v'} {n : p ≫ v ≅ u ≫ q} {U : X ⟶ X'}
    {U' : X' ⟶ X} {V : Y ⟶ Y'} {V' : Y' ⟶ Y} {P : X ⟶ Y} {Q : X' ⟶ Y'} {ε' : U' ≫ U ≅ 𝟙 X'}
    {η' : 𝟙 Y ≅ V ≫ V'} {n' : P ≫ V ≅ U ≫ Q} {i : K.bord hx hx' u ≅ U}
    {i' : K.bord hx' hx u' ≅ U'} {j : K.bord hy hy' v ≅ V} {j' : K.bord hy' hy v' ≅ V'}
    {k : K.bord hx hy p ≅ P} {l : K.bord hx' hy' q ≅ Q}
    (hε : K.Forwards hx' hx' (K.compCmp i' i) (K.idIso hx') ε.hom ε'.hom)
    (hη : K.Forwards hy hy (K.idIso hy) (K.compCmp j j') η.hom η'.hom)
    (hn : K.Forwards hx hy' (K.compCmp k j) (K.compCmp i l) n.hom n'.hom) :
    K.Forwards hx' hy (K.compCmp l j') (K.compCmp i' k)
      (CategoryTheory.Bicategory.mateNatIso ε η n).hom
      (CategoryTheory.Bicategory.mateNatIso ε' η' n').hom :=
  (Forwards.leftUnitor K (K.compCmp l j')).inv.comp <|
    ((hε.inv).whiskerRight _).comp <| (Forwards.associator K i' i (K.compCmp l j')).comp <|
      Forwards.whiskerLeft i' <| (Forwards.associator K i l j').inv.comp <|
        ((hn.inv).whiskerRight j').comp <| (Forwards.associator K k j j').comp <|
          ((hη.inv).whiskerLeft k).comp <| Forwards.rightUnitor K k

/-- The naturality cell of the inverse right unitor is forwarded. -/
theorem Forwards.rightUnitorInvNat {hx : obj a = X} {hx' : obj a' = X'} {f : a ⟶ a'} {f' : X ⟶ X'}
    (i : K.bord hx hx' f ≅ f') :
    K.Forwards hx (K.obj_tensor_eq hx' K.obj_unit_eq) (K.compCmp i (K.rightUnitorInvCmp hx'))
      (K.compCmp (K.rightUnitorInvCmp hx) (K.tensorCmp i (K.idIso K.obj_unit_eq)))
      (M.monoidal.tensorUnit.rightUnitor.inv.naturality f).hom
      ((BordismBicat m).monoidal.tensorUnit.rightUnitor.inv.naturality f').hom := by
  rw [Equivalence.inv_naturality_eq_mateNatIso, Equivalence.inv_naturality_eq_mateNatIso]
  exact (K.forwards_rightUnitorCounit hx).mateNatIso (K.forwards_rightUnitorUnit hx')
    (Forwards.rightUnitorNat K i)

/-- The middle 2-unitor in the form of Table 2.5 is forwarded. -/
theorem forwards_middleUnitorIso (hx : obj a = X) (hy : obj b = Y) :
    K.Forwards (K.obj_tensor_eq hx hy) (K.obj_tensor_eq hx hy)
      (K.compCmp (K.tensorCmp (K.rightUnitorInvCmp hx) (K.idIso hy))
        (K.compCmp (K.assocCmp hx K.obj_unit_eq hy)
          (K.tensorCmp (K.idIso hx) (K.leftUnitorCmp hy))))
      (K.idIso _) (M.middleUnitorIso a b).hom ((BordismBicat m).middleUnitorIso X Y).hom :=
  ((K.forwards_twoUnitors hx hy).2.1.whiskerLeft _).comp <|
    (Forwards.tensorator K (K.rightUnitorInvCmp hx) (K.rightUnitorCmp hx) (K.idIso hy)
      (K.idIso hy)).comp <|
    ((K.forwards_rightUnitorCounit hx).tensor (Forwards.leftUnitor K (K.idIso hy))).comp <|
      K.forwards_tensorIdIso hx hy

/-- The right 2-unitor in the form of Table 2.5 is forwarded. -/
theorem forwards_rightUnitorIso₂ (hx : obj a = X) (hy : obj b = Y) :
    K.Forwards (K.obj_tensor_eq hx hy) (K.obj_tensor_eq hx (K.obj_tensor_eq hy K.obj_unit_eq))
      (K.tensorCmp (K.idIso hx) (K.rightUnitorInvCmp hy))
      (K.compCmp (K.rightUnitorInvCmp (K.obj_tensor_eq hx hy)) (K.assocCmp hx hy K.obj_unit_eq))
      (M.rightUnitorIso₂ a b).hom ((BordismBicat m).rightUnitorIso₂ X Y).hom :=
  (Forwards.leftUnitor K _).inv.comp <|
    (((K.forwards_rightUnitorCounit (K.obj_tensor_eq hx hy)).inv).whiskerRight _).comp <|
    ((((K.forwards_twoUnitors hx hy).2.2).inv.whiskerLeft _).whiskerRight _).comp <|
    (Forwards.associator K _ _ _).comp <|
    ((Forwards.associator K _ _ _).comp <|
      (((Forwards.tensorator K (K.idIso hx) (K.idIso hx) (K.rightUnitorCmp hy)
          (K.rightUnitorInvCmp hy)).comp <|
        ((Forwards.leftUnitor K (K.idIso hx)).tensor
          ((K.forwards_rightUnitorUnit hy).inv)).comp <|
          K.forwards_tensorIdIso hx (K.obj_tensor_eq hy K.obj_unit_eq)).whiskerLeft _).comp <|
        Forwards.rightUnitor K _).whiskerLeft _

/-- The full twist of the syllepsis is forwarded. -/
theorem forwards_fullTwistIso (hx : obj a = X) (hy : obj b = Y) :
    K.Forwards (K.obj_tensor_eq hx hy) (K.obj_tensor_eq hx hy)
      (K.compCmp (K.braidCmp hx hy) (K.braidCmp hy hx)) (K.idIso _)
      (M.symmetric.syllepsis.fullTwistIso a b).hom
      ((BordismBicat m).symmetric.syllepsis.fullTwistIso X Y).hom :=
  ((K.forwards_syllepsis hx hy).whiskerRight (K.braidCmp hy hx)).comp (K.forwards_braidCounit hy hx)

end MonoidalCells

end BordismB
