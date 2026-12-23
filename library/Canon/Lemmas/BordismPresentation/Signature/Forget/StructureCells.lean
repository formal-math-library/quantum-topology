/-
The coherence cells of a bicategory of bordisms, forwarded to those of the bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Forget.StructureComparisons

/-!
# Coherence cells, forwarded

A comparison is straight when it carries given lines exactly to lines which a mark straightens.
Strict comparisons with cylinders of diffeomorphisms and their composites are straight, so the
coherence cells, which follow the segments, are forwarded to those of `BordismB.BordismBicat m`.

## Main definitions

* `BordismB.MonoidalCells.Straight`: a straight comparison.

## Main results

* `BordismB.MonoidalCells.Forwards.of_straight`: cells which follow lines are forwarded.
* `forwards_tensorIdIso`, `forwards_assocUnit`, `forwards_pentagonator` and the other coherence
  cells, in `BordismB.MonoidalCells`.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismB

namespace MonoidalCells

open Oriented Oriented.CobBicat

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a a' b b' c d : M.carrier}
  {X X' Y Y' Z W : (BordismBicat m).carrier}

/-- The comparison `i` carries the lines `L` exactly to the lines `L'`, which a mark
straightens. -/
def Straight (hx : obj a = X) (hy : obj b = Y) {f : a ⟶ b}
    (L : (hom f).carrier → (obj a).carrier ⊕ (obj b).carrier → Prop) {f' : X ⟶ Y}
    (i : K.bord hx hy f ≅ f')
    (L' : BordismB.carrier (M := CobBicat.as X) (N := CobBicat.as Y) f' →
      (CobBicat.as X).carrier ⊕ (CobBicat.as Y).carrier → Prop) : Prop :=
  K.Carries hx hy L i L' ∧ ∃ (φ : Tight X Y) (k : f' ≅ companion φ), IsLineMark L' k

include K

variable {K}

/-- A strict comparison with the cylinder of a diffeomorphism is straight. -/
theorem Straight.of_companion {hx : obj a = X} {hy : obj b = Y} {f : a ⟶ b} {φ : Tight X Y}
    {i : K.bord hx hy f ≅ companion φ} (hi : IsStrict i) :
    K.Straight hx hy productLines i productLines :=
  ⟨K.carries_productLines hi ⟨_, _, isProduct_ofDiffeoChart φ.1 φ.2⟩,
    φ, Iso.refl _, isLineMark_refl φ⟩

/-- A tensor product of strict comparisons with cylinders of diffeomorphisms is straight. -/
theorem Straight.tensor {hx : obj a = X} {hx' : obj a' = X'} {hy : obj b = Y} {hy' : obj b' = Y'}
    {f : a ⟶ b} {g : a' ⟶ b'} {φ : Tight X Y} {ψ : Tight X' Y'}
    {i : K.bord hx hy f ≅ companion φ} {j : K.bord hx' hy' g ≅ companion ψ} (hi : IsStrict i)
    (hj : IsStrict j) :
    K.Straight (K.obj_tensor_eq hx hx') (K.obj_tensor_eq hy hy') productLines (K.tensorCmp i j)
      productLines :=
  ⟨K.carries_productLines (IsStrict.tensorCmp K hi hj) isProduct_homSum_companion,
    φ.sum ψ, _, isLineMark_markSum_refl φ ψ⟩

/-- A composite of straight comparisons is straight. -/
theorem Straight.comp {hx : obj a = X} {hy : obj b = Y} {hz : obj c = Z} {f : a ⟶ b} {g : b ⟶ c}
    {L : (hom f).carrier → (obj a).carrier ⊕ (obj b).carrier → Prop}
    {N : (hom g).carrier → (obj b).carrier ⊕ (obj c).carrier → Prop} {f' : X ⟶ Y} {g' : Y ⟶ Z}
    {L' : BordismB.carrier (M := CobBicat.as X) (N := CobBicat.as Y) f' →
      (CobBicat.as X).carrier ⊕ (CobBicat.as Y).carrier → Prop}
    {N' : BordismB.carrier (M := CobBicat.as Y) (N := CobBicat.as Z) g' →
      (CobBicat.as Y).carrier ⊕ (CobBicat.as Z).carrier → Prop}
    {i : K.bord hx hy f ≅ f'} {j : K.bord hy hz g ≅ g'} (hi : K.Straight hx hy L i L')
    (hj : K.Straight hy hz N j N') :
    K.Straight hx hz (K.toBicategoryCells.compLines L N) (K.compCmp i j)
      ((CobBicat.bicategoryCells m).compLines (f := f') (g := g') L' N') := by
  obtain ⟨hi, φ, k, hk⟩ := hi
  obtain ⟨hj, ψ, l, hl⟩ := hj
  exact ⟨hi.comp K hj, φ.trans ψ, markComp k l, isLineMark_markComp hk hl⟩

/-- A 2-cell which follows lines is forwarded to the classes which follow lines, through straight
comparisons. -/
theorem Forwards.of_straight {hx : obj a = X} {hy : obj b = Y} {f g : a ⟶ b}
    {L₁ : (hom f).carrier → (obj a).carrier ⊕ (obj b).carrier → Prop}
    {L₂ : (hom g).carrier → (obj a).carrier ⊕ (obj b).carrier → Prop} {f' g' : X ⟶ Y}
    {L₁' : BordismB.carrier (M := CobBicat.as X) (N := CobBicat.as Y) f' →
      (CobBicat.as X).carrier ⊕ (CobBicat.as Y).carrier → Prop}
    {L₂' : BordismB.carrier (M := CobBicat.as X) (N := CobBicat.as Y) g' →
      (CobBicat.as X).carrier ⊕ (CobBicat.as Y).carrier → Prop}
    {i : K.bord hx hy f ≅ f'} {j : K.bord hx hy g ≅ g'} {η : f ⟶ g} {η' : f' ⟶ g'}
    (hi : K.Straight hx hy L₁ i L₁') (hj : K.Straight hx hy L₂ j L₂')
    (hη : (hom₂ η).IsLineClass L₁ L₂)
    (hη' : TwoBordism.Class.IsLineClass (M := CobBicat.as X) (N := CobBicat.as Y) L₁' L₂' η') :
    K.Forwards hx hy i j η η' :=
  Forwards.of_isLineClass K hi.1 hj.1 hη hη' hi.2 hj.2

variable (K)

/-- The comparison of an identity is straight. -/
theorem straight_idIso (hx : obj a = X) :
    K.Straight hx hx productLines (K.idIso hx) productLines :=
  Straight.of_companion (φ := Tight.refl X) (K.isStrict_idIso hx)

/-- The comparison of the associator is straight. -/
theorem straight_assocCmp (hx : obj a = X) (hy : obj b = Y) (hz : obj c = Z) :
    K.Straight _ _ productLines (K.assocCmp hx hy hz) productLines :=
  Straight.of_companion (φ := Tight.sumAssoc X Y Z) (K.isStrict_assocCmp hx hy hz)

/-- The comparison of the inverse associator is straight. -/
theorem straight_assocInvCmp (hx : obj a = X) (hy : obj b = Y) (hz : obj c = Z) :
    K.Straight _ _ productLines (K.assocInvCmp hx hy hz) productLines :=
  Straight.of_companion (φ := (Tight.sumAssoc X Y Z).symm) (K.isStrict_assocInvCmp hx hy hz)

/-- The comparison of the left unitor is straight. -/
theorem straight_leftUnitorCmp (hx : obj a = X) :
    K.Straight _ _ productLines (K.leftUnitorCmp hx) productLines :=
  Straight.of_companion (φ := Tight.emptySum X) (K.isStrict_leftUnitorCmp hx)

/-- The comparison of the inverse left unitor is straight. -/
theorem straight_leftUnitorInvCmp (hx : obj a = X) :
    K.Straight _ _ productLines (K.leftUnitorInvCmp hx) productLines :=
  Straight.of_companion (φ := (Tight.emptySum X).symm) (K.isStrict_leftUnitorInvCmp hx)

/-- The comparison of the right unitor is straight. -/
theorem straight_rightUnitorCmp (hx : obj a = X) :
    K.Straight _ _ productLines (K.rightUnitorCmp hx) productLines :=
  Straight.of_companion (φ := Tight.sumEmpty X) (K.isStrict_rightUnitorCmp hx)

/-- The comparison of the inverse right unitor is straight. -/
theorem straight_rightUnitorInvCmp (hx : obj a = X) :
    K.Straight _ _ productLines (K.rightUnitorInvCmp hx) productLines :=
  Straight.of_companion (φ := (Tight.sumEmpty X).symm) (K.isStrict_rightUnitorInvCmp hx)

/-- The comparison of the braiding is straight. -/
theorem straight_braidCmp (hx : obj a = X) (hy : obj b = Y) :
    K.Straight _ _ productLines (K.braidCmp hx hy) productLines :=
  Straight.of_companion (φ := Tight.sumComm X Y) (K.isStrict_braidCmp hx hy)

/-- The comparison of the inverse braiding is straight. -/
theorem straight_braidInvCmp (hx : obj a = X) (hy : obj b = Y) :
    K.Straight _ _ productLines (K.braidInvCmp hx hy) productLines :=
  Straight.of_companion (φ := (Tight.sumComm X Y).symm) (K.isStrict_braidInvCmp hx hy)

/-- The comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` is forwarded. -/
theorem forwards_tensorIdIso (hx : obj a = X) (hy : obj b = Y) :
    K.Forwards (K.obj_tensor_eq hx hy) (K.obj_tensor_eq hx hy)
      (K.tensorCmp (K.idIso hx) (K.idIso hy)) (K.idIso _) (M.monoidal.tensorIdIso a b).hom
      ((BordismBicat m).monoidal.tensorIdIso X Y).hom :=
  Forwards.of_straight
    (Straight.tensor (φ := Tight.refl X) (ψ := Tight.refl Y) (K.isStrict_idIso hx)
      (K.isStrict_idIso hy))
    (K.straight_idIso _) (K.tensorId a b) ((BordismBicat.monoidalCells m).tensorId X Y)

/-- The unit of the associator is forwarded. -/
theorem forwards_assocUnit (hx : obj a = X) (hy : obj b = Y) (hz : obj c = Z) :
    K.Forwards _ _ (K.idIso _) (K.compCmp (K.assocCmp hx hy hz) (K.assocInvCmp hx hy hz))
      (M.monoidal.associator.unitAppIso ((a, b), c)).hom
      ((BordismBicat m).monoidal.associator.unitAppIso ((X, Y), Z)).hom :=
  Forwards.of_straight (K.straight_idIso _)
    ((K.straight_assocCmp hx hy hz).comp (K.straight_assocInvCmp hx hy hz))
    (K.assocUnit a b c).1 ((BordismBicat.monoidalCells m).assocUnit X Y Z).1

/-- The counit of the associator is forwarded. -/
theorem forwards_assocCounit (hx : obj a = X) (hy : obj b = Y) (hz : obj c = Z) :
    K.Forwards _ _ (K.compCmp (K.assocInvCmp hx hy hz) (K.assocCmp hx hy hz)) (K.idIso _)
      (M.monoidal.associator.counitAppIso ((a, b), c)).hom
      ((BordismBicat m).monoidal.associator.counitAppIso ((X, Y), Z)).hom :=
  Forwards.of_straight ((K.straight_assocInvCmp hx hy hz).comp (K.straight_assocCmp hx hy hz))
    (K.straight_idIso _) (K.assocUnit a b c).2 ((BordismBicat.monoidalCells m).assocUnit X Y Z).2

/-- The unit of the left unitor is forwarded. -/
theorem forwards_leftUnitorUnit (hx : obj a = X) :
    K.Forwards _ _ (K.idIso _) (K.compCmp (K.leftUnitorCmp hx) (K.leftUnitorInvCmp hx))
      (M.monoidal.tensorUnit.leftUnitor.unitAppIso a).hom
      ((BordismBicat m).monoidal.tensorUnit.leftUnitor.unitAppIso X).hom :=
  Forwards.of_straight (K.straight_idIso _)
    ((K.straight_leftUnitorCmp hx).comp (K.straight_leftUnitorInvCmp hx))
    (K.leftUnitorUnit a).1 ((BordismBicat.monoidalCells m).leftUnitorUnit X).1

/-- The counit of the left unitor is forwarded. -/
theorem forwards_leftUnitorCounit (hx : obj a = X) :
    K.Forwards hx hx (K.compCmp (K.leftUnitorInvCmp hx) (K.leftUnitorCmp hx)) (K.idIso hx)
      (M.monoidal.tensorUnit.leftUnitor.counitAppIso a).hom
      ((BordismBicat m).monoidal.tensorUnit.leftUnitor.counitAppIso X).hom :=
  Forwards.of_straight ((K.straight_leftUnitorInvCmp hx).comp (K.straight_leftUnitorCmp hx))
    (K.straight_idIso _) (K.leftUnitorUnit a).2
    ((BordismBicat.monoidalCells m).leftUnitorUnit X).2

/-- The unit of the right unitor is forwarded. -/
theorem forwards_rightUnitorUnit (hx : obj a = X) :
    K.Forwards _ _ (K.idIso _) (K.compCmp (K.rightUnitorCmp hx) (K.rightUnitorInvCmp hx))
      (M.monoidal.tensorUnit.rightUnitor.unitAppIso a).hom
      ((BordismBicat m).monoidal.tensorUnit.rightUnitor.unitAppIso X).hom :=
  Forwards.of_straight (K.straight_idIso _)
    ((K.straight_rightUnitorCmp hx).comp (K.straight_rightUnitorInvCmp hx))
    (K.rightUnitorUnit a).1 ((BordismBicat.monoidalCells m).rightUnitorUnit X).1

/-- The counit of the right unitor is forwarded. -/
theorem forwards_rightUnitorCounit (hx : obj a = X) :
    K.Forwards hx hx (K.compCmp (K.rightUnitorInvCmp hx) (K.rightUnitorCmp hx)) (K.idIso hx)
      (M.monoidal.tensorUnit.rightUnitor.counitAppIso a).hom
      ((BordismBicat m).monoidal.tensorUnit.rightUnitor.counitAppIso X).hom :=
  Forwards.of_straight ((K.straight_rightUnitorInvCmp hx).comp (K.straight_rightUnitorCmp hx))
    (K.straight_idIso _) (K.rightUnitorUnit a).2
    ((BordismBicat.monoidalCells m).rightUnitorUnit X).2

/-- The unit of the braiding is forwarded. -/
theorem forwards_braidUnit (hx : obj a = X) (hy : obj b = Y) :
    K.Forwards _ _ (K.idIso _) (K.compCmp (K.braidCmp hx hy) (K.braidInvCmp hx hy))
      (M.symmetric.braiding.unitAppIso (a, b)).hom
      ((BordismBicat m).symmetric.braiding.unitAppIso (X, Y)).hom :=
  Forwards.of_straight (K.straight_idIso _)
    ((K.straight_braidCmp hx hy).comp (K.straight_braidInvCmp hx hy))
    (K.braidingUnit a b).1 ((BordismBicat.monoidalCells m).braidingUnit X Y).1

/-- The counit of the braiding is forwarded. -/
theorem forwards_braidCounit (hx : obj a = X) (hy : obj b = Y) :
    K.Forwards _ _ (K.compCmp (K.braidInvCmp hx hy) (K.braidCmp hx hy)) (K.idIso _)
      (M.symmetric.braiding.bCounitIso a b).hom
      ((BordismBicat m).symmetric.braiding.bCounitIso X Y).hom :=
  Forwards.of_straight ((K.straight_braidInvCmp hx hy).comp (K.straight_braidCmp hx hy))
    (K.straight_idIso _) (K.braidingUnit a b).2
    ((BordismBicat.monoidalCells m).braidingUnit X Y).2

/-- The pentagonator is forwarded. -/
theorem forwards_pentagonator (hx : obj a = X) (hy : obj b = Y) (hz : obj c = Z)
    (hw : obj d = W) :
    K.Forwards _ _
      (K.compCmp (K.tensorCmp (K.assocCmp hx hy hz) (K.idIso hw))
        (K.compCmp (K.assocCmp hx (K.obj_tensor_eq hy hz) hw)
          (K.tensorCmp (K.idIso hx) (K.assocCmp hy hz hw))))
      (K.compCmp (K.assocCmp (K.obj_tensor_eq hx hy) hz hw)
        (K.assocCmp hx hy (K.obj_tensor_eq hz hw)))
      (M.monoidal.pentagonator.app a b c d).hom
      ((BordismBicat m).monoidal.pentagonator.app X Y Z W).hom :=
  Forwards.of_straight
    ((Straight.tensor (φ := Tight.sumAssoc X Y Z) (ψ := Tight.refl W)
        (K.isStrict_assocCmp hx hy hz) (K.isStrict_idIso hw)).comp
      ((K.straight_assocCmp hx (K.obj_tensor_eq hy hz) hw).comp
        (Straight.tensor (φ := Tight.refl X) (ψ := Tight.sumAssoc Y Z W) (K.isStrict_idIso hx)
          (K.isStrict_assocCmp hy hz hw))))
    ((K.straight_assocCmp _ hz hw).comp (K.straight_assocCmp hx hy _))
    (K.pentagonator a b c d) ((BordismBicat.monoidalCells m).pentagonator X Y Z W)

/-- The three 2-unitors are forwarded. -/
theorem forwards_twoUnitors (hx : obj a = X) (hy : obj b = Y) :
    K.Forwards _ _
        (K.compCmp (K.assocCmp K.obj_unit_eq hx hy) (K.leftUnitorCmp (K.obj_tensor_eq hx hy)))
        (K.tensorCmp (K.leftUnitorCmp hx) (K.idIso hy))
        (M.monoidal.twoUnitors.leftApp a b).hom
        ((BordismBicat m).monoidal.twoUnitors.leftApp X Y).hom ∧
      K.Forwards _ _
        (K.compCmp (K.assocCmp hx K.obj_unit_eq hy) (K.tensorCmp (K.idIso hx) (K.leftUnitorCmp hy)))
        (K.tensorCmp (K.rightUnitorCmp hx) (K.idIso hy))
        (M.monoidal.twoUnitors.middleApp a b).hom
        ((BordismBicat m).monoidal.twoUnitors.middleApp X Y).hom ∧
      K.Forwards _ _
        (K.compCmp (K.assocCmp hx hy K.obj_unit_eq)
          (K.tensorCmp (K.idIso hx) (K.rightUnitorCmp hy)))
        (K.rightUnitorCmp (K.obj_tensor_eq hx hy))
        (M.monoidal.twoUnitors.rightApp a b).hom
        ((BordismBicat m).monoidal.twoUnitors.rightApp X Y).hom := by
  have h := K.twoUnitors a b
  have h' := (BordismBicat.monoidalCells m).twoUnitors X Y
  refine ⟨Forwards.of_straight ?_ ?_ h.1 h'.1, Forwards.of_straight ?_ ?_ h.2.1 h'.2.1,
    Forwards.of_straight ?_ ?_ h.2.2 h'.2.2⟩
  · exact (K.straight_assocCmp _ hx hy).comp (K.straight_leftUnitorCmp _)
  · exact Straight.tensor (φ := Tight.emptySum X) (ψ := Tight.refl Y)
      (K.isStrict_leftUnitorCmp hx) (K.isStrict_idIso hy)
  · exact (K.straight_assocCmp hx _ hy).comp (Straight.tensor (φ := Tight.refl X)
      (ψ := Tight.emptySum Y) (K.isStrict_idIso hx) (K.isStrict_leftUnitorCmp hy))
  · exact Straight.tensor (φ := Tight.sumEmpty X) (ψ := Tight.refl Y)
      (K.isStrict_rightUnitorCmp hx) (K.isStrict_idIso hy)
  · exact (K.straight_assocCmp hx hy _).comp (Straight.tensor (φ := Tight.refl X)
      (ψ := Tight.sumEmpty Y) (K.isStrict_idIso hx) (K.isStrict_rightUnitorCmp hy))
  · exact K.straight_rightUnitorCmp _

/-- The first hexagonator is forwarded. -/
theorem forwards_hexR (hx : obj a = X) (hy : obj b = Y) (hz : obj c = Z) :
    K.Forwards _ _
      (K.compCmp (K.assocCmp hx hy hz)
        (K.compCmp (K.braidCmp hx (K.obj_tensor_eq hy hz)) (K.assocCmp hy hz hx)))
      (K.compCmp (K.tensorCmp (K.braidCmp hx hy) (K.idIso hz))
        (K.compCmp (K.assocCmp hy hx hz) (K.tensorCmp (K.idIso hy) (K.braidCmp hx hz))))
      (M.symmetric.hexagonators.hexR a b c).hom
      ((BordismBicat m).symmetric.hexagonators.hexR X Y Z).hom :=
  Forwards.of_straight
    ((K.straight_assocCmp hx hy hz).comp
      ((K.straight_braidCmp hx _).comp (K.straight_assocCmp hy hz hx)))
    ((Straight.tensor (φ := Tight.sumComm X Y) (ψ := Tight.refl Z) (K.isStrict_braidCmp hx hy)
        (K.isStrict_idIso hz)).comp
      ((K.straight_assocCmp hy hx hz).comp (Straight.tensor (φ := Tight.refl Y)
        (ψ := Tight.sumComm X Z) (K.isStrict_idIso hy) (K.isStrict_braidCmp hx hz))))
    (K.hexagonators a b c).1 ((BordismBicat.monoidalCells m).hexagonators X Y Z).1

/-- The second hexagonator is forwarded. -/
theorem forwards_hexS (hx : obj a = X) (hy : obj b = Y) (hz : obj c = Z) :
    K.Forwards _ _
      (K.compCmp (K.assocInvCmp hx hy hz)
        (K.compCmp (K.braidCmp (K.obj_tensor_eq hx hy) hz) (K.assocInvCmp hz hx hy)))
      (K.compCmp (K.tensorCmp (K.idIso hx) (K.braidCmp hy hz))
        (K.compCmp (K.assocInvCmp hx hz hy) (K.tensorCmp (K.braidCmp hx hz) (K.idIso hy))))
      (M.symmetric.hexagonators.hexS a b c).hom
      ((BordismBicat m).symmetric.hexagonators.hexS X Y Z).hom :=
  Forwards.of_straight
    ((K.straight_assocInvCmp hx hy hz).comp
      ((K.straight_braidCmp _ hz).comp (K.straight_assocInvCmp hz hx hy)))
    ((Straight.tensor (φ := Tight.refl X) (ψ := Tight.sumComm Y Z) (K.isStrict_idIso hx)
        (K.isStrict_braidCmp hy hz)).comp
      ((K.straight_assocInvCmp hx hz hy).comp (Straight.tensor (φ := Tight.sumComm X Z)
        (ψ := Tight.refl Y) (K.isStrict_braidCmp hx hz) (K.isStrict_idIso hy))))
    (K.hexagonators a b c).2 ((BordismBicat.monoidalCells m).hexagonators X Y Z).2

/-- The syllepsis is forwarded. -/
theorem forwards_syllepsis (hx : obj a = X) (hy : obj b = Y) :
    K.Forwards _ _ (K.braidCmp hx hy) (K.braidInvCmp hy hx)
      (M.symmetric.syllepsis.app a b).hom
      ((BordismBicat m).symmetric.syllepsis.app X Y).hom :=
  Forwards.of_straight (K.straight_braidCmp hx hy) (K.straight_braidInvCmp hy hx)
    (K.syllepsis a b) ((BordismBicat.monoidalCells m).syllepsis X Y)

end MonoidalCells

end BordismB
