import Canon.HigherFusion.Condensation.Proofs.Fibration.Underlying
import Canon.HigherFusion.Condensation.Proofs.Locality.VertexConstant

/-!
# Maps out of collapsed products

Let `Y` be a part of `X` with the same levels at the vertex. The maps out of the quotient of
`A ⊗ X` by the projection of `A ⊗ Y` to `Y` are the pairs of a map from `X` into the exponential
constant over the vertices and a map out of `Y` with the same restriction. So restriction along
a map of `A` is invertible on such quotients when composition is on the exponentials, and, when
`Y` consists of degenerate simplices, only then.

## Main results

* `HigherFusion.Condensation.IsCollapse.isPullback`
* `HigherFusion.Condensation.IsCollapse.isWeakEquivalence_precomp`
* `HigherFusion.Condensation.IsCollapse.isWeakEquivalence_postcomp`
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite
open Limits Canon HomotopicalAlgebra SSet.modelCategoryQuillen

attribute [local instance] CategoryTheory.Functor.functorCategoryMonoidalClosed

universe u

namespace HigherFusion.Condensation

variable {m : ℕ} {A B : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {X Y Q QA QB : SplitIndex m ⥤ SSet.{u}}
  (D : SplitIndex m ⥤ SSet.{u})

/-- Restriction along an isomorphism is one of mapping spaces. -/
theorem isIso_precomp {J : Type} [SmallCategory J] {P P' : J ⥤ SSet.{u}} (e : P ⟶ P') [IsIso e]
    (Z : J ⥤ SSet.{u}) : IsIso (mapSpace.precomp e Z) := by
  have hid : ∀ P : J ⥤ SSet.{u}, mapSpace.precomp (𝟙 P) Z = 𝟙 _ := fun P =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun φ =>
      NatTrans.ext (funext fun _ =>
        (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))
  exact ⟨mapSpace.precomp (CategoryTheory.inv e) Z,
    by rw [← mapSpace.precomp_comp, IsIso.inv_hom_id, hid],
    by rw [← mapSpace.precomp_comp, IsIso.hom_inv_id, hid]⟩

/-- The constant maps, with values in the exponential constant over the vertices. -/
noncomputable def vertexConstantDiag (A : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    D ⟶ vertexConstant A D :=
  pullback.lift (constantMaps ((constFirst m).obj A) D) ((vertexPowerAdjunction m).unit.app D)
    ((vertexPowerAdjunction m).unit.naturality _)

/-- Constant maps restrict to constant maps. -/
theorem constantMaps_pre {W W' : SplitIndex m ⥤ SSet.{u}} (f : W ⟶ W') :
    constantMaps W' D ≫ (MonoidalClosed.pre f).app D = constantMaps W D := by
  rw [curry_pre_app, whiskerRight_snd]

/-- The restriction of exponentials constant over the vertices. -/
noncomputable def vertexConstantMap (f : A ⟶ B) : vertexConstant B D ⟶ vertexConstant A D :=
  pullback.lift (pullback.fst _ _ ≫ (MonoidalClosed.pre ((constFirst m).map f)).app D)
    (pullback.snd _ _) (by
      rw [Category.assoc, ← constantMaps_pre D ((constFirst m).map f), Functor.map_comp,
        Functor.map_comp, ← Category.assoc (pullback.snd _ _), ← pullback.condition,
        Category.assoc]
      exact congrArg (pullback.fst _ _ ≫ ·) ((vertexPowerAdjunction m).unit.naturality _))

/-- The exponential component of a constant map. -/
theorem vertexConstantDiag_fst (A : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    vertexConstantDiag D A ≫ pullback.fst _ _ = constantMaps ((constFirst m).obj A) D :=
  pullback.lift_fst _ _ _

/-- The vertex component of a constant map. -/
theorem vertexConstantDiag_snd (A : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    vertexConstantDiag D A ≫ pullback.snd _ _ = (vertexPowerAdjunction m).unit.app D :=
  pullback.lift_snd _ _ _

/-- The exponential component of the restriction. -/
theorem vertexConstantMap_fst (f : A ⟶ B) :
    vertexConstantMap D f ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (MonoidalClosed.pre ((constFirst m).map f)).app D :=
  pullback.lift_fst _ _ _

/-- The vertex component of the restriction. -/
theorem vertexConstantMap_snd (f : A ⟶ B) :
    vertexConstantMap D f ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- Constant maps restrict to constant maps over the vertices. -/
theorem vertexConstantDiag_map (f : A ⟶ B) :
    vertexConstantDiag D B ≫ vertexConstantMap D f = vertexConstantDiag D A := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, vertexConstantMap_fst, ← Category.assoc, vertexConstantDiag_fst,
      vertexConstantDiag_fst]
    exact constantMaps_pre D _
  · rw [Category.assoc, vertexConstantMap_snd, vertexConstantDiag_snd, vertexConstantDiag_snd]

section Legs

/-- A map into the exponential constant over the vertices as a map out of the product. -/
noncomputable abbrev productLeg (A : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
    (X : SplitIndex m ⥤ SSet.{u}) :
    mapSpace X (vertexConstant A D) ⟶ mapSpace ((constFirst m).obj A ⊗ X) D :=
  mapSpace.postcomp X (pullback.fst _ _) ≫
    (mapSpace.diagramExpIso ((constFirst m).obj A) X D).hom

/-- A map into the exponential constant over the vertices on the degenerate simplices. -/
noncomputable abbrev vertexLeg (A : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
    (X : SplitIndex m ⥤ SSet.{u}) :
    mapSpace X (vertexConstant A D) ⟶
      mapSpace ((constFirst m).obj ((vertexRestriction m).obj X)) D :=
  mapSpace.postcomp X (pullback.snd _ _) ≫ (vertexPowerIso X D).hom

/-- Restriction commutes with composition. -/
theorem precomp_postcomp_comm (ι : Y ⟶ X) {E E' : SplitIndex m ⥤ SSet.{u}} (g : E ⟶ E') :
    mapSpace.precomp ι E ≫ mapSpace.postcomp Y g =
      mapSpace.postcomp X g ≫ mapSpace.precomp ι E' :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    NatTrans.ext (funext fun _ => Category.assoc _ _ _)

/-- The mapping spaces out of degenerate simplices are natural in the source. -/
theorem precomp_vertexPowerIso (ι : Y ⟶ X) :
    mapSpace.precomp ι ((vertexPower m).obj ((vertexRestriction m).obj D)) ≫
        (vertexPowerIso Y D).hom =
      (vertexPowerIso X D).hom ≫
        mapSpace.precomp ((constFirst m).map ((vertexRestriction m).map ι)) D := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => ?_
  exact (congrArg ((constFirstAdjunction m).homEquiv _ D).symm
    ((vertexPowerAdjunction m).homEquiv_naturality_left_symm
      (Functor.whiskerRight ι (tensorRight (SSet.stdSimplex.{u}.obj l.unop))) φ)).trans
        ((constFirstAdjunction m).homEquiv_naturality_left_symm _ _)

/-- The legs are natural in the source. -/
theorem precomp_productLeg (ι : Y ⟶ X) :
    mapSpace.precomp ι (vertexConstant A D) ≫ productLeg D A Y =
      productLeg D A X ≫ mapSpace.precomp ((constFirst m).obj A ◁ ι) D := by
  rw [← Category.assoc, precomp_postcomp_comm, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (mapSpace.diagramExpIso_precomp ι _ D)

/-- The legs are natural in the source. -/
theorem precomp_vertexLeg (ι : Y ⟶ X) :
    mapSpace.precomp ι (vertexConstant A D) ≫ vertexLeg D A Y =
      vertexLeg D A X ≫
        mapSpace.precomp ((constFirst m).map ((vertexRestriction m).map ι)) D := by
  rw [← Category.assoc, precomp_postcomp_comm, Category.assoc, Category.assoc,
    precomp_vertexPowerIso]

/-- The legs of a constant map. -/
theorem diag_productLeg :
    mapSpace.postcomp Y (vertexConstantDiag D A) ≫ productLeg D A Y =
      mapSpace.precomp (snd ((constFirst m).obj A) Y) D := by
  rw [← Category.assoc, ← mapSpace.postcomp_comp, vertexConstantDiag_fst]
  exact postcomp_constantMaps _ Y D

/-- The legs of a constant map. -/
theorem diag_vertexLeg :
    mapSpace.postcomp Y (vertexConstantDiag D A) ≫ vertexLeg D A Y =
      mapSpace.precomp (constFirstCounit Y) D := by
  rw [← Category.assoc, ← mapSpace.postcomp_comp, vertexConstantDiag_snd]
  exact postcomp_unit_vertexPowerIso Y D

/-- The legs are natural in the factor. -/
theorem map_productLeg (f : A ⟶ B) :
    mapSpace.postcomp X (vertexConstantMap D f) ≫ productLeg D A X =
      productLeg D B X ≫ mapSpace.precomp ((constFirst m).map f ▷ X) D := by
  rw [← Category.assoc, ← mapSpace.postcomp_comp, vertexConstantMap_fst,
    mapSpace.postcomp_comp, Category.assoc, mapSpace.diagramExpIso_postcomp, Category.assoc]

/-- The legs are natural in the factor. -/
theorem map_vertexLeg (f : A ⟶ B) :
    mapSpace.postcomp X (vertexConstantMap D f) ≫ vertexLeg D A X = vertexLeg D B X := by
  rw [← Category.assoc, ← mapSpace.postcomp_comp, vertexConstantMap_snd]

end Legs

/-- A part `ι : Y ⟶ X` with the same levels at the vertex, and the quotient `Q` of `A ⊗ X` by
the projection of `A ⊗ Y` to `Y`. -/
structure IsCollapse (A : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (ι : Y ⟶ X)
    (q : (constFirst m).obj A ⊗ X ⟶ Q) (s : Y ⟶ Q) : Prop where
  sameVertices : IsIso ((vertexRestriction m).map ι)
  isPushout : IsPushout ((constFirst m).obj A ◁ ι) (snd _ _) q s

namespace IsCollapse

variable {D} {ι : Y ⟶ X} {q : (constFirst m).obj A ⊗ X ⟶ Q} {s : Y ⟶ Q}

/-- The degenerate simplices of `X` lie in `Y`. -/
noncomputable def intoPart (h : IsCollapse A ι q s) :
    (constFirst m).obj ((vertexRestriction m).obj X) ⟶ Y :=
  haveI := h.sameVertices
  CategoryTheory.inv ((constFirst m).map ((vertexRestriction m).map ι)) ≫ constFirstCounit Y

/-- Followed by the inclusion they are the degenerate simplices of `X`. -/
theorem intoPart_comp (h : IsCollapse A ι q s) : h.intoPart ≫ ι = constFirstCounit X := by
  have := h.sameVertices
  rw [intoPart, Category.assoc, ← constFirstCounit_naturality, IsIso.inv_hom_id_assoc]

/-- A map out of the quotient as a map into the exponential constant over the vertices. -/
noncomputable def toExp (h : IsCollapse A ι q s) (D : SplitIndex m ⥤ SSet.{u}) :
    mapSpace Q D ⟶ mapSpace X (vertexConstant A D) :=
  (isPullback_vertexConstant A X D).lift (mapSpace.precomp q D)
    (mapSpace.precomp (h.intoPart ≫ s) D) (by
      rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, ← h.intoPart_comp,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, h.isPushout.w, ← Category.assoc,
        whiskerLeft_snd, Category.assoc])

/-- The product leg of a map out of the quotient. -/
theorem toExp_productLeg (h : IsCollapse A ι q s) :
    h.toExp D ≫ productLeg D A X = mapSpace.precomp q D :=
  (isPullback_vertexConstant A X D).lift_fst _ _ _

/-- The vertex leg of a map out of the quotient. -/
theorem toExp_vertexLeg (h : IsCollapse A ι q s) :
    h.toExp D ≫ vertexLeg D A X = mapSpace.precomp (h.intoPart ≫ s) D :=
  (isPullback_vertexConstant A X D).lift_snd _ _ _

/-- Restricted to the part, a map out of the quotient is constant. -/
theorem toExp_precomp (h : IsCollapse A ι q s) :
    h.toExp D ≫ mapSpace.precomp ι (vertexConstant A D) =
      mapSpace.precomp s D ≫ mapSpace.postcomp Y (vertexConstantDiag D A) := by
  refine (isPullback_vertexConstant A Y D).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, precomp_productLeg, diag_productLeg, ← Category.assoc,
      toExp_productLeg, ← mapSpace.precomp_comp, ← mapSpace.precomp_comp, h.isPushout.w]
  · have := h.sameVertices
    rw [Category.assoc, Category.assoc, precomp_vertexLeg, diag_vertexLeg, ← Category.assoc,
      toExp_vertexLeg, ← mapSpace.precomp_comp, ← mapSpace.precomp_comp, intoPart, Category.assoc,
      IsIso.hom_inv_id_assoc]

/-- **Maps out of a collapse.** -/
theorem isPullback (h : IsCollapse A ι q s) :
    IsPullback (h.toExp D) (mapSpace.precomp s D) (mapSpace.precomp ι (vertexConstant A D))
      (mapSpace.postcomp Y (vertexConstantDiag D A)) := by
  have := h.sameVertices
  let a := mapSpace.precomp ((constFirst m).map ((vertexRestriction m).map ι)) D
  have : IsIso a := isIso_precomp _ D
  have := isIso_precomp
    ((constFirst m).obj A ◁ (constFirst m).map ((vertexRestriction m).map ι)) D
  have outer := (isPullback_vertexConstant A X D).paste_vert
    (IsPullback.of_vert_isIso (snd := a) (f := mapSpace.precomp
      ((constFirst m).obj A ◁ (constFirst m).map ((vertexRestriction m).map ι)) D)
      (g := mapSpace.precomp (snd ((constFirst m).obj A)
        ((constFirst m).obj ((vertexRestriction m).obj Y))) D) ⟨by
        rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, whiskerLeft_snd]⟩)
  rw [← precomp_vertexLeg, ← mapSpace.precomp_comp, ← MonoidalCategory.whiskerLeft_comp,
    constFirstCounit_naturality, MonoidalCategory.whiskerLeft_comp, mapSpace.precomp_comp]
    at outer
  have inner := outer.of_bot (precomp_productLeg D ι).symm (isPullback_vertexConstant A Y D)
  refine IsPullback.of_right ?_ h.toExp_precomp inner
  rw [toExp_productLeg, diag_productLeg]
  exact mapSpace.isPullback_precomp h.isPushout D

end IsCollapse

variable {D} {ι : Y ⟶ X} {qA : (constFirst m).obj A ⊗ X ⟶ QA} {sA : Y ⟶ QA}
  {qB : (constFirst m).obj B ⊗ X ⟶ QB} {sB : Y ⟶ QB} {f : A ⟶ B} {g : QA ⟶ QB}

/-- The comparison is natural in the factor. -/
theorem IsCollapse.precomp_toExp (hA : IsCollapse A ι qA sA) (hB : IsCollapse B ι qB sB)
    (hq : (constFirst m).map f ▷ X ≫ qB = qA ≫ g) (hs : sA ≫ g = sB) :
    mapSpace.precomp g D ≫ hA.toExp D =
      hB.toExp D ≫ mapSpace.postcomp X (vertexConstantMap D f) := by
  refine (isPullback_vertexConstant A X D).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, toExp_productLeg, map_productLeg, ← Category.assoc,
      toExp_productLeg, ← mapSpace.precomp_comp, ← mapSpace.precomp_comp, hq]
  · rw [Category.assoc, Category.assoc, toExp_vertexLeg, map_vertexLeg, toExp_vertexLeg,
      ← mapSpace.precomp_comp, Category.assoc, hs]
    rfl

/-- Restriction along a map of quotients is a weak equivalence when composition with the
restriction of exponentials is one, out of `X` and out of its part. -/
theorem IsCollapse.isWeakEquivalence_precomp [Mono ι] (hA : IsCollapse A ι qA sA)
    (hB : IsCollapse B ι qB sB) (hq : (constFirst m).map f ▷ X ≫ qB = qA ≫ g)
    (hs : sA ≫ g = sB) (hD : IsInjectivelyFibrant D)
    (hX : IsWeakEquivalence (mapSpace.postcomp X (vertexConstantMap D f)))
    (hY : IsWeakEquivalence (mapSpace.postcomp Y (vertexConstantMap D f))) :
    IsWeakEquivalence (mapSpace.precomp g D) := by
  have hEA := isInjectivelyFibrant_vertexConstant A hD
  have hEB := isInjectivelyFibrant_vertexConstant B hD
  have := mapSpace.fibration_precomp ι hEA
  have := mapSpace.fibration_precomp ι hEB
  have := mapSpace.kanComplex (X := Y) hEA
  have := mapSpace.kanComplex (X := Y) hEB
  have := mapSpace.kanComplex (X := Y) hD
  refine isWeakEquivalence_of_squares hB.isPullback hA.isPullback (b := 𝟙 _)
    (hA.precomp_toExp hB hq hs) ?_ (precomp_postcomp_comm ι _) ?_ hX
    (IsWeakEquivalence.id _) hY
  · rw [← mapSpace.precomp_comp, hs, Category.comp_id]
  · rw [← mapSpace.postcomp_comp, vertexConstantDiag_map, Category.id_comp]

/-- When the part consists of degenerate simplices, composition out of `X` with the restriction
of exponentials is a weak equivalence when restriction along the map of quotients is one. -/
theorem IsCollapse.isWeakEquivalence_postcomp [IsIso (constFirstCounit Y)]
    (hA : IsCollapse A ι qA sA) (hB : IsCollapse B ι qB sB)
    (hq : (constFirst m).map f ▷ X ≫ qB = qA ≫ g) (hs : sA ≫ g = sB)
    (h : IsWeakEquivalence (mapSpace.precomp g D)) :
    IsWeakEquivalence (mapSpace.postcomp X (vertexConstantMap D f)) := by
  have hd : ∀ C, IsIso (mapSpace.postcomp Y (vertexConstantDiag D C)) := fun C => by
    have := isIso_precomp (constFirstCounit Y) D
    have := isIso_precomp ((constFirst m).obj C ◁ constFirstCounit Y) D
    have := (isPullback_vertexConstant C Y D).flip.isIso_fst_of_isIso
    exact IsIso.of_isIso_fac_right (diag_vertexLeg D)
  have := hd A
  have := hd B
  have := hA.isPullback (D := D) |>.isIso_fst_of_isIso
  have := hB.isPullback (D := D) |>.isIso_fst_of_isIso
  have e := hA.precomp_toExp hB hq hs (D := D)
  rw [← IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso (hB.toExp D)), ← e]
  exact h.comp (IsWeakEquivalence.of_isIso _)

end HigherFusion.Condensation
