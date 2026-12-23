/-
Selections between endomorphisms of an object of the model and their constant families.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.CyclicTransfer
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionRelation
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ArrowImageMap
import Canon.FusionFieldTheory.Proofs.Boundary.CellsImages
import Canon.FusionFieldTheory.Proofs.Extension.IdleEdges
import Canon.FusionFieldTheory.Proofs.Extension.LabelNaturality
import Canon.FusionFieldTheory.Proofs.Extension.PartCyclic

/-!
# Selections and constant families

The endomorphisms of an object of the fibrant model of a 3-fold target are, along an equivalence
of the object with the image of a labelled one, the classes of 1-morphisms between two objects of
the target. Constant families of these are the classes of the constant families in a power, so
two different arrows are read on both sides from the morphisms of classes, and the functors of
both readings commute with the constant families of the models.

## Main definitions and results

* `FusionFieldTheory.Extension.labelFunctor_comp_objMap`: functors of labels under maps of
  targets.
* `FusionFieldTheory.Extension.constantModel`: constant families in a power of the model.
* `FusionFieldTheory.Extension.exists_constantSelection`: **the two functors of selections.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (constPower)
open CobordismLow.Local (model)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Whisker

universe w₁ w₂ v₁ v₂ u₁ u₂

/-- A pseudofunctor commutes with whiskering by 1-morphisms on both sides. -/
theorem nonempty_mapFunctor_whisker_iso {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂}
    [Bicategory.{w₂, v₂} B'] (S : Pseudofunctor B B') {a b c d : B} (l : c ⟶ a) (r : b ⟶ d) :
    Nonempty ((Bicategory.precomp b l ⋙ Bicategory.postcomp c r) ⋙ S.mapFunctor c d ≅
      S.mapFunctor a b ⋙
        Bicategory.precomp (S.obj b) (S.map l) ⋙ Bicategory.postcomp (S.obj c) (S.map r)) :=
  ⟨NatIso.ofComponents
    (fun T => S.mapComp (l ≫ T) r ≪≫ Bicategory.whiskerRightIso (S.mapComp l T) (S.map r))
    fun {T T'} θ => by
      show S.map₂ ((l ◁ θ) ▷ r) ≫
          ((S.mapComp (l ≫ T') r).hom ≫ (S.mapComp l T').hom ▷ S.map r) =
        ((S.mapComp (l ≫ T) r).hom ≫ (S.mapComp l T).hom ▷ S.map r) ≫
          (S.map l ◁ S.map₂ θ) ▷ S.map r
      rw [S.map₂_whisker_right, S.map₂_whisker_left]
      simp [-Bicategory.whisker_assoc]⟩

variable {C AR C' AR' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {hC : IsSymmetricMonoidalComplete C} {hA : IsSymmetricMonoidalComplete AR}
  {hC' : IsSymmetricMonoidalComplete C'} {hA' : IsSymmetricMonoidalComplete AR'}
  {i : C ⟶ AR} {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C) (ht : i ≫ t = 𝟙 C)
  {i' : C' ⟶ AR'} {s' t' : AR' ⟶ C'} (hs' : i' ≫ s' = 𝟙 C') (ht' : i' ≫ t' = 𝟙 C')
  (S : Pseudofunctor (LabelBicat hC oneLabel) (LabelBicat hC' oneLabel))
  {a₀ a : LabelBicat hC oneLabel} {j : a₀ ⟶ a} (hj : IsInvertible j)
  {X₀ X : Type*} [Category X₀] [Category X] (A₀ : X₀ ⥤ (a₀ ⟶ a₀)) [A₀.Full] [A₀.EssSurj]
  (A : X ⥤ (S.obj a₀ ⟶ S.obj a₀)) [A.Full] {κ : X₀ ⥤ X}
  (e : A₀ ⋙ S.mapFunctor a₀ a₀ ≅ κ ⋙ A)

include hj e hs ht hs' ht' in
/-- Functors reading selections between endomorphisms of an object give such functors at every
equivalent object, with the same relations and commuting with the images. -/
theorem exists_whiskered_selection :
    ∃ (Ψ₀ : X₀ ⥤ (a ⟶ a)) (Ψ : X ⥤ (S.obj a ⟶ S.obj a)), Ψ₀.Full ∧ Ψ₀.EssSurj ∧ Ψ.Full ∧
      Nonempty (Ψ₀ ⋙ S.mapFunctor a a ≅ κ ⋙ Ψ) ∧
      (∀ {u v : X₀} (P Q : u ⟶ v), HasTwoCells hA hs ht (Ψ₀.map P) (Ψ₀.map Q) ↔
        HasTwoCells hA hs ht (A₀.map P) (A₀.map Q)) ∧
      ∀ {u v : X} (P Q : u ⟶ v), HasTwoCells hA' hs' ht' (Ψ.map P) (Ψ.map Q) ↔
        HasTwoCells hA' hs' ht' (A.map P) (A.map Q) := by
  obtain ⟨j', ⟨eη⟩, ⟨eε⟩⟩ := hj
  let eη' : 𝟙 (S.obj a₀) ≅ S.map j ≫ S.map j' :=
    (S.mapId _).symm ≪≫ (S.mapFunctor _ _).mapIso eη ≪≫ S.mapComp j j'
  let eε' : S.map j' ≫ S.map j ≅ 𝟙 (S.obj a) :=
    (S.mapComp j' j).symm ≪≫ (S.mapFunctor _ _).mapIso eε ≪≫ S.mapId _
  let W₀ := (Bicategory.precompEquivalenceOfIso eε.symm eη.symm a₀).functor ⋙
    (Bicategory.postcompEquivalenceOfIso eη eε a).functor
  let W := (Bicategory.precompEquivalenceOfIso eε'.symm eη'.symm (S.obj a₀)).functor ⋙
    (Bicategory.postcompEquivalenceOfIso eη' eε' (S.obj a)).functor
  obtain ⟨hW⟩ : Nonempty (W₀ ⋙ S.mapFunctor a a ≅ S.mapFunctor a₀ a₀ ⋙ W) :=
    nonempty_mapFunctor_whisker_iso S j' j
  refine ⟨A₀ ⋙ W₀, A ⋙ W, inferInstance, inferInstance, inferInstance,
    ⟨Functor.isoWhiskerLeft A₀ hW ≪≫ Functor.isoWhiskerRight e W⟩, fun P Q => ?_, fun P Q => ?_⟩
  · exact (hasTwoCells_whiskerRight_iff hs ht ⟨j', ⟨eη⟩, ⟨eε⟩⟩ _ _).trans
      (hasTwoCells_whiskerLeft_iff hs ht ⟨j, ⟨eε.symm⟩, ⟨eη.symm⟩⟩ _ _)
  · exact (hasTwoCells_whiskerRight_iff hs' ht' ⟨S.map j', ⟨eη'⟩, ⟨eε'⟩⟩ _ _).trans
      (hasTwoCells_whiskerLeft_iff hs' ht' ⟨S.map j, ⟨eε'.symm⟩, ⟨eη'.symm⟩⟩ _ _)

end Whisker

section Labels

variable {D D' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (η : D ⟶ D')
  {x y : (D.obj oneLabel).Obj}

variable (hD : IsSymmetricMonoidalComplete D)
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  {hC' : IsSymmetricMonoidalComplete (D' ⋙ truncation 2 1)}
  {a b : LabelBicat hC oneLabel} {a' b' : LabelBicat hC' oneLabel}
  (ha : (targetMap hC hC' (Functor.whiskerRight η (truncation 2 1)) oneLabel).obj a = a')
  (hb : (targetMap hC hC' (Functor.whiskerRight η (truncation 2 1)) oneLabel).obj b = b')
  {L₀ : hoCat ((D.obj oneLabel).homSpace x y) ⥤ (a ⟶ b)}
  {L : hoCat ((D'.obj oneLabel).homSpace (objMap (η.app oneLabel) x) (objMap (η.app oneLabel) y)) ⥤
    (a' ⟶ b')}
  (he : ∀ u, (L₀.obj (hoCat.mk u)).edge = labelEdge D u)
  (hm : ∀ {u v} (P : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj),
    cellArrowOf hC (L₀.map (hoCat.homMk P)) = labelArrow D (appendObj ⦋0⦌ _ P))
  (he' : ∀ u, (L.obj (hoCat.mk u)).edge = labelEdge D' u)
  (hm' : ∀ {u v} (P : (((D'.obj oneLabel).homSpace (objMap (η.app oneLabel) x)
      (objMap (η.app oneLabel) y)).homSpace u v).Obj),
    cellArrowOf hC' (L.map (hoCat.homMk P)) = labelArrow D' (appendObj ⦋0⦌ _ P))

include hD he hm he' hm' in
/-- **Functors of labels commute with maps of targets.** -/
theorem labelFunctor_comp_objMap :
    L₀ ⋙ targetHom (Functor.whiskerRight η (truncation 2 1)) ha hb =
      hoCat.map (homSpaceMap (η.app oneLabel) x y) ⋙ L := by
  refine CategoryTheory.Functor.ext (fun p => ?_) fun p q f => ?_
  · obtain ⟨u, rfl⟩ := hoCat.mk_bijective.2 p
    exact MarkedArr.ext' ((edge_targetHom _ ha hb _).trans
      ((congrArg (mapPoint _) (he u)).trans
        ((mapPoint_labelEdge_map η rfl rfl rfl).trans (he' _).symm)))
  · obtain ⟨u, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨v, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨P, rfl⟩ := exists_homMk_eq (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) x y) f
    refine HoPoint.arrow_injective (Eq.trans ?_ (Boundary.arrow_eqToHom_cell _ _ _).symm)
    refine (cellArrowOf_targetHom _ ha hb _).trans ((congrArg (fun t => HoArrow.map _ t)
      (hm P)).trans ((labelArrow_appendObj_map η rfl rfl rfl rfl P).trans ?_))
    exact (hm' _).symm.trans
      (congrArg (fun t => cellArrowOf hC' (L.map t)) (hoCat.map_map_homMk _ P).symm)

end Labels

section Square

variable {C₁ C₂ C₃ C₄ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {h₁ : IsSymmetricMonoidalComplete C₁} {h₂ : IsSymmetricMonoidalComplete C₂}
  {h₃ : IsSymmetricMonoidalComplete C₃} {h₄ : IsSymmetricMonoidalComplete C₄}
  {F : C₁ ⟶ C₂} {G : C₂ ⟶ C₄} {F' : C₁ ⟶ C₃} {G' : C₃ ⟶ C₄}

/-- A commuting square of maps of targets carries functors to the endomorphisms of an object that
commute with one of its sides to functors that commute with the other side. -/
theorem nonempty_targetHom_square (e : F ≫ G = F' ≫ G') {x : LabelBicat h₁ oneLabel}
    {y : LabelBicat h₃ oneLabel} {z : LabelBicat h₂ oneLabel}
    (hy : (targetMap h₁ h₃ F' oneLabel).obj x = y) (hz : (targetMap h₁ h₂ F oneLabel).obj x = z)
    (hsq : (targetMap h₃ h₄ G' oneLabel).obj y = (targetMap h₂ h₄ G oneLabel).obj z)
    {X₀ X : Type*} [Category X₀] [Category X] {κ : X₀ ⥤ X} {L₀ : X₀ ⥤ (x ⟶ x)}
    {L : X ⥤ (y ⟶ y)} (hV : L₀ ⋙ targetHom F' hy hy = κ ⋙ L) :
    Nonempty ((L₀ ⋙ targetHom F hz hz) ⋙
        (targetMap h₂ h₄ G oneLabel).mapFunctor z z ≅ κ ⋙ L ⋙ targetHom G' hsq hsq) := by
  subst hy hz
  have hG : ∀ a b : LabelBicat h₂ oneLabel, (targetMap h₂ h₄ G oneLabel).mapFunctor a b =
      targetHom (hC := h₂) (hC' := h₄) G (x := a) (y := b) rfl rfl :=
    fun a b => (targetHom_eq_homImage G rfl rfl).symm
  rw [hG]
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L₀
    (targetHomTrans F rfl rfl rfl rfl rfl (targetMap_obj_trans F rfl x).symm
        (targetMap_obj_trans F rfl x).symm ≪≫
      (targetHomTrans (H := F ≫ G) F' e.symm rfl rfl hsq hsq _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫ eqToIso (congrArg (· ⋙ targetHom G' hsq hsq) hV) ≪≫
    Functor.associator _ _ _⟩

end Square

section Constant

variable (K : SSet.{0}) {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- Constant families in a power of the fibrant model. -/
abbrev constantModel (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    Functor.curry.obj (model C) ⟶ Functor.curry.obj (model C ⋙ ihom K) :=
  Functor.curry.map (constPower (model C) K)

/-- The constant families of the truncation go to those of its model. -/
theorem modelUnit_comp_constantModel :
    modelUnit (D ⋙ truncation 2 1) ≫ constantModel K (D ⋙ truncation 2 1) =
      Functor.whiskerRight (constantFamilies K D) (truncation 2 1) ≫ truncationPowerUnit K D :=
  NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun j ↦
    (CobordismLow.DimensionOne.constantFamilyMaps_naturality K
      (((modelUnit (D ⋙ truncation 2 1)).app m).app j))))

variable (hD : IsSymmetricMonoidalComplete D)
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D)))}
  {hMK : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom K))}
  {hMAK : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom K))}

include hD in
/-- The cells of labels of a power have two different arrows in the power of the model exactly
when their classes have two different morphisms, as soon as one is fixed. -/
theorem hasTwoCells_powerLabels_iff
    {hP : IsSymmetricMonoidalComplete ((powerTarget K).obj D ⋙ truncation 2 1)}
    {a b : LabelBicat hP oneLabel} {a' b' : LabelBicat hMK oneLabel}
    {x y : (((powerTarget K).obj D).obj oneLabel).Obj}
    (ha : (targetMap hP hMK (truncationPowerUnit K D) oneLabel).obj a = a')
    (hb : (targetMap hP hMK (truncationPowerUnit K D) oneLabel).obj b = b')
    (L : hoCat ((((powerTarget K).obj D).obj oneLabel).homSpace x y) ⥤ (a ⟶ b))
    (he : ∀ u, (L.obj (hoCat.mk u)).edge = labelEdge ((powerTarget K).obj D) u)
    (hm : ∀ {u v} (P : (((((powerTarget K).obj D).obj oneLabel).homSpace x y).homSpace u v).Obj),
      cellArrowOf hP (L.map (hoCat.homMk P)) =
        labelArrow ((powerTarget K).obj D) (appendObj ⦋0⦌ _ P))
    {u v} (P Q : (((((powerTarget K).obj D).obj oneLabel).homSpace x y).homSpace u v).Obj)
    (z : hoCat.mk P ⟶ hoCat.mk Q)
    (hz : ∀ (i : hoCat.mk P ≅ hoCat.mk P) (j : hoCat.mk Q ≅ hoCat.mk Q), i.hom ≫ z ≫ j.hom = z) :
    HasTwoCells hMAK (modelPowerHom_comp_eq_id K (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id K (identityArrow_arrowTarget D))
        ((L ⋙ targetHom (truncationPowerUnit K D) ha hb).map (hoCat.homMk P))
        ((L ⋙ targetHom (truncationPowerUnit K D) ha hb).map (hoCat.homMk Q)) ↔
      Nontrivial (hoCat.mk P ⟶ hoCat.mk Q) :=
  have hDK := isSymmetricMonoidalComplete_powerTarget K hD
  (hasTwoCells_modelPower_iff K D (hPA := isSymmetricMonoidalComplete_fixLast hDK ⦋1⦌) hD
    ha hb _ _).trans (hasTwoCells_iff_nontrivial hDK _ _ (he u) (he v) (hm P) (hm Q) z hz)

include hD in
/-- **The functors of selections.** The endomorphisms of an object of the model and those of its
constant family are, up to isomorphism and along full functors, classes of 1-morphisms between two
objects of the target and between their constant families; the functors commute with constant
families, and two different arrows between cells are two different morphisms of classes wherever
one is fixed by the automorphisms of its ends. -/
theorem exists_constantSelection (a : LabelBicat hM oneLabel) :
    ∃ (x : (D.obj oneLabel).Obj) (Ψ₀ : hoCat ((D.obj oneLabel).homSpace x x) ⥤ (a ⟶ a))
      (Ψ : hoCat ((((powerTarget K).obj D).obj oneLabel).homSpace
          (objMap ((constantFamilies K D).app oneLabel) x)
          (objMap ((constantFamilies K D).app oneLabel) x)) ⥤
        ((targetMap hM hMK (constantModel K _) oneLabel).obj a ⟶
          (targetMap hM hMK (constantModel K _) oneLabel).obj a)),
      Ψ₀.Full ∧ Ψ₀.EssSurj ∧ Ψ.Full ∧
      Nonempty (Ψ₀ ⋙ (targetMap hM hMK (constantModel K _) oneLabel).mapFunctor a a ≅
        hoCat.map (homSpaceMap ((constantFamilies K D).app oneLabel) x x) ⋙ Ψ) ∧
      (∀ {u v : ((D.obj oneLabel).homSpace x x).Obj}
          (P Q : (((D.obj oneLabel).homSpace x x).homSpace u v).Obj),
        (∃ z : hoCat.mk P ⟶ hoCat.mk Q, ∀ (i : hoCat.mk P ≅ hoCat.mk P)
            (j : hoCat.mk Q ≅ hoCat.mk Q), i.hom ≫ z ≫ j.hom = z) →
          (HasTwoCells (C := Functor.curry.obj (model (D ⋙ truncation 2 1))) hMA
              (modelHom_comp_eq_id (identityArrow_arrowSource D))
              (modelHom_comp_eq_id (identityArrow_arrowTarget D))
              (Ψ₀.map (hoCat.homMk P)) (Ψ₀.map (hoCat.homMk Q)) ↔
            Nontrivial (hoCat.mk P ⟶ hoCat.mk Q))) ∧
      ∀ {u v} (P Q : ((((((powerTarget K).obj D).obj oneLabel).homSpace
          (objMap ((constantFamilies K D).app oneLabel) x)
          (objMap ((constantFamilies K D).app oneLabel) x))).homSpace u v).Obj),
        (∃ z : hoCat.mk P ⟶ hoCat.mk Q, ∀ (i : hoCat.mk P ≅ hoCat.mk P)
            (j : hoCat.mk Q ≅ hoCat.mk Q), i.hom ≫ z ≫ j.hom = z) →
          (HasTwoCells (C := Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom K)) hMAK
              (modelPowerHom_comp_eq_id K (identityArrow_arrowSource D))
              (modelPowerHom_comp_eq_id K (identityArrow_arrowTarget D))
              (Ψ.map (hoCat.homMk P)) (Ψ.map (hoCat.homMk Q)) ↔
            Nontrivial (hoCat.mk P ⟶ hoCat.mk Q)) := by
  have hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1) :=
    (fixLast_zero D) ▸ isSymmetricMonoidalComplete_fixLast hD ⦋0⦌
  have hCA : IsSymmetricMonoidalComplete (arrows D) := isSymmetricMonoidalComplete_fixLast hD ⦋1⦌
  have hDK := isSymmetricMonoidalComplete_powerTarget K hD
  have hP : IsSymmetricMonoidalComplete ((powerTarget K).obj D ⋙ truncation 2 1) :=
    (fixLast_zero _) ▸ isSymmetricMonoidalComplete_fixLast hDK ⦋0⦌
  obtain ⟨a₁, a₀, ha₀, j, hj⟩ : ∃ (a₁ : LabelBicat hC oneLabel) (a₀ : LabelBicat hM oneLabel)
      (_ : (targetMap hC hM (modelUnit (D ⋙ truncation 2 1)) oneLabel).obj a₁ = a₀)
      (j : a₀ ⟶ a), IsInvertible j := by
    obtain ⟨a₁, j, hj⟩ := exists_isInvertible_image (hC := hC)
      (isWeakEquivalence_modelUnit (D ⋙ truncation 2 1)) a
    exact ⟨a₁, _, rfl, j, hj⟩
  obtain ⟨x, hx⟩ := Dualizable.exists_labelMark_eq (hC := hC) a₁
  -- the endomorphisms of the image
  obtain ⟨L₀, hL₀, hLe, hLm⟩ := exists_labelFunctor hD (a := a₁) (b := a₁) hx hx
  have hL₀s : L₀.EssSurj := ⟨fun f => by
    obtain ⟨u, hu⟩ := exists_labelEdge_eq D hD hx hx f
    exact ⟨hoCat.mk u, ⟨eqToIso (MarkedArr.ext' ((hLe u).trans hu.symm))⟩⟩⟩
  obtain ⟨c₁, hc₀⟩ : ∃ c₁ : LabelBicat hP oneLabel, (targetMap hC hP
      (Functor.whiskerRight (constantFamilies K D) (truncation 2 1)) oneLabel).obj a₁ = c₁ :=
    ⟨_, rfl⟩
  have hc₁ : c₁.mark = labelMark (D := (powerTarget K).obj D)
      (objMap ((constantFamilies K D).app oneLabel) x) := by
    subst hc₀
    exact ((congrArg (mapPoint _) hx).trans (mapPoint_labelMark_map (constantFamilies K D) rfl))
  have hsq : (targetMap hP hMK (truncationPowerUnit K D) oneLabel).obj c₁ =
      (targetMap hM hMK (constantModel K (D ⋙ truncation 2 1)) oneLabel).obj a₀ := by
    subst hc₀ ha₀
    exact (targetMap_obj_trans _ rfl a₁).trans
      (targetMap_obj_trans (modelUnit (D ⋙ truncation 2 1)) (modelUnit_comp_constantModel K)
        a₁).symm
  obtain ⟨L, hL, hLKe, hLKm⟩ := exists_labelFunctor hDK (a := c₁) (b := c₁) hc₁ hc₁
  have hrel := isWeakEquivalence_powerTargetUnit K
    ((fixLast_zero D) ▸ isSymmetricMonoidalComplete_fixLast hD ⦋0⦌)
  have hTfull := (full_faithful_targetHom (F := truncationPowerUnit K D) hrel hsq hsq).1
  let T₀ := targetHom (hC := hC) (hC' := hM) (modelUnit (D ⋙ truncation 2 1))
    (x := a₁) (y := a₁) ha₀ ha₀
  have hT₀ : T₀.EssSurj ∧ T₀.Full :=
    ⟨essSurj_targetHom (Φ := modelUnit (D ⋙ truncation 2 1))
        (isWeakEquivalence_modelUnit (D ⋙ truncation 2 1)) ha₀ ha₀,
      (full_faithful_targetHom (isWeakEquivalence_modelUnit (D ⋙ truncation 2 1)) ha₀ ha₀).1⟩
  have := hT₀.1
  have := hT₀.2
  obtain ⟨hbase⟩ := nonempty_targetHom_square (h₁ := hC) (h₂ := hM) (h₃ := hP) (h₄ := hMK)
    (modelUnit_comp_constantModel K) hc₀ ha₀ hsq
    (labelFunctor_comp_objMap (constantFamilies K D) hD (hC := hC) (hC' := hP)
      (a := a₁) (b := a₁) (a' := c₁) (b' := c₁) hc₀ hc₀ hLe hLm hLKe hLKm)
  obtain ⟨Ψ₀, Ψ, h₀, h₀', h₁, hiso, hrel₀, hrelK⟩ := exists_whiskered_selection
    (C := Functor.curry.obj (model (D ⋙ truncation 2 1)))
    (C' := Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom K))
    (hA := hMA) (hA' := hMAK) (modelHom_comp_eq_id (identityArrow_arrowSource D))
    (modelHom_comp_eq_id (identityArrow_arrowTarget D))
    (modelPowerHom_comp_eq_id K (identityArrow_arrowSource D))
    (modelPowerHom_comp_eq_id K (identityArrow_arrowTarget D))
    (targetMap hM hMK (constantModel K (D ⋙ truncation 2 1)) oneLabel) hj (L₀ ⋙ T₀)
    (L ⋙ targetHom (truncationPowerUnit K D) hsq hsq) hbase
  refine ⟨x, Ψ₀, Ψ, h₀, h₀', h₁, hiso, fun {u v} P Q ⟨z, hz⟩ => ?_,
    fun {u v} P Q ⟨z, hz⟩ => ?_⟩
  · refine (hrel₀ (hoCat.homMk P) (hoCat.homMk Q)).trans ?_
    rw [Functor.comp_map, Functor.comp_map]
    refine (hasTwoCells_modelUnit_iff (hC := hC) (hA := hCA) (identityArrow_arrowSource D)
      (identityArrow_arrowTarget D) (hM := hM) (hMA := hMA) ha₀ ha₀
      (L₀.map (hoCat.homMk P)) (L₀.map (hoCat.homMk Q))).trans ?_
    exact hasTwoCells_iff_nontrivial hD _ _ (hLe u) (hLe v) (hLm P) (hLm Q) z hz
  · exact Iff.trans (hrelK _ _)
      (hasTwoCells_powerLabels_iff K hD hsq hsq L hLKe hLKm P Q z hz)

end Constant

end FusionFieldTheory.Extension
