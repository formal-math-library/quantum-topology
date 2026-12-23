/-
Invertible endomorphisms of an object of a part read at vector spaces: automorphisms and families.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RestrictionClass
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedSelection
import Canon.FusionFieldTheory.Proofs.Powers.FamilyPreimage

/-!
# Automorphisms of invertible endomorphisms

In a part an object which is read at vector spaces has only the identity as an automorphism of its
identity. Whiskering with an inverse, the same holds of every invertible endomorphism of the
object, as the autoequivalences of vector spaces are trivial. So the values of an invertible family
over parameters of endomorphisms have no automorphisms, the loops of the family are trivial and
its restrictions along loops are constant.

## Main results

* `FusionFieldTheory.Extension.eq_id_of_isIso_of_isInvertible`: **no automorphisms of invertible
  endomorphisms.**
* `FusionFieldTheory.Extension.eq_id_of_isIso_of_family`: **no automorphisms of the values of an
  invertible family.**
* `FusionFieldTheory.Extension.exists_iso_restrict_of_isInvertible`: **restrictions of invertible
  endomorphisms along loops are constant.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat hiding IsInvertible
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open FusionFieldTheory.Dualizable
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

/-- If the identity of an object has only the identity as automorphism, so has every invertible
endomorphism of it. -/
theorem eq_id_of_isIso_of_forall_id {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b : B}
    (h : ∀ (φ : 𝟙 a ⟶ 𝟙 a) [IsIso φ], φ = 𝟙 _) {f : b ⟶ a} (hf : IsInvertible f)
    (ψ : f ⟶ f) [IsIso ψ] : ψ = 𝟙 f := by
  obtain ⟨E, rfl⟩ := (isInvertible_iff_exists_equivalence).1 hf
  have h' := h (E.counit.inv ≫ E.inv ◁ ψ ≫ E.counit.hom)
  have h'' : E.inv ◁ ψ = E.inv ◁ 𝟙 E.hom := by
    rw [← cancel_epi E.counit.inv, ← cancel_mono E.counit.hom, Category.assoc, h']
    simp
  exact (Bicategory.whiskerLeftIsoEquiv E.counit.symm E.unit.symm _ _).injective
    (a₁ := asIso ψ) (a₂ := Iso.refl _) (Iso.ext h'') |> congrArg Iso.hom

/-- Where two 1-morphisms go to images of images, so does their composite. -/
theorem nonempty_iso_map_map_comp {B' : Type u₂} [Bicategory.{w₂, v₂} B'] {B'' : Type u₃}
    [Bicategory.{w₃, v₃} B''] {B : Type u₁} [Bicategory.{w₁, v₁} B] (K : B ⥤ᵖ B') (T : B' ⥤ᵖ B'')
    {a b c : B} {f : a ⟶ b} {g : b ⟶ c} {F : K.obj a ⟶ K.obj b} {G : K.obj b ⟶ K.obj c}
    (e : T.map F ≅ T.map (K.map f)) (e' : T.map G ≅ T.map (K.map g)) :
    Nonempty (T.map (F ≫ G) ≅ T.map (K.map (f ≫ g))) :=
  ⟨T.mapComp _ _ ≪≫ Bicategory.whiskerRightIso e _ ≪≫ Bicategory.whiskerLeftIso _ e' ≪≫
    (T.mapComp _ _).symm ≪≫ T.map₂Iso (K.mapComp f g).symm⟩

/-- Conjugates of images by images of invertible 1-morphisms go to images. -/
theorem exists_iso_map_map_of_conjugate {B' : Type u₂} [Bicategory.{w₂, v₂} B'] {B'' : Type u₃}
    [Bicategory.{w₃, v₃} B''] {B : Type u₁} [Bicategory.{w₁, v₁} B] (K : B ⥤ᵖ B') (T : B' ⥤ᵖ B'')
    {a x : B} {P : K.obj a ⟶ K.obj a} {q : a ⟶ x} {q' : x ⟶ a} (i : 𝟙 a ≅ q ≫ q')
    {X : K.obj x ⟶ K.obj x} (iX : K.map q' ≫ P ≫ K.map q ≅ X) {m : x ⟶ x}
    (iR : T.map X ≅ T.map (K.map m)) :
    ∃ p : a ⟶ a, Nonempty (T.map P ≅ T.map (K.map p)) := by
  let u : 𝟙 (K.obj a) ≅ K.map q ≫ K.map q' :=
    (K.mapId a).symm ≪≫ K.map₂Iso i ≪≫ K.mapComp q q'
  let iP : P ≅ K.map q ≫ X ≫ K.map q' := Iso.refl _ ≪⊗≫
    Bicategory.whiskerRightIso u P ≪⊗≫
    Bicategory.whiskerLeftIso ((K.map q ≫ K.map q') ≫ P) u ≪⊗≫
    Bicategory.whiskerLeftIso (K.map q) (Bicategory.whiskerRightIso iX (K.map q')) ≪⊗≫ Iso.refl _
  obtain ⟨c⟩ := nonempty_iso_map_map_comp K T (g := q') iR (Iso.refl _)
  obtain ⟨c'⟩ := nonempty_iso_map_map_comp K T (f := q) (Iso.refl _) c
  exact ⟨_, ⟨T.map₂Iso iP ≪≫ c'⟩⟩

variable {k : Type} [Field k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {Fc : Set (EdgeClasses A)} {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn Fc m K z)
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {R : TCReading k (LabelBicat hN oneLabel)} {a b : LabelBicat hM oneLabel}

include hι in
/-- **No automorphisms of invertible endomorphisms.** In a part an invertible 1-morphism to an
object which is read at vector spaces has only the identity as an invertible cell to itself. -/
theorem eq_id_of_isIso_of_isInvertible
    (e : Bicategory.Equivalence
      ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a)
      (R.pt (FinTensorCat.vect k)))
    {f : b ⟶ a} (hf : IsInvertible f) (ψ : f ⟶ f) [IsIso ψ] : ψ = 𝟙 f :=
  eq_id_of_isIso_of_forall_id (fun φ _ ↦ eq_id_of_isIso_conjugate hι e φ) hf ψ

section Labels

variable (hD : IsSymmetricMonoidalComplete D)
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  {x : (D.obj oneLabel).Obj}
  (e : Bicategory.Equivalence
    ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj
      (partPoint hC hM x)) (R.pt (FinTensorCat.vect k)))

include hι hD e in
/-- An arrow of an object read at vector spaces with an invertible 1-morphism for its label has
only the identity as an invertible class to itself. -/
theorem eq_id_of_isIso_of_label {g : (⟨labelMark x⟩ : LabelBicat hC oneLabel) ⟶ ⟨labelMark x⟩}
    (hg : IsInvertible g) {v : ((D.obj oneLabel).homSpace x x).Obj} (hv : g.edge = labelEdge D v)
    (φ : hoCat.mk v ⟶ hoCat.mk v) (hφ : IsIso φ) : φ = 𝟙 _ := by
  obtain ⟨Ψ, -, hΨ, he, -⟩ := exists_labelFunctor_faithful hD (hC := hC)
    (a := (⟨labelMark x⟩ : LabelBicat hC oneLabel)) (b := ⟨labelMark x⟩) rfl rfl
  obtain rfl : Ψ.obj (hoCat.mk v) = g := MarkedArr.ext' ((he v).trans hv.symm)
  have := isEquivalence_mapFunctor_toModel (hC := hC) (hM := hM) (k := oneLabel) ⟨labelMark x⟩
    ⟨labelMark x⟩
  let T := (targetMap hC hM (toModel _) oneLabel).mapFunctor ⟨labelMark x⟩ ⟨labelMark x⟩
  have : IsIso ((Ψ ⋙ T).map φ) := Functor.map_isIso _ φ
  refine (Ψ ⋙ T).map_injective ?_
  rw [CategoryTheory.Functor.map_id]
  have key := fun ψ (h : IsIso ψ) ↦ eq_id_of_isIso_of_isInvertible hι e
    (Dualizable.isInvertible_map (targetMap hC hM (toModel _) oneLabel) hg) ψ
  exact key _ this

variable {S : SSet.{0}} {hS : IsSymmetricMonoidalComplete ((powerTarget S).obj D ⋙ truncation 2 1)}
  {hMS : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}
  {c : LabelBicat hS oneLabel} {a' : LabelBicat hMS oneLabel}

include hι hD e in
/-- An invertible family of arrows of such an object has at every parameter a value with only the
identity as an invertible class to itself. -/
theorem eq_id_of_isIso_of_family
    (hc : c.mark = labelMark (D := (powerTarget S).obj D) (constObj S x))
    (ha' : (targetMap hS hMS (truncationPowerUnit S D) oneLabel).obj c = a')
    {U : ((((powerTarget S).obj D).obj oneLabel).homSpace (constObj S x) (constObj S x)).Obj}
    {X : a' ⟶ a'} (hX : X.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
      (labelEdge ((powerTarget S).obj D) U)) (hXi : IsInvertible X) {s : S _⦋0⦌}
    (hs : objMap ((pointValue D s).app oneLabel) (constObj S x) = x)
    {v : ((D.obj oneLabel).homSpace x x).Obj}
    (hv : objMap (homSpaceMapOfEq ((pointValue D s).app oneLabel) hs hs) U = v)
    (φ : hoCat.mk v ⟶ hoCat.mk v) (hφ : IsIso φ) : φ = 𝟙 _ := by
  obtain ⟨Ψ, -, he, -⟩ := exists_labelFunctor (isSymmetricMonoidalComplete_powerTarget S hD)
    (hC := hS) (a := c) (b := c) hc hc
  have hX' : (targetHom (truncationPowerUnit S D) ha' ha').obj (Ψ.obj (hoCat.mk U)) = X :=
    MarkedArr.ext' ((edge_targetHom _ ha' ha' _).trans
      ((congrArg (mapPoint _) (he U)).trans hX.symm))
  have hg : IsInvertible (Ψ.obj (hoCat.mk U)) := isInvertible_of_targetHom
    (isWeakEquivalence_powerTargetUnit S
      ((fixLast_zero D) ▸ isSymmetricMonoidalComplete_fixLast hD ⦋0⦌)) ha' ha' (hX'.symm ▸ hXi)
  have hc₁ : (targetMap hS hC (Functor.whiskerRight (pointValue D s) (truncation 2 1))
      oneLabel).obj c = ⟨labelMark x⟩ :=
    congrArg MarkedBicat.mk ((congrArg (mapPoint _) hc).trans (mapPoint_labelMark_map _ hs))
  exact eq_id_of_isIso_of_label hι hD e (isInvertible_targetHom _ hc₁ hc₁ hg)
    ((edge_targetHom _ hc₁ hc₁ _).trans ((congrArg (mapPoint _) (he U)).trans
      (mapPoint_labelEdge_map (pointValue D s) (hx := hs) (hy := hs) hv))) φ hφ

end Labels

section Loops

open FusionFieldTheory.Dualizable (zeroFunctor)
open CobordismLow.DimensionOne (evalPower)

variable {m : ℕ} {W : NUpleSimplicialSpace.{0} (m + 1)} [SSet.KanComplex (W.zeroSlice _⦋0⦌)]

/-- A loop at an object with only the identity as automorphism has the identity as arrow. -/
theorem pathArrow_map_eq_id_of_forall_isIso (hW : IsCompleteNFoldSegal W) (l : circle ⟶ W.core)
    (h : ∀ φ : hoCat.mk (l.app (op ⦋0⦌) circleBase) ⟶ hoCat.mk (l.app (op ⦋0⦌) circleBase),
      IsIso φ → φ = 𝟙 _) :
    (pathArrow (circleProj ≫ l ≫
        W.map (toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))).op)).map (constMap W.zeroSlice) =
      HoArrow.id (W.objZero (l.app (op ⦋0⦌) circleBase)) := by
  let a : (powerSpace circle W).Obj := Canon.ihomVertex l
  obtain ⟨μ, hμ⟩ := exists_monodromy hW a
  have e : objMap (evalPower W circleBase) a = l.app (op ⦋0⦌) circleBase :=
    Canon.evalVertex_ihomVertex l circleBase
  have hend : ∀ i, (pathSpace.ev (W.zeroSlice _⦋0⦌) i).app (op ⦋0⦌)
      (circleLoop (W := W.zeroSlice) ((powerSpace circle W).objZero a)) =
        W.objZero (objMap (evalPower W circleBase) a) := fun i ↦
    (congrArg (fun t ↦ (t.app (op ⦋0⦌)).app (op ⦋0⦌) ((powerSpace circle W).objZero a))
      (circleRestrict_evalPower W.zeroSlice i)).trans (evalPower_objZero a)
  have : IsIso μ := by
    have : IsIso ((zeroFunctor hW).map μ) := HoPoint.IsPath.isIso
      ⟨_, (src_pathSpaceArrow _).trans (hend 0), (tgt_pathSpaceArrow _).trans (hend 1), hμ.symm⟩
    exact isIso_of_reflects_iso μ (zeroFunctor hW)
  have key : ∀ {o} (_ : o = l.app (op ⦋0⦌) circleBase) (φ : hoCat.mk (n := m) o ⟶ hoCat.mk o),
      IsIso φ → φ = 𝟙 _ := fun ho ↦ by
    subst ho
    exact h
  rw [key e μ this, CategoryTheory.Functor.map_id, HoPoint.arrow_id] at hμ
  rw [← arrow_circleLoop_objZero]
  exact hμ.symm.trans (congrArg (fun o ↦ HoArrow.id (W.objZero o)) e)

end Loops

section Constants

open CobordismLow.DimensionOne (evalPower)

/-- The value at a parameter of a family of arrows between constants. -/
theorem objMap_homSpaceMapOfEq_ihomVertex {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 1)}
    {S : SSet.{0}} (s : S _⦋0⦌) (φ : powerSpace S Y ⟶ Y) (hφ : φ = evalPower Y s) {x y : Y.Obj}
    (hx : objMap φ (constObj S x) = x) (hy : objMap φ (constObj S y) = y)
    (w : S ⟶ (Y.homSpace x y).core) :
    objMap (homSpaceMapOfEq φ hx hy) (objMap (powerHomSpace S Y x y) (Canon.ihomVertex w)) =
      w.app (op ⦋0⦌) s := by
  subst hφ
  exact (NatTrans.comp_app_apply _ _ _ _).symm.trans
    ((congrArg (fun F ↦ objMap F (Canon.ihomVertex w))
      (powerHomSpace_evalPower S Y s x y _ _)).trans
      (Canon.evalVertex_ihomVertex w s))

end Constants

section Restriction

open CobordismLow.DimensionOne (constPower)
open MonoidalClosed (pre)

variable [CharZero k] {S : SSet.{0}} (P : TCPresentation k A)
  {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  (hD : IsSymmetricMonoidalComplete D) (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
  {hMS : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}
  {hMK : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))}

variable {x : (D.obj oneLabel).Obj}

include hD hC in
/-- A family over parameters whose values along a loop have only the identity as automorphism
restricts to a constant in the power of the model over the circle. -/
theorem exists_iso_restrict_of_forall_isIso (f : circle ⟶ S)
    {w : S ⟶ ((D.obj oneLabel).homSpace x x).core}
    {X : (targetMap hM hMS (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S))
        oneLabel).obj (partPoint hC hM x) ⟶
      (targetMap hM hMS (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S))
        oneLabel).obj (partPoint hC hM x)}
    (hX : X.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
      (labelEdge ((powerTarget S).obj D)
        (objMap (powerHomSpace S (D.obj oneLabel) x x) (Canon.ihomVertex w))))
    (hone : ∀ φ : hoCat.mk ((f ≫ w).app (op ⦋0⦌) circleBase) ⟶
      hoCat.mk ((f ≫ w).app (op ⦋0⦌) circleBase), IsIso φ → φ = 𝟙 _) :
    ∃ m : partPoint hC hM x ⟶ partPoint hC hM x, Nonempty
      ((targetMap hMS hMK (Functor.curry.map (Functor.whiskerLeft (model (D ⋙ truncation 2 1))
          (pre f))) oneLabel).map X ≅
        (targetMap hMS hMK (Functor.curry.map (Functor.whiskerLeft (model (D ⋙ truncation 2 1))
          (pre f))) oneLabel).map ((targetMap hM hMS (Functor.curry.map
            (constPower (model (D ⋙ truncation 2 1)) S)) oneLabel).map m)) := by
  have hH := isCompleteNFoldSegal_homSpace (hD.2 oneLabel) x x
  have : SSet.KanComplex (((D.obj oneLabel).homSpace x x).zeroSlice _⦋0⦌) :=
    (isCompleteSegalSpace_zeroSlice hH).1.1 0
  exact exists_iso_restrict_of_pathArrow_eq hD hC (hM₀ := hM) (hM := hMK) f hX
    (pathArrow_map_eq_id_of_forall_isIso hH (f ≫ w) hone)

include hι hD hC in
/-- **Restrictions of invertible endomorphisms along loops are constant.** An invertible family
over parameters of endomorphisms of a constant at an object which is read at vector spaces is,
restricted along a loop, isomorphic to a constant. -/
theorem exists_iso_restrict_of_isInvertible
    (e₀ : Bicategory.Equivalence
      ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a)
      ((toModelReading hN (labelReading P hA₂)).pt (FinTensorCat.vect k)))
    {P₁ : (targetMap hM hMS (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S))
        oneLabel).obj a ⟶
      (targetMap hM hMS (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S))
        oneLabel).obj a}
    (hP₁ : IsInvertible P₁) (f : circle ⟶ S) :
    ∃ p : a ⟶ a, Nonempty
      ((targetMap hMS hMK (Functor.curry.map (Functor.whiskerLeft (model (D ⋙ truncation 2 1))
          (pre f))) oneLabel).map P₁ ≅
        (targetMap hMS hMK (Functor.curry.map (Functor.whiskerLeft (model (D ⋙ truncation 2 1))
          (pre f))) oneLabel).map ((targetMap hM hMS (Functor.curry.map
            (constPower (model (D ⋙ truncation 2 1)) S)) oneLabel).map p)) := by
  let K := targetMap hM hMS (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S))
    oneLabel
  have hE : IsInvertible e₀.hom := isInvertible_iff_exists_equivalence.2 ⟨e₀, rfl⟩
  obtain ⟨x, hx, hxm⟩ := exists_partObject P hι hE
  obtain ⟨Q, ⟨Q', ⟨i⟩, ⟨j⟩⟩, -⟩ := exists_partEnd P hι hD (hC := hC) hx hxm hE
  obtain ⟨e', -⟩ := isInvertible_iff_exists_equivalence.1 (isInvertible_eqToHom
    (targetMap_partPoint P (hA₂ := hA₂) (hC := hC) (hM := hM) (hN := hN) hx))
  let e : Bicategory.Equivalence
      ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj
        (partPoint hC hM x))
      ((toModelReading hN (labelReading P hA₂)).pt (FinTensorCat.vect k)) := e'
  obtain ⟨c, hc, hc'⟩ := exists_constantPoint (hC := hC)
    (hS := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation (m := 2)
      (isSymmetricMonoidalComplete_powerTarget S hD)) (hM := hM) (hMS := hMS)
    (x := x) (a₁ := ⟨labelMark x⟩) (a₀ := partPoint hC hM x) rfl rfl
  obtain ⟨w, X, hX, ⟨iX⟩⟩ := exists_family_iso hD hc hc hc' hc' (K.map Q' ≫ P₁ ≫ K.map Q)
  have hXi : IsInvertible X :=
    ((Dualizable.isInvertible_map K (f := Q') ⟨Q, ⟨j.symm⟩, ⟨i.symm⟩⟩).comp
      (hP₁.comp (Dualizable.isInvertible_map K (f := Q) ⟨Q', ⟨i⟩, ⟨j⟩⟩))).of_iso iX
  obtain ⟨m, ⟨iR⟩⟩ := exists_iso_restrict_of_forall_isIso hD hC (hMK := hMK) f hX
    (eq_id_of_isIso_of_family hι hD e hc hc' hX hXi (s := f.app (op ⦋0⦌) circleBase)
      (objMap_evalPower_constObj _ x) (objMap_homSpaceMapOfEq_ihomVertex _ _ rfl _ _ w))
  exact exists_iso_map_map_of_conjugate K _ i iX iR

end Restriction

end FusionFieldTheory.Extension
