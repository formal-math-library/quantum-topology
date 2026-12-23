/-
2-morphisms of a part on a closed set of 1-morphisms as those of labels.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.LevelTwo
import Canon.FusionFieldTheory.Proofs.Core.Endpoints
import Canon.FusionFieldTheory.Proofs.Extension.ComponentHoms
import Canon.FusionFieldTheory.Proofs.Extension.PartCyclic
import Canon.FusionFieldTheory.Proofs.Powers.CellsCircle
import Canon.HigherCat.LoopGamma
import Canon.HigherCat.UnderlyingSegal

/-!
# 2-morphisms of a part

The 2-morphisms between two 1-morphisms of the part on a set of classes of semisimple bimodule
categories over separable tensor categories are those between the labels of two of these.

## Main results

* `FusionFieldTheory.exists_oneLabel_span`: 1-morphisms of the part as labels.
* `FusionFieldTheory.exists_twoHom_label`: **2-morphisms of the part as those of labels.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace FusionFieldTheory

section Linked

/-- All spaces of arrows of a space are homotopy discrete. -/
abbrev HasDiscreteHoms (W : NUpleSimplicialSpace.{0} 1) : Prop :=
  ∀ c d : W.Obj, TensorCat.IsHomotopyDiscrete (W.homSpace c d).core

/-- Spaces of arrows are homotopy discrete together along a weak equivalence, and the homotopy
categories are equivalent. -/
theorem isEquivalence_and_discrete_iff {B W : NUpleSimplicialSpace.{0} 1}
    (hB : IsCompleteNFoldSegal B) (hW : IsCompleteNFoldSegal W) (f : B ⟶ W)
    (hf : ∀ K, IsWeakEquivalence (f.app K)) :
    (hoCat.map f).IsEquivalence ∧ (HasDiscreteHoms B ↔ HasDiscreteHoms W) := by
  have kB : ∀ M, SSet.KanComplex (B.obj M) := fun M => hB.2.1 M.unop
  have kW : ∀ M, SSet.KanComplex (W.obj M) := fun M => hW.2.1 M.unop
  refine ⟨HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal hB.1 hW.1 _
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ kB kW hf), ?_⟩
  have key : ∀ b b' : B.Obj, TensorCat.IsHomotopyDiscrete (B.homSpace b b').core ↔
      TensorCat.IsHomotopyDiscrete (W.homSpace (objMap f b) (objMap f b')).core := fun b b' =>
    (isWeakEquivalence_toComponents_iff_exists _).symm.trans
      ((isWeakEquivalence_toComponents_iff_of_isWeakEquivalence
        (isWeakEquivalence_homSpaceMapOfEq_app f rfl rfl kB kW hf (op (zeroIndex 0)))).trans
        (isWeakEquivalence_toComponents_iff_exists _))
  refine ⟨fun h c d => ?_, fun h b b' => (key b b').2 (h _ _)⟩
  obtain ⟨b, hb⟩ := (Core.objMap_bijective_of_isWeakEquivalence hB hW f (hf _)).2 c
  obtain ⟨b', hb'⟩ := (Core.objMap_bijective_of_isWeakEquivalence hB hW f (hf _)).2 d
  exact TensorCat.LabelComparison.isHomotopyDiscrete_homSpace hW hb hb' ((key b b').1 (h b b'))

/-- Two spaces at the ends of a span of weak equivalences. -/
theorem equivalence_and_discrete_iff_of_span {B W W' : NUpleSimplicialSpace.{0} 1}
    (hB : IsCompleteNFoldSegal B) (hW : IsCompleteNFoldSegal W) (hW' : IsCompleteNFoldSegal W')
    (f : B ⟶ W) (g : B ⟶ W') (hf : ∀ K, IsWeakEquivalence (f.app K))
    (hg : ∀ K, IsWeakEquivalence (g.app K)) :
    Nonempty (hoCat W ≌ hoCat W') ∧ (HasDiscreteHoms W ↔ HasDiscreteHoms W') := by
  obtain ⟨e₀, d₀⟩ := isEquivalence_and_discrete_iff hB hW f hf
  obtain ⟨e₁, d₁⟩ := isEquivalence_and_discrete_iff hB hW' g hg
  exact ⟨⟨(hoCat.map f).asEquivalence.symm.trans (hoCat.map g).asEquivalence⟩, d₀.symm.trans d₁⟩

/-- Spaces of arrows between equivalent objects. -/
theorem homSpace_linked_of_isEquivalentObj {Z : NUpleSimplicialSpace.{0} 2}
    (hZ : IsCompleteNFoldSegal Z) {a b a' b' : Z.Obj} (ha : IsEquivalentObj Z a a')
    (hb : IsEquivalentObj Z b b') :
    Nonempty (hoCat (Z.homSpace a b) ≌ hoCat (Z.homSpace a' b')) ∧
      (HasDiscreteHoms (Z.homSpace a b) ↔ HasDiscreteHoms (Z.homSpace a' b')) := by
  obtain ⟨γ, g₀, g₁⟩ := Core.exists_pathUple_obj hZ ha
  obtain ⟨δ, d₀, d₁⟩ := Core.exists_pathUple_obj hZ hb
  exact equivalence_and_discrete_iff_of_span
    (isCompleteNFoldSegal_homSpace (Core.isCompleteNFoldSegal_pathUple hZ) γ δ)
    (isCompleteNFoldSegal_homSpace hZ a b) (isCompleteNFoldSegal_homSpace hZ a' b') _ _
    (Core.isWeakEquivalence_homSpaceMapOfEq_ev hZ 0 g₀ d₀)
    (Core.isWeakEquivalence_homSpaceMapOfEq_ev hZ 1 g₁ d₁)

end Linked

section Labels

open Dualizable
open TensorCat

variable {k : Type} [Field k] [PerfectField k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hD : IsSymmetricMonoidalComplete D)
  {F : Set (EdgeClasses A)} (hF : F ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)

include hF hι in
/-- An object of the part is equivalent to that of a split separable tensor category. -/
theorem exists_isEquivalentObj_label (x : (D.obj (1 : ℕ)).Obj) :
    ∃ C, IsSplitSeparable C ∧
      IsEquivalentObj (A.obj (1 : ℕ)) (objMap (ι.app (1 : ℕ)) x) (P.obj C) := by
  let x' := objMap (ι.app (1 : ℕ)) x
  have hid : idClass (SSet.π₀.mk x') ∈ F := by
    refine (congrArg (· ∈ F) ?_).mp
      (π₀_app_mem hι (((D.obj (1 : ℕ)).map (toZero edgeIndex).op).app (op ⦋0⦌) x))
    exact (congrArg SSet.π₀.mk (hom_app_map_apply _ _)).trans (SSet.mapπ₀_mk _ _).symm
  obtain ⟨C, C', M, hC, -, -, hM⟩ := hF hid
  refine ⟨C, hC, (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2 ?_⟩
  exact ((endClass_idClass 0 _).symm.trans (congrArg (endClass 0) hM.symm)).trans
      (endVertex_edgeClassOf P.complete (oneClass P M) 0)

include hD hι in
/-- The edge class of a 1-morphism of the part is in the set. -/
theorem edgeClassOf_map_part_mem {x y : (D.obj (1 : ℕ)).Obj}
    (u : ((D.obj (1 : ℕ)).homSpace x y).Obj) :
    edgeClassOf P.complete (hoCat.homMk (objMap (homSpaceMap (ι.app (1 : ℕ)) x y) u)) ∈ F := by
  rw [← hoCat.map_map_homMk]
  refine (congrArg (· ∈ F) (edgeClassOf_map (hD.2 _) P.complete (ι.app (1 : ℕ)) _)).mpr ?_
  obtain ⟨z, hz⟩ := SSet.π₀.mk_surjective (edgeClassOf (hD.2 (1 : ℕ)) (hoCat.homMk u))
  rw [← hz, SSet.mapπ₀_mk]
  exact π₀_app_mem hι z

/-- The class of the image of a 1-morphism. -/
theorem edgeClassOf_homSpaceMapOfEq {X Y : NUpleSimplicialSpace.{0} 3}
    (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y) (f : X ⟶ Y) {x y : X.Obj}
    {x' y' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y') (a : (X.homSpace x y).Obj) :
    edgeClassOf hY (hoCat.homMk (objMap (homSpaceMapOfEq f hx hy) a)) =
      SSet.mapπ₀ (f.app (op edgeIndex)) (edgeClassOf hX (hoCat.homMk a)) := by
  subst hx hy
  refine (congrArg (edgeClassOf hY) (hoCat.map_map_homMk f a).symm).trans ?_
  exact edgeClassOf_map hX hY f _

/-- The two evaluations of paths are the same on components. -/
theorem mapπ₀_pathUple_ev (X : NUpleSimplicialSpace.{0} 3)
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (K) (c : SSet.π₀ ((pathUple X).obj K)) :
    SSet.mapπ₀ ((pathUple.ev X 0).app K) c = SSet.mapπ₀ ((pathUple.ev X 1).app K) c := by
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
  have := kX K
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge
      (((pathUple.ev X 0).app K).app (op ⦋0⦌) t) (((pathUple.ev X 1).app K).app (op ⦋0⦌) t)).1
    ⟨SSet.yonedaEquiv.symm t,
      SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
        ((congrArg _ (Equiv.apply_symm_apply _ t)).trans (SSet.yonedaEquiv_const _).symm)),
      SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
        ((congrArg _ (Equiv.apply_symm_apply _ t)).trans (SSet.yonedaEquiv_const _).symm))⟩
  exact SSet.π₀.sound e

include hD hF hι in
/-- **1-morphisms of the part as labels.** The objects of two labels of split separable tensor
categories are joined to those of two objects of the part by paths, and every 1-morphism between
these is the start of an arrow of paths whose end is that of a semisimple bimodule category. -/
theorem exists_oneLabel_span (x y : (D.obj (1 : ℕ)).Obj) :
    ∃ (C E : FinTensorCat.{0, 0, 1} k) (γ δ : (pathUple (A.obj (1 : ℕ))).Obj)
      (g₀ : objMap (pathUple.ev _ 0) γ = objMap (ι.app (1 : ℕ)) x)
      (g₁ : objMap (pathUple.ev _ 1) γ = P.obj C)
      (d₀ : objMap (pathUple.ev _ 0) δ = objMap (ι.app (1 : ℕ)) y)
      (d₁ : objMap (pathUple.ev _ 1) δ = P.obj E),
      IsSplitSeparable C ∧ IsSplitSeparable E ∧ ∀ w : ((D.obj (1 : ℕ)).homSpace x y).Obj,
      ∃ (w' : ((pathUple (A.obj (1 : ℕ))).homSpace γ δ).Obj) (M : FinBimodCat k C E),
        IsSemisimple M.carrier ∧
        IsEquivalentObj _ (objMap (homSpaceMapOfEq (pathUple.ev _ 0) g₀ d₀) w')
          (objMap (homSpaceMapOfEq (ι.app (1 : ℕ)) rfl rfl) w) ∧
        IsEquivalentObj _ (P.one M) (objMap (homSpaceMapOfEq (pathUple.ev _ 1) g₁ d₁) w') := by
  let X := A.obj (1 : ℕ)
  have hX : IsCompleteNFoldSegal X := P.complete
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => hX.2.1 M.unop
  obtain ⟨C, hC, hx⟩ := exists_isEquivalentObj_label P hF hι x
  obtain ⟨E, hE, hy⟩ := exists_isEquivalentObj_label P hF hι y
  obtain ⟨γ, g₀, g₁⟩ := Core.exists_pathUple_obj hX hx
  obtain ⟨δ, d₀, d₁⟩ := Core.exists_pathUple_obj hX hy
  have hB := Core.isCompleteNFoldSegal_pathUple hX
  have w₀ := Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 0 g₀ d₀
  let p₀ := homSpaceMapOfEq (pathUple.ev X 0) g₀ d₀
  let p₁ := homSpaceMapOfEq (pathUple.ev X 1) g₁ d₁
  have h2 := isCompleteNFoldSegal_homSpace hB γ δ
  have h0 := isCompleteNFoldSegal_homSpace hX (objMap (ι.app (1 : ℕ)) x)
    (objMap (ι.app (1 : ℕ)) y)
  have lift₀ := (Core.objMap_bijective_of_isWeakEquivalence h2 h0 p₀ (w₀ _)).2
  refine ⟨C, E, γ, δ, g₀, g₁, d₀, d₁, hC, hE, fun w => ?_⟩
  obtain ⟨w', hw'⟩ := lift₀ (objMap (homSpaceMapOfEq (ι.app (1 : ℕ)) rfl rfl) w)
  obtain ⟨M, hM⟩ := P.one_essSurj (objMap p₁ w')
  have hclass : labelEdge P M =
      edgeClassOf P.complete (hoCat.homMk (objMap (homSpaceMap (ι.app (1 : ℕ)) x y) w)) := by
    rw [labelEdge, oneClass, hoCat.homMk_eq_of_isEquivalentObj hM]
    refine Eq.trans ?_ (congrArg (edgeClassOf P.complete)
      (hoCat.homMk_eq_of_isEquivalentObj hw'))
    rw [edgeClassOf_homSpaceMapOfEq hB P.complete, edgeClassOf_homSpaceMapOfEq hB P.complete]
    exact (mapπ₀_pathUple_ev X kX _ _).symm
  obtain ⟨C', E', N, hC', hE', hN, hN'⟩ :=
    hF (hclass.symm ▸ edgeClassOf_map_part_mem P hD hι w)
  exact ⟨w', M, isSemisimple_of_labelEdge_eq P hC'.separable hE'.separable hC.separable
    hE.separable hN'.symm, hw', hM⟩

include hD hF hι in
/-- **2-morphisms of the part are those of semisimple labels.** The space of 2-morphisms between
two 1-morphisms of the part has the homotopy category of, and is discrete with, that between the
labels of two semisimple bimodule categories over separable tensor categories. -/
theorem exists_twoHom_label {x y : (D.obj (1 : ℕ)).Obj}
    (u v : ((D.obj (1 : ℕ)).homSpace x y).Obj) :
    ∃ (C E : FinTensorCat.{0, 0, 1} k) (M N : FinBimodCat k C E),
      IsSeparable k C.carrier ∧ IsSeparable k E.carrier ∧ IsSemisimple M.carrier ∧
      IsSemisimple N.carrier ∧
      Nonempty (hoCat (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)) ≌
        hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace u v)) ∧
      HasDiscreteHoms (((D.obj (1 : ℕ)).homSpace x y).homSpace u v) := by
  let X := A.obj (1 : ℕ)
  have hX : IsCompleteNFoldSegal X := P.complete
  obtain ⟨C, E, γ, δ, g₀, g₁, d₀, d₁, hC, hE, hlabel⟩ := exists_oneLabel_span P hD hF hι x y
  have hB := Core.isCompleteNFoldSegal_pathUple hX
  let p₀ := homSpaceMapOfEq (pathUple.ev X 0) g₀ d₀
  let p₁ := homSpaceMapOfEq (pathUple.ev X 1) g₁ d₁
  have w₀ := Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 0 g₀ d₀
  have w₁ := Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 1 g₁ d₁
  have h2 := isCompleteNFoldSegal_homSpace hB γ δ
  have h0 := isCompleteNFoldSegal_homSpace hX (objMap (ι.app (1 : ℕ)) x)
    (objMap (ι.app (1 : ℕ)) y)
  have h1 := isCompleteNFoldSegal_homSpace hX (P.obj C) (P.obj E)
  obtain ⟨u', M, hMs, hu', hM⟩ := hlabel u
  obtain ⟨v', N, hNs, hv', hN⟩ := hlabel v
  obtain ⟨e₁, d1⟩ := homSpace_linked_of_isEquivalentObj h1 hM hN
  obtain ⟨e₂, d2⟩ := equivalence_and_discrete_iff_of_span (isCompleteNFoldSegal_homSpace h2 u' v')
    (isCompleteNFoldSegal_homSpace h1 _ _) (isCompleteNFoldSegal_homSpace h0 _ _)
    (homSpaceMap p₁ u' v') (homSpaceMap p₀ u' v')
    (isWeakEquivalence_homSpaceMapOfEq_app p₁ rfl rfl (fun M => h2.2.1 M.unop)
      (fun M => h1.2.1 M.unop) w₁)
    (isWeakEquivalence_homSpaceMapOfEq_app p₀ rfl rfl (fun M => h2.2.1 M.unop)
      (fun M => h0.2.1 M.unop) w₀)
  obtain ⟨e₃, d3⟩ := homSpace_linked_of_isEquivalentObj h0 hu' hv'
  have := isIso_twoHom_part hι (rfl : objMap (ι.app (1 : ℕ)) x = _)
    (rfl : objMap (ι.app (1 : ℕ)) y = _) (u := u) (v := v) rfl rfl
  obtain ⟨eI, dI⟩ := isEquivalence_and_discrete_iff
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace (hD.2 (1 : ℕ)) x y) u v)
    (isCompleteNFoldSegal_homSpace h0 _ _)
    (homSpaceMapOfEq (homSpaceMapOfEq (ι.app (1 : ℕ)) rfl rfl) rfl rfl)
    (fun K => isWeakEquivalence_of_isIso _)
  obtain ⟨e₁⟩ := e₁
  obtain ⟨e₂⟩ := e₂
  obtain ⟨e₃⟩ := e₃
  exact ⟨C, E, M, N, hC.separable, hE.separable, hMs, hNs,
    ⟨e₁.trans (e₂.trans (e₃.trans (@Functor.asEquivalence _ _ _ _ _ eI).symm))⟩,
    dI.2 (d3.1 (d2.1 (d1.1 (Powers.isHomotopyDiscrete_twoHom P))))⟩

end Labels

end FusionFieldTheory
