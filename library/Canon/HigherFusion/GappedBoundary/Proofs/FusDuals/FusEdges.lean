/-
The closed set of classes of 1-morphisms of `Fus`.
-/
import Canon.Lemmas.TensorCat.Dual.SemisimpleComposite
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Main
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.DrinfeldCenter.CharZeroSeparable
import Canon.Lemmas.HigherFusion.GappedBoundary.ProductUnit
import Canon.Lemmas.TensorCat.SubcategoryModels
import Canon.Lemmas.TensorCat.TCSep.ProductSeparable

/-!
# The classes of 1-morphisms of `Fus`

The classes of semisimple bimodule categories between fusion categories form a closed set of
classes of 1-morphisms of a presented 3-category of finite tensor categories.

* `HigherFusion.fusEdges`: these classes.
* `HigherFusion.exists_externalProduct_edge`: the class of an external product is the fold of a
  1-morphism over `⟨2⟩` with the classes of the factors as components.
* `HigherFusion.mem_fusEdges_of_endClass`: membership by ends.
* `HigherFusion.isClosedEdges_fusEdges`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DualLink TensorCat FusionFieldTheory FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

/-- A fusion category over an algebraically closed field of characteristic zero is separable with
scalar endomorphisms of simple objects. -/
theorem IsFusionCat.isSplitSeparable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : FinTensorCat.{0, 0, 1} k} (hC : IsFusionCat C) : IsSplitSeparable C :=
  IsSplitSeparable.of_isAlgClosed (IsMultifusion.isSeparable_of_charZero k C.carrier (h := hC.1))

section External

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

/-- The class of an external product is the fold of a 1-morphism over `⟨2⟩` whose components
have the classes of the factors. -/
theorem exists_externalProduct_edge {C C' D D' E E' : FinTensorCat.{0, 0, 1} k}
    {M : FinBimodCat k C C'} {N : FinBimodCat k D D'} {TA : FinTensorCat.Product C D E}
    {TB : FinTensorCat.Product C' D' E'} {Q : FinBimodCat k E E'}
    (e : FinBimodCat.ExternalProduct M N TA TB Q) :
    ∃ t : levelPoint ((A.obj (2 : ℕ)).cells 1) 1,
      SSet.π₀.mk (mapPoint (cellsMap 1 (A.map (SegalGamma.segalMorphism 2 0))) t) =
        labelEdge P M ∧
      SSet.π₀.mk (mapPoint (cellsMap 1 (A.map (SegalGamma.segalMorphism 2 1))) t) =
        labelEdge P N ∧
      SSet.π₀.mk (mapPoint (cellsMap 1 (A.map gammaFold)) t) = labelEdge P Q := by
  obtain ⟨p, a, b, c, hS, -⟩ := P.symmetry.2
  obtain ⟨u, hu₀, hu₁, hu₂⟩ := @hS ⟨C, D, E, TA⟩ ⟨C', D', E', TB⟩ ⟨M, N, Q, e⟩
  have hA₂ := P.monoidal.2 (2 : ℕ)
  have image : ∀ {g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} {x y : (A.obj (1 : ℕ)).Obj}
      (i : (hoCat.map (A.map g)).obj (hoCat.mk (p ⟨C, D, E, TA⟩).as) ≅ hoCat.mk x)
      (j : (hoCat.map (A.map g)).obj (hoCat.mk (p ⟨C', D', E', TB⟩).as) ≅ hoCat.mk y)
      (f : hoCat.mk x ⟶ hoCat.mk y),
      (hoCat.map (A.map g)).map u ≫ j.hom = i.hom ≫ f →
        SSet.mapπ₀ ((A.map g).app (op edgeIndex)) (edgeClassOf hA₂ u) =
          edgeClassOf P.complete f := by
    intro g x y i j f h
    refine (edgeClassOf_map hA₂ P.complete (A.map g) u).symm.trans ?_
    refine (@edgeClassOf_comp_right _ P.complete _ _ _ _ j.hom (Iso.isIso_hom j)).symm.trans ?_
    exact (congrArg (edgeClassOf P.complete) h).trans
      (@edgeClassOf_comp_left _ P.complete _ _ _ i.hom (Iso.isIso_hom i) _)
  obtain ⟨z, hz⟩ := SSet.π₀.mk_surjective (edgeClassOf hA₂ u)
  have im : ∀ g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      SSet.mapπ₀ ((A.map g).app (op edgeIndex)) (edgeClassOf hA₂ u) =
        SSet.π₀.mk (((A.map g).app (op edgeIndex)).app (op ⦋0⦌) z) := fun g => by
    rw [← hz, SSet.mapπ₀_mk]
  refine ⟨z, (im _).symm.trans (image (a _) (a _) _ hu₀),
    (im _).symm.trans (image (b _) (b _) _ hu₁), ?_⟩
  rw [show gammaFold = foldMorphism from SegalGamma.hom_ext (by decide)]
  exact (im _).symm.trans (image (c _) (c _) _ hu₂)

/-- The class of an external product is in a closed set when those of the factors are. -/
theorem labelEdge_externalProduct_mem {F : Set (EdgeClasses A)} (hF : IsClosedEdges F)
    {C C' D D' E E' : FinTensorCat.{0, 0, 1} k}
    {M : FinBimodCat k C C'} {N : FinBimodCat k D D'} {TA : FinTensorCat.Product C D E}
    {TB : FinTensorCat.Product C' D' E'} {Q : FinBimodCat k E E'}
    (e : FinBimodCat.ExternalProduct M N TA TB Q) (hM : labelEdge P M ∈ F)
    (hN : labelEdge P N ∈ F) : labelEdge P Q ∈ F := by
  obtain ⟨t, h₀, h₁, h₂⟩ := exists_externalProduct_edge P e
  exact h₂ ▸ hF.fold t (h₀.symm ▸ hM) (h₁.symm ▸ hN)

/-- The ends of the class of a bimodule category are the objects of its tensor categories. -/
theorem endClass_labelEdge {C D : FinTensorCat.{0, 0, 1} k} (M : FinBimodCat k C D) (i : Fin 2) :
    endClass i (labelEdge P M) = SSet.π₀.mk (P.obj (![C, D] i)) :=
  (endVertex_edgeClassOf P.complete (oneClass P M) i).trans
    (congrArg SSet.π₀.mk (by fin_cases i <;> rfl))

end External

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- The classes of semisimple bimodule categories between fusion categories. -/
def fusEdges : Set (EdgeClasses A) :=
  {c | ∃ (C D : FinTensorCat.{0, 0, 1} ℂ) (M : FinBimodCat ℂ C D), IsFusionCat C ∧
    IsFusionCat D ∧ IsSemisimple M.carrier ∧ labelEdge P M = c}

/-- They are classes of semisimple bimodule categories between separable tensor categories. -/
theorem fusEdges_subset : fusEdges P ⊆ separableEdges P :=
  fun _ ⟨C, D, M, hC, hD, hM, h⟩ =>
    ⟨C, D, M, hC.isSplitSeparable, hD.isSplitSeparable, hM, h⟩

/-- The identity of the object of a fusion category. -/
theorem idClass_mem_fusEdges {C : FinTensorCat.{0, 0, 1} ℂ} (hC : IsFusionCat C) :
    idClass (SSet.π₀.mk (P.obj C)) ∈ fusEdges P :=
  ⟨C, C, FinBimodCat.regular C, hC, hC, hC.1.toIsSemisimple, labelEdge_regular P C⟩

/-- Membership by ends: a class of a semisimple bimodule category between separable tensor
categories is in the set when both its ends are objects of fusion categories. -/
theorem mem_fusEdges_of_endClass {c : EdgeClasses A} (hc : c ∈ separableEdges P)
    (h : ∀ i, ∃ Φ, IsFusionCat Φ ∧ SSet.π₀.mk (P.obj Φ) = endClass i c) : c ∈ fusEdges P := by
  obtain ⟨C', D', M', hC', hD', hM', rfl⟩ := hc
  obtain ⟨C, hC, eC⟩ := h 0
  obtain ⟨D, hD, eD⟩ := h 1
  rw [endClass_labelEdge] at eC eD
  obtain ⟨i⟩ := CobordismLow.nonempty_hoCat_iso_of_π₀_mk_eq
    (x := P.obj C) (y := P.obj C') eC
  obtain ⟨j⟩ := CobordismLow.nonempty_hoCat_iso_of_π₀_mk_eq
    (x := P.obj D') (y := P.obj D) eD.symm
  obtain ⟨R, hR⟩ := exists_oneClass_eq P i.hom
  obtain ⟨S, hS⟩ := exists_oneClass_eq P j.hom
  have : IsIso (oneClass P R) := hR ▸ inferInstance
  have : IsIso (oneClass P S) := hS ▸ inferInstance
  have := isSemisimple_of_isIso_oneClass P hC.isSplitSeparable.separable hC'.separable R
  have := isSemisimple_of_isIso_oneClass P hD'.separable hD.isSplitSeparable.separable S
  obtain ⟨Q, ⟨q⟩⟩ := FinBimodCat.exists_composite R M'
  obtain ⟨Q', ⟨q'⟩⟩ := FinBimodCat.exists_composite Q S
  have := q.isSemisimple_of_isSeparable_middle hC'.separable
  refine ⟨C, D, Q', hC, hD, q'.isSemisimple_of_isSeparable_middle hD'.separable, ?_⟩
  rw [labelEdge, oneClass_comp P q', edgeClassOf_comp_right, oneClass_comp P q,
    edgeClassOf_comp_left]
  rfl

/-- An object whose identity is in the set is the object of a fusion category. -/
theorem exists_fusionCat_of_idClass_mem {x : ObjClasses A} (h : idClass x ∈ fusEdges P) :
    ∃ Φ, IsFusionCat Φ ∧ SSet.π₀.mk (P.obj Φ) = x := by
  obtain ⟨C, D, M, hC, -, -, hM⟩ := h
  refine ⟨C, hC, Eq.trans ?_ (endClass_idClass 0 x)⟩
  rw [← hM, endClass_labelEdge]
  rfl

/-- The ends of a member are objects of fusion categories. -/
theorem exists_fusionCat_endClass {c : EdgeClasses A} (hc : c ∈ fusEdges P) (i : Fin 2) :
    ∃ Φ, IsFusionCat Φ ∧ SSet.π₀.mk (P.obj Φ) = endClass i c := by
  obtain ⟨C, D, M, hC, hD, -, rfl⟩ := hc
  refine ⟨![C, D] i, ?_, (endClass_labelEdge P M i).symm⟩
  fin_cases i
  · exact hC
  · exact hD

/-- The classes of `Fus` form a closed set. -/
theorem isClosedEdges_fusEdges : IsClosedEdges (fusEdges P) where
  ident c hc i := by
    obtain ⟨Φ, hΦ, e⟩ := exists_fusionCat_endClass P hc i
    exact e ▸ idClass_mem_fusEdges P hΦ
  comp s h₁ h₂ := by
    refine mem_fusEdges_of_endClass P
      (comp_mem_separableEdges P s (fusEdges_subset P h₁) (fusEdges_subset P h₂)) fun i => ?_
    have ends : ∀ (a b a' b' : Fin 3) (j : Fin 2),
        endVertex i ≫ (cellIndexFunctor 1 3).map
          ((SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left, 𝟙 ⦋0⦌) :
            ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌)) =
        endVertex j ≫ (cellIndexFunctor 1 3).map
          ((SimplexCategory.mkOfLe a' (a' ⊔ b') le_sup_left, 𝟙 ⦋0⦌) :
            ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌)) →
        endClass i (SSet.π₀.mk (edgeOf ((A.obj (1 : ℕ)).cells 1) s a b)) =
          endClass j (SSet.π₀.mk (edgeOf ((A.obj (1 : ℕ)).cells 1) s a' b')) := by
      intro a b a' b' j he
      exact (mapπ₀_map_map (A := A) _ (endVertex i) s).trans
        ((congrArg (fun u : zeroIndex 3 ⟶ (cellIndexFunctor 1 3).obj (⦋2⦌, ⦋0⦌) =>
          SSet.π₀.mk (((A.obj (1 : ℕ)).map u.op).app (op ⦋0⦌) s)) he).trans
            (mapπ₀_map_map (A := A) _ (endVertex j) s).symm)
    fin_cases i
    · obtain ⟨Φ, hΦ, e⟩ := exists_fusionCat_endClass P h₁ 0
      exact ⟨Φ, hΦ, e.trans (ends 0 2 0 1 0 (hom_three_ext (by decide)
        (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
        (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))).symm⟩
    · obtain ⟨Φ, hΦ, e⟩ := exists_fusionCat_endClass P h₂ 1
      exact ⟨Φ, hΦ, e.trans (ends 0 2 1 2 1 (hom_three_ext (by decide)
        (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
        (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))).symm⟩
  unit t := by
    obtain ⟨-, e, he⟩ := P.obj_vect
    have hx := (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 he
    refine (congrArg (· ∈ fusEdges P) ?_).mp
      (idClass_mem_fusEdges P (C := FinTensorCat.vect ℂ)
        ⟨fgModuleCat_isMultifusion, TensorCat.Witnesses.fgModuleCat_not_isZero_unit⟩)
    have ht : SSet.π₀.mk t =
        SSet.π₀.mk (((A.obj (0 : ℕ)).map (toZero edgeIndex).op).app (op ⦋0⦌) e) :=
      π₀_mk_eq_of_forall_segalMorphism P.monoidal.1 fun β => β.elim0
    refine ((congrArg idClass hx.symm).trans (SSet.mapπ₀_mk _ _)).trans ?_
    refine Eq.trans ?_ (((SSet.mapπ₀_mk _ _).symm.trans (congrArg
      (SSet.mapπ₀ ((A.map (SegalGamma.unitHom (1 : ℕ))).app (op edgeIndex))) ht.symm)).trans
      (SSet.mapπ₀_mk _ _))
    exact congrArg SSet.π₀.mk (congrArg (fun θ => θ.app (op ⦋0⦌) e)
      ((A.map (SegalGamma.unitHom (1 : ℕ))).naturality (toZero edgeIndex).op)).symm
  fold t h₀ h₁ := by
    obtain ⟨C, C', M, hC, hC', hM, hMt⟩ := h₀
    obtain ⟨D, D', N, hD, hD', hN, hNt⟩ := h₁
    have := hC.1.toIsSemisimple
    have := hC'.1.toIsSemisimple
    have := hD.1.toIsSemisimple
    have := hD'.1.toIsSemisimple
    obtain ⟨E, ⟨TA⟩⟩ := FinTensorCat.exists_product_of_isSemisimple (C := C) (D := D)
    obtain ⟨E', ⟨TB⟩⟩ := FinTensorCat.exists_product_of_isSemisimple (C := C') (D := D')
    obtain ⟨Q, ⟨e⟩⟩ := FinBimodCat.exists_externalProduct M N TA TB
    obtain ⟨t', e₀, e₁, e₂⟩ := exists_externalProduct_edge P e
    have ht : SSet.π₀.mk t' = SSet.π₀.mk t :=
      π₀_mk_eq_of_forall_segalMorphism P.monoidal.1 fun β => by
        fin_cases β
        · exact e₀.trans hMt
        · exact e₁.trans hNt
    have hsep := fun {X Y Z : FinTensorCat.{0, 0, 1} ℂ} (T : FinTensorCat.Product X Y Z)
        (hX : IsFusionCat X) (hY : IsFusionCat Y) =>
      T.isSeparable hX.isSplitSeparable.separable hY.isSplitSeparable.separable
    refine ⟨E, E', Q, ⟨(hsep TA hC hD).2.1, FinTensorCat.not_isZero_unit_product TA hC.2 hD.2⟩,
      ⟨(hsep TB hC' hD').2.1, FinTensorCat.not_isZero_unit_product TB hC'.2 hD'.2⟩,
      e.isDeligneTensorProduct.isSemisimple, ?_⟩
    exact e₂.symm.trans (π₀_mk_app_eq (((A.map gammaFold)).app (op edgeIndex)) ht)

end HigherFusion
