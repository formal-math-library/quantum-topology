/-
Components of points at the last index as classes of morphisms of a complete 1-fold space.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowLifts
import Canon.FusionFieldTheory.Proofs.Extension.ArrowHomSpace

/-!
# Components of arrows as classes of morphisms

Every component of edges between two objects of a complete fold Segal space is that of a morphism.
So two components of edges of a 1-fold space with ends at two objects are two morphisms of which
no isomorphisms of the objects carry one to the other, and two morphisms as soon as one is fixed
by those isomorphisms, as the zero morphism is.

## Main results

* `FusionFieldTheory.Dualizable.exists_arrowClass_eq`: the surjectivity.
* `FusionFieldTheory.Extension.exists_components_iff_hasTwoClasses`: the two components.
* `FusionFieldTheory.Extension.hasTwoClasses_iff_nontrivial`, `exists_forall_conj_eq`: morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherCat.Bridge HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.Dualizable

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsCompleteNFoldSegal X)

/-- Every component of edges between two objects is that of a morphism. -/
theorem exists_arrowClass_eq {x y : X.Obj} (c : SSet.π₀ (X.zeroSlice _⦋1⦌))
    (hs : SSet.mapπ₀ (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) c =
      SSet.π₀.mk (X.objZero x))
    (ht : SSet.mapπ₀ (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) c =
      SSet.π₀.mk (X.objZero y)) :
    ∃ f : hoCat.mk x ⟶ hoCat.mk y, arrowClass hX f = c := by
  obtain ⟨e, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hs ht
  have := (isCompleteSegalSpace_zeroSlice hX).1.1 0
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq (X.zeroSlice _⦋0⦌) hs
  obtain ⟨δ⟩ := nonempty_edge_of_π₀_mk_eq (X.zeroSlice _⦋0⦌) ht
  refine ⟨hoCat.homMk (x := x) (y := y) (pointArrow (mapSpace.pathPoint X.zeroSlice e
    (SSet.yonedaEquiv.symm γ.edge) (SSet.yonedaEquiv.symm δ.edge)
    (intervalVertex_zero_comp_edge γ) (intervalVertex_one_comp_edge γ)
    (intervalVertex_zero_comp_edge δ) (intervalVertex_one_comp_edge δ))), ?_⟩
  rw [arrowClass_homMk]
  refine congrArg SSet.π₀.mk ?_
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst ..)).trans (SSet.yonedaEquiv_const _))

end FusionFieldTheory.Dualizable

namespace FusionFieldTheory.Extension

open FusionFieldTheory.Dualizable

/-- Two morphisms of which no isomorphisms of the ends carry one to the other. -/
def HasTwoClasses {C : Type*} [Category C] (P Q : C) : Prop :=
  ∃ φ ψ : P ⟶ Q, ∀ (i : P ≅ P) (j : Q ≅ Q), i.hom ≫ φ ≫ j.hom ≠ ψ

/-- If some morphism is fixed by the isomorphisms of the ends, two classes are two morphisms. -/
theorem hasTwoClasses_iff_nontrivial {C : Type*} [Category C] {P Q : C} (z : P ⟶ Q)
    (hz : ∀ (i : P ≅ P) (j : Q ≅ Q), i.hom ≫ z ≫ j.hom = z) :
    HasTwoClasses P Q ↔ Nontrivial (P ⟶ Q) := by
  refine ⟨fun ⟨φ, ψ, h⟩ => ⟨φ, ψ, fun e => h (Iso.refl _) (Iso.refl _) ?_⟩, fun _ => ?_⟩
  · simpa using e
  · obtain ⟨φ, hφ⟩ := exists_ne z
    exact ⟨z, φ, fun i j e => hφ (e.symm.trans (hz i j))⟩

/-- In the image of a category with zero morphisms under a full functor, up to isomorphism, some
morphism is fixed by the isomorphisms of the ends. -/
theorem exists_forall_conj_eq {B C : Type*} [Category B] [Category C] [Limits.HasZeroMorphisms B]
    (T : B ⥤ C) [T.Full] [T.EssSurj] (P Q : C) :
    ∃ z : P ⟶ Q, ∀ (i : P ≅ P) (j : Q ≅ Q), i.hom ≫ z ≫ j.hom = z := by
  obtain ⟨f, ⟨p⟩⟩ := Functor.EssSurj.mem_essImage (F := T) P
  obtain ⟨g, ⟨q⟩⟩ := Functor.EssSurj.mem_essImage (F := T) Q
  refine ⟨p.inv ≫ T.map 0 ≫ q.hom, fun i j => ?_⟩
  obtain ⟨a, ha⟩ := T.map_surjective (p.hom ≫ i.hom ≫ p.inv)
  obtain ⟨b, hb⟩ := T.map_surjective (q.hom ≫ j.hom ≫ q.inv)
  have h : T.map a ≫ T.map (0 : f ⟶ g) ≫ T.map b = T.map 0 := by
    rw [← T.map_comp, ← T.map_comp, Limits.zero_comp, Limits.comp_zero]
  rw [ha, hb] at h
  refine ((cancel_epi p.hom).1 ?_)
  refine (cancel_mono q.inv).1 ?_
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at h ⊢
  exact h

/-- The change of the last simplex on a space. -/
abbrev lastMap {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) {q q' : SimplexCategory}
    (φ : q ⟶ q') :
    ((appendIndex (n := n) q').op ⋙ X : NUpleSimplicialSpace.{u} n) ⟶
      ((appendIndex (n := n) q).op ⋙ X : NUpleSimplicialSpace.{u} n) :=
  Functor.whiskerRight (NatTrans.op (appendIndexMap φ)) X

/-- The index of the arrows of a 1-fold space as the only index put last. -/
def levelIso (q : SimplexCategory) :
    (consFunctor 0).obj (q, zeroIndex 0) ≅ (appendIndex (n := 0) q).obj (zeroIndex 0) :=
  Pi.isoMk fun j => eqToIso (by fin_cases j; rfl)

/-- The index changes as the simplex does. -/
theorem map_comp_levelIso {q q' : SimplexCategory} (φ : q ⟶ q') :
    (consFunctor 0).map (φ, 𝟙 (zeroIndex 0)) ≫ (levelIso q').hom =
      (levelIso q).hom ≫ (appendIndexMap φ).app (zeroIndex 0) := by
  funext j
  fin_cases j
  exact (Category.comp_id φ).trans (((Category.id_comp _).trans (Category.comp_id φ)).symm.trans
    (Category.id_comp _).symm)

/-- The points of a 1-fold space with its index at a simplex. -/
abbrev pointsAt (q : SimplexCategory) (W : NUpleSimplicialSpace.{u} 1) :
    NUpleSimplicialSpace.{u} 0 :=
  (appendIndex (n := 0) q).op ⋙ W

variable {W : NUpleSimplicialSpace.{u} 1}

/-- The component of edges of a point at the last simplex `⦋1⦌`. -/
def edgeComponent (w : (pointsAt ⦋1⦌ W).Obj) :
    SSet.π₀ (W.zeroSlice _⦋1⦌) :=
  SSet.π₀.mk ((W.map (levelIso ⦋1⦌).hom.op).app (op ⦋0⦌) w)

/-- Points in different components have different components of edges, and all components occur. -/
theorem bijective_mapπ₀_levelIso (q : SimplexCategory) :
    Function.Bijective (SSet.mapπ₀ (W.map (levelIso q).hom.op)) :=
  (isWeakEquivalence_of_isIso _).bijective_mapπ₀

/-- A face of the edge of a point lies in the component of an object exactly when that face of the
point lies in that of the object. -/
theorem mapπ₀_edgeComponent_eq_iff {P : W.Obj} {i : Fin 2} {δ : ⦋0⦌ ⟶ ⦋1⦌}
    (hδ : SimplexCategory.const ⦋0⦌ ⦋1⦌ i = δ)
    (w : (pointsAt ⦋1⦌ W).Obj) :
    SSet.mapπ₀ (W.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) (edgeComponent w) =
        SSet.π₀.mk (W.objZero P) ↔
      SSet.π₀.mk (X := (pointsAt ⦋0⦌ W).core)
        (objMap (lastMap W δ) w) = SSet.π₀.mk (appendObj ⦋0⦌ W P) := by
  subst hδ
  refine Iff.trans ?_ (bijective_mapπ₀_levelIso ⦋0⦌).1.eq_iff
  have h₁ : (W.map ((consFunctor 0).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 (zeroIndex 0))).op).app
        (op ⦋0⦌) ((W.map (levelIso ⦋1⦌).hom.op).app (op ⦋0⦌) w) =
      (W.map (levelIso ⦋0⦌).hom.op).app (op ⦋0⦌)
        ((W.map ((appendIndexMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).app (zeroIndex 0)).op).app
          (op ⦋0⦌) w) := by
    rw [← NatTrans.comp_app_apply, ← W.map_comp, ← op_comp, map_comp_levelIso, op_comp,
      W.map_comp, NatTrans.comp_app_apply]
  have h₂ : (W.map (levelIso ⦋0⦌).hom.op).app (op ⦋0⦌) (appendObj ⦋0⦌ W P) = W.objZero P := by
    refine (NatTrans.comp_app_apply _ _ _ _).symm.trans ?_
    rw [← W.map_comp, ← op_comp, hom_zeroIndex_ext ((levelIso ⦋0⦌).hom ≫ _)
      (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))]
    rfl
  refine iff_of_eq (congrArg₂ (· = ·) ?_ ?_)
  · exact (SSet.mapπ₀_mk _ _).trans ((congrArg SSet.π₀.mk h₁).trans (SSet.mapπ₀_mk _ _).symm)
  · exact (congrArg SSet.π₀.mk h₂).symm.trans (SSet.mapπ₀_mk _ _).symm

/-- **Two components of points with the ends in those of two objects are two classes of
morphisms.** -/
theorem exists_components_iff_hasTwoClasses (hW : IsCompleteNFoldSegal W) (P Q : W.Obj) :
    (∃ w w' : (pointsAt ⦋1⦌ W).Obj,
      SSet.π₀.mk (X := (pointsAt ⦋1⦌ W).core) w ≠
          SSet.π₀.mk w' ∧
      ∀ v, v = w ∨ v = w' →
        SSet.π₀.mk (X := (pointsAt ⦋0⦌ W).core)
            (objMap (lastMap W (SimplexCategory.δ (1 : Fin 2))) v) =
          SSet.π₀.mk (appendObj ⦋0⦌ W P) ∧
        SSet.π₀.mk (X := (pointsAt ⦋0⦌ W).core)
            (objMap (lastMap W (SimplexCategory.δ (0 : Fin 2))) v) =
          SSet.π₀.mk (appendObj ⦋0⦌ W Q)) ↔
      HasTwoClasses (hoCat.mk P) (hoCat.mk Q) := by
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by decide
  have key : ∀ w, (∃ φ : hoCat.mk P ⟶ hoCat.mk Q, arrowClass hW φ = edgeComponent w) ↔
      SSet.π₀.mk (X := (pointsAt ⦋0⦌ W).core)
            (objMap (lastMap W (SimplexCategory.δ (1 : Fin 2))) w) =
          SSet.π₀.mk (appendObj ⦋0⦌ W P) ∧
        SSet.π₀.mk (X := (pointsAt ⦋0⦌ W).core)
            (objMap (lastMap W (SimplexCategory.δ (0 : Fin 2))) w) =
          SSet.π₀.mk (appendObj ⦋0⦌ W Q) := fun w => by
    rw [← mapπ₀_edgeComponent_eq_iff e₀, ← mapπ₀_edgeComponent_eq_iff e₁]
    refine ⟨fun ⟨φ, h⟩ => ⟨h ▸ arrowClass_end hW φ 0, h ▸ arrowClass_end hW φ 1⟩,
      fun h => exists_arrowClass_eq hW _ h.1 h.2⟩
  constructor
  · rintro ⟨w, w', hne, h⟩
    obtain ⟨φ, hφ⟩ := (key w).2 (h w (Or.inl rfl))
    obtain ⟨ψ, hψ⟩ := (key w').2 (h w' (Or.inr rfl))
    refine ⟨φ, ψ, fun i j e => hne ((bijective_mapπ₀_levelIso ⦋1⦌).1 ?_)⟩
    refine (SSet.mapπ₀_mk _ _).trans ((hφ.symm.trans (Eq.trans ?_ hψ)).trans
      (SSet.mapπ₀_mk _ _).symm)
    rw [← e, arrowClass_comp_left, arrowClass_comp_right]
  · rintro ⟨φ, ψ, hne⟩
    obtain ⟨c, hc⟩ := (bijective_mapπ₀_levelIso (W := W) ⦋1⦌).2 (arrowClass hW φ)
    obtain ⟨c', hc'⟩ := (bijective_mapπ₀_levelIso (W := W) ⦋1⦌).2 (arrowClass hW ψ)
    obtain ⟨w, rfl⟩ := c.mk_surjective
    obtain ⟨w', rfl⟩ := c'.mk_surjective
    replace hc := (SSet.mapπ₀_mk _ _).symm.trans hc
    replace hc' := (SSet.mapπ₀_mk _ _).symm.trans hc'
    refine ⟨w, w', fun e => ?_, ?_⟩
    · have h : arrowClass hW φ = arrowClass hW ψ := hc.symm.trans ((π₀_mk_app_eq _ e).trans hc')
      obtain ⟨i, j, hij⟩ := exists_iso_of_arrowClass_eq hW φ ψ h
      exact hne i j hij.symm
    · rintro v (rfl | rfl)
      · exact (key v).1 ⟨φ, hc.symm⟩
      · exact (key v).1 ⟨ψ, hc'.symm⟩

end FusionFieldTheory.Extension
