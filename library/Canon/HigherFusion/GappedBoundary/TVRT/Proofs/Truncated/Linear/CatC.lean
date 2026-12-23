/-
The complex numbers among the endomorphisms of the identity of the unit of Cat_C.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Label
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Linear.Loops
import Canon.Lemmas.FurtherProofs.TVRT.Labels.Line

/-!
# Numbers in a presented `Cat_ℂ`

The endomorphisms of the identity of a unit of a presented `Cat_ℂ` are the complex numbers.

* `FurtherProofs.TVRT.exists_linked_number`: the endomorphisms of the identity are numbers.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace HigherFusion FusionFieldTheory

noncomputable section

universe u

namespace FurtherProofs.TVRT

section Paths

variable {X : NUpleSimplicialSpace.{u} 2} (hX : IsCompleteNFoldSegal X) {γ : (pathUple X).Obj}
  {x x' : X.Obj} (h₀ : objMap (pathUple.ev X 0) γ = x) (h₁ : objMap (pathUple.ev X 1) γ = x')
include hX

/-- Evaluation of paths at an end is an equivalence on the endomorphisms of a path. -/
theorem isEquivalence_map_pathUple_ev (i : Fin 2) {y : X.Obj} (h : objMap (pathUple.ev X i) γ = y) :
    (hoCat.map (homSpaceMapOfEq (pathUple.ev X i) h h)).IsEquivalence :=
  Core.isEquivalence_map_homSpaceMapOfEq (Core.isCompleteNFoldSegal_pathUple hX) hX
    (fun M => isWeakEquivalence_pathSpace_ev (X.obj M) i) h h

/-- Every endomorphism of the identity of the start of a path is carried along it. -/
theorem exists_corresponds (ℓ : (endId X x).Obj) :
    ∃ ℓ' : (endId X x').Obj, Corresponds (pathUple.ev X 0) (pathUple.ev X 1) h₀ h₁ ℓ ℓ' := by
  have kX := isCompleteNFoldSegal_homSpace hX x x
  have kP := isCompleteNFoldSegal_homSpace (Core.isCompleteNFoldSegal_pathUple hX) γ γ
  obtain ⟨L, hL⟩ := (Core.objMap_bijective_of_isWeakEquivalence
    (isCompleteNFoldSegal_homSpace kP _ _) (isCompleteNFoldSegal_homSpace kX _ _)
    (endIdMap (pathUple.ev X 0) h₀) (isWeakEquivalence_homSpaceMapOfEq_app _ _ _
      (fun M => kP.2.1 M.unop) (fun M => kX.2.1 M.unop)
      (Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 0 h₀ h₀) _)).2 ℓ
  exact ⟨_, L, hL, IsEquivalentObj.refl _ _⟩

end Paths

section Labels

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

/-- The identity of the label of a category is the label of its identity functor. -/
theorem nonempty_idHom_iso_one (A : CatCObj) :
    Nonempty (hoCat.mk ((K.obj (1 : ℕ)).idHom (P.obj A)) ≅ hoCat.mk (P.one (𝟙 A))) :=
  hoCat.nonempty_iso_of_isEquivalentObj ((homMk_eq_iff (P.monoidal.2 (1 : ℕ))).1
    ((hoCat.homMk_idHom _).trans (P.isCatC.one_id A).symm))

/-- The endomorphisms of the identity of the label of vector spaces are the numbers. -/
theorem exists_linked_line :
    ∃ R, Linked (hoCat.mk ((K.obj (1 : ℕ)).idHom (P.obj catCVect))) (FGModuleCat.of ℂ ℂ) R ∧
      ∀ φ, ∃ z : ℂ, R φ (z • 𝟙 _) ∧
        ∃ i : hoCat.mk ((K.obj (1 : ℕ)).idHom (P.obj catCVect)) ≅ hoCat.mk (P.one (𝟙 catCVect)),
          φ ≫ i.hom = i.hom ≫ hoCat.homMk (P.two (scalarTwo z (𝟙 catCVect))) := by
  have := isEquivalence_labelFunctor P catCVect catCVect
  have := isEquivalence_evalLine catCVect
  let L := labelFunctor P catCVect catCVect
  let V := evalLine catCVect
  obtain ⟨i⟩ : Nonempty (hoCat.mk ((K.obj (1 : ℕ)).idHom (P.obj catCVect)) ≅ L.obj (𝟙 catCVect)) :=
    nonempty_idHom_iso_one P catCVect
  refine ⟨_, (Linked.of_functor L i.symm).symm.trans
    (Linked.of_functor V (Iso.refl (V.obj (𝟙 catCVect)))), fun φ => ?_⟩
  obtain ⟨η, hη⟩ := L.map_surjective (i.inv ≫ φ ≫ i.hom)
  obtain ⟨z, hz⟩ := bijective_algebraMap_line.2 (V.map η)
  obtain rfl : η = scalarTwo z (𝟙 catCVect) := V.map_injective hz.symm
  have hφ : φ ≫ i.hom = i.hom ≫ L.map (scalarTwo z (𝟙 catCVect)) := by
    rw [hη, Iso.hom_inv_id_assoc]
  exact ⟨z, ⟨_, by rw [hη]; simp, (Category.comp_id _).trans (Category.id_comp _).symm⟩, i, hφ⟩

/-- The endomorphisms of the identity of an object that goes to a unit of `Cat_ℂ`, by a map that is
fully faithful there, are the numbers. -/
theorem exists_linked_number {L : NUpleSimplicialSpace.{1} 2} (hL : IsNFoldSegal L)
    (J : L ⟶ K.obj (1 : ℕ)) {y : L.Obj} (hJ : IsDwyerKanEquivalence (homSpaceMap J y y))
    (hy : IsEquivalentObj (K.obj (1 : ℕ)) (objMap J y) (P.obj catCVect)) :
    ∃ R, Linked (hoCat.mk (L.idHom y)) (FGModuleCat.of ℂ ℂ) R ∧
      ∀ ℓ : (endId L y).Obj, ∃ z : ℂ, R (hoCat.homMk ℓ) (z • 𝟙 _) ∧
        P.IsNumber z (objMap (endIdMap J rfl) ℓ) := by
  have hK := P.monoidal.2 (1 : ℕ)
  obtain ⟨γ, h₀, h₁⟩ := Core.exists_pathUple_obj hK hy
  obtain ⟨S, hS, h⟩ := exists_linked_line P
  have hR := linked_of_corresponds h₀ h₁ (isEquivalence_map_pathUple_ev hK 0 h₀)
    (isEquivalence_map_pathUple_ev hK 1 h₁)
  refine ⟨_, ((linked_of_map J rfl (isEquivalence_map_of_isDwyerKanEquivalence J hL hK.1 rfl
    hJ)).trans hR).trans hS, fun ℓ => ?_⟩
  obtain ⟨ℓ', t⟩ := exists_corresponds hK h₀ h₁ (objMap (endIdMap J rfl) ℓ)
  obtain ⟨z, hz, i, hi⟩ := h (hoCat.homMk ℓ')
  exact ⟨z, ⟨_, ⟨_, ⟨ℓ, rfl, rfl⟩, _, ℓ', t, rfl, rfl⟩, hz⟩, catCVect, γ, h₀, h₁, ℓ', t, i, hi⟩

end Labels

end FurtherProofs.TVRT
