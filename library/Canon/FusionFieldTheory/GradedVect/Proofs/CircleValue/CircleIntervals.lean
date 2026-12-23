/-
Simplices with two intervals over the halves of an exact pairing.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.CircleTriangle
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Realisation
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerComplete
import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Circles of intervals

Two composable arrows of a complete target, isomorphic to the coevaluation and to the braiding
followed by the evaluation of an exact pairing, are the intervals of a simplex of the model. If
the pairing is at the value of the point, this simplex is in the component of the value of the
cut circle.

## Main results

* `FusionFieldTheory.CircleValue.π₀_mk_eq_circle_of_intervals`: **circles of intervals.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open CobordismLow.DimensionOne (Index levelsOf levelEdge vertex_levelEdge endArrow arrowLevel
  modelUnit)
open CobordismLow.Local (model)
open CobordismLow.Slices (circleVertex UnitCircle)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Dualizable (zeroFunctor levelsMap arrow_zeroFunctor_map_homMk)

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- The image of a morphism with the arrow of an edge is the class of the image of the edge. -/
theorem exists_map_eq_homOfEdge {X Y : NUpleSimplicialSpace.{0} 1} (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (μ : X ⟶ Y) {p q : hoCat X} (f : p ⟶ q)
    (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hf : HoPoint.arrow ((zeroFunctor hX).map f) = HoArrow.ofEdge e)
    {u v : Y.Obj} (e' : (Y.zeroSlice _⦋1⦌) _⦋0⦌)
    (he : ((levelsMap μ).app (op ⦋1⦌)).app (op ⦋0⦌) e = e')
    (hs : edgeSource Y.zeroSlice e' = Y.objZero u) (ht : edgeTarget Y.zeroSlice e' = Y.objZero v) :
    ∃ (hp : hoCat.mk u = (hoCat.map μ).obj p) (hq : (hoCat.map μ).obj q = hoCat.mk v),
      hoCat.homOfEdge e' hs ht = eqToHom hp ≫ (hoCat.map μ).map f ≫ eqToHom hq := by
  have hg : HoPoint.arrow ((zeroFunctor hY).map ((hoCat.map μ).map f)) = HoArrow.ofEdge e' := by
    have h := Functor.congr_hom (Codiagonal.zeroFunctor_natural hX hY μ) f
    simp only [Functor.comp_map] at h
    rw [h, HoPoint.arrow_eqToHom_comp_comp_eqToHom, HoPoint.arrow_map, hf, HoArrow.map_ofEdge, he]
  have hp : hoCat.mk u = (hoCat.map μ).obj p := (Codiagonal.bijective_zeroFunctor_obj hY).1
    (congrArg HoPoint.mk (hs.symm.trans (congrArg (fun w : HoArrow _ ↦ w.src) hg).symm))
  have hq : (hoCat.map μ).obj q = hoCat.mk v := (Codiagonal.bijective_zeroFunctor_obj hY).1
    (congrArg HoPoint.mk ((congrArg (fun w : HoArrow _ ↦ w.tgt) hg).trans ht))
  refine ⟨hp, hq, (zeroFunctor hY).map_injective (HoPoint.arrow_injective ?_)⟩
  simp only [Functor.map_comp, eqToHom_map]
  rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom, hg, hoCat.homOfEdge_eq_homMk]
  exact (arrow_zeroFunctor_map_homMk hY _).trans (HoArrow.mk_point_eq_ofEdge e' hs ht)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} (hC : IsSymmetricMonoidalComplete C)
  {Y : Type} [TopologicalSpace Y]

/-- The comparison with the model at an index is the unit. -/
theorem modelUnit_app (m : SegalGamma) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    ((modelUnit C).app m).app K =
      (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app (m, K) := by
  simp [modelUnit]

/-- The edge of the image of an arrow in the model. -/
theorem levelEdge_unit (e : ((Functor.uncurry.obj C).obj (Index.mk 1 1)) _⦋0⦌) :
    ((levelsMap ((modelUnit C).app (1 : ℕ))).app (op ⦋1⦌)).app (op ⦋0⦌)
        (levelEdge (G := Functor.uncurry.obj C) e) =
      levelEdge (G := model C) (((Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app
        (Index.mk 1 1)).app (op ⦋0⦌) e) := by
  refine Eq.trans (congrArg (fun t ↦ t.app (op ⦋0⦌) (levelEdge (G := Functor.uncurry.obj C) e))
    (modelUnit_app (1 : ℕ) (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).naturality arrowLevel) (op ⦋0⦌)) e

/-- **Circles of intervals.** A simplex of the model whose intervals are two composable arrows
isomorphic to the halves of the circle of an exact pairing at the value of the point is in the
component of the value of the cut circle. -/
theorem π₀_mk_eq_circle_of_intervals [MonoidalCategory (hoCat (C.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (C.obj (1 : ℕ)))] (hC' : Nonempty (InducedComparisons (n := 0) C))
    (φ : curves ⟶ model C) (g : C(UnitCircle, Y))
    {σ : (curves.obj (Index.mk 1 2)) _⦋0⦌}
    (hσ : ((Extension.forgetColour Y).app _).app (op ⦋0⦌) (circleVertex g) = σ)
    (S : ((model C).obj (Index.mk 1 2)) _⦋0⦌)
    (E : Fin 2 → ((Functor.uncurry.obj C).obj (Index.mk 1 1)) _⦋0⦌)
    (hS : ∀ k, ((model C).map (side (![2, 0] k))).app (op ⦋0⦌) S =
      ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app (Index.mk 1 1)).app
        (op ⦋0⦌) (E k)) :
    ∀ {p₀ p₁ p₂ A B : hoCat (C.obj (1 : ℕ))} (l : p₀ ⟶ p₁) (r : p₁ ⟶ p₂) (P : ExactPairing A B)
      (_ : valueClass φ (framesPoint 1) ≅ (hoCat.map ((modelUnit C).app (1 : ℕ))).obj A)
      (a₀ : p₀ ≅ 𝟙_ _) (m : p₁ ≅ A ⊗ B) (a₁ : p₂ ≅ 𝟙_ _),
      HoPoint.arrow ((zeroFunctor (hC.2 (1 : ℕ))).map l) =
          HoArrow.ofEdge (X := (C.obj (1 : ℕ)).zeroSlice)
            (levelEdge (G := Functor.uncurry.obj C) (E 0)) →
        HoPoint.arrow ((zeroFunctor (hC.2 (1 : ℕ))).map r) =
          HoArrow.ofEdge (X := (C.obj (1 : ℕ)).zeroSlice)
            (levelEdge (G := Functor.uncurry.obj C) (E 1)) →
        l ≫ m.hom = a₀.hom ≫ P.coevaluation' →
        r ≫ a₁.hom = m.hom ≫ (β_ A B).hom ≫ P.evaluation' →
        SSet.π₀.mk S = SSet.π₀.mk ((φ.app _).app (op ⦋0⦌) σ) := by
  intro p₀ p₁ p₂ A B l r P hA a₀ m a₁ hl hr hlm hra
  have hT := CobordismLow.DimensionOne.isSymmetricMonoidalComplete_model hC
  let := (hoSymmMonoidal hT.1).1
  let := (hoSymmMonoidal hT.1).2
  obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons hT.1
  let Φ := hoCat.map ((modelUnit C).app (1 : ℕ))
  obtain ⟨br⟩ := InducedComparisons.nonempty_braided_map
    hC' hC.1 ⟨h⟩ (modelUnit C)
  let _ : Φ.Braided := br
  let _ : ExactPairing A B := P
  obtain ⟨hp, hq, hl'⟩ := exists_map_eq_homOfEdge (hC.2 (1 : ℕ)) (hT.2 (1 : ℕ))
    ((modelUnit C).app (1 : ℕ)) l _ hl
    (u := ((model C).map (corner 0)).app (op ⦋0⦌) S)
    (v := ((model C).map (corner 1)).app (op ⦋0⦌) S)
    (levelEdge (((model C).map (side 2)).app (op ⦋0⦌) S))
    ((levelEdge_unit (E 0)).trans (congrArg levelEdge (hS 0).symm))
    ((vertex_levelEdge _ 1 0 rfl).trans (congrArg _ (map_endArrow_side S 2 1 (k := 0) rfl)))
    ((vertex_levelEdge _ 0 1 rfl).trans (congrArg _ (map_endArrow_side S 2 0 (k := 1) rfl)))
  obtain ⟨hq', hw, hr'⟩ := exists_map_eq_homOfEdge (hC.2 (1 : ℕ)) (hT.2 (1 : ℕ))
    ((modelUnit C).app (1 : ℕ)) r _ hr
    (u := ((model C).map (corner 1)).app (op ⦋0⦌) S)
    (v := ((model C).map (corner 2)).app (op ⦋0⦌) S)
    (levelEdge (((model C).map (side 0)).app (op ⦋0⦌) S))
    ((levelEdge_unit (E 1)).trans (congrArg levelEdge (hS 1).symm))
    ((vertex_levelEdge _ 1 0 rfl).trans (congrArg _ (map_endArrow_side S 0 1 (k := 1) rfl)))
    ((vertex_levelEdge _ 0 1 rfl).trans (congrArg _ (map_endArrow_side S 0 0 (k := 2) rfl)))
  refine π₀_mk_eq_circle (T := model C) (CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)) hT h φ g hσ S
    (Functor.Monoidal.mapExactPairing Φ A B) hA
    (eqToIso hp ≪≫ Φ.mapIso a₀ ≪≫ (Functor.Monoidal.εIso Φ).symm)
    (eqToIso hq.symm ≪≫ Φ.mapIso m ≪≫ (Functor.Monoidal.μIso Φ A B).symm)
    (eqToIso hw.symm ≪≫ Φ.mapIso a₁ ≪≫ (Functor.Monoidal.εIso Φ).symm) ?_ ?_
  · rw [hl']
    simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hc : (Functor.Monoidal.mapExactPairing Φ A B).coevaluation' =
        ε Φ ≫ Φ.map P.coevaluation' ≫ δ Φ A B := rfl
    rw [← Φ.map_comp_assoc, hlm, Φ.map_comp, hc]
    simp [Φ]
  · rw [hr']
    simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have he : (Functor.Monoidal.mapExactPairing Φ A B).evaluation' =
        μ Φ B A ≫ Φ.map P.evaluation' ≫ η Φ := rfl
    rw [← Φ.map_comp_assoc, hra, he]
    simp [Functor.map_braiding, Φ]

end FusionFieldTheory.CircleValue
