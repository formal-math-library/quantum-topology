import Canon.Bridge.Proofs.FactorizationHomology.Finality.LandingColimit
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SliceCover
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexFinal

/-!
# Colimits over slices from covers by arrows

Let a growing family of arrows to a vertex cancel, with sources in a class, and let the mapping
simplices of the maps factoring through them model the spaces of maps to the vertex from the
vertices in the class.  Then a cylinder on the part of the slice with vertices in the class is a
colimit exactly if it is one on the arrows.

## Main results

* `SSet.coneSlice.isColimitCylinder_arrowsMap_iff_of_cover`

See more: Lurie, *Higher algebra*, Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite CoherentNerve
open CartesianMonoidalCategory (fst snd)

universe w v

noncomputable section

namespace SSet.coneSlice

open overVertex (fullSlice forget)

variable {C : Type w} [Category.{v} C] [SimplicialCategory C]
  {y : (SimplicialNerve C) _⦋0⦌} {T : SSet.{max w v}} {G : T _⦋0⦌ → Arrow (point y)}

theorem isGrowing_of_factorPart_le
    (h : ∀ (e : T _⦋1⦌) (A : C), factorPart (G (T.δ 1 e)) A ≤ factorPart (G (T.δ 0 e)) A) :
    IsGrowing G :=
  fun e L ↦ h e _ L ⟨sId _ L, sId_comp _⟩

variable [Quasicategory (SimplicialNerve C)] {Q : (SimplicialNerve C) _⦋0⦌ → Prop}
  (hG : IsGrowing G) (hQ : ∀ t z, point z = (G t).obj → Q z)

/-- A cylinder on a part of the slice is a colimit exactly if it is one on a family of arrows
whose images model the spaces of maps from the vertices of the part. -/
theorem isColimitCylinder_arrowsMap_iff_of_cover
    (hmono : ∀ (e : T _⦋1⦌) (A : C), factorPart (G (T.δ 1 e)) A ≤ factorPart (G (T.δ 0 e)) A)
    (x : T _⦋0⦌ → (SimplicialNerve C) _⦋0⦌) (hx : ∀ t, point (x t) = (G t).obj)
    (hK : ∀ z, KanComplex (homSpace z y))
    (hKG : ∀ t z, KanComplex (upPart.{w} (factorPart (G t) (point z)) : SSet.{max w v}))
    (hcover : ∀ z, Q z → Canon.IsWeakEquivalence
      ((mappingSimplex fun t ↦ upPart.{w} (factorPart (G t) (point z))).ι ≫
        snd T (homSpace z y)))
    {Y : SSet.{max w v}} [Quasicategory Y]
    {k : (fullSlice y Q : SSet.{max w v}) ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌} (hk : ι₁ ≫ k = const z) :
    IsColimitCylinder (arrowsMap hG hQ ▷ Δ[1] ≫ k) z ↔ IsColimitCylinder k z := by
  have := quasicategory_fullSubcomplex (X := SimplicialNerve C) Q
  refine (isColimitCylinder_arrowsMap_iff hG hQ hk).trans
    (IsColimitCylinder.precomp_iff_mappingSimplex isRightFibration_toPart_fullSlice
      (landingFamily G Q) (landingFamily_mono hG) (fun t ↦ ?_) (fun a ↦ ?_) hk)
  · show IsRightFibration_o ((landingIn (Q := Q) (factorPart (G t))).ι ≫
      toPart (fullSlice y Q) le_rfl)
    rw [← landingInIso_hom_toPart (G t)]
    exact IsRightFibration_o.comp (fun _ _ _ ↦ inferInstance)
      (isRightFibration_toPart_arrowPart (hx t))
  · have hQa : Q (underVertex a) := by
      have h := (yonedaEquiv a).2 0
      rwa [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
        Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _),
        Functor.map_id_apply] at h
    have := hK (underVertex a)
    refine (mappingSimplex.isWeakEquivalence_snd_iff_of_map
      (upPart_le_preimage_fibreUnit a fun t ↦ factorPart (G t)) (fun e _ _ hf ↦ hmono e _ _ hf)
      (fun e _ _ hσ ↦ landingFamily_mono hG e _ hσ) (isWeakEquivalence_fibreUnit a)
      fun t ↦ ?_).1 (hcover _ hQa)
    have := hKG t (underVertex a)
    exact isWeakEquivalence_fibreMap_fibreUnit a (fun t ↦ factorPart (G t)) t

end SSet.coneSlice

end
