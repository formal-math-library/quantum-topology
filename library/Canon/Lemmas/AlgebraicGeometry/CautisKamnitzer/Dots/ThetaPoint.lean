/-
The dots of the transform of the point by a cap.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Vanishing
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CapPoint
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.Theta
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.FlatSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.ProjectiveReduction

/-!
# The dots at the transform of the point by a cap

A sheaf on the line of a cap has no flat lift in a direction with `c 0 ≠ c 1`, so its obstruction
does not vanish: the dot of such a direction is non-zero at the transform of the point by a cap.

## Main results

* `CautisKamnitzer.not_hasFlatLift_of_isCapLineSheaf`
* `CautisKamnitzer.deformedTheta_capPoint_ne_zero`
-/

noncomputable section

open DualNumber TrivSqZeroExt AlgebraicGeometry GradedRingDiagram CategoryTheory
open CategoryTheory.Linear CategoryTheory.Linear.RightModule

namespace CautisKamnitzer

/-- A natural transformation vanishes at isomorphic objects together. -/
theorem natTrans_app_eq_zero_of_iso {C D : Type*} [Category C] [Category D]
    [Limits.HasZeroMorphisms D] {F G : C ⥤ D} (α : F ⟶ G) {X Y : C} (e : X ≅ Y)
    (h : α.app X = 0) : α.app Y = 0 := by
  rw [← cancel_epi (F.map e.hom), α.naturality, h, Limits.zero_comp, Limits.comp_zero]

variable {N : ℕ} (hn : 2 < N) {c : Fin 2 → ℂ} {d : ℤ} {w : Fin 2 → ℤ} (hc : c 0 ≠ c 1)

include hc

/-- **A sheaf on the line of a cap has no flat lift.** -/
theorem not_hasFlatLift_of_isCapLineSheaf {M : (chartDiagram hn.le d w).Modules} {a b : Fin 2}
    (hM : IsCapLineSheaf hn M a b) (hab : a ≠ b) :
    ¬(deformedThickening hn c d w).HasFlatLift M := by
  rintro ⟨X, π, h, hπ, hex, hX⟩
  let hη := isPrincipalThickening_chartDeformation hn c d w
  have hsurj : ∀ U, Function.Surjective (totMap U π) := fun U =>
    (ModuleCat.epi_iff_surjective ((totFunctor U).map π)).1 inferInstance
  refine hc (hM.eq_of_lift (c := c) (Mt := X) π hsurj
    (fun U x hx => ?_) hab fun U x hx => ?_)
  · obtain ⟨z, hz⟩ := hη.exists_smul_eq_of_exact π h hex U x hx
    exact ⟨z, hz.symm⟩
  · obtain ⟨z, hz⟩ := hη.exists_smul_eq_of_isFlat hX U x hx
    exact ⟨z, hz.symm⟩

/-- The dot does not vanish at such a sheaf. -/
theorem deformedTheta_single_ne_zero {M : (chartDiagram hn.le d w).Modules} {a b : Fin 2}
    (hM : IsCapLineSheaf hn M a b) (hab : a ≠ b) :
    (deformedTheta hn c d w).app ((DerivedCategory.singleFunctor _ 0).obj M) ≠ 0 := by
  intro h
  let 𝔠 := deformedFreeCover hn c d w
  let K := (CochainComplex.singleFunctor (chartDiagram hn.le d w).Modules 0).obj M
  let P := (𝔠.mapComplexes (ComplexShape.up ℤ)).presentation K
  have hQ : (deformedTheta hn c d w).app (DerivedCategory.Q.obj K) = 0 :=
    natTrans_app_eq_zero_of_iso (deformedTheta hn c d w)
      ((DerivedCategory.singleFunctorIsoCompQ (chartDiagram hn.le d w).Modules 0).app M) h
  rw [deformedTheta_app hn c d w P, Preadditive.IsIso.comp_right_eq_zero] at hQ
  have : Projective ((deformedThickening hn c d w).red.obj
      (𝔠.F.obj ((deformedThickening hn c d w).i.obj M))) :=
    (isPrincipalThickening_chartDeformation hn c d w).projective_redFunctor_freeCover _
  exact not_hasFlatLift_of_isCapLineSheaf hn hc hM hab
    (𝔠.hasFlatLift_of_classNatTrans_eq_zero M hQ)

/-- **The dot of a direction with `c 0 ≠ c 1` at the transform of the point by a cap is not
zero.** -/
theorem deformedTheta_capPoint_ne_zero :
    letI := wordOrder 0
    (deformedTheta hn c 2 w).app
      (((fourierMukai (chartDiagram (Nat.zero_le N) 2 w) (chartDiagram hn.le 2 w)).obj
        (capKernel w (Nat.zero_le N) (show 0 + 2 ≤ N from hn.le) (0 : Fin 1))).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (unitSheaf (chartDiagram (Nat.zero_le N) 2 w)))) ≠ 0 := by
  let := wordOrder 0
  intro h
  let U₀ : ChartSet 0 := ⟨Finset.univ, Finset.univ_nonempty⟩
  obtain ⟨e⟩ := nonempty_capKernel_point_iso hn w U₀
  exact deformedTheta_single_ne_zero hn hc
    (isCapLineSheaf_capSheaf hn (U₀ := U₀) (show (0 : Fin 2) ≠ 1 by decide)) (by decide)
    (natTrans_app_eq_zero_of_iso (deformedTheta hn c 2 w) e h)

end CautisKamnitzer

end
