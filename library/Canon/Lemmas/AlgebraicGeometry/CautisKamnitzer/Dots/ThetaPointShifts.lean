/-
The dots at the shifts of the transform of the point by a cap.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.ObstructionShift
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.ThetaPoint
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.BubblePoint
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistExternalProduct

/-!
# The dots at the shifts of the transform of the point by a cap

The sheaves on the line of a cap are closed under twists, and the dots commute with shifts.  So
the dot of a direction with `c 0 ≠ c 1` is not zero at the transform by a cap of any shift and
twist of the structure sheaf of the point.

## Main results

* `CautisKamnitzer.IsCapLineSheaf.twist`
* `CautisKamnitzer.deformedTheta_capTransform_pointObject_ne_zero`
-/

noncomputable section

open AlgebraicGeometry GradedRingDiagram CategoryTheory Limits

namespace CautisKamnitzer

attribute [local instance] wordOrder

variable {N : ℕ} {hn : 2 < N} {d : ℤ} {w : Fin 2 → ℤ} {M : (chartDiagram hn.le d w).Modules}
  {a b : Fin 2}

/-- **A twist of a sheaf on the line of a cap is one.** -/
theorem IsCapLineSheaf.twist (hM : IsCapLineSheaf hn M a b) (t : ℤ) :
    IsCapLineSheaf hn (((chartDiagram hn.le d w).twist t).obj M) a b := by
  let e (U : ChartSet 2) := LinearEquiv.ofBijective (shiftTot t M U) (bijective_shiftTot t M U)
  have he (U : ChartSet 2) (r : (chartDiagram hn.le d w).ring U) x :
      e U (r • x) = r • e U x := shiftTot_act t M U r x
  have hres {U V : ChartSet 2} (h : U ≤ V) (g : Tot M U) :
      e V (totRes _ h ((e U).symm g)) = totRes M h g :=
    (shiftTot_totRes t M h _).trans (congrArg (totRes M h) ((e U).apply_symm_apply g))
  obtain ⟨ga, gb, hya, hyb, hga, hgb, ⟨u, hu⟩, hgen, hann⟩ := hM
  refine ⟨(e _).symm ga, (e _).symm gb, ?_, ?_, fun m => ?_, fun m => ?_, ⟨u, ?_⟩, fun m => ?_,
    fun r hr => hann r ?_⟩
  · exact (e _).injective (by rw [he, LinearEquiv.apply_symm_apply, hya, map_zero])
  · exact (e _).injective (by rw [he, LinearEquiv.apply_symm_apply, hyb, map_zero])
  · obtain ⟨r, hr⟩ := hga (e _ m)
    exact ⟨r, (e _).injective (by rw [he, LinearEquiv.apply_symm_apply, hr])⟩
  · obtain ⟨r, hr⟩ := hgb (e _ m)
    exact ⟨r, (e _).injective (by rw [he, LinearEquiv.apply_symm_apply, hr])⟩
  · exact (e _).injective (by rw [he, hres, hres, hu])
  · obtain ⟨r, hr⟩ := hgen (e _ m)
    exact ⟨r, (e _).injective (by rw [he, hres, hr])⟩
  · rw [← hres, ← he, hr, map_zero]

variable (hn) {c : Fin 2 → ℂ} (d w)

/-- A dot that vanishes at a shift vanishes at the object. -/
theorem deformedTheta_app_eq_zero_of_shift (k : ℤ)
    {A : DerivedCategory (chartDiagram hn.le d w).Modules}
    (h : (deformedTheta hn c d w).app (A⟦k⟧) = 0) : (deformedTheta hn c d w).app A = 0 := by
  let T := (deformedThickening hn c d w).T
  let θ := ((deformedFreeCover hn c d w).mapComplexes (ComplexShape.up ℤ)).obstruction
    T.mapDerivedCategory T.mapDerivedCategoryFactors
  have hs : θ.app (A⟦k⟧) = (θ.app A)⟦k⟧' ≫
      (shiftFunctorComm _ (2 : ℤ) k).hom.app (T.mapDerivedCategory.obj A) ≫
        (shiftFunctor _ (2 : ℤ)).map ((T.mapDerivedCategory.commShiftIso k).inv.app A) :=
    SquareZeroThickening.Cover.obstruction_shift (deformedThickening hn c d w) _
      T.mapDerivedCategoryFactors k A
  have h0 : (shiftFunctor _ k).map (θ.app A) = 0 :=
    Preadditive.IsIso.comp_right_eq_zero _ _ |>.1 (hs.symm.trans h)
  exact (shiftFunctor _ k).map_injective (h0.trans ((shiftFunctor _ k).map_zero _ _).symm)

variable (hc : c 0 ≠ c 1) (s t : ℤ)

include hc

/-- **The dot of a direction with `c 0 ≠ c 1` is not zero at the transform by a cap of a shift and
a twist of the point.** -/
theorem deformedTheta_capTransform_pointObject_ne_zero :
    (deformedTheta hn c 2 w).app
      ((capTransform w (Nat.zero_le N) (show 0 + 2 ≤ N from hn.le) 0).obj
        (pointObject w N s t)) ≠ 0 := by
  let U₀ : ChartSet 0 := ⟨Finset.univ, Finset.univ_nonempty⟩
  let X := chartDiagram (Nat.zero_le N) 2 w
  let Y := chartDiagram (show 0 + 2 ≤ N from hn.le) 2 w
  let C := capTransform w (Nat.zero_le N) (show 0 + 2 ≤ N from hn.le) 0
  obtain ⟨f⟩ := nonempty_capKernel_point_iso hn w U₀
  let g : C.obj (pointObject w N s t) ≅
      ((DerivedCategory.singleFunctor Y.Modules 0).obj
        ((Y.twist t).obj (capLineModule hn 2 w U₀)))⟦s⟧ :=
    ((fourierMukaiObjectTwistIso t X Y).app (capKernel w (Nat.zero_le N) _ 0)).app
        ((unitObject X)⟦s⟧) ≪≫
      (Y.derivedTwist t).mapIso ((C.commShiftIso s).app (unitObject X) ≪≫
        (shiftFunctor _ s).mapIso f) ≪≫
      ((Y.derivedTwist t).commShiftIso s).app _ ≪≫
      (shiftFunctor _ s).mapIso ((derivedTwistSingleIso Y t 0).app _)
  intro h
  exact deformedTheta_single_ne_zero hn hc
    ((isCapLineSheaf_capSheaf hn (U₀ := U₀) (show (0 : Fin 2) ≠ 1 by decide)).twist t) (by decide)
    (deformedTheta_app_eq_zero_of_shift hn 2 w s
      (natTrans_app_eq_zero_of_iso (deformedTheta hn c 2 w) g h))

end CautisKamnitzer

end
