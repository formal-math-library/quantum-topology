/-
Only zero kills the cube of the closed curl over the Gaussian integers.
-/
import Canon.Lemmas.ClarkMorrisonWalker.Delooping
import Canon.Lemmas.ClarkMorrisonWalker.FaithfulScalars
import Canon.Lemmas.Export.LinkHom.ClosedCurlStates

/-!
# Scalars on the cube of the closed curl

Over the Gaussian integers at `ω = i` no scalar but zero kills the identity of the circles of a
state of the closed curl, or the edge between the two.

## Main results

* `Export.ClosedCurl.eq_zero_of_smul_id_state`, `Export.ClosedCurl.eq_zero_of_smul_edge`.
-/

noncomputable section

namespace Export.ClosedCurl

open CategoryTheory BarNatan ClarkMorrisonWalker Sum CurlPictures CurlFlip SplitSlide

set_option synthInstance.maxSize 65536
set_option backward.isDefEq.respectTransparency false

/-- Only zero kills the identity of a circle. -/
theorem eq_zero_of_smul_id_one {c : GaussianInt}
    (h : c • 𝟙 (DisCob.of one : DisCob GaussianInt gaussianI) = 0) : c = 0 := by
  refine (DisCob.smul_id_empty_eq_zero_iff c).1 ?_
  have e := congrArg (fun z => (DisCob.cupDisc true :
    (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) ≫ z ≫
      DisCob.capDisc false) h
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Limits.zero_comp,
    Limits.comp_zero, DisCob.cupDisc_comp_capDisc] at e
  simpa using e

/-- Only zero kills the saddle without seams of two circles. -/
theorem eq_zero_of_smul_pants {c : GaussianInt}
    (h : c • (DisCob.ofSurface pants : (DisCob.of two : DisCob GaussianInt gaussianI) ⟶
      DisCob.of one) = 0) : c = 0 := by
  refine eq_zero_of_smul_id_one ?_
  have e := congrArg (fun z =>
    (DisCob.ofSurface cup : (DisCob.of one : DisCob GaussianInt gaussianI) ⟶ _) ≫ z) h
  simp only [Linear.comp_smul, Limits.comp_zero, ofSurface_comp cup_pants] at e
  exact (congrArg (c • ·) ((congrArg DisCob.ofCobordism (Quotient.sound annulus_isHomeomorphic :
    DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans
      DisCob.ofSurface_product)).symm.trans e

/-- **Only zero kills the edge of the closed curl.** -/
theorem eq_zero_of_smul_edge {c : GaussianInt}
    (h : c • (Cob3l.toDotted GaussianInt 0 ⋙ alternatingFunctor GaussianInt gaussianI).map
      ((Cob3l.quotient 0).map (cubeEdge curl.cubeFreeMap Fin.instLinearOrder (curlState false)
        (curlState true))) = 0) : c = 0 := by
  refine eq_zero_of_smul_pants ?_
  have e := congrArg (fun z => (DisCob.smoothingIso loopsA).hom ≫ z ≫
    (DisCob.smoothingIso loopsB).inv) ((congrArg (c • ·) (seamless_edge _ _)).symm.trans h)
  simpa [Linear.smul_comp, Linear.comp_smul] using e

/-- **Only zero kills the identity of a state of the closed curl.** -/
theorem eq_zero_of_smul_id_state (s : curl.State) {c : GaussianInt}
    (h : c • 𝟙 (DisCob.of (DisorientedSmoothing.ofCircles (curl.smoothing s).Loop) :
      DisCob GaussianInt gaussianI) = 0) : c = 0 := by
  have e := eq_curlState s
  generalize s ⟨0, by decide⟩ = b at e
  subst e
  cases b
  · refine eq_zero_of_smul_pants ?_
    have e := congrArg (fun z => (DisCob.smoothingIso loopsA).hom ≫ z ≫
      (DisCob.smoothingIso loopsA).inv ≫ DisCob.ofSurface pants) h
    simpa [Linear.smul_comp, Linear.comp_smul] using e
  · refine eq_zero_of_smul_id_one ?_
    have e := congrArg (fun z => (DisCob.smoothingIso loopsB).hom ≫ z ≫
      (DisCob.smoothingIso loopsB).inv) h
    simpa [Linear.smul_comp, Linear.comp_smul] using e

end Export.ClosedCurl

end
