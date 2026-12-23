/-
The integral of a knot among open diagrams.
-/
import Canon.Aarhus.Proofs.Gaussianity.Main
import Canon.Aarhus.Proofs.RationalSurgery.Chains
import Canon.Aarhus.SurgeryPairing
import Canon.Lemmas.Jacobi.GaussianParts.StrutFree
import Canon.Lemmas.Jacobi.GaussianParts.Integral
import Canon.Lemmas.Jacobi.GaussianParts.SurgeryGlue
import Canon.Lemmas.Kontsevich.Wheels.Formula
import Canon.Lemmas.Kontsevich.Wheels.Unknot
import Canon.Lemmas.Jacobi.FullWheels
import Canon.Lemmas.Jacobi.RemoveChordWords
import Canon.Lemmas.Jacobi.StrutComponents
import Canon.Lemmas.Jacobi.Wheeling.Closing
import Canon.Lemmas.Jacobi.Wheeling.ModulePlumbing
import Canon.Lemmas.Jacobi.Wheeling.WheeledColours
import Canon.Lemmas.Kontsevich.Nu

/-!
# The integral of a knot among open diagrams

The integral of a knot with framing zero has no chord at one arc, so among open diagrams it has
no strut. Before the wheeling map it is the series that a knot brings to the end of a chain.

## Main definitions and results

* `Aarhus.knotSeries K`: the series of open diagrams whose wheeling is `σ Z(K⁰)`.
* `Aarhus.connSum_framedLinkIntegral`: joining `Z(K⁰)` to a strand.
* `Aarhus.atColour_knotSeries_mem_strutFreePart`: there is no strut.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi Jacobi.GaussianParts Jacobi.TangleSpace Jacobi.colouredOpenAlgebra Kontsevich
  Kontsevich.stringLinkIntegral GradedCompletion

variable (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)

/-- The series `σ Z(K⁰)` of a knot. -/
def symmetricKnotSeries :
    GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk)) :=
  (LinearEquiv.ofBijective (completedSymmetrization ℂ)
    (completedSymmetrization_bijective ℂ)).symm
      (ofCompletedChordSpace ℂ (framedLinkIntegral ⟨K, fun _ => 0⟩))

/-- The series among open diagrams, read among all open diagrams, is `Ž(K)`. -/
theorem map_symmetricKnotSeries :
    GradedCompletion.map (FullOpenSpace.ofOpenAlgHom ℂ)
        (fun _ _ h => FullOpenSpace.ofOpen_mem_degreePart h) (symmetricKnotSeries K) =
      knotOpenIntegral K :=
  rfl

/-- Each term has a term that wheels to it. -/
theorem exists_wheelingMap_eq (e : ℕ) :
    ∃ y ∈ TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk) e,
      wheelingMap ℂ () (Or.inl rfl) y = component _ e (symmetricKnotSeries K) := by
  have hbij := wheelingMap_bijective (k := ℂ) (κ := fun _ : Unit => SiteKind.asterisk) ()
    (Or.inl rfl)
  obtain ⟨y, hy⟩ := hbij.2 (component _ e (symmetricKnotSeries K))
  exact ⟨y, mem_degreePart_of_map_mem _ (fun _ _ hx => wheelingMap_mem_degreePart ℂ () _ hx)
    hbij.1 (by rw [hy]; exact component_mem e _), hy⟩

/-- The series of open diagrams whose wheeling is `σ Z(K⁰)`. -/
def knotSeries :
    GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk)) :=
  GradedCompletion.mk _ fun e =>
    ⟨(exists_wheelingMap_eq K e).choose, (exists_wheelingMap_eq K e).choose_spec.1⟩

/-- The wheeling of the series of a knot. -/
theorem wheelingMap_component_knotSeries (e : ℕ) :
    wheelingMap ℂ () (Or.inl rfl) (component _ e (knotSeries K)) =
      component _ e (symmetricKnotSeries K) := by
  rw [knotSeries, component_mk]
  exact (exists_wheelingMap_eq K e).choose_spec.2

/-- **The factor of a knot**: `Z(K⁰)` on a strand is its series of open diagrams, wheeled. -/
theorem connSum_framedLinkIntegral {m : ℕ} (i : Fin m) (e : ℕ)
    (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
        (ofChordSpace ℂ (framedLinkIntegral ⟨K, fun _ => 0⟩ e : ChordDiagram.Space ℂ 1)) y =
      placeAt ℂ _ i rfl (lineSymmetrization ℂ (wheelingMap ℂ () (Or.inl rfl)
        (component _ e (knotSeries K)))) * y := by
  have : Fact (∀ s : Fin m, (fun _ : Fin m => SiteKind.interval) s = SiteKind.interval ∨
      (fun _ : Fin m => SiteKind.interval) s = SiteKind.asterisk) := ⟨fun _ => Or.inl rfl⟩
  have h := congrArg (component _ e) ((LinearEquiv.ofBijective (completedSymmetrization ℂ)
    (completedSymmetrization_bijective ℂ)).apply_symm_apply
      (ofCompletedChordSpace ℂ (framedLinkIntegral ⟨K, fun _ => 0⟩)))
  rw [component_ofCompletedChordSpace, LinearEquiv.ofBijective_apply] at h
  rw [wheelingMap_component_knotSeries, ← h,
    ← connSum_closeIntervalAt_eq_placeAt_mul ℂ (fun _ : Fin m => SiteKind.interval) i rfl]
  refine congrArg (fun c => TangleSpace.connSum ℂ _ i _ c y) ?_
  rw [lineSymmetrization, closeIntervalAt_symmetrizationAt (hs := rfl)]
  exact GradedCompletion.component_mapL _ _ _ _

/-- **The series of a knot has no strut.** -/
theorem atColour_knotSeries_mem_strutFreePart (e : ℕ) :
    atColour ℂ (0 : Colour 1) (component _ e (knotSeries K)) ∈ strutFreePart ℂ 1 := by
  have h0 : removeChord circle_ne_circledAsterisk () ()
      (ofChordSpace ℂ (framedLinkIntegral ⟨K, fun _ => 0⟩ e : ChordDiagram.Space ℂ 1)) = 0 := by
    obtain ⟨D, hD, hDm⟩ := K.exists_isotopic_isMorse
    rw [framedLinkIntegral_eq_finalFramedIntegral ⟨K, fun _ => 0⟩ hD hDm,
      finalFramedIntegral_eq_foldr_toFramed]
    simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldr_cons,
      List.foldr_nil, Int.cast_zero, zero_div, framedIntegral.expTheta_zero,
      ChordDiagram.Space.Completed.connectedSum_one]
    exact removeChord_ofChordSpace_unframedSection _
  have h1 : removeChord (intervals_ne_circledAsterisk 1) 0 0
      (placeAt ℂ (fun _ : Fin 1 => SiteKind.interval) 0 rfl (lineSymmetrization ℂ
        (wheelingMap ℂ () (Or.inl rfl) (component _ e (knotSeries K))))) = 0 := by
    have h := connSum_framedLinkIntegral K (0 : Fin 1) e 1
    rw [mul_one] at h
    rw [← h, removeChord_connSum (intervals_ne_circledAsterisk 1) circle_ne_circledAsterisk, h0,
      map_zero, LinearMap.zero_apply, smul_zero, zero_add,
      show removeChord (intervals_ne_circledAsterisk 1) 0 0
        (1 : TangleSpace ℂ (fun _ : Fin 1 => SiteKind.interval)) = 0
      from removeChord_of_empty _ 0 0,
      map_zero]
  refine mem_strutFreePart_of_wheelingOver 0 (atColour_mem_degreePart 0 _ _
    (component_mem e (knotSeries K))) ?_
  rw [← wheeledSymmetrization_atColour] at h1
  refine mem_span_legsOnVertices_of_removeChord_eq_zero fun a b => ?_
  obtain rfl : a = 0 := Subsingleton.elim _ _
  obtain rfl : b = 0 := Subsingleton.elim _ _
  set z := wheelingOver ℂ (colourKinds 1) [(0 : Colour 1)] (fun _ _ => Or.inl rfl)
    (atColour ℂ 0 (component _ e (knotSeries K)))
  have hz : z = (pbwEquiv 1).symm (wheeledSymmetrization ℂ 1
      (atColour ℂ 0 (component _ e (knotSeries K)))) := by
    rw [LinearEquiv.eq_symm_apply]
    rfl
  rw [hz, removeChord_pbwEquiv_symm, h1, map_zero]

/-- **`σ Z(K⁰)` has no strut.** -/
theorem atColour_symmetricKnotSeries_mem_strutFreePart (e : ℕ) :
    atColour ℂ (0 : Colour 1) (component _ e (symmetricKnotSeries K)) ∈ strutFreePart ℂ 1 := by
  rw [← wheelingMap_component_knotSeries, ← wheelingOver_singleton_atColour,
    wheelingOver_eq_sum _ _ (atColour_mem_degreePart 0 _ _ (component_mem e (knotSeries K)))]
  exact Submodule.sum_mem _ fun i _ => colouredDiffOp_mem_strutFreePart
    (prod_wheelsColour_mem_balancedSeries _ i) (atColour_knotSeries_mem_strutFreePart K e)

/-- **The series of the unknot is the wheels element.** -/
theorem symmetricKnotSeries_of_isUnknot (hK : K.IsUnknot) :
    symmetricKnotSeries K = wheelsElement ℂ := by
  rw [symmetricKnotSeries, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply,
    framedLinkIntegral_eq_finalFramedIntegral _ (hK.trans Invariance.unknot_isotopic_hump)
      Invariance.isMorse_hump]
  exact ofCompletedChordSpace_finalFramedIntegral_eq_wheels hump Invariance.isMorse_hump
    Invariance.unknot_isotopic_hump.symm

/-- **`Ž` of the unknot is the wheels element.** -/
theorem knotOpenIntegral_of_isUnknot (hK : K.IsUnknot) :
    knotOpenIntegral K = FullOpenSpace.wheels ℂ := by
  rw [← map_symmetricKnotSeries, symmetricKnotSeries_of_isUnknot K hK]
  exact FullOpenSpace.map_ofOpenAlgHom_wheelsElement ℂ

end Aarhus

end
