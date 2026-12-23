/-
Representatives in a crossed section as images whose operators split.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedOrientation

/-!
# Products of representatives in a crossed section

A representative in a crossed section of a manifold is one in the manifold.  Its operator there is
the sum of the operator in the section and an invertible one that does not depend on the time.  So
the framings of the first, with no section added, are framings of the sum.

## Main results

* `Supplements.ContactIndependence.isSplitOff_crossedRep`: the operator splits.
* `Supplements.ContactIndependence.isFraming_extendBorder_crossedRep`: the framings.
* `Supplements.ContactIndependence.isImageRep_crossedRep`: over an open subset of a manifold it is
  the image under a map of the manifold.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SingularInstanton SeidelSmith
open FarFloer.ContactIndependence FarFloer.Signs FarFloer.Sutured
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.ContactIndependence

variable {d n m : ℕ} {e : FibreSplitting d n m} {κ : Fin d ↪ Fin m}
  (hl : ∀ v, extendCoord κ v = e.inl v) (hp : ∀ w, restrictCoord κ w = e.fst w)

include hl hp in
/-- Extension by zero of borders is the lift to the whole fibre. -/
theorem extendBorder_eq (b : StripBorder d) : extendBorder κ b = liftBorder e b := by
  obtain ⟨k, l, ψ, Q, A⟩ := b
  have h1 : ∀ ξ : ℝ × ℝ → Fin d → ℂ, extendCoord κ ∘ ξ = inclSection e ξ := fun ξ =>
    funext fun p => hl (ξ p)
  have h2 : ∀ ξ : ℝ × ℝ → Fin m → ℂ, restrictCoord κ ∘ ξ = projSection e ξ := fun ξ =>
    funext fun p => hp (ξ p)
  show (⟨k, l, fun j => extendCoord κ ∘ ψ j, fun ξ => Q (restrictCoord κ ∘ ξ), A⟩ :
    StripBorder m) = _
  simp only [h1, h2]
  rfl

section Section

variable {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {c : Fin n → ℝ} {j : C(Z, X)}
  {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}
  (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ)
include h hl hp

/-- **The operator in the manifold splits**: it is that in the section and, on the other
coordinates, one that does not depend on the time. -/
theorem isSplitOff_crossedRep (r : StripRep d Z) :
    IsSplitOff κ (r.operator J') ((crossedRep e c j N r).operator J) := by
  have hinc : ∀ ξ : ℝ × ℝ → Fin d → ℂ, extendCoord κ ∘ ξ = inclSection e ξ := fun ξ =>
    funext fun p => hl (ξ p)
  have hproj : ∀ ξ : ℝ × ℝ → Fin m → ℂ, restrictCoord κ ∘ ξ = fun p => e.fst (ξ p) := fun ξ =>
    funext fun p => hp (ξ p)
  refine ⟨fun ξ hξ => ?_, fun ξ hξ => ?_, fun ξ hξ h0 t => ?_⟩
  · rw [hinc, hinc, operator_eq_fieldOperator, operator_eq_fieldOperator]
    exact fieldOperator_comp e.inl (fun p hp z => by rw [h.lead_crossedRep r hp, blockMap_inl])
      (fun p _ z => (blockMap_inl _ _ _ z).symm) hξ.1.2.1
  · rw [hproj, hproj]
    exact h.fst_operator_crossedRep r hξ.1.2.1
  have hξc := (stripShift_mem_stripSections t hξ).1.2.1
  have hz : ∀ η : ℝ × ℝ → Fin d → ℂ, η = 0 → r.operator J' η = 0 := fun η hη => by
    rw [hη]
    exact (isLinearMap_operator r J').map_zero
  have h1 : ∀ q, e.fst (ξ q) = 0 := fun q => by
    rw [← hp]
    exact congrFun h0 q
  have e1 := (h.fst_operator_crossedRep r hξ.1.2.1).trans (hz _ (funext h1))
  have e1' := (h.fst_operator_crossedRep r hξc).trans (hz _ (funext fun q => h1 _))
  have e2 := h.snd_operator_crossedRep r hξ.1.2.1
  have e2' := h.snd_operator_crossedRep r hξc
  have hext : ∀ v w : Fin m → ℂ, e.fst v = e.fst w → e.snd v = e.snd w → v = w := fun v w h h' => by
    rw [← e.inl_add_inr v, ← e.inl_add_inr w, h, h']
  exact funext fun q => hext _ _ ((congrFun e1' q).trans (congrFun e1 (q.1, q.2 - t)).symm)
    ((congrFun e2' q).trans ((congrFun (fieldOperator_stripShift (fun _ => Gauge.mulI n)
      (fun _ => diagI c) t fun q => e.snd (ξ q)) q).trans
        (congrFun e2 (q.1, q.2 - t)).symm))

/-- **Framings in the section are framings in the manifold.** -/
theorem isFraming_extendBorder_crossedRep {r : StripRep d Z} {b : StripBorder d}
    (hb : b.IsFraming (r.operator J') (stripSections d) (stripTargets d) (stripForms d)) :
    (extendBorder κ b).IsFraming ((crossedRep e c j N r).operator J) (stripSections m)
      (stripTargets m) (stripForms m) := by
  rw [extendBorder_eq hl hp]
  exact h.isFraming_liftBorder hb

end Section

include hl in
omit hp in
/-- **The image under a map**: a section that is an open subset of a manifold, embedded by the
restriction of a map of the manifold. -/
theorem isImageRep_crossedRep {M X : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X] {W : TopologicalSpace.Opens M} {Φ : M → X}
    (hΦ : ∀ z ∈ W, MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) Φ z) {U : Set M}
    (hU : (W : Set M) ⊆ U) (c : Fin n → ℝ) (N : W → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ))
    (r : StripRep d W) :
    IsImageRep U Φ κ (inclRep r) (crossedRep e c (fun z : W => Φ z) N r) := by
  refine fun p _ => ⟨hU (r.map p).2, rfl, fun v => ?_⟩
  have h1 := mfderiv_comp (r.map p) (hΦ _ (r.map p).2)
    ((contMDiff_subtype_val (n := ∞) (r.map p)).mdifferentiableAt (by simp))
  rw [mfderiv_opens_val] at h1
  rw [hl]
  refine (congrArg (crossedFrame e (fun z : W => Φ z) N (r.map p))
    (blockMap_inl e (r.frame p) (TR.endRotation c p.1) v)).trans ?_
  let D : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) (fun z : W => Φ z) (r.map p)
  show D (e.fst (e.inl (r.frame p v))) + N (r.map p) (e.snd (e.inl (r.frame p v))) = _
  rw [e.fst_inl, e.snd_inl, map_zero, add_zero]
  exact DFunLike.congr_fun h1 (r.frame p v)

end Supplements.ContactIndependence

end
