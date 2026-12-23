/-
Products of representatives with the crossing of the imaginary and the real vectors.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedOrientation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.FactorSections

/-!
# Products with a crossing

The imaginary and the real vectors of `ℂ^n` cross in the origin.  So every representative of a class
of discs has a product with the constant strip there.  The operator of the product is the sum of
that of the representative and an invertible one, and the framings of the first, with no section
added, are framings of the sum.

## Main results

* `FarFloer.ContactIndependence.exists_productRep`: the product.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SingularInstanton SeidelSmith
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.ContactIndependence

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {Tα Tβ : Set M} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- Extension by zero is the inclusion of the first factor. -/
theorem extendCoord_castAdd (n : ℕ) (v : Fin d → ℂ) :
    extendCoord (Fin.castAddEmb n) v = (joinSplitting d n).inl v := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · exact ((Fin.castAddEmb n).injective.extend_apply v 0 i).trans
      (joinEquiv_castAdd (v, (0 : Fin n → ℂ)) i).symm
  · refine (Function.extend_apply' v (0 : Fin (d + n) → ℂ) _ ?_).trans
      (joinEquiv_natAdd (v, (0 : Fin n → ℂ)) i).symm
    rintro ⟨j, hj⟩
    have h := congrArg Fin.val hj
    simp at h
    omega

/-- The coordinates of the first factor. -/
theorem restrictCoord_castAdd (n : ℕ) (w : Fin (d + n) → ℂ) :
    restrictCoord (Fin.castAddEmb n) w = (joinSplitting d n).fst w := by
  funext i
  have h := joinEquiv_castAdd ((joinEquiv d n).symm w) i
  rw [(joinEquiv d n).apply_symm_apply] at h
  exact h

/-- **The product with the crossing.**  Every representative has one, and its framings are framings
of the product. -/
theorem exists_productRep {x y : M} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d M}
    (hr : r.IsOver φ) (n : ℕ) :
    ∃ (φ' : WhitneyClass (Tα ×ˢ imaginaryVectors n) (Tβ ×ˢ realVectors n) (x, (0 : Fin n → ℂ))
        (y, (0 : Fin n → ℂ))) (r' : StripRep (d + n) (M × (Fin n → ℂ))),
      r'.IsOver φ' ∧ IsImageRep univ (fun m => (m, (0 : Fin n → ℂ))) (Fin.castAddEmb n) r r' ∧
      IsSplitOff (Fin.castAddEmb n) (r.operator J) (r'.operator (flatProduct n J)) ∧
      ∀ b : StripBorder d,
        b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
        (extendBorder (Fin.castAddEmb n) b).IsFraming (r'.operator (flatProduct n J))
          (stripSections (d + n)) (stripTargets (d + n)) (stripForms (d + n)) := by
  have h := isCrossedSection_prod (J := J) (Tα := Tα) (Tβ := Tβ) n
  have hinc : ∀ ξ : ℝ × ℝ → Fin d → ℂ, extendCoord (Fin.castAddEmb n) ∘ ξ =
      FarFloer.Signs.inclSection (joinSplitting d n) ξ := fun ξ =>
    funext fun p => extendCoord_castAdd n (ξ p)
  have hproj : ∀ ξ : ℝ × ℝ → Fin (d + n) → ℂ, restrictCoord (Fin.castAddEmb n) ∘ ξ =
      fun p => (joinSplitting d n).fst (ξ p) := fun ξ =>
    funext fun p => restrictCoord_castAdd n (ξ p)
  refine ⟨_, _, h.isOver_crossedRep hr, fun p _ => ⟨trivial, rfl, fun v => ?_⟩,
    ⟨fun ξ hξ => ?_, fun ξ hξ => ?_, fun ξ hξ h0 c => ?_⟩, fun b hb => ?_⟩
  · rw [extendCoord_castAdd]
    refine (congrArg (crossedFrame (joinSplitting d n) (fibreInclusion (0 : Fin n → ℂ))
      (fun _ => (joinSplitting d n).inr) (r.map p))
      (FarFloer.Signs.blockMap_inl (joinSplitting d n) _ _ v)).trans ?_
    let A : (Fin d → ℂ) →L[ℝ] (Fin (d + n) → ℂ) :=
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + n) → ℂ) (fibreInclusion (0 : Fin n → ℂ)) (r.map p)
    show A ((joinSplitting d n).fst ((joinSplitting d n).inl (r.frame p v))) +
      (joinSplitting d n).inr ((joinSplitting d n).snd ((joinSplitting d n).inl (r.frame p v))) =
        A (r.frame p v)
    rw [FarFloer.Signs.FibreSplitting.fst_inl, FarFloer.Signs.FibreSplitting.snd_inl, map_zero,
      add_zero]
  · rw [hinc, hinc]
    rw [operator_eq_fieldOperator, operator_eq_fieldOperator]
    exact FarFloer.Signs.fieldOperator_comp (joinSplitting d n).inl
      (fun p hp z => by rw [h.lead_crossedRep r hp, FarFloer.Signs.blockMap_inl])
      (fun p _ z => (FarFloer.Signs.blockMap_inl _ _ _ z).symm) hξ.1.2.1
  · rw [hproj, hproj]
    exact h.fst_operator_crossedRep r hξ.1.2.1
  · have hξc := (stripShift_mem_stripSections c hξ).1.2.1
    have hz : ∀ η : ℝ × ℝ → Fin d → ℂ, η = 0 → r.operator J η = 0 := fun η hη => by
      rw [hη]
      exact (isLinearMap_operator r J).map_zero
    have h1 : ∀ q, (joinSplitting d n).fst (ξ q) = 0 := fun q => by
      rw [← restrictCoord_castAdd]
      exact congrFun h0 q
    have e1 := h.fst_operator_crossedRep r hξ.1.2.1
    have e1' := h.fst_operator_crossedRep r hξc
    have e2 := h.snd_operator_crossedRep r hξ.1.2.1
    have e2' := h.snd_operator_crossedRep r hξc
    replace e1 := e1.trans (hz _ (funext h1))
    replace e1' := e1'.trans (hz _ (funext fun q => h1 _))
    have hext : ∀ v w : Fin (d + n) → ℂ, (joinSplitting d n).fst v = (joinSplitting d n).fst w →
        (joinSplitting d n).snd v = (joinSplitting d n).snd w → v = w := fun v w h h' => by
      rw [← (joinSplitting d n).inl_add_inr v, ← (joinSplitting d n).inl_add_inr w, h, h']
    exact funext fun q => hext _ _ ((congrFun e1' q).trans (congrFun e1 (q.1, q.2 - c)).symm)
      ((congrFun e2' q).trans ((congrFun (fieldOperator_stripShift (fun _ => Gauge.mulI n)
        (fun _ => diagI fun _ => -(Real.pi / 2)) c fun q => (joinSplitting d n).snd (ξ q)) q).trans
          (congrFun e2 (q.1, q.2 - c)).symm))
  · have h1 := h.isFraming_liftBorder hb
    have h2 : extendBorder (Fin.castAddEmb n) b =
        FarFloer.Signs.liftBorder (joinSplitting d n) b := by
      obtain ⟨m, k, ψ, Q, A⟩ := b
      show (⟨m, k, fun j => extendCoord (Fin.castAddEmb n) ∘ ψ j,
        fun ξ => Q (restrictCoord (Fin.castAddEmb n) ∘ ξ), A⟩ : StripBorder (d + n)) = _
      simp only [hinc, hproj]
      rfl
    rw [h2]
    exact h1

end FarFloer.ContactIndependence

end
