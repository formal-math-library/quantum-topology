import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicX.Base
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicX.Bottom
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reduction
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.SpanA.Peel
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableInputs
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Straighten

/-!
# Atomicity on the `A`-space

In a finite set of points of one non-negative degree each is picked out by a coefficient of the
plain functions in some chart: flips make its arcs edges, further flips away from these edges
make its closed curves stable for the set, and there the exponent of the point lowered by the
shear of the closed curves has the coefficient one in its function and zero in the others. The
stable charts are a hypothesis.

## Main results

* `hasAtomA_of_stableCharts`: atomicity.
-/

namespace ConjectureProofs.FGDuality.AtomicX

open FockGoncharov FockGoncharov.TrivalentRibbonGraph IXStates

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

omit [Fintype E] in
/-- The coordinates in a chart of the `X`-space determine those in the first chart. -/
theorem tropXChart_injective (w : List E) : Function.Injective fun x => tropXChart Γ x w := by
  induction w generalizing Γ with
  | nil => exact fun _ _ h => h
  | cons k w ih =>
    intro x y h
    have h1 : tropXFlip Γ k x = tropXFlip Γ k y := ih h
    rw [← tropXFlip_tropXFlip Γ k x, h1, tropXFlip_tropXFlip]

/-- **Atomicity on the `A`-space** from stable charts reached without flips off the curves. -/
theorem hasAtomA_of_stableCharts
    (hst : ∀ Δ : TrivalentRibbonGraph E, HasStableCharts Δ) {D : Γ.Hole → ℤ}
    (hD : ∀ p, 0 ≤ D p) : HasAtomA Γ D := by
  classical
  intro S hS b hb
  have hdeg : ∀ x ∈ S, ∀ p, 0 ≤ (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum p :=
    fun x hx p => (hD p).trans (congrFun (hS x hx) p).ge
  obtain ⟨w₁, hw₁⟩ := Straighten.exists_straight Γ b (hdeg b hb)
  set l₁ : XTropicalPoint (flips Γ w₁) := XTropicalPoint.ofCoord (tropXChart Γ b w₁)
  set P := classPieces l₁ (closedReps l₁)
  obtain ⟨u, hu⟩ := isSplit_of_straight l₁
    (SpanA.holeSum_tropXChart_nonneg Γ (hdeg b hb) w₁) hw₁ (P := P) fun p =>
      ⟨isClosedPiece_of_mem_classPieces subset_rfl, mem_classPieces_closedReps⟩
  obtain ⟨w₂, hsupp, hstable⟩ :=
    hst _ _ hu.corners (S.image fun x => tropXChart Γ x w₁)
  have hu' := hu.chart w₂ fun k hk => (hu.disjoint k).resolve_right (hsupp k hk)
  rw [← flips_append, show tropXChart (flips Γ w₁) l₁.coord w₂ = tropXChart Γ b (w₁ ++ w₂) from
    (tropXChart_append Γ b w₁ w₂).symm] at hu'
  set i := tropAChart (flips Γ w₁) (fun e => (countAlong P (e, false) : ℤ)) w₂
  set lb : XTropicalPoint (flips Γ (w₁ ++ w₂)) :=
    XTropicalPoint.ofCoord (tropXChart Γ b (w₁ ++ w₂))
  have hu'' : IsSplit (flips Γ (w₁ ++ w₂)) lb.coord i u := hu'
  have key : ∀ a ∈ S, ∀ Q : LPoly E, evalLP (aAtlas Γ (w₁ ++ w₂)) Q = plainCurve Γ a →
      Q.coeff (lb.coord - shear (flips Γ (w₁ ++ w₂)) i) = if a = b then 1 else 0 := by
    intro a ha Q hQ
    have hQ' : Q = ixPoly (XTropicalPoint.ofCoord (tropXChart Γ a (w₁ ++ w₂)) :
        XTropicalPoint (flips Γ (w₁ ++ w₂))) :=
      evalLP_injective (algebraicIndependent_aAtlas Γ _)
        (hQ.trans (SpanA.evalLP_ixPoly_chart Γ (hdeg a ha) _).symm)
    have hLRN : LeftRightNonneg (flips Γ (w₁ ++ w₂)) (shear (flips Γ (w₁ ++ w₂)) i)
        (tropXChart Γ a (w₁ ++ w₂)) := by
      have h1 := hstable _ (Finset.mem_image_of_mem _ ha)
      rwa [← flips_append, ← tropXChart_append Γ a w₁ w₂] at h1
    rw [hQ', hu''.coeff_bottom (l' := XTropicalPoint.ofCoord (tropXChart Γ a (w₁ ++ w₂))) hLRN]
    exact if_congr (tropXChart_injective (Γ := Γ) (w₁ ++ w₂)).eq_iff rfl rfl
  refine ⟨w₁ ++ w₂, lb.coord - shear (flips Γ (w₁ ++ w₂)) i, fun Q hQ => ?_,
    fun a ha hab Q hQ => ?_⟩
  · rw [key b hb Q hQ, if_pos rfl]
  · rw [key a ha Q hQ, if_neg hab]

end ConjectureProofs.FGDuality.AtomicX
