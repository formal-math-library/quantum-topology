import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicA.Chart
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reduction
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.SpanA.Peel

/-!
# The inputs of the reduction from stable charts and peeling

Atomicity on the `X`-space follows from a chart that is stable for finitely many pairs, and
spanning on the `A`-space from extreme monomials and common stable charts.

## Main statements

* `hasAtomX_of_stable`, `hasSpanA_of_peelable`.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- Atomicity on the `X`-space from stable charts. -/
theorem hasAtomX_of_stable
    (h : ∀ (S : Finset (ATropicalPoint Γ)) (b : ATropicalPoint Γ), b ∈ S →
      ∃ w : List E, ∀ a ∈ S, IsStablePair w b a) : HasAtomX Γ := by
  classical
  intro S b hb
  obtain ⟨w, hw⟩ := h S b hb
  refine ⟨w, tropAChart Γ b.coord w, fun P hP => ?_, fun a ha hab P hP => ?_⟩
  · rw [coeff_chart_canonicalA (hw b hb) hP, if_pos rfl]
  · rw [coeff_chart_canonicalA (hw a ha) hP, if_neg (Ne.symm hab)]

/-- Spanning on the `A`-space from extreme monomials and common stable charts. -/
theorem hasSpanA_of_peelable (hST : SpanA.HasCommonStableCharts Γ) {D : Γ.Hole → ℤ}
    (hD : ∀ p, 0 ≤ D p)
    (hEX : ∀ f ∈ goodLaurent (aAtlas Γ), IsHomogeneous Γ D f → f ≠ 0 → SpanA.IsPeelable Γ f) :
    HasSpanA Γ D := by
  classical
  intro g hg hgD
  obtain ⟨N, hN, hmem⟩ := SpanA.exists_zsmul_mem_span hST hD hEX hg hgD.homogeneous
  obtain ⟨c, hcs, hc⟩ := Finsupp.mem_span_image_iff_linearCombination ℤ |>.1 hmem
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n := ⟨N.toNat, by omega⟩
  refine ⟨n, by omega, c.mapDomain fun l => l.coord, fun x hx => ?_, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
    exact (coordHoleSum_coord Γ l).trans ((Finsupp.mem_supported ℤ c).1 hcs hl)
  · rw [Finsupp.linearCombination_mapDomain, show (plainCurve Γ ∘ fun l : XTropicalPoint Γ =>
        l.coord) = fun l => l.curveValue coord from funext fun l => by
      simp only [Function.comp_apply, plainCurve, IXFlip.ofCoord_coord], hc, zsmul_eq_mul,
      Int.cast_natCast]

end ConjectureProofs.FGDuality
