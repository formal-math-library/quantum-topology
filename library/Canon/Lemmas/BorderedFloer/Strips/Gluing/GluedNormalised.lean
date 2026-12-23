/-
Gluing with normalisations that do not see the ends, read at the pregluing.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.GluedUnique
import Canon.Lemmas.BorderedFloer.Strips.Gluing.NeckData

/-!
# Gluing at the pregluing

Where the normalisations of two levels do not see their ends they vanish on the pregluing too.
So for every long neck the pregluing plus the glued increment is a small common zero on which
both vanish, and every small matched pair has its weighted parts.

## Main results

* `BorderedFloer.Strips.Gluing.exists_glued_normalised`: **gluing at the pregluing**.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter Metric FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Gluing

open Linear

/-- A family that tends to zero keeps small vectors small. -/
theorem exists_norm_add_le {E : Type*} [SeminormedAddCommGroup E] {P : ℝ → E}
    (hP : Tendsto P atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ η : E, ‖η‖ ≤ δ / 2 → ‖P s + η‖ ≤ δ :=
  (eventually_atTop.1 (hP.eventually (closedBall_mem_nhds 0 (half_pos hδ)))).imp
    fun _ h s hs η hη =>
    (norm_add_le _ _).trans (by linarith [mem_closedBall_zero_iff.1 (h s hs)])

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : Type*} [Fintype γ]
  {P₀ : Type} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
  {U₀ : Set P₀} {ρ₀ R₀ : γ → ℝ}

variable {ι : Type*} [Fintype ι] {ch : γ ↪ ι} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] {r G : ι → ι → Transfer d} {a : ι → TR.LeadCoeff d Q}
  {b : ι → TR.ZeroCoeff d Q} {U : Set Q} {ρ R : ι → ℝ} {S S' : GluingSystem ι d}
  {z : Q × (ι → TR.StripSections d p)} {N : Q × S.sections p → S'.values p}
  {D : Q × S.sections p →L[ℝ] S'.values p}

variable {a₀ : γ → TR.LeadCoeff d P₀} {b₀ : γ → TR.ZeroCoeff d P₀}

variable {ι' : Type*} [Fintype ι'] {ch' : γ ↪ ι'}
  {Q' : Type} [NormedAddCommGroup Q'] [NormedSpace ℝ Q']
  [FiniteDimensional ℝ Q'] {r' G' : ι' → ι' → Transfer d} {a' : ι' → TR.LeadCoeff d Q'}
  {b' : ι' → TR.ZeroCoeff d Q'} {U' : Set Q'} {ρ' R' : ι' → ℝ} {T T' : GluingSystem ι' d}
  {z' : Q' × (ι' → TR.StripSections d p)} {N' : Q' × T.sections p → T'.values p}
  {D' : Q' × T.sections p →L[ℝ] T'.values p}
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  {l : Q × S.sections p →L[ℝ] F} {l' : Q' × T.sections p →L[ℝ] F'}

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1600000 in
/-- **Gluing at the pregluing.**  For all long necks the levels have a small common zero at the
pregluing plus a glued increment, with both normalisations zero on it, and its weighted parts are
those of every small matched pair. -/
theorem exists_glued_normalised (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (hU₀o : IsOpen U₀) (hU₀ : (0 : P₀) ∈ U₀)
    (h₀ : ∀ k, TR.IsSmoothStripCoeff U₀ (ρ₀ k) (R₀ k) (a₀ k) (b₀ k))
    (hstat : ∀ k, ∀ x ∈ strip, ∀ c, ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ k),
      a₀ k (GLUA.timeShift c x) (0, v) = a₀ k x (0, v) ∧
      b₀ k (GLUA.timeShift c x) (0, v) = b₀ k x (0, v))
    {r₀ : ℝ} (hU : IsOpen U) (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j))
    (hS : IsIsolatedCharts S.glue ch (Ici r₀)) (hS' : IsIsolatedCharts S'.glue ch (Ici r₀))
    (hr : IsIsolatedCharts r ch (Ici r₀)) (hG : IsIsolatedCharts G ch (Ici r₀))
    (hend : ∀ k, ∀ x ∈ strip, x.2 ∈ Ici r₀ → ∀ q ∈ U, ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ k),
      a (ch k) x (q, v) = a₀ k x (0, v) ∧ b (ch k) x (q, v) = b₀ k x (0, v))
    (hz : z ∈ gluedDomain r U ρ) (hc : (fun k => z.2 (ch k)) ∈ neckDomain U₀ ρ₀)
    (hN : ∀ x, (N x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap r G a b (z + (x.1, (x.2 : ι → TR.StripSections d p))))
    (hD : ∀ x, (D x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      fderiv ℝ (Strips.gluedMap r G a b) z (x.1, (x.2 : ι → TR.StripSections d p)))
    (h0 : N 0 = 0) (e : (Q × S.sections p) ≃L[ℝ] S'.values p × F) (he : ∀ x, e x = (D x, l x))
    (hl : ∀ f ∈ supportedIn (Ici r₀), ∀ w, l (((sectionEnd hp' hp hW hS.1).withParam Q).inn
      (neckMul γ hW f w)) = 0)
    (hU' : IsOpen U') (h' : ∀ j, TR.IsSmoothStripCoeff U' (ρ' j) (R' j) (a' j) (b' j))
    (hT : IsIsolatedCharts T.glue ch' (Iic (-r₀))) (hT' : IsIsolatedCharts T'.glue ch' (Iic (-r₀)))
    (hr' : IsIsolatedCharts r' ch' (Iic (-r₀))) (hG' : IsIsolatedCharts G' ch' (Iic (-r₀)))
    (hend' : ∀ k, ∀ x ∈ strip, x.2 ∈ Iic (-r₀) → ∀ q ∈ U', ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ k),
      a' (ch' k) x (q, v) = a₀ k x (0, v) ∧ b' (ch' k) x (q, v) = b₀ k x (0, v))
    (hz' : z' ∈ gluedDomain r' U' ρ') (hc' : (fun k => z'.2 (ch' k)) ∈ neckDomain U₀ ρ₀)
    (hN' : ∀ x, (N' x : ι' → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap r' G' a' b' (z' + (x.1, (x.2 : ι' → TR.StripSections d p))))
    (hD' : ∀ x, (D' x : ι' → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      fderiv ℝ (Strips.gluedMap r' G' a' b') z' (x.1, (x.2 : ι' → TR.StripSections d p)))
    (h0' : N' 0 = 0) (e' : (Q' × T.sections p) ≃L[ℝ] T'.values p × F')
    (he' : ∀ x, e' x = (D' x, l' x))
    (hl' : ∀ f ∈ supportedIn (Iic (-r₀)), ∀ w, l' (((sectionEnd hp' hp hW hT.1).withParam Q').inn
      (neckMul γ hW f w)) = 0) :
    let E₁ := (sectionEnd hp' hp hW hS.1).withParam Q
    let E₂ := (sectionEnd hp' hp hW hT.1).withParam Q'
    let F₁ := valueEnd (p := p) hp' hS'.1
    let F₂ := valueEnd (p := p) hp' hT'.1
    ∃ m > 0, ∀ δ > 0, ∃ s₀ : ℝ, ∀ s > s₀, ∀ (hs : 2 * r₀ ≤ s), 0 < s →
      let c₁ := piIsometry γ (hW.shiftEquiv s) fun k => z.2 (ch k)
      let c₂ := piIsometry γ (hW.shiftEquiv (-s)) fun k => z'.2 (ch' k)
      let e₁ := (isNeck_neckMul hW).leftEnd E₁ hs
      let e₂ := (isNeck_neckMul hW).rightEnd E₂ hs
      let f₁ := isNeck_neckValueMul.leftEnd F₁ hs
      let f₂ := isNeck_neckValueMul.rightEnd F₂ hs
      let P := pregluing (neckLeft s) (neckRight s) e₁ e₂ c₁ c₂
      ∃ η ∈ gluedSpace (neckWeight s) (neckLeft s) (neckRight s) e₁ e₂,
        ‖P + η‖ ≤ δ ∧ IsGluedZero (neckWeight s) f₁ f₂ N N' l l' P η ∧
        l (P.1 + η.1) = 0 ∧ l' (P.2 + η.2) = 0 ∧
        ∀ y : (Q × S.sections p) × (Q' × T.sections p),
          IsSmallIncrement ch r m y.1 → IsSmallIncrement ch' r' m y.2 →
          IsMatchedPair (neckWeight s) e₁ e₂ f₁ f₂ N N' l l' c₁ c₂ y →
          e₁.mul (neckWeight s) y.1 = e₁.mul (neckWeight s) (P.1 + η.1) ∧
            e₂.mul (1 - neckWeight s) y.2 = e₂.mul (1 - neckWeight s) (P.2 + η.2) := by
  intro E₁ E₂ F₁ F₂
  classical
  let Pf : ℝ → (Q × S.sections p) × (Q' × T.sections p) := fun s =>
    if hs : 2 * r₀ ≤ s then
      pregluing (neckLeft s) (neckRight s) ((isNeck_neckMul hW).leftEnd E₁ hs)
        ((isNeck_neckMul hW).rightEnd E₂ hs) (piIsometry γ (hW.shiftEquiv s) fun k => z.2 (ch k))
        (piIsometry γ (hW.shiftEquiv (-s)) fun k => z'.2 (ch' k))
    else 0
  have hPf : ∀ s (hs : 2 * r₀ ≤ s), Pf s = pregluing (neckLeft s) (neckRight s)
      ((isNeck_neckMul hW).leftEnd E₁ hs) ((isNeck_neckMul hW).rightEnd E₂ hs)
      (piIsometry γ (hW.shiftEquiv s) fun k => z.2 (ch k))
      (piIsometry γ (hW.shiftEquiv (-s)) fun k => z'.2 (ch' k)) := fun s hs => dif_pos hs
  have hlim : Tendsto Pf atTop (𝓝 0) := tendsto_pregluing hW hp' E₁ E₂
    (fun k => z.2 (ch k)) (fun k => z'.2 (ch' k)) hPf
  refine (exists_matched_eq_glued hp hp' hW hU₀o hU₀ h₀ hstat hU h hS hS' hr hG hend hz hc hN hD
    h0 e he hl hU' h' hT hT' hr' hG' hend' hz' hc' hN' hD' h0' e' he' hl' hPf).imp fun m hm =>
      ⟨hm.1, fun δ hδ => ?_⟩
  refine (hm.2 (δ / 2) (half_pos hδ)).elim fun s₁ hs₁ => ?_
  refine (exists_norm_add_le hlim hδ).elim fun s₂ hs₂ => ?_
  refine ⟨max s₁ s₂, fun s hgt hs hpos => ?_⟩
  intro c₁ c₂ e₁ e₂ f₁ f₂ P
  have hP : Pf s = P := hPf s hs
  have hPl := map_pregluing_eq_zero (isNeck_neckMul hW) E₁ E₂ hs hpos hl hl'
    (fun k => z.2 (ch k)) (fun k => z'.2 (ch' k))
  refine (hs₁ s ((le_max_left _ _).trans_lt hgt) hs hpos).imp fun η hη => ?_
  refine ⟨hη.1, ?_, hP ▸ hη.2.2.1, ?_, ?_, fun y hy hy' hpair => hP ▸ hη.2.2.2 y hy hy' hpair⟩
  · exact hP ▸ hs₂ s ((le_max_right _ _).trans_lt hgt).le η hη.2.1
  · rw [map_add, hη.2.2.1.2.2.1, add_zero]
    exact hPl.1
  · rw [map_add, hη.2.2.1.2.2.2, add_zero]
    exact hPl.2

end BorderedFloer.Strips.Gluing
