/-
The single arc lemma for the straight end pieces of the strands of a braid box.
-/
import Canon.Lemmas.Braid.ShortCircuitArc.Arch
import Canon.Lemmas.Braid.StrandTraversal
import Canon.Lemmas.Knot.OneBridge.Family
import Canon.Lemmas.Knot.BridgeArc.Bridge

/-!
# The single arc lemma for straight ends of strands

A closing arc of a knot that runs up a straight end piece of a strand, outside the box in the
plane of the picture, and down another straight end piece is replaced by the canonical bridge
`Braid.ShortCircuitArc.arch` between the two end pieces, by an isotopy of the knot that does not
move the rest of it.

## Main statements

* `Braid.ShortCircuitArc.exists_isotopic_arch`: the single arc lemma in canonical form.
-/

open Set
open scoped Manifold ContDiff

namespace Braid

namespace ShortCircuitArc

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The depth of the point of a knot below the top or above the bottom of the box is a smooth
function of the parameter. -/
theorem contDiff_endDepth
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (top : Bool) : ContDiff ℝ ∞ fun τ => endDepth top (K 0 τ) := by
  cases top
  · exact Knot.OneBridge.contDiff_coord K 2
  · exact contDiff_const.sub (Knot.OneBridge.contDiff_coord K 2)

/-- Where the depth of a knot has non-zero derivative, so has its height. -/
theorem deriv_height_ne_zero_of_deriv_endDepth_ne_zero {top : Bool} {τ : ℝ}
    (h : deriv (fun τ => endDepth top (K 0 τ)) τ ≠ 0) : deriv (fun τ => K 0 τ 2) τ ≠ 0 := by
  cases top
  · exact h
  · intro h0
    apply h
    have hd : HasDerivAt (fun τ => K 0 τ 2) 0 τ := by
      rw [← h0]
      exact ((Knot.OneBridge.contDiff_coord K 2).differentiable
        (by simp)).differentiableAt.hasDerivAt
    have := (hd.const_sub 1).deriv
    simpa [endDepth] using this

/-- **Single arc lemma, canonical form.** The arc `[s, t]` of the knot runs up the straight end
piece `(kP, topP)` from the depth `δ` to the face of the box (`[s, β]`), outside in the plane of
vanishing second coordinate (`[β, α]`), and down the straight end piece `(kQ, topQ)` to the depth
`δ` (`[α, t]`). The rest of the knot does not meet the projection of the arc and lies below the
level `c`. Then the knot is isotopic to one that is unchanged off the arc and whose arc is the
canonical bridge. -/
theorem exists_isotopic_arch
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {s β α t δ c kP kQ : ℝ} {topP topQ : Bool} (hδ : 0 < δ) (hc : 0 < c)
    (hsβ : s < β) (hβα : β < α) (hαt : α < t) (hts : t < s + 2 * Real.pi)
    (hP : ∀ τ ∈ Icc s β, K 0 τ = endPoint kP topP (endDepth topP (K 0 τ)))
    (hPs : endDepth topP (K 0 s) = δ) (hPβ : endDepth topP (K 0 β) = 0)
    (hPd : ∀ τ ∈ Icc s β, deriv (fun τ => endDepth topP (K 0 τ)) τ < 0)
    (hQ : ∀ τ ∈ Icc α t, K 0 τ = endPoint kQ topQ (endDepth topQ (K 0 τ)))
    (hQα : endDepth topQ (K 0 α) = 0) (hQt : endDepth topQ (K 0 t) = δ)
    (hQd : ∀ τ ∈ Icc α t, 0 < deriv (fun τ => endDepth topQ (K 0 τ)) τ)
    (hplane : ∀ τ ∈ Icc s t, K 0 τ 1 = 0)
    (hrest : ∀ p ∈ K.carrier, p ∉ K 0 '' Icc s t →
      (∀ τ ∈ Icc s t, ¬(p 0 = K 0 τ 0 ∧ p 2 = K 0 τ 2)) ∧ p 1 < c) :
    ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ (∀ τ ∈ Icc t (s + 2 * Real.pi), K' 0 τ = K 0 τ) ∧
        K' 0 '' Icc s t = arch δ c kP topP kQ topQ := by
  have hπ := Real.pi_pos
  have hcP : ContinuousOn (fun τ => endDepth topP (K 0 τ)) (Icc s β) :=
    (contDiff_endDepth K topP).continuous.continuousOn
  have hcQ : ContinuousOn (fun τ => endDepth topQ (K 0 τ)) (Icc α t) :=
    (contDiff_endDepth K topQ).continuous.continuousOn
  -- the two collar parameters
  obtain ⟨s₁, hs₁, hs₁d⟩ := intermediate_value_Icc' hsβ.le hcP
    (show δ / 2 ∈ Icc (endDepth topP (K 0 β)) (endDepth topP (K 0 s)) by
      rw [hPβ, hPs]; constructor <;> linarith)
  obtain ⟨t₁, ht₁, ht₁d⟩ := intermediate_value_Icc hαt.le hcQ
    (show δ / 2 ∈ Icc (endDepth topQ (K 0 α)) (endDepth topQ (K 0 t)) by
      rw [hQα, hQt]; constructor <;> linarith)
  simp only at hs₁d ht₁d
  have hss₁ : s < s₁ := lt_of_le_of_ne hs₁.1 fun e => by
    rw [← e, hPs] at hs₁d
    linarith
  have ht₁t : t₁ < t := lt_of_le_of_ne ht₁.2 fun e => by
    rw [e, hQt] at ht₁d
    linarith
  -- the arc is planar, so its projection is injective
  have hinj : ∀ σ ∈ Icc s t, ∀ σ' ∈ Icc s t, K 0 σ 0 = K 0 σ' 0 → K 0 σ 2 = K 0 σ' 2 →
      σ = σ' := by
    intro σ hσ σ' hσ' h0 h2
    refine Traversal.eq_of_apply_eq (K := K) ?_ ?_
    · ext i
      fin_cases i
      · exact h0
      · show K 0 σ 1 = K 0 σ' 1
        rw [hplane σ hσ, hplane σ' hσ']
      · exact h2
    · rw [abs_lt]
      constructor <;> linarith [hσ.1, hσ.2, hσ'.1, hσ'.2]
  -- and regular
  have hreg : ∀ σ ∈ Icc s t, deriv (fun τ => K 0 τ 0) σ = 0 →
      deriv (fun τ => K 0 τ 2) σ ≠ 0 := by
    intro σ hσ h0
    rcases le_or_gt σ β with hβ | hβ
    · exact deriv_height_ne_zero_of_deriv_endDepth_ne_zero (hPd σ ⟨hσ.1, hβ⟩).ne
    · rcases le_or_gt α σ with hα | hα
      · exact deriv_height_ne_zero_of_deriv_endDepth_ne_zero (hQd σ ⟨hα, hσ.2⟩).ne'
      · have h1 : deriv (fun τ => K 0 τ 1) σ = 0 := by
          have hev : (fun τ => K 0 τ 1) =ᶠ[nhds σ] fun _ => (0 : ℝ) := by
            filter_upwards [Icc_mem_nhds (show s < σ by linarith) (show σ < t by linarith)]
              with τ hτ using hplane τ hτ
          rw [hev.deriv_eq, deriv_const]
        exact Knot.OneBridge.deriv_coord_ne_zero K σ h0 h1
  -- a parameter off the arc gives a point off the arc
  have hoff : ∀ τ ∈ Ioo t (s + 2 * Real.pi), K 0 τ ∉ K 0 '' Icc s t := by
    rintro τ hτ ⟨σ, hσ, hστ⟩
    have := Traversal.eq_of_apply_eq (K := K) hστ (by
      rw [abs_lt]
      constructor <;> linarith [hσ.1, hσ.2, hτ.1, hτ.2])
    linarith [hσ.2, hτ.1]
  have hmem : ∀ τ, K 0 τ ∈ K.carrier := fun τ => mem_iUnion.2 ⟨0, τ, rfl⟩
  have hrest' : ∀ σ ∈ Icc s t, ∀ τ ∈ Ioo t (s + 2 * Real.pi), K 0 σ 0 = K 0 τ 0 →
      K 0 σ 2 ≠ K 0 τ 2 := fun σ hσ τ hτ h0 h2 =>
    (hrest _ (hmem τ) (hoff τ hτ)).1 σ hσ ⟨h0.symm, h2.symm⟩
  -- the whole knot lies below the level `c`
  have hlevel : ∀ τ, K 0 τ 1 < c := by
    intro τ
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos τ s
    have hper : K 0 (τ + m • (2 * Real.pi)) = K 0 τ := by
      rw [zsmul_eq_mul]
      exact ((K.periodic 0).int_mul m) τ
    rw [← hper]
    rcases le_or_gt (τ + m • (2 * Real.pi)) t with h | h
    · rw [hplane _ ⟨hm.1, h⟩]
      exact hc
    · exact (hrest _ (hmem _) (hoff _ ⟨h, hm.2⟩)).2
  have hy₁ : K 0 s₁ 1 = 0 := hplane s₁ ⟨hs₁.1, by linarith [hs₁.2]⟩
  have hy₂ : K 0 t₁ 1 = 0 := hplane t₁ ⟨by linarith [ht₁.1], ht₁.2⟩
  -- the clocks of the two end pieces
  have hf₁ : ContDiff ℝ ∞ fun τ => -endDepth topP (K 0 τ) := (contDiff_endDepth K topP).neg
  have hf₁d : ∀ σ ∈ Icc s s₁, 0 < deriv (fun τ => -endDepth topP (K 0 τ)) σ := by
    intro σ hσ
    have h := hPd σ ⟨hσ.1, hσ.2.trans hs₁.2⟩
    have e : deriv (fun τ => -endDepth topP (K 0 τ)) σ =
        -deriv (fun τ => endDepth topP (K 0 τ)) σ := deriv.neg
    rw [e]
    linarith
  obtain ⟨K', hiso, hout, himg⟩ := Knot.BridgeArc.exists_isotopic_bridge K (c := c) (L := c)
    hss₁ (by linarith [hs₁.2, ht₁.1]) ht₁t hts hinj hreg hrest' hlevel
    (by rw [hy₁, zero_add]) (by rw [hy₂, zero_add]) hf₁ (contDiff_endDepth K topQ) hf₁d
    (fun σ hσ => hQd σ ⟨ht₁.1.trans hσ.1, hσ.2⟩)
    (γ₁ := fun x => endPoint kP topP (-x)) (γ₂ := endPoint kQ topQ)
    (fun σ hσ => by
      simp only [neg_neg]
      exact hP σ ⟨hσ.1, hσ.2.trans hs₁.2⟩)
    (fun σ hσ => hQ σ ⟨ht₁.1.trans hσ.1, hσ.2⟩)
  refine ⟨K', hiso, hout, ?_⟩
  rw [himg]
  simp only [hPs, hs₁d, ht₁d, hQt]
  rfl

end ShortCircuitArc

end Braid
