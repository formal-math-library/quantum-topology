import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Stable.Part

/-!
# The components of a chart with tied weights

A component is two tied parts at the two ends of its root edge, or a tied part and a loop at an
original hole whose degree is at most that of the outer face, or two loops at original holes. In
each case the segments of the leaves in it have no positive weight.

## Main definitions

* `Stable.Component`: a component with tied weights.

## Main results

* `Stable.rightLeftNonpos_of_components`: a graph covered by such components satisfies the
  segment criterion.
-/

namespace ConjectureProofs.FGDuality.Stable

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E} {m W : E → ℤ}
  {K R N : ℤ}

/-- A component with tied weights and the set `S` of its oriented edges. The outer face has a
degree that is not negative. -/
inductive Component (Γ : TrivalentRibbonGraph E) (m W : E → ℤ) (K R N : ℤ) :
    Set (E × Bool) → Prop
  | parts {d : E × Bool} {β β' σ σ' : ℤ} {S S' : Set (E × Bool)}
      (c : Part Γ m W K R N d β σ S) (c' : Part Γ m W K R N (otherEnd d) β' σ' S')
      (hD : 0 ≤ 2 * m d.1 + β + β') (hK : 2 * R ≤ K) (hW : W d.1 = -2 * σ - 2 * σ') :
      Component Γ m W K R N (S ∪ S' ∪ {d, otherEnd d})
  | hole {d y : E × Bool} {β σ : ℤ} {S : Set (E × Bool)}
      (c : Part Γ m W K R N d β σ S) (h₁ : Γ.rot d = y) (h₂ : Γ.rot y = otherEnd y)
      (h₃ : Γ.rot (otherEnd y) = d) (hm : 0 ≤ m y.1) (hD : 0 ≤ 2 * m d.1 + β) (hK : R ≤ K)
      (hW : W d.1 = -2 * σ) (hℓ : W y.1 = 0) :
      Component Γ m W K R N (S ∪ {y, otherEnd y} ∪ {d, otherEnd d})
  | pants {d y y' : E × Bool}
      (h₁ : Γ.rot (otherEnd d) = y) (h₂ : Γ.rot y = otherEnd y)
      (h₃ : Γ.rot (otherEnd y) = otherEnd d) (h₁' : Γ.rot d = y')
      (h₂' : Γ.rot y' = otherEnd y') (h₃' : Γ.rot (otherEnd y') = d) (hm : 0 ≤ m y.1)
      (hm' : 0 ≤ m y'.1) (hD : 0 ≤ 2 * m d.1 + m y.1 + m y'.1) (hW : W d.1 = 0)
      (hℓ : W y.1 = 0) (hℓ' : W y'.1 = 0) :
      Component Γ m W K R N ({y, otherEnd y} ∪ {y', otherEnd y'} ∪ {d, otherEnd d})

/-- **The segments in a component with tied weights are not positive.** -/
theorem Component.segmentSum_nonpos {S : Set (E × Bool)} (h : Component Γ m W K R N S)
    {s : (E × Bool) × ℤ} (hs : s.1 ∈ S) (hu : m s.1.1 ≤ s.2) {n : ℕ}
    (hn : ((leafNext Γ m)^[n] s).2 < 0) : segmentSum Γ m W s n ≤ 0 := by
  cases h with
  | @parts d β β' σ σ' S S' c c' hD hK hW =>
    obtain ⟨⟨l, u, hz⟩, hb⟩ := c.tied
    obtain ⟨⟨l', u', hz'⟩, hb'⟩ := c'.tied
    have hK0 : 0 ≤ K := by omega
    have mul : ∀ z : ℤ, 1 ≤ z → K ≤ K * z := fun z hz => le_mul_of_one_le_right hK0 hz
    have root : ∀ g b b' s s' : ℤ, 0 ≤ b → 0 ≤ b' → 0 ≤ 2 * g + b + b' → Tied K R b s →
        Tied K R b' s' → RootBound g (-2 * s - 2 * s') b (4 * s) b' (4 * s') := by
      intro g b b' s s' hb hb' hD ⟨l, u, _⟩ ⟨l', u', hz'⟩
      refine ⟨fun hg => ?_, fun hg => ?_, fun j hj => ?_⟩
      · have := mul (b + b') (by omega)
        linarith
      · have := mul (b' - b) (by omega)
        linarith
      · have hj0 : 0 ≤ (j : ℤ) * (2 * g + b + b') := mul_nonneg (by positivity) hD
        have := mul b' (by omega)
        linarith
    refine LoopLike.root c.loopLike c'.loopLike hD ?_ ?_ hs hu hn <;> rw [hW]
    · exact root _ _ _ _ _ hb hb' hD ⟨l, u, hz⟩ ⟨l', u', hz'⟩
    · rw [show -2 * σ - 2 * σ' = -2 * σ' - 2 * σ by ring]
      exact root _ _ _ _ _ hb' hb (by omega) ⟨l', u', hz'⟩ ⟨l, u, hz⟩
  | @hole d y β σ S c h₁ h₂ h₃ hm hD hK hW hℓ =>
    obtain ⟨⟨l, u, -⟩, hb⟩ := c.tied
    have c' : LoopLike Γ m W (otherEnd d) (m y.1) 0 {y, otherEnd y} :=
      hℓ ▸ loopLike_of_loop hm (by rwa [otherEnd_otherEnd_eq]) h₂ (by rwa [otherEnd_otherEnd_eq])
    have hw : m d.1 < 0 → W d.1 ≤ 0 := fun hg => by
      have : K ≤ K * β := le_mul_of_one_le_right (by omega) (by omega)
      linarith
    refine LoopLike.root c.loopLike c' (by omega) ⟨hw, fun hg => absurd hg (by omega),
      fun j hj => ?_⟩ ⟨hw, fun hg => ?_, fun j hj => ?_⟩ hs hu hn
    · have : 0 ≤ (j : ℤ) * (2 * m d.1 + β + m y.1) := mul_nonneg (by positivity) (by omega)
      omega
    · rw [add_zero]
      exact hw (by omega)
    · have : 0 ≤ (j : ℤ) * (2 * m d.1 + m y.1 + β) := mul_nonneg (by positivity) (by omega)
      have := hw (by omega)
      rw [hW] at this ⊢
      linarith
  | @pants d y y' h₁ h₂ h₃ h₁' h₂' h₃' hm hm' hD hW hℓ hℓ' =>
    have c : LoopLike Γ m W d (m y.1) 0 {y, otherEnd y} :=
      hℓ ▸ loopLike_of_loop hm h₁ h₂ h₃
    have c' : LoopLike Γ m W (otherEnd d) (m y'.1) 0 {y', otherEnd y'} :=
      hℓ' ▸ loopLike_of_loop hm' (by rwa [otherEnd_otherEnd_eq]) h₂' (by rwa [otherEnd_otherEnd_eq])
    refine LoopLike.root c c' hD ?_ ?_ hs hu hn <;> simp [RootBound, hW]

/-- **A graph covered by components with tied weights satisfies the segment criterion.** -/
theorem rightLeftNonpos_of_components
    (h : ∀ x : E × Bool, ∃ S, x ∈ S ∧ Component Γ m W K R N S) : RightLeftNonpos Γ m W := by
  intro s hu n hn
  obtain ⟨S, hs, hS⟩ := h s.1
  exact hS.segmentSum_nonpos hs hu hn

end ConjectureProofs.FGDuality.Stable
