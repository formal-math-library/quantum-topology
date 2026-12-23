/-
Links related by ambient isotopies and self-crossing changes.
-/
import Canon.Lemmas.Checks.LinkHomotopyMoves.SelfCrossing

/-!
# Isotopies and self-crossing changes

Tame links are related when a chain of ambient isotopies and self-crossing changes leads from one
to the other.  A family of polygons that moves with constant velocities and is a link at all times,
except when a component crosses itself once, joins related links.

## Main definitions and results

* `Checks.LinkHomotopyMoves.IsTameFamily`, `Checks.LinkHomotopyMoves.AreRelated`
* `Checks.LinkHomotopyMoves.areRelated_of_motion`
-/

open Set Filter Real
open scoped Topology

namespace Checks.LinkHomotopyMoves

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curves are carried to disjoint closed polygons by an ambient isotopy. -/
def IsTameFamily (γ : ι → ℝ → E) : Prop :=
  ∃ (N : ℕ) (_ : NeZero N) (w : ι × ZMod N → E), AreDisjointCircles (polygonLink w) ∧
    IsCarried γ (polygonLink w)

/-- A chain of ambient isotopies and self-crossing changes of tame links leads from `γ` to `γ'`. -/
def AreRelated (γ γ' : ι → ℝ → E) : Prop :=
  Relation.EqvGen (fun δ δ' => IsTameFamily δ ∧ IsTameFamily δ' ∧
    (IsCarried δ δ' ∨ IsSelfCrossingChange δ δ')) γ γ'

/-- An ambient isotopy carries tame links to tame links. -/
theorem IsTameFamily.of_isCarried {γ γ' : ι → ℝ → E} (h : IsTameFamily γ) (h' : IsCarried γ γ') :
    IsTameFamily γ' := by
  obtain ⟨N, hN, w, hw, hγ⟩ := h
  exact ⟨N, hN, w, hw, h'.symm.trans hγ⟩

/-- Links that differ by an ambient isotopy are related. -/
theorem IsTameFamily.areRelated {γ γ' : ι → ℝ → E} (h : IsTameFamily γ) (h' : IsCarried γ γ') :
    AreRelated γ γ' :=
  Relation.EqvGen.rel _ _ ⟨h, h.of_isCarried h', Or.inl h'⟩

/-- **Motions through links with self-crossings.**  Closed polygons move with constant velocities.
At every time they form a link, or they have one double point, at which a component crosses itself,
and the motion leads out of the plane of the crossing.  Then the links at the beginning and at the
end are related. -/
theorem areRelated_of_motion [Finite ι] (hE : Module.finrank ℝ E = 3) {γ G : ι → ℝ → E}
    (hγ : ArePolygons γ) (hG : ArePolygons G)
    (hT : ∀ τ : ℝ, AreDisjointCircles (fun i θ => γ i θ + τ • G i θ) →
      IsTameFamily fun i θ => γ i θ + τ • G i θ)
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, AreDisjointCircles (fun i θ => γ i θ + τ • G i θ) ∨
      ∃ i s t a b, HasCrossing (fun i θ => γ i θ + τ • G i θ) i s t a b ∧
        LinearIndependent ℝ ![a, b, G i s - G i t])
    (h0 : AreDisjointCircles γ) (h1 : AreDisjointCircles fun i θ => γ i θ + G i θ) :
    AreRelated γ fun i θ => γ i θ + G i θ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  set L : ℝ → ι → ℝ → E := fun τ i θ => γ i θ + τ • G i θ with hL
  have hadd : ∀ τ τ' : ℝ, (fun i θ => L τ i θ + τ' • G i θ) = L (τ + τ') := fun τ τ' => by
    funext i θ
    simp only [hL]
    module
  have hpoly : ∀ τ, ArePolygons (L τ) := fun τ => hγ.add (hG.smul τ)
  -- straight motions through links
  have hstraight : ∀ σ σ', (∀ ρ ∈ Icc (0 : ℝ) 1, AreDisjointCircles (L (σ + ρ * (σ' - σ)))) →
      AreRelated (L σ) (L σ') := fun σ σ' hρ => by
    have h1 := isCarried_add (hpoly σ) (hG.smul (σ' - σ)) fun ρ hρ' => by
      have := hρ ρ hρ'
      rw [← hadd] at this
      simpa only [smul_smul] using this
    rw [hadd, add_sub_cancel] at h1
    have h2 := hρ 0 (by simp)
    rw [zero_mul, add_zero] at h2
    exact (hT σ h2).areRelated h1
  -- near every time all links are related
  have hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ ε > 0,
      (∀ σ σ', |σ - τ| < ε → |σ' - τ| < ε → AreDisjointCircles (L σ) → AreDisjointCircles (L σ') →
        AreRelated (L σ) (L σ')) ∧
      (AreDisjointCircles (L τ) ∨ ∀ σ, σ ≠ τ → |σ - τ| < ε → AreDisjointCircles (L σ)) := by
    intro τ hτ
    rcases h τ hτ with hl | ⟨i, s, t, a, b, hc, hli⟩
    · obtain ⟨ε, hε, hcar⟩ := exists_isCarried_add_smul (hpoly τ) hl hG
      have hrel : ∀ σ, |σ - τ| < ε → AreRelated (L τ) (L σ) := fun σ hσ => by
        have := hcar (σ - τ) hσ
        rw [hadd, add_sub_cancel] at this
        exact (hT τ hl).areRelated this
      exact ⟨ε, hε, fun σ σ' hσ hσ' _ _ => (hrel σ hσ).symm.trans _ _ _ (hrel σ' hσ'), Or.inl hl⟩
    · have hnot : ¬AreDisjointCircles (L τ) := fun hl => by
        obtain ⟨k, hk⟩ := (hl i i s t hc.eq).2
        exact hc.ne k hk
      have hdis := hc.eventually_areDisjointCircles (hpoly τ) hG (hG.sub hG) (by simp) hli
      obtain ⟨ε, hε, hdis⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hdis)
      have hdis' : ∀ σ, σ ≠ τ → |σ - τ| < ε → AreDisjointCircles (L σ) := fun σ hσ hσ' => by
        have := hdis (y := σ - τ) (by rwa [Real.dist_eq, sub_zero]) (sub_ne_zero.2 hσ) 0 (by simp)
        simp only [zero_smul, add_zero] at this
        rwa [hadd, add_sub_cancel] at this
      obtain ⟨τ₀, ⟨δ, δ', c1, c2, c3⟩, hτ₀⟩ := ((hc.eventually_isSelfCrossingChange hE (hpoly τ) hG
        hli).and (Ioo_mem_nhdsGT hε)).exists
      rw [hadd] at c1 c3
      have t1 := hT (τ + τ₀) (hdis' _ (by linarith [hτ₀.1]) (by
        rw [add_sub_cancel_left, abs_of_pos hτ₀.1]
        exact hτ₀.2))
      have t2 := hT (τ + -τ₀) (hdis' _ (by linarith [hτ₀.1]) (by
        rw [add_sub_cancel_left, abs_neg, abs_of_pos hτ₀.1]
        exact hτ₀.2))
      have hcross : AreRelated (L (τ + τ₀)) (L (τ + -τ₀)) :=
        ((t1.areRelated c1).trans _ _ _ (Relation.EqvGen.rel _ _ ⟨t1.of_isCarried c1,
          t2.of_isCarried c3, Or.inr c2⟩)).trans _ _ _ (t2.areRelated c3).symm
      -- every link near the crossing is related to the first resolution
      have hrel : ∀ σ, |σ - τ| < ε → AreDisjointCircles (L σ) → AreRelated (L σ) (L (τ + τ₀)) := by
        intro σ hσ hl
        rcases lt_trichotomy σ τ with hlt | heq | hgt
        · rw [abs_of_neg (by linarith)] at hσ
          refine (hstraight σ (τ + -τ₀) fun ρ hρ => ?_).trans _ _ _ hcross.symm
          have hm := (convex_Ioo (τ - ε) τ).add_smul_sub_mem (x := σ) (y := τ + -τ₀)
            ⟨by linarith, hlt⟩ ⟨by linarith [hτ₀.2], by linarith [hτ₀.1]⟩ hρ
          rw [smul_eq_mul] at hm
          exact hdis' _ hm.2.ne (abs_lt.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩)
        · exact absurd (heq ▸ hl) hnot
        · rw [abs_of_pos (by linarith)] at hσ
          refine hstraight σ (τ + τ₀) fun ρ hρ => ?_
          have hm := (convex_Ioo τ (τ + ε)).add_smul_sub_mem (x := σ) (y := τ + τ₀)
            ⟨hgt, by linarith⟩ ⟨by linarith [hτ₀.1], by linarith [hτ₀.2]⟩ hρ
          rw [smul_eq_mul] at hm
          exact hdis' _ hm.1.ne' (abs_lt.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩)
      exact ⟨ε, hε, fun σ σ' hσ hσ' l l' => (hrel σ hσ l).trans _ _ _ (hrel σ' hσ' l').symm,
        Or.inr hdis'⟩
  have key := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).induction₂
    (fun τ τ' => ∃ ε > 0, ∀ σ σ', |σ - τ| < ε → |σ' - τ'| < ε → AreDisjointCircles (L σ) →
      AreDisjointCircles (L σ') → AreRelated (L σ) (L σ'))
    (fun τ hτ => ?_) (fun τ₁ τ₂ τ₃ _ hτ₂ _ h₁ h₂ => ?_) (fun τ₁ τ₂ _ _ h₁ => ?_)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · obtain ⟨ε, hε, hrel⟩ := key
    have := hrel 0 1 (by simpa using hε) (by simpa using hε) (by simpa [hL] using h0)
      (by simpa [hL] using h1)
    simpa [hL] using this
  · obtain ⟨ε, hε, hrel, -⟩ := hloc τ hτ
    refine mem_nhdsWithin_of_mem_nhds (Metric.mem_nhds_iff.2 ⟨ε / 2, half_pos hε, fun τ' hτ' => ?_⟩)
    refine ⟨ε / 2, half_pos hε, fun σ σ' hσ hσ' => hrel σ σ' (by linarith) ?_⟩
    have h2 : |τ' - τ| < ε / 2 := hτ'
    have h3 := abs_sub_le σ' τ' τ
    linarith
  · obtain ⟨ε₁, hε₁, h₁⟩ := h₁
    obtain ⟨ε₂, hε₂, h₂⟩ := h₂
    obtain ⟨ε, hε, -, hex⟩ := hloc τ₂ hτ₂
    -- a link close to the middle
    obtain ⟨σ₂, e1, e2, hl⟩ :
        ∃ σ₂, |σ₂ - τ₂| < ε₁ ∧ |σ₂ - τ₂| < ε₂ ∧ AreDisjointCircles (L σ₂) := by
      rcases hex with hl | hl
      · exact ⟨τ₂, by simpa using hε₁, by simpa using hε₂, hl⟩
      · have hpos : 0 < min ε (min ε₁ ε₂) := lt_min hε (lt_min hε₁ hε₂)
        have e0 : |τ₂ + min ε (min ε₁ ε₂) / 2 - τ₂| < min ε (min ε₁ ε₂) := by
          rw [add_sub_cancel_left, abs_of_pos (half_pos hpos)]
          exact half_lt_self hpos
        exact ⟨τ₂ + min ε (min ε₁ ε₂) / 2,
          e0.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
          e0.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
          hl _ (by linarith) (e0.trans_le (min_le_left _ _))⟩
    exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun σ σ' hσ hσ' l l' =>
      (h₁ σ σ₂ (hσ.trans_le (min_le_left _ _)) e1 l hl).trans _ _ _
        (h₂ σ₂ σ' e2 (hσ'.trans_le (min_le_right _ _)) hl l')⟩
  · obtain ⟨ε, hε, h₁⟩ := h₁
    exact ⟨ε, hε, fun σ σ' hσ hσ' l l' => (h₁ σ' σ hσ' hσ l' l).symm⟩

end Checks.LinkHomotopyMoves
