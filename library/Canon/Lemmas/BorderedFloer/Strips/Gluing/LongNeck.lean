/-
The curve glued from two levels along a long neck.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Neck
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Pregluing

/-!
# Curves on long necks

Two levels whose equations are, at the joined ends, one local translation invariant equation of
the neck: for every long neck exactly one small increment of the pregluing solves both level
equations where their weights are positive and keeps both normalisations.  It is unique also
among the increments that stay in the chart and are absorbed by the linearisation, as all
increments with small values are.

## Main definitions

* `BorderedFloer.Strips.Gluing.IsGluedZero`: an increment solves both levels.

## Main results

* `BorderedFloer.Strips.Gluing.exists_glued_curve`: existence and uniqueness.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace BorderedFloer.Strips.Gluing

variable {W V X₁ X₂ Z₁ Z₂ F₁ F₂ : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- The increment `g` of `p` solves the equation of each level where its weight is positive and
both normalisations vanish on it. -/
def IsGluedZero {A : Type*} [CommRing A] [Algebra ℝ A] {σ : A →ₐ[ℝ] V →L[ℝ] V} {U₁ U₂ : Ideal A}
    (φ : A) (f₁ : End σ U₁ Z₁) (f₂ : End σ U₂ Z₂) (N₁ : X₁ → Z₁) (N₂ : X₂ → Z₂)
    (l₁ : X₁ →L[ℝ] F₁) (l₂ : X₂ →L[ℝ] F₂) (p g : X₁ × X₂) : Prop :=
  f₁.mul φ (N₁ (p.1 + g.1)) = 0 ∧ f₂.mul (1 - φ) (N₂ (p.2 + g.2)) = 0 ∧ l₁ g.1 = 0 ∧ l₂ g.2 = 0

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Z₁] [CompleteSpace Z₂]
  [CompleteSpace F₁] [CompleteSpace F₂]
  {ρ : slowFunctions →ₐ[ℝ] W →L[ℝ] W} {σ : slowFunctions →ₐ[ℝ] V →L[ℝ] V}
  {S : ℝ → W ≃ₗᵢ[ℝ] W} {Sv : ℝ → V ≃ₗᵢ[ℝ] V}

/-- **The glued curve.**  For all long necks the levels `N₁`, `N₂` have exactly one small common
zero near their pregluing. -/
theorem exists_glued_curve (hρ : IsNeck ρ S) (hσ : IsNeck σ Sv) {T : W →L[ℝ] V}
    (hT : ∀ c w, T (S c w) = Sv c (T w)) {r : ℝ}
    (e₁ : End ρ (supportedIn (Ici r)) X₁) (e₂ : End ρ (supportedIn (Iic (-r))) X₂)
    (f₁ : End σ (supportedIn (Ici r)) Z₁) (f₂ : End σ (supportedIn (Iic (-r))) Z₂)
    {d₁ : X₁ →L[ℝ] Z₁} {d₂ : X₂ →L[ℝ] Z₂} {l₁ : X₁ →L[ℝ] F₁} {l₂ : X₂ →L[ℝ] F₂}
    (a₁ : X₁ ≃L[ℝ] Z₁ × F₁) (a₂ : X₂ ≃L[ℝ] Z₂ × F₂)
    (ha₁ : ∀ x, a₁ x = (d₁ x, l₁ x)) (ha₂ : ∀ x, a₂ x = (d₂ x, l₂ x))
    (hd₁ : IsEndLimit e₁ f₁ T d₁ Ici) (hd₂ : IsEndLimit e₂ f₂ T d₂ fun s => Iic (-s))
    (hl₁ : ∀ a ∈ supportedIn (Ici r), ∀ w, l₁ (e₁.inn (ρ a w)) = 0)
    (hl₂ : ∀ a ∈ supportedIn (Iic (-r)), ∀ w, l₂ (e₂.inn (ρ a w)) = 0)
    {N₁ : X₁ → Z₁} {N₂ : X₂ → Z₂} (hN₁ : HasStrictFDerivAt N₁ d₁ 0)
    (hN₂ : HasStrictFDerivAt N₂ d₂ 0) (h₁0 : N₁ 0 = 0) (h₂0 : N₂ 0 = 0)
    {E : W → V} {D : Set W} (hE : IsLocalEquation ρ σ E D)
    (hshift : ∀ c, ∀ w ∈ D, S c w ∈ D ∧ E (S c w) = Sv c (E w))
    (hback : ∀ c w, S c w ∈ D → w ∈ D)
    {O₁ : Set X₁} {O₂ : Set X₂} (hO₁ : O₁ ∈ 𝓝 0) (hO₂ : O₂ ∈ 𝓝 0) {c₁ c₂ : W}
    (hE₁ : IsLevelEquation e₁ f₁ E D O₁ N₁ c₁) (hE₂ : IsLevelEquation e₂ f₂ E D O₂ N₂ c₂)
    (hc₁ : D ∈ 𝓝 c₁) (hc₂ : D ∈ 𝓝 c₂) {P : ℝ → X₁ × X₂} (hP₀ : Tendsto P atTop (𝓝 0))
    (hP : ∀ R (hR : 2 * r ≤ R), P R = pregluing (neckLeft R) (neckRight R) (hρ.leftEnd e₁ hR)
      (hρ.rightEnd e₂ hR) (S R c₁) (S (-R) c₂)) :
    ∃ κ > 0, ∀ δ > 0, ∃ R₀ : ℝ, ∀ R > R₀, ∀ (hR : 2 * r ≤ R), 0 < R →
      ∃ η ∈ gluedSpace (neckWeight R) (neckLeft R) (neckRight R) (hρ.leftEnd e₁ hR)
          (hρ.rightEnd e₂ hR), ‖η‖ ≤ δ ∧
        IsGluedZero (neckWeight R) (hσ.leftEnd f₁ hR) (hσ.rightEnd f₂ hR) N₁ N₂ l₁ l₂ (P R) η ∧
        ∀ ζ ∈ gluedSpace (neckWeight R) (neckLeft R) (neckRight R) (hρ.leftEnd e₁ hR)
            (hρ.rightEnd e₂ hR),
          (P R).1 + ζ.1 ∈ O₁ → (P R).2 + ζ.2 ∈ O₂ →
          c₁ + e₁.out ((P R).1 + ζ.1) ∈ D → c₂ + e₂.out ((P R).2 + ζ.2) ∈ D →
          IsGluedZero (neckWeight R) (hσ.leftEnd f₁ hR) (hσ.rightEnd f₂ hR) N₁ N₂ l₁ l₂ (P R) ζ →
          ‖Prod.map N₁ N₂ (P R + ζ) - Prod.map N₁ N₂ (P R) - d₁.prodMap d₂ ζ‖ ≤ κ * ‖ζ‖ →
          ζ = η := by
  obtain ⟨κ, hκ, h⟩ := exists_zero_long_neck hρ hσ hT e₁ e₂ f₁ f₂ a₁ a₂ ha₁ ha₂ hd₁ hd₂ hl₁ hl₂
    (N := Prod.map N₁ N₂) (HasStrictFDerivAt.prodMap (0 : X₁ × X₂) hN₁ hN₂)
    (Prod.ext h₁0 h₂0) hP₀
  refine ⟨κ, hκ, fun δ hδ => ?_⟩
  -- small increments stay in the chart
  obtain ⟨ε, hε, hεD⟩ : ∃ ε > 0, ∀ x : X₁ × X₂, ‖x‖ < ε →
      (x.1 ∈ O₁ ∧ x.2 ∈ O₂) ∧ c₁ + e₁.out x.1 ∈ D ∧ c₂ + e₂.out x.2 ∈ D := by
    have hsmall : ∀ᶠ x : X₁ × X₂ in 𝓝 0,
        (x.1 ∈ O₁ ∧ x.2 ∈ O₂) ∧ c₁ + e₁.out x.1 ∈ D ∧ c₂ + e₂.out x.2 ∈ D := by
      have h₁ : Continuous fun x : X₁ × X₂ => c₁ + e₁.out x.1 :=
        continuous_const.add (e₁.out.continuous.comp continuous_fst)
      have h₂ : Continuous fun x : X₁ × X₂ => c₂ + e₂.out x.2 :=
        continuous_const.add (e₂.out.continuous.comp continuous_snd)
      exact Filter.inter_mem (prod_mem_nhds hO₁ hO₂)
        (Filter.inter_mem (h₁.tendsto' 0 c₁ (by simp) hc₁) (h₂.tendsto' 0 c₂ (by simp) hc₂))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
    exact ⟨ε, hε, fun x hx => hball (by simpa using hx)⟩
  obtain ⟨R₁, hR₁⟩ := h (min δ (ε / 3)) (lt_min hδ (by positivity))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1
    (hP₀.eventually (Metric.ball_mem_nhds 0 (show 0 < ε / 3 by positivity)))
  refine ⟨max R₁ R₂, fun R hR hr hpos => ?_⟩
  obtain ⟨η, hη, ⟨hzero, hη₁, hη₂⟩, huniq⟩ :=
    hR₁ R ((le_max_left _ _).trans_lt hR) hr hpos
  have hPR : ‖P R‖ < ε / 3 := by simpa using hR₂ R ((le_max_right _ _).trans hR.le)
  -- the moved level equations
  have hm₁ := hE₁.moved (θ := timeTranslate (-R)) (S := S R) (Sv := Sv R)
    (hS := hρ.cut_shift R) (hSv := hσ.cut_shift R) (hU := timeTranslate_mem_Ici hr)
    (hshift R) (hback R)
  have hm₂ := hE₂.moved (θ := timeTranslate (-(-R))) (S := S (-R)) (Sv := Sv (-R))
    (hS := hρ.cut_shift (-R)) (hSv := hσ.cut_shift (-R)) (hU := timeTranslate_mem_Iic hr)
    (hshift (-R)) (hback (-R))
  have hiff : ∀ g ∈ gluedSpace (neckWeight R) (neckLeft R) (neckRight R) (hρ.leftEnd e₁ hr)
      (hρ.rightEnd e₂ hr), (P R).1 + g.1 ∈ O₁ → (P R).2 + g.2 ∈ O₂ →
      c₁ + e₁.out ((P R).1 + g.1) ∈ D → c₂ + e₂.out ((P R).2 + g.2) ∈ D →
      (glue (neckWeight R) (neckLeft R) (neckRight R) (hσ.leftEnd f₁ hr) (hσ.rightEnd f₂ hr)
          (Prod.map N₁ N₂ (P R + g)) = 0 ↔
        (hσ.leftEnd f₁ hr).mul (neckWeight R) (N₁ ((P R).1 + g.1)) = 0 ∧
          (hσ.rightEnd f₂ hr).mul (1 - neckWeight R) (N₂ ((P R).2 + g.2)) = 0) := by
    intro g hg hgO₁ hgO₂ hg₁ hg₂
    rw [hP R hr] at hgO₁ hgO₂ hg₁ hg₂ ⊢
    refine glue_apply_eq_zero_iff _ _ _ _ (isSplit_neck hpos) hE hm₁ hm₂ hg hgO₁ hgO₂ ?_ ?_
    · have := (hshift R _ hg₁).1
      rwa [map_add] at this
    · have := (hshift (-R) _ hg₂).1
      rwa [map_add] at this
  have hηD := hεD (P R + η) (by
    refine (norm_add_le _ _).trans_lt ?_
    have := (Submodule.coe_norm η).symm.trans_le (hη.trans (min_le_right _ _))
    linarith)
  refine ⟨η, η.2, (Submodule.coe_norm η).symm.trans_le (hη.trans (min_le_left _ _)), ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := (hiff η η.2 hηD.1.1 hηD.1.2 hηD.2.1 hηD.2.2).1 (congrArg Subtype.val hzero)
    exact ⟨h₁, h₂, hη₁, hη₂⟩
  · intro ζ hζ hζO₁ hζO₂ hζ₁ hζ₂ hsol hrem
    refine congrArg Subtype.val (huniq ⟨ζ, hζ⟩ (Subtype.ext ?_) hsol.2.2.1 hsol.2.2.2 hrem)
    exact (hiff ζ hζ hζO₁ hζO₂ hζ₁ hζ₂).2 ⟨hsol.1, hsol.2.1⟩

end BorderedFloer.Strips.Gluing
