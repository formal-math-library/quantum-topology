/-
Nearby solutions that agree on the overlap are the glued ones.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.GluedIncrement

/-!
# Uniqueness of gluing

Small increments of two levels that are one section on the overlap of the weights, solve their
weighted equations and keep the normalisations give a small zero on the glued surface.  So their
weighted parts are those of the glued zero: near a broken curve the glued curves are all curves.

## Main definitions

* `BorderedFloer.Strips.Gluing.IsMatchedPair`: such increments.
* `BorderedFloer.Strips.Gluing.IsSmallness`: what gluing needs of small increments.

## Main results

* `BorderedFloer.Strips.Gluing.exists_gluedZero_of_matched`: the glued zero of a pair.
* `BorderedFloer.Strips.Gluing.exists_matched_eq_glued`: **uniqueness**.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter Metric FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Gluing

open Linear

section Abstract

variable {W V X₁ X₂ Z₁ Z₂ F₁ F₂ : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {A : Type*} [CommRing A] [Algebra ℝ A] {ρ : A →ₐ[ℝ] W →L[ℝ] W} {σ : A →ₐ[ℝ] V →L[ℝ] V}
  {U₁ U₂ : Ideal A}

/-- The increments `y` of the two levels solve their weighted equations, keep the normalisations
and are, added to `c₁`, `c₂`, one section on the overlap. -/
def IsMatchedPair (φ : A) (e₁ : End ρ U₁ X₁) (e₂ : End ρ U₂ X₂) (f₁ : End σ U₁ Z₁)
    (f₂ : End σ U₂ Z₂) (N₁ : X₁ → Z₁) (N₂ : X₂ → Z₂) (l₁ : X₁ →L[ℝ] F₁) (l₂ : X₂ →L[ℝ] F₂)
    (c₁ c₂ : W) (y : X₁ × X₂) : Prop :=
  f₁.mul φ (N₁ y.1) = 0 ∧ f₂.mul (1 - φ) (N₂ y.2) = 0 ∧ l₁ y.1 = 0 ∧ l₂ y.2 = 0 ∧
    ρ (φ * (1 - φ)) (c₁ + e₁.out y.1) = ρ (φ * (1 - φ)) (c₂ + e₂.out y.2)

/-- A matched pair whose glued increment keeps the weighted equations is a glued zero with the
same weighted parts, when the normalisations vanish on the pregluing and on cut-off
insertions. -/
theorem IsMatchedPair.isGluedZero {φ χ₁ χ₂ : A} {e₁ : End ρ U₁ X₁} {e₂ : End ρ U₂ X₂}
    {f₁ : End σ U₁ Z₁} {f₂ : End σ U₂ Z₂} {N₁ : X₁ → Z₁} {N₂ : X₂ → Z₂} {l₁ : X₁ →L[ℝ] F₁}
    {l₂ : X₂ →L[ℝ] F₂} {c₁ c₂ : W} {y : X₁ × X₂} (h : IsSplit U₁ U₂ φ χ₁ χ₂)
    (hy : IsMatchedPair φ e₁ e₂ f₁ f₂ N₁ N₂ l₁ l₂ c₁ c₂ y) {P : X₁ × X₂}
    (hP : P = pregluing χ₁ χ₂ e₁ e₂ c₁ c₂)
    (hl₁ : ∀ a ∈ U₁, ∀ w, l₁ (e₁.inn (ρ a w)) = 0) (hl₂ : ∀ a ∈ U₂, ∀ w, l₂ (e₂.inn (ρ a w)) = 0)
    {w₁ w₂ : W} {ζ : X₁ × X₂} (hζ₁ : P.1 + ζ.1 = y.1 + e₁.inn (ρ (1 - φ) w₁))
    (hζ₂ : P.2 + ζ.2 = y.2 + e₂.inn (ρ (1 - (1 - φ)) w₂))
    (hw₁ : ρ φ (ρ (1 - φ) w₁) = 0) (hw₂ : ρ (1 - φ) (ρ (1 - (1 - φ)) w₂) = 0)
    (hN₁ : f₁.mul φ (N₁ (y.1 + e₁.inn (ρ (1 - φ) w₁))) = f₁.mul φ (N₁ y.1))
    (hN₂ : f₂.mul (1 - φ) (N₂ (y.2 + e₂.inn (ρ (1 - (1 - φ)) w₂))) = f₂.mul (1 - φ) (N₂ y.2)) :
    IsGluedZero φ f₁ f₂ N₁ N₂ l₁ l₂ P ζ ∧
      e₁.mul φ (P.1 + ζ.1) = e₁.mul φ y.1 ∧ e₂.mul (1 - φ) (P.2 + ζ.2) = e₂.mul (1 - φ) y.2 := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hy
  have hcompl : 1 - (1 - φ) ∈ U₂ := by rw [sub_sub_cancel]; exact h.mem
  have hP₁ : l₁ P.1 = 0 := by rw [hP, pregluing, map_neg, hl₁ _ h.right_mem, neg_zero]
  have hP₂ : l₂ P.2 = 0 := by rw [hP, pregluing, map_neg, hl₂ _ h.left_mem, neg_zero]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hζ₁, hN₁, h₁]
  · rw [hζ₂, hN₂, h₂]
  · have := congrArg l₁ hζ₁
    rwa [map_add, map_add, hP₁, h₃, hl₁ _ h.compl_mem, zero_add, add_zero] at this
  · have := congrArg l₂ hζ₂
    rwa [map_add, map_add, hP₂, h₄, hl₂ _ hcompl, zero_add, add_zero] at this
  · rw [hζ₁, e₁.mul_add_inn_eq h.compl_mem hw₁]
  · rw [hζ₂, e₂.mul_add_inn_eq hcompl hw₂]

/-- Normalisations that vanish on cut-off insertions at an end do so at a moved end. -/
theorem moved_apply_eq_zero {U U' : Ideal A} {e : End ρ U X₁} {θ : A →ₐ[ℝ] A} {T : W ≃ₗᵢ[ℝ] W}
    {hT : ∀ a w, ρ a (T w) = T (ρ (θ a) w)} {hU : ∀ a ∈ U', θ a ∈ U} {l : X₁ →L[ℝ] F₁}
    (hl : ∀ a ∈ U, ∀ w, l (e.inn (ρ a w)) = 0) (a : A) (ha : a ∈ U') (w : W) :
    l ((e.moved θ T hT hU).inn (ρ a w)) = 0 := by
  obtain ⟨w₁, rfl⟩ := T.surjective w
  rw [inn_moved_cut]
  exact hl _ (hU a ha) _

variable {ρ : slowFunctions →ₐ[ℝ] W →L[ℝ] W} {σ : slowFunctions →ₐ[ℝ] V →L[ℝ] V}
  {S : ℝ → W ≃ₗᵢ[ℝ] W} {Sv : ℝ → V ≃ₗᵢ[ℝ] V}

/-- The cut-offs of the neck have absolute value at most one. -/
theorem abs_neck_le (R t : ℝ) :
    |(((1 - neckWeight R : slowFunctions)) : ℝ → ℝ) t| ≤ 1 ∧
      |(((1 - (1 - neckWeight R) : slowFunctions)) : ℝ → ℝ) t| ≤ 1 ∧
      |(neckLeft R : ℝ → ℝ) t| ≤ 1 ∧ |(neckRight R : ℝ → ℝ) t| ≤ 1 := by
  simp only [sub_sub_cancel, neckWeight, neckLeft, neckRight]
  exact ⟨GLUA.abs_upperCut_le _ _ t, GLUA.abs_lowerCut_le _ _ t, GLUA.abs_lowerCut_le _ _ t,
    GLUA.abs_upperCut_le _ _ t⟩

/-- Smallness of increments of a level, for bounds `bnd` of sections of the neck: differences add
the bounds, the readings at the end obey them and small defects can be inserted. -/
def IsSmallness {U : Ideal slowFunctions} (e : End ρ U X₁) (f : End σ U Z₁) (N : X₁ → Z₁)
    (bnd : ℝ → W → Prop) (small : ℝ → X₁ → Prop) (φ : slowFunctions) (m₀ : ℝ) : Prop :=
  (∀ {m m' x x'}, small m x → small m' x' → small (m + m') (x - x')) ∧
    (∀ {m m' x}, small m x → m ≤ m' → small m' x) ∧ (∀ {m x}, small m x → bnd m (e.out x)) ∧
    ∀ y w m, 2 * m ≤ m₀ → small m y → bnd m w → ρ φ (ρ (1 - φ) w) = 0 →
      small (m + m) (y + e.inn (ρ (1 - φ) w)) ∧
        f.mul φ (N (y + e.inn (ρ (1 - φ) w))) = f.mul φ (N y)

/-- **The glued zero of a matched pair.** -/
theorem exists_gluedZero_of_matched (hρ : IsNeck ρ S) (hσ : IsNeck σ Sv) {r s : ℝ}
    (e₁ : End ρ (supportedIn (Ici r)) X₁) (e₂ : End ρ (supportedIn (Iic (-r))) X₂)
    (f₁ : End σ (supportedIn (Ici r)) Z₁) (f₂ : End σ (supportedIn (Iic (-r))) Z₂)
    {N₁ : X₁ → Z₁} {N₂ : X₂ → Z₂} {l₁ : X₁ →L[ℝ] F₁} {l₂ : X₂ →L[ℝ] F₂}
    (hl₁ : ∀ a ∈ supportedIn (Ici r), ∀ w, l₁ (e₁.inn (ρ a w)) = 0)
    (hl₂ : ∀ a ∈ supportedIn (Iic (-r)), ∀ w, l₂ (e₂.inn (ρ a w)) = 0)
    {bnd : ℝ → W → Prop}
    (hdefect : ∀ {m m' x x'} {χ : slowFunctions}, (∀ t, |(χ : ℝ → ℝ) t| ≤ 1) → bnd m x →
      bnd m' x' → bnd (m' + m) (ρ χ x' - x))
    {small₁ : ℝ → X₁ → Prop} {small₂ : ℝ → X₂ → Prop} {m₁ m₂ : ℝ} (hs : 2 * r ≤ s) (hpos : 0 < s)
    (h₁ : IsSmallness (hρ.leftEnd e₁ hs) (hσ.leftEnd f₁ hs) N₁ bnd small₁ (neckWeight s) m₁)
    (h₂ : IsSmallness (hρ.rightEnd e₂ hs) (hσ.rightEnd f₂ hs) N₂ bnd small₂ (1 - neckWeight s) m₂)
    {c₁ c₂ : W} {P y : X₁ × X₂}
    (hP : P = pregluing (neckLeft s) (neckRight s) (hρ.leftEnd e₁ hs) (hρ.rightEnd e₂ hs) c₁ c₂)
    {μ m : ℝ} (hμ₁ : 8 * μ ≤ m₁) (hμ₂ : 8 * μ ≤ m₂) (hm : 9 * μ ≤ m) (hμ : 0 ≤ μ)
    (hy₁ : small₁ μ y.1) (hy₂ : small₂ μ y.2) (hP₁ : small₁ μ P.1) (hP₂ : small₂ μ P.2)
    (hy : IsMatchedPair (neckWeight s) (hρ.leftEnd e₁ hs) (hρ.rightEnd e₂ hs) (hσ.leftEnd f₁ hs)
      (hσ.rightEnd f₂ hs) N₁ N₂ l₁ l₂ c₁ c₂ y) :
    ∃ ζ ∈ gluedSpace (neckWeight s) (neckLeft s) (neckRight s) (hρ.leftEnd e₁ hs)
        (hρ.rightEnd e₂ hs), (small₁ m ζ.1 ∧ small₂ m ζ.2) ∧
      IsGluedZero (neckWeight s) (hσ.leftEnd f₁ hs) (hσ.rightEnd f₂ hs) N₁ N₂ l₁ l₂ P ζ ∧
      (hρ.leftEnd e₁ hs).mul (neckWeight s) (P.1 + ζ.1) =
        (hρ.leftEnd e₁ hs).mul (neckWeight s) y.1 ∧
      (hρ.rightEnd e₂ hs).mul (1 - neckWeight s) (P.2 + ζ.2) =
        (hρ.rightEnd e₂ hs).mul (1 - neckWeight s) y.2 := by
  obtain ⟨hsub₁, hmono₁, hout₁, hins₁⟩ := h₁
  obtain ⟨hsub₂, hmono₂, hout₂, hins₂⟩ := h₂
  have hsp := isSplit_neck hpos
  obtain ⟨hmem, ⟨k₁, v₁⟩, k₂, v₂⟩ := glue_sub_of_overlap _ _ hsp hP hy.2.2.2.2
  have hx₁ := hsub₁ hy₁ hP₁
  have hx₂ := hsub₂ hy₂ hP₂
  have hw₁ := hdefect (fun t => (abs_neck_le s t).2.2.1) (hout₁ hx₁) (hout₂ hx₂)
  have hw₂ := hdefect (fun t => (abs_neck_le s t).2.2.2) (hout₂ hx₂) (hout₁ hx₁)
  obtain ⟨q₁, n₁⟩ := hins₁ y.1 _ (μ + μ + (μ + μ)) (by linarith) (hmono₁ hy₁ (by linarith)) hw₁ v₁
  obtain ⟨q₂, n₂⟩ := hins₂ y.2 _ (μ + μ + (μ + μ)) (by linarith) (hmono₂ hy₂ (by linarith)) hw₂ v₂
  refine ⟨_, hmem, ⟨?_, ?_⟩, hy.isGluedZero hsp hP (moved_apply_eq_zero hl₁)
    (moved_apply_eq_zero hl₂) k₁ k₂ v₁ v₂ n₁ n₂⟩
  · rw [eq_sub_of_add_eq' k₁]
    exact hmono₁ (hsub₁ q₁ hP₁) (by linarith)
  · rw [eq_sub_of_add_eq' k₂]
    exact hmono₂ (hsub₂ q₂ hP₂) (by linarith)

end Abstract

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : Type*} [Fintype γ]

/-- The smallness of increments of a level, in the sense of gluing. -/
theorem isSmallness_level (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) {ι : Type*}
    [Fintype ι] {ch : γ ↪ ι} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {r : ι → ι → Transfer d} {S S' : GluingSystem ι d} {I I' : Set ℝ} {c : ℝ}
    (hS : IsIsolatedCharts S.glue ch I) (hS' : IsIsolatedCharts S'.glue ch I)
    (hmove : ∀ f ∈ supportedIn I', timeTranslate (-c) f ∈ supportedIn I)
    {N : Q × S.sections p → S'.values p} {φ : slowFunctions} {m₀ : ℝ}
    (h : ∀ (y : Q × S.sections p) (w : γ → TR.StripSections d p) (m : ℝ), 2 * m ≤ m₀ →
      IsSmallIncrement ch r m y → (∀ k x, ‖CR.rep (w k) x‖ ≤ m) →
      neckMul γ hW φ (neckMul γ hW (1 - φ) w) = 0 →
      IsSmallIncrement ch r (m + m) (y + (((sectionEnd hp' hp hW hS.1).withParam Q).moved
          (timeTranslate (-c)) (piIsometry γ (hW.shiftEquiv c))
          ((isNeck_neckMul hW).cut_shift c) hmove).inn (neckMul γ hW (1 - φ) w)) ∧
        ((valueEnd hp' hS'.1).moved (timeTranslate (-c))
            (piIsometry γ (GLUA.translationEquiv GLUA.isTimeInvariant_strip c (Fin d → ℂ)))
            (isNeck_neckValueMul.cut_shift c) hmove).mul φ
          (N (y + (((sectionEnd hp' hp hW hS.1).withParam Q).moved
            (timeTranslate (-c)) (piIsometry γ (hW.shiftEquiv c))
            ((isNeck_neckMul hW).cut_shift c) hmove).inn (neckMul γ hW (1 - φ) w))) =
        ((valueEnd hp' hS'.1).moved (timeTranslate (-c))
            (piIsometry γ (GLUA.translationEquiv GLUA.isTimeInvariant_strip c (Fin d → ℂ)))
            (isNeck_neckValueMul.cut_shift c) hmove).mul φ (N y)) :
    IsSmallness
      (((sectionEnd hp' hp hW hS.1).withParam Q).moved (timeTranslate (-c))
        (piIsometry γ (hW.shiftEquiv c)) ((isNeck_neckMul hW).cut_shift c) hmove)
      ((valueEnd hp' hS'.1).moved (timeTranslate (-c))
        (piIsometry γ (GLUA.translationEquiv GLUA.isTimeInvariant_strip c (Fin d → ℂ)))
        (isNeck_neckValueMul.cut_shift c) hmove) N
      (fun m w => ∀ k x, ‖CR.rep (w k) x‖ ≤ m) (IsSmallIncrement ch r) φ m₀ :=
  ⟨fun hx hx' => hx.sub hp hp' hx', fun hx h => hx.mono h,
    fun hx k => norm_rep_shift_le hW c (hx.2.2 k), h⟩

/-- A positive number below three given ones, with room. -/
theorem exists_pos_le_three {m m₁ m₂ : ℝ} (hm : 0 < m) (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    ∃ μ, 0 < μ ∧ 9 * μ ≤ m ∧ 8 * μ ≤ m₁ ∧ 8 * μ ≤ m₂ :=
  ⟨min m (min m₁ m₂) / 9, div_pos (lt_min hm (lt_min h₁ h₂)) (by norm_num),
    by linarith [min_le_left m (min m₁ m₂)],
    by linarith [(min_le_right m (min m₁ m₂)).trans (min_le_left m₁ m₂)],
    by linarith [(min_le_right m (min m₁ m₂)).trans (min_le_right m₁ m₂)]⟩

/-- Pairs of small norm are small on both levels. -/
theorem eventually_small {X X' : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup X']
    {small : ℝ → X → Prop} {small' : ℝ → X' → Prop} {μ C C' : ℝ} (hμ : 0 < μ)
    (hC : C ≥ 0 ∧ ∀ x, small (C * ‖x‖) x) (hC' : C' ≥ 0 ∧ ∀ x, small' (C' * ‖x‖) x)
    (hmono : ∀ {m m' x}, small m x → m ≤ m' → small m' x)
    (hmono' : ∀ {m m' x}, small' m x → m ≤ m' → small' m' x) :
    ∀ᶠ x : X × X' in 𝓝 0, small μ x.1 ∧ small' μ x.2 := by
  have hden : 0 < C + C' + 1 := by linarith [hC.1, hC'.1]
  filter_upwards [Metric.ball_mem_nhds _ (div_pos hμ hden)] with x hx
  rw [mem_ball_zero_iff, lt_div_iff₀ hden] at hx
  refine ⟨hmono (hC.2 _) ?_, hmono' (hC'.2 _) ?_⟩
  · exact (mul_le_mul_of_nonneg_left (norm_fst_le x) hC.1).trans
      (by linarith [mul_nonneg hC'.1 (norm_nonneg x), norm_nonneg x])
  · exact (mul_le_mul_of_nonneg_left (norm_snd_le x) hC'.1).trans
      (by linarith [mul_nonneg hC.1 (norm_nonneg x), norm_nonneg x])

variable {P₀ : Type} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
  {a₀ : γ → TR.LeadCoeff d P₀} {b₀ : γ → TR.ZeroCoeff d P₀} {U₀ : Set P₀} {ρ₀ R₀ : γ → ℝ}
  {ι : Type*} [Fintype ι] {ch : γ ↪ ι} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] {r G : ι → ι → Transfer d} {a : ι → TR.LeadCoeff d Q}
  {b : ι → TR.ZeroCoeff d Q} {U : Set Q} {ρ R : ι → ℝ} {S S' : GluingSystem ι d}
  {z : Q × (ι → TR.StripSections d p)} {N : Q × S.sections p → S'.values p}
  {D : Q × S.sections p →L[ℝ] S'.values p}
  {ι' : Type*} [Fintype ι'] {ch' : γ ↪ ι'}
  {Q' : Type} [NormedAddCommGroup Q'] [NormedSpace ℝ Q']
  [FiniteDimensional ℝ Q'] {r' G' : ι' → ι' → Transfer d} {a' : ι' → TR.LeadCoeff d Q'}
  {b' : ι' → TR.ZeroCoeff d Q'} {U' : Set Q'} {ρ' R' : ι' → ℝ} {T T' : GluingSystem ι' d}
  {z' : Q' × (ι' → TR.StripSections d p)} {N' : Q' × T.sections p → T'.values p}
  {D' : Q' × T.sections p →L[ℝ] T'.values p}
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {l : Q × S.sections p →L[ℝ] F} {l' : Q' × T.sections p →L[ℝ] F'}

set_option maxSynthPendingDepth 3 in
/-- **Matched pairs are glued zeros.**  For long necks a small matched pair differs only where
its weights vanish from the pregluing plus a small glued zero. -/
theorem exists_matched_isGluedZero (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (hU₀o : IsOpen U₀) (h₀ : ∀ k, TR.IsSmoothStripCoeff U₀ (ρ₀ k) (R₀ k) (a₀ k) (b₀ k))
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
    (hl' : ∀ f ∈ supportedIn (Iic (-r₀)), ∀ w, l' (((sectionEnd hp' hp hW hT.1).withParam Q').inn
      (neckMul γ hW f w)) = 0)
    {P : ℝ → (Q × S.sections p) × (Q' × T.sections p)} (hP₀ : Tendsto P atTop (𝓝 0))
    (hP : ∀ s (hs : 2 * r₀ ≤ s), P s = pregluing (neckLeft s) (neckRight s)
      ((isNeck_neckMul hW).leftEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hs)
      ((isNeck_neckMul hW).rightEnd ((sectionEnd hp' hp hW hT.1).withParam Q') hs)
      (piIsometry γ (hW.shiftEquiv s) fun k => z.2 (ch k))
      (piIsometry γ (hW.shiftEquiv (-s)) fun k => z'.2 (ch' k))) :
    ∀ m > 0, ∃ m' > 0, ∃ s₀ : ℝ, ∀ s > s₀, ∀ (hs : 2 * r₀ ≤ s), 0 < s →
      ∀ y : (Q × S.sections p) × (Q' × T.sections p),
        IsSmallIncrement ch r m' y.1 → IsSmallIncrement ch' r' m' y.2 →
        IsMatchedPair (neckWeight s)
          ((isNeck_neckMul hW).leftEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hs)
          ((isNeck_neckMul hW).rightEnd ((sectionEnd hp' hp hW hT.1).withParam Q') hs)
          (isNeck_neckValueMul.leftEnd (valueEnd hp' hS'.1) hs)
          (isNeck_neckValueMul.rightEnd (valueEnd hp' hT'.1) hs) N N' l l'
          (piIsometry γ (hW.shiftEquiv s) fun k => z.2 (ch k))
          (piIsometry γ (hW.shiftEquiv (-s)) fun k => z'.2 (ch' k)) y →
        ∃ ζ ∈ gluedSpace (neckWeight s) (neckLeft s) (neckRight s)
            ((isNeck_neckMul hW).leftEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hs)
            ((isNeck_neckMul hW).rightEnd ((sectionEnd hp' hp hW hT.1).withParam Q') hs),
          (IsSmallIncrement ch r m ζ.1 ∧ IsSmallIncrement ch' r' m ζ.2) ∧
          IsGluedZero (neckWeight s) (isNeck_neckValueMul.leftEnd (valueEnd hp' hS'.1) hs)
            (isNeck_neckValueMul.rightEnd (valueEnd hp' hT'.1) hs) N N' l l' (P s) ζ ∧
          ((isNeck_neckMul hW).leftEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hs).mul
              (neckWeight s) ((P s).1 + ζ.1) =
            ((isNeck_neckMul hW).leftEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hs).mul
              (neckWeight s) y.1 ∧
          ((isNeck_neckMul hW).rightEnd ((sectionEnd hp' hp hW hT.1).withParam Q') hs).mul
              (1 - neckWeight s) ((P s).2 + ζ.2) =
            ((isNeck_neckMul hW).rightEnd ((sectionEnd hp' hp hW hT.1).withParam Q') hs).mul
              (1 - neckWeight s) y.2 := by
  intro m hm
  refine (level_add_inn hp hp' hW isClosed_Ici (by rw [frontier_Ici, Real.volume_singleton]) hU₀o
    hU hS hS' hr hG h h₀ hend hz hc hN hD).elim fun m₁ hm₁ =>
    (level_add_inn hp hp' hW isClosed_Iic (by rw [frontier_Iic, Real.volume_singleton]) hU₀o hU'
      hT hT' hr' hG' h' h₀ hend' hz' hc' hN' hD').elim fun m₂ hm₂ =>
    (exists_isSmallIncrement_norm (Q := Q) (S := S) ch r hp hp').elim fun C hC =>
    (exists_isSmallIncrement_norm (Q := Q') (S := T) ch' r' hp hp').elim fun C' hC' =>
    (exists_pos_le_three hm hm₁.1 hm₂.1).elim fun μ hμ =>
    (eventually_atTop.1 (hP₀.eventually (eventually_small hμ.1 hC hC' (fun hx h => hx.mono h)
      (fun hx h => hx.mono h)))).elim fun s₁ hs₁ =>
      ⟨μ, hμ.1, s₁, fun s hsgt hs hpos y hy hy' hpair => ?_⟩
  exact exists_gluedZero_of_matched (isNeck_neckMul hW) isNeck_neckValueMul
    ((sectionEnd hp' hp hW hS.1).withParam Q) ((sectionEnd hp' hp hW hT.1).withParam Q')
    (valueEnd hp' hS'.1) (valueEnd hp' hT'.1) hl hl'
    (bnd := fun m w => ∀ k x, ‖CR.rep (w k) x‖ ≤ m)
    (fun hχ hx hx' k => norm_rep_sub_le hp hp' (norm_rep_neckMul_le hW hχ (hx' k)) (hx k))
    hs hpos
    (isSmallness_level hp hp' hW hS hS' (timeTranslate_mem_Ici hs) (hm₁.2 s _ _ _ _
      (isSplit_neck hpos).compl_mem (isSplit_neck hpos).right_mem (isSplit_neck hpos).right_mul
      fun t => (abs_neck_le s t).1))
    (isSmallness_level hp hp' hW hT hT' (timeTranslate_mem_Iic hs) (hm₂.2 (-s) _ _ _ _
      (by rw [sub_sub_cancel]; exact (isSplit_neck hpos).mem) (isSplit_neck hpos).left_mem
      (by rw [sub_sub_cancel]; exact (isSplit_neck hpos).left_mul)
      fun t => (abs_neck_le s t).2.1))
    (hP s hs) hμ.2.2.1 hμ.2.2.2 hμ.2.1 hμ.1.le hy hy' (hs₁ s hsgt.le).1 (hs₁ s hsgt.le).2 hpair

set_option maxSynthPendingDepth 3 in
/-- **Uniqueness of gluing.**  For long necks there is a small glued zero, and every small matched
pair has its weighted parts. -/
theorem exists_matched_eq_glued [CompleteSpace F] [CompleteSpace F'] (hp : 2 < p) (hp' : p ≠ ⊤)
    {K : ℝ}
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
      (neckMul γ hW f w)) = 0)
    {P : ℝ → (Q × S.sections p) × (Q' × T.sections p)}
    (hP : ∀ s (hs : 2 * r₀ ≤ s), P s = pregluing (neckLeft s) (neckRight s)
      ((isNeck_neckMul hW).leftEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hs)
      ((isNeck_neckMul hW).rightEnd ((sectionEnd hp' hp hW hT.1).withParam Q') hs)
      (piIsometry γ (hW.shiftEquiv s) fun k => z.2 (ch k))
      (piIsometry γ (hW.shiftEquiv (-s)) fun k => z'.2 (ch' k))) :
    ∃ m > 0, ∀ δ > 0, ∃ s₀ : ℝ, ∀ s > s₀, ∀ (hs : 2 * r₀ ≤ s), 0 < s →
      ∃ η ∈ gluedSpace (neckWeight s) (neckLeft s) (neckRight s)
          ((isNeck_neckMul hW).leftEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hs)
          ((isNeck_neckMul hW).rightEnd ((sectionEnd hp' hp hW hT.1).withParam Q') hs),
        ‖η‖ ≤ δ ∧
        IsGluedZero (neckWeight s) (isNeck_neckValueMul.leftEnd (valueEnd hp' hS'.1) hs)
          (isNeck_neckValueMul.rightEnd (valueEnd hp' hT'.1) hs) N N' l l' (P s) η ∧
        ∀ y : (Q × S.sections p) × (Q' × T.sections p),
          IsSmallIncrement ch r m y.1 → IsSmallIncrement ch' r' m y.2 →
          IsMatchedPair (neckWeight s)
            ((isNeck_neckMul hW).leftEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hs)
            ((isNeck_neckMul hW).rightEnd ((sectionEnd hp' hp hW hT.1).withParam Q') hs)
            (isNeck_neckValueMul.leftEnd (valueEnd hp' hS'.1) hs)
            (isNeck_neckValueMul.rightEnd (valueEnd hp' hT'.1) hs) N N' l l'
            (piIsometry γ (hW.shiftEquiv s) fun k => z.2 (ch k))
            (piIsometry γ (hW.shiftEquiv (-s)) fun k => z'.2 (ch' k)) y →
          ((isNeck_neckMul hW).leftEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hs).mul
              (neckWeight s) y.1 =
            ((isNeck_neckMul hW).leftEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hs).mul
              (neckWeight s) ((P s).1 + η.1) ∧
          ((isNeck_neckMul hW).rightEnd ((sectionEnd hp' hp hW hT.1).withParam Q') hs).mul
              (1 - neckWeight s) y.2 =
            ((isNeck_neckMul hW).rightEnd ((sectionEnd hp' hp hW hT.1).withParam Q') hs).mul
              (1 - neckWeight s) ((P s).2 + η.2) := by
  refine (exists_glued_gluedMap hp hp' hW hU₀o hU₀ h₀ hstat hU h hS hS' hr hG hend hz hc hN hD h0
    e he hl hU' h' hT hT' hr' hG' hend' hz' hc' hN' hD' h0' e' he' hl' hP).elim fun m hm =>
    (exists_matched_isGluedZero hp hp' hW hU₀o h₀ hU h hS hS' hr hG hend hz hc hN hD hl hU' h' hT
      hT' hr' hG' hend' hz' hc' hN' hD' hl' (tendsto_pregluing hW hp' _ _ _ _ hP) hP m hm.1).elim
      fun m' hm' => ⟨m', hm'.1, fun δ hδ => ?_⟩
  refine (hm.2 δ hδ).elim fun s₁ hs₁ => hm'.2.elim fun s₂ hs₂ =>
    ⟨max s₁ s₂, fun s hgt hs hpos => ?_⟩
  refine (hs₁ s ((le_max_left _ _).trans_lt hgt) hs hpos).imp fun η hη =>
    ⟨hη.1, hη.2.1, hη.2.2.1, fun y hy hy' hpair => ?_⟩
  refine (hs₂ s ((le_max_right _ _).trans_lt hgt) hs hpos y hy hy' hpair).elim fun ζ hζ => ?_
  have heq := hη.2.2.2 ζ hζ.1 hζ.2.1.1 hζ.2.1.2 hζ.2.2.1
  subst heq
  exact ⟨hζ.2.2.2.1.symm, hζ.2.2.2.2.symm⟩

end BorderedFloer.Strips.Gluing
