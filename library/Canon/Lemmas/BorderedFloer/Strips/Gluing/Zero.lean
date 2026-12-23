/-
The zero of the equation near two glued curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Linear
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedSolution
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The glued zero

Two levels are zeros of maps with strict derivatives there, and pregluing moves each by an
increment tending to zero with growing neck.  If the derivatives tend to one
operator of the neck at the ends and are isomorphisms when completed by maps that do not see the
ends, then for all long necks the equation of the glued surface has exactly one small zero on
which both maps vanish.  It is unique also among the increments whose Taylor remainder is a small
multiple of their norm, as holds for all increments with small values.

## Main definitions

* `BorderedFloer.Strips.Gluing.gluedMap`: the equation of the glued surface.

## Main results

* `BorderedFloer.Strips.Gluing.exists_glued_zero`: the unique zero.
-/

open Filter Metric
open scoped Topology NNReal

noncomputable section

namespace BorderedFloer.Strips.Gluing

open ContinuousLinearMap

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {W V X₁ X₂ Z₁ Z₂ F₁ F₂ : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {ρ : A →ₐ[ℝ] W →L[ℝ] W} {σ : A →ₐ[ℝ] V →L[ℝ] V}

section Map

variable {U₁ U₂ : Ideal A} {φ χ₁ χ₂ : A} (e₁ : End ρ U₁ X₁) (e₂ : End ρ U₂ X₂)
  (f₁ : End σ U₁ Z₁) (f₂ : End σ U₂ Z₂)

/-- The equation of the glued surface at an increment of the pregluing, whose components on the
two levels are at `p`. -/
def gluedMap (h : IsSplit U₁ U₂ φ χ₁ χ₂) (N : X₁ × X₂ → Z₁ × Z₂) (p : X₁ × X₂)
    (g : gluedSpace φ χ₁ χ₂ e₁ e₂) : gluedSpace φ χ₁ χ₂ f₁ f₂ :=
  toGlued f₁ f₂ h (N (p + g))

end Map

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Z₁] [CompleteSpace Z₂]
  [CompleteSpace F₁] [CompleteSpace F₂]
  {ι : Type*} {l : Filter ι} {U₁ U₂ : ι → Ideal A} {φ χ₁ χ₂ : ι → A}
  (e₁ : ∀ i, End ρ (U₁ i) X₁) (e₂ : ∀ i, End ρ (U₂ i) X₂)
  (f₁ : ∀ i, End σ (U₁ i) Z₁) (f₂ : ∀ i, End σ (U₂ i) Z₂)

/-- **Gluing.**  For long necks exactly one zero of the glued equation with vanishing
normalisations is near the pregluing, and it tends to the pregluing. -/
theorem exists_glued_zero (h : ∀ i, IsSplit (U₁ i) (U₂ i) (φ i) (χ₁ i) (χ₂ i))
    {T : ι → W →L[ℝ] V} {d₁ : X₁ →L[ℝ] Z₁} {d₂ : X₂ →L[ℝ] Z₂} {l₁ : X₁ →L[ℝ] F₁}
    {l₂ : X₂ →L[ℝ] F₂} (a₁ : X₁ ≃L[ℝ] Z₁ × F₁) (a₂ : X₂ ≃L[ℝ] Z₂ × F₂)
    (ha₁ : ∀ x, a₁ x = (d₁ x, l₁ x)) (ha₂ : ∀ x, a₂ x = (d₂ x, l₂ x))
    {N : X₁ × X₂ → Z₁ × Z₂} (hN : HasStrictFDerivAt N (d₁.prodMap d₂) 0) (hN0 : N 0 = 0)
    {p : ι → X₁ × X₂} (hp : Tendsto p l (𝓝 0)) {c : ℝ}
    (hend : ∀ ε > 0, ∀ᶠ i in l,
      (e₁ i).IsBoundedOn (cutSet (φ i) (χ₁ i) (χ₂ i)) c ∧
      (e₂ i).IsBoundedOn (cutSet (1 - φ i) (χ₂ i) (χ₁ i)) c ∧
      (f₁ i).IsBoundedOn (cutSet (φ i) (χ₁ i) (χ₂ i)) c ∧
      (f₂ i).IsBoundedOn (cutSet (1 - φ i) (χ₂ i) (χ₁ i)) c ∧
      IsEndOperator (e₁ i) (f₁ i) (T i) d₁ (cutSet (φ i) (χ₁ i) (χ₂ i)) ε ∧
      IsEndOperator (e₂ i) (f₂ i) (T i) d₂ (cutSet (1 - φ i) (χ₂ i) (χ₁ i)) ε ∧
      (∀ a ∈ cutSet (φ i) (χ₁ i) (χ₂ i), ∀ w, l₁ ((e₁ i).inn (ρ a w)) = 0) ∧
      ∀ a ∈ cutSet (1 - φ i) (χ₂ i) (χ₁ i), ∀ w, l₂ ((e₂ i).inn (ρ a w)) = 0) :
    ∃ κ > 0, ∀ δ > 0, ∀ᶠ i in l,
      ∃ η : gluedSpace (φ i) (χ₁ i) (χ₂ i) (e₁ i) (e₂ i), ‖η‖ ≤ δ ∧
        (gluedMap (e₁ i) (e₂ i) (f₁ i) (f₂ i) (h i) N (p i) η = 0 ∧
          l₁ (η : X₁ × X₂).1 = 0 ∧ l₂ (η : X₁ × X₂).2 = 0) ∧
        ∀ ζ : gluedSpace (φ i) (χ₁ i) (χ₂ i) (e₁ i) (e₂ i),
          gluedMap (e₁ i) (e₂ i) (f₁ i) (f₂ i) (h i) N (p i) ζ = 0 →
          l₁ (ζ : X₁ × X₂).1 = 0 → l₂ (ζ : X₁ × X₂).2 = 0 →
          ‖N (p i + ζ) - N (p i) - d₁.prodMap d₂ ζ‖ ≤ κ * ‖ζ‖ → ζ = η := by
  set G : ℝ := 1 + 2 * |c| ^ 3
  set M : ℝ := max ‖(a₁.symm : Z₁ × F₁ →L[ℝ] X₁)‖ ‖(a₂.symm : Z₂ × F₂ →L[ℝ] X₂)‖
  set K : ℝ := 2 * (G * M) + 1
  have hG : 0 < G := by positivity
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  have hK : 0 < K := by positivity
  set κ : ℝ := 1 / (2 * K * G) with hκdef
  have hκ : 0 < κ := by positivity
  have hKκ : K * (G * κ) ≤ 1 / 2 := le_of_eq (by rw [hκdef]; field_simp)
  obtain ⟨r, hr, happ⟩ : ∃ r > 0, ApproximatesLinearOn N (d₁.prodMap d₂)
      (closedBall 0 r) κ.toNNReal := by
    obtain ⟨s, hs, hsN⟩ := hN.approximates_deriv_on_nhds (Or.inr (Real.toNNReal_pos.2 hκ))
    obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hs
    exact ⟨r, hr, hsN.mono_set hrs⟩
  refine ⟨κ, hκ, fun δ hδ => ?_⟩
  have hNp : Tendsto (fun i => 2 * K * (G * ‖N (p i)‖)) l (𝓝 0) := by
    have := ((((hN.continuousAt.tendsto.comp hp).norm).const_mul G).const_mul (2 * K))
    simpa [hN0] using this
  set ε : ℝ := 1 / (8 * (G * M + 1) * (|c| + 1))
  have hε₀ : 0 < ε := by positivity
  have hεi : G * M * (4 * |c| * ε) ≤ 1 / 2 := by
    have h8 : 0 < 8 * (G * M + 1) * (|c| + 1) := by positivity
    rw [show G * M * (4 * |c| * ε) = G * M * (4 * |c|) / (8 * (G * M + 1) * (|c| + 1)) by
      simp only [ε]; ring, div_le_iff₀ h8]
    nlinarith [mul_nonneg hG.le hM, abs_nonneg c, mul_nonneg (mul_nonneg hG.le hM) (abs_nonneg c)]
  filter_upwards [hend ε hε₀, hNp.eventually_le_const (lt_min hδ (half_pos hr)),
    hp.eventually (closedBall_mem_nhds 0 (half_pos hr))] with i hi hdef hpi
  obtain ⟨he₁, he₂, hf₁, hf₂, hd₁, hd₂, hl₁, hl₂⟩ := hi
  have hc : |c| = c := abs_of_nonneg ((norm_nonneg _).trans he₁.norm_out_le)
  obtain ⟨E, hE, hEn⟩ := exists_inverse_glued (e₁ i) (e₂ i) (f₁ i) (f₂ i) (h i) a₁ a₂ ha₁ ha₂
    (M := M) (ε := ε) (le_max_left _ _) (le_max_right _ _) he₁ he₂ hf₁ hf₂ hd₁ hd₂ hl₁ hl₂
    hε₀.le (by simpa [G, hc] using hεi)
  have hEK : ‖(E.symm : gluedSpace (φ i) (χ₁ i) (χ₂ i) (f₁ i) (f₂ i) × (F₁ × F₂) →L[ℝ]
      gluedSpace (φ i) (χ₁ i) (χ₂ i) (e₁ i) (e₂ i))‖ ≤ K := by
    refine hEn.trans ?_
    show 2 * ((1 + 2 * c ^ 3) * M) ≤ 2 * ((1 + 2 * |c| ^ 3) * M) + 1
    rw [hc]
    exact le_add_of_nonneg_right zero_le_one
  have hto : ∀ z, ‖toGlued (f₁ i) (f₂ i) (h i) z‖ ≤ G * ‖z‖ := fun z => by
    simpa [G, hc] using le_of_opNorm_le _ (norm_glue_le hf₁ hf₂) z
  set Φ := fun g : gluedSpace (φ i) (χ₁ i) (χ₂ i) (e₁ i) (e₂ i) =>
    (gluedMap (e₁ i) (e₂ i) (f₁ i) (f₂ i) (h i) N (p i) g,
      (l₁ (g : X₁ × X₂).1, l₂ (g : X₁ × X₂).2)) with hΦ
  have hdiff : ∀ g g' : gluedSpace (φ i) (χ₁ i) (χ₂ i) (e₁ i) (e₂ i),
      Φ g - Φ g' - E (g - g') = (toGlued (f₁ i) (f₂ i) (h i)
        (N (p i + g) - N (p i + g') - d₁.prodMap d₂ (g - g' : X₁ × X₂)), 0) := fun g g' => by
    simp [hΦ, hE, gluedMap, gluedOperator, map_sub]
  have happ' : ApproximatesLinearOn Φ
      (E : gluedSpace (φ i) (χ₁ i) (χ₂ i) (e₁ i) (e₂ i) →L[ℝ] _) (closedBall 0 (r / 2))
      (G * κ).toNNReal := by
    intro g hg g' hg'
    rw [ContinuousLinearEquiv.coe_coe, hdiff, Real.coe_toNNReal _ (by positivity)]
    rw [mem_closedBall_zero_iff] at hg hg'
    rw [dist_zero_right] at hpi
    have hmem : ∀ x : gluedSpace (φ i) (χ₁ i) (χ₂ i) (e₁ i) (e₂ i), ‖x‖ ≤ r / 2 →
        p i + (x : X₁ × X₂) ∈ closedBall (0 : X₁ × X₂) r := fun x hx =>
      mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans (by
        rw [← Submodule.coe_norm]; linarith))
    have := happ _ (hmem g hg) _ (hmem g' hg')
    rw [Real.coe_toNNReal _ hκ.le, add_sub_add_left_eq_sub] at this
    simp only [Prod.norm_mk, norm_zero]
    refine max_le ((hto _).trans ?_) (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this hG.le
  have hΦ0 : ‖Φ 0‖ ≤ G * ‖N (p i)‖ := by
    simp only [hΦ, gluedMap, ZeroMemClass.coe_zero, add_zero, Prod.fst_zero, Prod.snd_zero,
      map_zero, Prod.norm_def, norm_zero, max_self]
    exact max_le (hto _) (by positivity)
  have hΦ0' : 2 * K * ‖Φ 0‖ ≤ min δ (r / 2) :=
    (mul_le_mul_of_nonneg_left hΦ0 (by positivity)).trans hdef
  obtain ⟨η, hη, hzero, huniq⟩ := FloerAnalysis.GLUB.existsUnique_zero happ' hEK
    (by rw [Real.coe_toNNReal _ (by positivity)]; exact hKκ) (hΦ0'.trans (min_le_right _ _))
  simp only [hΦ, Prod.mk_eq_zero] at hzero
  refine ⟨η, hη.trans (hΦ0'.trans (min_le_left _ _)), hzero, fun ζ hζ h₁ h₂ hrem => ?_⟩
  have hΦζ : Φ ζ = 0 := by simp [hΦ, hζ, h₁, h₂]
  refine huniq ζ ((FloerAnalysis.GLUB.norm_le_of_absorption (δ := G * κ) hEK hΦζ ?_ hKκ).trans
    (hΦ0'.trans (min_le_right _ _))) hΦζ
  have := hdiff ζ 0
  rw [sub_zero] at this
  rw [this]
  simp only [ZeroMemClass.coe_zero, add_zero, sub_zero, Prod.norm_mk, norm_zero]
  refine max_le ((hto _).trans ?_) (by positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hrem hG.le

end BorderedFloer.Strips.Gluing
