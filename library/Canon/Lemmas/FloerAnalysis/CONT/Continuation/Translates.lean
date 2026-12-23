/-
The translates of a family of paths that joins two paths, with the two paths as their limits.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FloerAnalysis.CPT.Rigidity
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The translates of a joining family

A family `K` of paths that joins `J₀` to `J₁`, seen from the time `r`, is the family `K (t + r)`.
For `r → -∞` and `r → +∞` it becomes the path `J₀` and the path `J₁`, so the translates, indexed
by the extended reals, form a compact family of structures over the strip.  It has bounded
derivatives and uniformly totally real boundary conditions, and the corners that are tamed for
all times are tamed for it: the hypotheses of compactness.

## Main definitions

* `FloerAnalysis.Continuation.translates K J₀ J₁ r`: the translate by `r`.

## Main results

* `FloerAnalysis.Continuation.translates_shift`: a translate of a translate.
* `FloerAnalysis.Continuation.IsPathJoining.tendsto_translates`: continuity in `r`.
* `FloerAnalysis.Continuation.IsPathJoining.isStructureFamily_translates`,
  `FloerAnalysis.Continuation.IsPathJoining.isTamedCorner_translates`: the hypotheses of
  compactness.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology Pointwise

open HeegaardFloer (EndomorphismPath IsAlmostComplexPath)
open HeegaardFloer.PathCoefficients (coefficients)

noncomputable section

namespace FloerAnalysis.Continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {K : ℝ → EndomorphismPath 𝓘(ℝ, E) X}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, E) X} {T : ℝ}

/-- The family `K` seen from the extended time `r`: at the point `(s, t)` it is the structure
`K (t + r) s`, and `J₀ s`, `J₁ s` for the two infinite values of `r`. -/
def translates (K : ℝ → EndomorphismPath 𝓘(ℝ, E) X) (J₀ J₁ : EndomorphismPath 𝓘(ℝ, E) X)
    (r : EReal) : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  fun z => (EReal.rec (motive := fun _ => EndomorphismPath 𝓘(ℝ, E) X) J₀ (fun a => K (z.2 + a))
    J₁ r) z.1

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The translate by `0` is the family itself. -/
theorem translates_zero : translates K J₀ J₁ ((0 : ℝ) : EReal) = pointFamily K := by
  funext z
  simp only [translates, pointFamily, EReal.rec_coe, add_zero]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The translate by `-∞` is the first path. -/
theorem translates_bot : translates K J₀ J₁ ⊥ = fun z => J₀ z.1 := rfl

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The translate by `+∞` is the second path. -/
theorem translates_top : translates K J₀ J₁ ⊤ = fun z => J₁ z.1 := rfl

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A translate of a translate is the translate by the sum. -/
theorem translates_shift (r : EReal) (τ : ℝ) :
    (fun z => translates K J₀ J₁ r (z.1, z.2 + τ)) = translates K J₀ J₁ (r + (τ : EReal)) := by
  funext z
  induction r using EReal.rec with
  | bot => simp [translates]
  | top => simp [translates]
  | coe a => simp only [translates, ← EReal.coe_add, EReal.rec_coe, add_assoc, add_comm τ a]

/-- A family constant beyond `T` is constant beyond every larger time. -/
theorem IsPathJoining.mono (h : IsPathJoining K J₀ J₁ T) {S : ℝ} (hS : T ≤ S) :
    IsPathJoining K J₀ J₁ S :=
  ⟨h.isPath, fun t ht => h.eq_bot t (by linarith), fun t ht => h.eq_top t (hS.trans ht),
    h.contDiffOn⟩

/-- The path at a time is the path at the nearest time of `[-S, S]`. -/
theorem IsPathJoining.apply_clamp (h : IsPathJoining K J₀ J₁ T) {S : ℝ} (hS : T ≤ S)
    (hS0 : 0 ≤ S) (t : ℝ) : K (max (-S) (min S t)) = K t := by
  rcases le_total t (-S) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1, (h.mono hS).eq_bot _ le_rfl,
      (h.mono hS).eq_bot _ h1]
  rcases le_total S t with h2 | h2
  · rw [min_eq_left h2, max_eq_right (by linarith), (h.mono hS).eq_top _ le_rfl,
      (h.mono hS).eq_top _ h2]
  rw [min_eq_right h2, max_eq_right h1]

/-- At each point a translate is one of the paths of a compact interval of times. -/
theorem IsPathJoining.exists_translates_eq (h : IsPathJoining K J₀ J₁ T) (r : EReal) (z : ℝ × ℝ) :
    ∃ τ ∈ Icc (-max T 0) (max T 0), translates K J₀ J₁ r z = K τ z.1 := by
  have hS : T ≤ max T 0 := le_max_left _ _
  have hS0 : (0 : ℝ) ≤ max T 0 := le_max_right _ _
  induction r using EReal.rec with
  | bot =>
    refine ⟨-max T 0, ⟨le_rfl, by linarith⟩, ?_⟩
    rw [(h.mono hS).eq_bot _ le_rfl]
    rfl
  | top =>
    refine ⟨max T 0, ⟨by linarith, le_rfl⟩, ?_⟩
    rw [(h.mono hS).eq_top _ le_rfl]
    rfl
  | coe a =>
    exact ⟨_, ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
      congrFun (h.apply_clamp hS hS0 (z.2 + a)).symm z.1⟩

/-- The restriction of the family to an interval of times is continuous for the `C^∞` topology. -/
theorem IsPathJoining.continuous_restrict (h : IsPathJoining K J₀ J₁ T) (S : ℝ) :
    Continuous fun t : Icc (-S) S => K t :=
  (continuousOn_univ.1 (continuousOn_smoothFamily isOpen_univ h.contDiffOn)).comp
    continuous_subtype_val

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The coefficients of the family in a chart are smooth functions of the time, of `s` and of the
coordinates. -/
theorem IsPathJoining.contDiffOn_timeCoeff (h : IsPathJoining K J₀ J₁ T)
    {φ : OpenPartialHomeomorph X E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) :
    ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × E) => chartCoeff φ (pathFamily K a.1) ((a.2.1, 0), a.2.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target)) := by
  refine contDiffOn_of_locally_contDiffOn fun a ha => ?_
  obtain ⟨t₀, s₀, y₀⟩ := a
  set x₀ := φ.symm y₀ with hx₀
  set ψ := chartAt E x₀ with hψ
  have hψa : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas x₀
  set g : E → E := ψ ∘ φ.symm with hg
  refine ⟨univ ×ˢ (univ ×ˢ chartOverlap φ ψ),
    isOpen_univ.prod (isOpen_univ.prod (isOpen_chartOverlap φ ψ)),
    ⟨mem_univ _, mem_univ _, ha.2.2, mem_chart_source E x₀⟩, ?_⟩
  set B : Set (ℝ × (ℝ × E)) :=
    univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target) ∩ univ ×ˢ (univ ×ˢ chartOverlap φ ψ)
  have hy : ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × E) => a.2.2) B :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hmem : MapsTo (fun a : ℝ × (ℝ × E) => a.2.2) B (chartOverlap φ ψ) :=
    fun a ha => ha.2.2.2
  have h1 := (contDiffOn_chartConjugation hφ hψa).comp hy hmem
  have h2 : ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × E) => coefficients (K a.1) x₀ (a.2.1, g a.2.2))
      B := by
    refine (h.contDiffOn x₀).comp (contDiff_fst.contDiffOn.prodMk
      (((contDiff_fst.comp contDiff_snd).contDiffOn).prodMk
        ((contDiffOn_chartChange hφ hψa).comp hy hmem))) fun a ha => ?_
    exact ⟨mem_univ _, ha.1.2.1, by simpa using (change_mem_chartOverlap (hmem ha)).1⟩
  refine (h1.clm_apply h2).congr fun a ha => ?_
  rw [chartCoeff_change hφ hψa _ _ (hmem ha), chartCoeff_chartAt, pathInChart_eq_coefficients]
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] in
/-- The coefficients of a translate at a point are those of the path of one time. -/
theorem chartCoeff_translates_eq (φ : OpenPartialHomeomorph X E) {r : EReal} {z : ℝ × ℝ} {τ : ℝ}
    (hτ : translates K J₀ J₁ r z = K τ z.1) (t : ℝ) (y : E) :
    chartCoeff φ (translates K J₀ J₁ r) (z, y) = chartCoeff φ (pathFamily K τ) ((z.1, t), y) := by
  simp only [chartCoeff, pathFamily, hτ]
  rfl

omit [FiniteDimensional ℝ E] in
/-- **The translates depend continuously on the extended time**, continuously in the point. -/
theorem IsPathJoining.tendsto_translates (h : IsPathJoining K J₀ J₁ T) {r : ℕ → EReal} {a : EReal}
    (hr : Tendsto r atTop (𝓝 a)) (x : X) {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    {y : E} (hy : y ∈ (chartAt E x).target) :
    Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (translates K J₀ J₁ (r p.1)) (z, p.2))
      (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (translates K J₀ J₁ a) (z, y))) := by
  set φ := chartAt E x with hφ
  set S := max T 0
  have hS : T ≤ S := le_max_left _ _
  -- the time of the translate at the point
  set θ : EReal → ℝ := fun b => EReal.rec (motive := fun _ => ℝ) (-S)
    (fun c => max (-S) (min S (z.2 + c))) S b with hθ
  have hθeq : ∀ b, translates K J₀ J₁ b z = K (θ b) z.1 := fun b => by
    induction b using EReal.rec with
    | bot => simp [hθ, translates, (h.mono hS).eq_bot (-S) le_rfl]
    | top => simp [hθ, translates, (h.mono hS).eq_top S le_rfl]
    | coe c =>
      simp only [hθ, EReal.rec_coe]
      exact congrFun (h.apply_clamp hS (le_max_right _ _) _).symm z.1
  have hS0 : (0 : ℝ) ≤ S := le_max_right _ _
  have hθlim : Tendsto (fun n => θ (r n)) atTop (𝓝 (θ a)) := by
    induction a using EReal.rec with
    | bot =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [EReal.tendsto_nhds_bot_iff_real.1 hr (-S - z.2)] with n hn
      revert hn
      induction r n using EReal.rec with
      | bot => exact fun _ => rfl
      | top => exact fun hn => absurd hn not_top_lt
      | coe c =>
        intro hn
        have hc : z.2 + c ≤ -S := by linarith [EReal.coe_lt_coe_iff.1 hn]
        simp only [hθ, EReal.rec_bot, EReal.rec_coe]
        rw [min_eq_right (by linarith), max_eq_left hc]
    | top =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [EReal.tendsto_nhds_top_iff_real.1 hr (S - z.2)] with n hn
      revert hn
      induction r n using EReal.rec with
      | bot => exact fun hn => absurd hn not_lt_bot
      | top => exact fun _ => rfl
      | coe c =>
        intro hn
        have hc : S ≤ z.2 + c := by linarith [EReal.coe_lt_coe_iff.1 hn]
        simp only [hθ, EReal.rec_top, EReal.rec_coe]
        rw [min_eq_left hc, max_eq_right (by linarith)]
    | coe c =>
      have hto := (EReal.tendsto_toReal (EReal.coe_ne_top c) (EReal.coe_ne_bot c)).comp hr
      have hcl : Continuous fun b : ℝ => max (-S) (min S (z.2 + b)) := by fun_prop
      refine ((hcl.tendsto c).comp hto).congr' ?_
      filter_upwards [hr.eventually_ne (EReal.coe_ne_top c),
        hr.eventually_ne (EReal.coe_ne_bot c)] with n h1 h2
      simp only [Function.comp_apply]
      conv_rhs => rw [← EReal.coe_toReal h1 h2]
      rfl
  have hcont := (h.contDiffOn_timeCoeff (IsManifold.chart_mem_maximalAtlas x)).continuousOn
    (θ a, (z.1, y)) ⟨mem_univ _, hz.1, hy⟩
  have hpair : Tendsto (fun p : ℕ × E => (θ (r p.1), (z.1, p.2))) (atTop ×ˢ 𝓝 y)
      (𝓝[univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target)] (θ a, (z.1, y))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hθlim.comp tendsto_fst).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_snd), ?_⟩
    filter_upwards [(φ.open_target.eventually_mem hy).prod_inr atTop] with p hp
    exact ⟨mem_univ _, hz.1, hp⟩
  rw [chartCoeff_translates_eq φ (hθeq a) 0]
  exact (hcont.tendsto.comp hpair).congr fun p =>
    (chartCoeff_translates_eq φ (hθeq (r p.1)) 0 p.2).symm

/-- On a piece of a chart the coefficients of the family have derivatives bounded for all
times. -/
theorem IsPathJoining.hasUniformDerivBounds_timeCoeff (h : IsPathJoining K J₀ J₁ T)
    {φ : OpenPartialHomeomorph X E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {y : E} {r : ℝ}
    (hr : 0 < r) (hsub : closedBall y r ⊆ φ.target) :
    HasUniformDerivBounds ⊤
      (fun (_ : Unit) (a : ℝ × (ℝ × E)) => chartCoeff φ (pathFamily K a.1) ((a.2.1, 0), a.2.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ closedBall y r)) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  set G : ℝ × (ℝ × E) → E →L[ℝ] E :=
    fun a => chartCoeff φ (pathFamily K a.1) ((a.2.1, 0), a.2.2) with hG
  set B : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ closedBall y r with hB
  have hBc : IsCompact B := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hBu : UniqueDiffOn ℝ B := (uniqueDiffOn_Icc zero_lt_one).prod
    (uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨y, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ hr)⟩)
  have hu : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ B) := uniqueDiffOn_univ.prod hBu
  have hGd : ContDiffOn ℝ ∞ G (univ ×ˢ B) :=
    (h.contDiffOn_timeCoeff hφ).mono (prod_mono subset_rfl (prod_mono subset_rfl hsub))
  set S := max T 0 + 2 with hS
  have hTS : T ≤ S - 2 := by rw [hS]; simp
  have hS2 : (2 : ℝ) ≤ S := by rw [hS]; simp
  refine ⟨fun _ => hGd, fun k _ => ?_⟩
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -S) (b := S)).prod hBc).exists_bound_of_continuousOn
    ((hGd.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top) hu).mono
      (prod_mono (subset_univ _) subset_rfl))
  refine ⟨C, fun _ a ha => ?_⟩
  -- beyond the interval the derivatives are those of a time in it
  have hmove : ∀ (O : Set ℝ) (c : ℝ), IsOpen O → a.1 ∈ O →
      (∀ t ∈ O, K t = K (t + c)) → a.1 + c ∈ Icc (-S) S →
        ‖iteratedFDerivWithin ℝ k G (univ ×ˢ B) a‖ ≤ C := fun O c hO haO heq hc => by
    have hev : G =ᶠ[𝓝[univ ×ˢ B] a] fun b => G (b + (c, 0)) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hO.preimage continuous_fst).mem_nhds haO)]
        with b hb
      rw [show b + ((c, 0) : ℝ × (ℝ × E)) = (b.1 + c, b.2) from Prod.ext rfl (add_zero b.2)]
      simp [hG, pathFamily, chartCoeff, heq _ hb]
      rfl
    rw [hev.iteratedFDerivWithin_eq (hev.eq_of_nhdsWithin ha) k,
      iteratedFDerivWithin_comp_add_right]
    have hvadd : ((c, 0) : ℝ × (ℝ × E)) +ᵥ (univ : Set ℝ) ×ˢ B = univ ×ˢ B := by
      ext b
      simp [mem_vadd_set_iff_neg_vadd_mem]
    rw [hvadd]
    exact hC _ ⟨by simpa using hc, by simpa using ha.2⟩
  rcases lt_or_ge a.1 (-S) with h1 | h1
  · refine hmove (Iio (a.1 + 1)) (-S - a.1) isOpen_Iio (mem_Iio.2 (by linarith))
      (fun t ht => ?_) ⟨by linarith, by linarith⟩
    rw [h.eq_bot t (by linarith [mem_Iio.1 ht]), h.eq_bot _ (by linarith [mem_Iio.1 ht])]
  rcases le_or_gt a.1 S with h2 | h2
  · exact hC a ⟨⟨h1, h2⟩, ha.2⟩
  · refine hmove (Ioi (a.1 - 1)) (S - a.1) isOpen_Ioi (mem_Ioi.2 (by linarith))
      (fun t ht => ?_) ⟨by linarith, by linarith⟩
    rw [h.eq_top t (by linarith [mem_Ioi.1 ht]), h.eq_top _ (by linarith [mem_Ioi.1 ht])]

/-- **The translates are a family for compactness**, when at every time the two subspaces of a
straightening chart are totally real. -/
theorem IsPathJoining.isStructureFamily_translates (h : IsPathJoining K J₀ J₁ T) {T₀ T₁ : Set X}
    (h₀ : ∀ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E), IsStraightened φ L T₀ →
      ∀ (t : ℝ), ∀ y ∈ φ.target, y ∈ L → ∀ v ∈ L,
        chartCoeff φ (pathFamily K t) ((0, 0), y) v ∈ L → v = 0)
    (h₁ : ∀ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E), IsStraightened φ L T₁ →
      ∀ (t : ℝ), ∀ y ∈ φ.target, y ∈ L → ∀ v ∈ L,
        chartCoeff φ (pathFamily K t) ((1, 0), y) v ∈ L → v = 0) :
    IsStructureFamily T₀ T₁ (translates K J₀ J₁) := by
  have hP := isStructureFamily_pathFamily (P := fun t : Icc (-max T 0) (max T 0) => K t)
    (h.continuous_restrict _) (fun t => h.isPath t)
    (fun φ L hφ t => h₀ φ L hφ t) (fun φ L hφ t => h₁ φ L hφ t)
  refine ⟨fun r z hz x v => ?_, fun φ hφ y r hr hsub => ?_, fun φ L hφ C hC hCc => ?_,
    fun φ L hφ C hC hCc => ?_⟩
  · obtain ⟨τ, -, hτ⟩ := h.exists_translates_eq r z
    rw [hτ]
    exact (h.isPath τ).1 z.1 hz.1 x v
  · have : ProperSpace E := FiniteDimensional.proper_real E
    set A : (ℝ × ℝ) × E →L[ℝ] ℝ × (ℝ × E) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E)).prod
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) E)) with hA
    set A' : (ℝ × ℝ) × E →L[ℝ] ℝ × (ℝ × E) :=
      (0 : (ℝ × ℝ) × E →L[ℝ] ℝ).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E)).prod
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) E)) with hA'
    set L : EReal → (ℝ × ℝ) × E →L[ℝ] ℝ × (ℝ × E) :=
      fun q => EReal.rec (motive := fun _ => (ℝ × ℝ) × E →L[ℝ] ℝ × (ℝ × E)) A' (fun _ => A) A' q
      with hL
    set b : EReal → ℝ × (ℝ × E) := fun q => (EReal.rec (motive := fun _ => ℝ) (-max T 0)
      (fun c => c) (max T 0) q, 0) with hb
    have hcv : UniqueDiffOn ℝ (closedBall y r) := uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨y, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ hr)⟩
    refine (((h.hasUniformDerivBounds_timeCoeff hφ hr hsub).comp_index
      fun _ : EReal => ()).comp_affine
        (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc zero_lt_one).prod hcv))
        (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).prod hcv) L b
        (R := max ‖A‖ ‖A'‖) (fun q => ?_) fun q a ha => ?_).congr fun q a _ => ?_
    · induction q using EReal.rec with
      | bot => exact le_max_right _ _
      | top => exact le_max_right _ _
      | coe c => exact le_max_left _ _
    · induction q using EReal.rec <;> exact ⟨mem_univ _, by simpa [hL, hA, hA', hb] using ha.1.1,
        by simpa [hL, hA, hA', hb] using ha.2⟩
    · have hS := h.mono (le_max_left T 0)
      induction q using EReal.rec with
      | bot =>
        simp only
        rw [show b ⊥ + L ⊥ a = (-max T 0, a.1.1, a.2) by
          ext <;> simp [hL, hA', hb]]
        simp [chartCoeff, pathFamily, translates, hS.eq_bot _ le_rfl]
        rfl
      | top =>
        simp only
        rw [show b ⊤ + L ⊤ a = (max T 0, a.1.1, a.2) by
          ext <;> simp [hL, hA', hb]]
        simp [chartCoeff, pathFamily, translates, hS.eq_top _ le_rfl]
        rfl
      | coe c =>
        simp only
        rw [show b c + L c a = (a.1.2 + c, a.1.1, a.2) by
          ext <;> simp [hL, hA, hb, add_comm c]]
        simp [chartCoeff, pathFamily, translates]
        rfl
  · obtain ⟨c, hc⟩ := hP.totallyReal_zero φ L hφ C hC hCc
    refine ⟨c, fun r t v hv hvL u hu w hw => ?_⟩
    obtain ⟨τ, hτ, heq⟩ := h.exists_translates_eq r (0, t)
    rw [chartCoeff_translates_eq φ heq t]
    exact hc ⟨τ, hτ⟩ t v hv hvL u hu w hw
  · obtain ⟨c, hc⟩ := hP.totallyReal_one φ L hφ C hC hCc
    refine ⟨c, fun r t v hv hvL u hu w hw => ?_⟩
    obtain ⟨τ, hτ, heq⟩ := h.exists_translates_eq r (1, t)
    rw [chartCoeff_translates_eq φ heq t]
    exact hc ⟨τ, hτ⟩ t v hv hvL u hu w hw

omit [FiniteDimensional ℝ E] in
/-- A corner that is tamed for the paths of the times in the interval is tamed for all the
translates. -/
theorem IsPathJoining.isTamedCorner_translates (h : IsPathJoining K J₀ J₁ T) {T₀ T₁ : Set X}
    {x : X} (hx : IsTamedCorner T₀ T₁
      (pathFamily fun t : Icc (-max T 0) (max T 0) => K t) x) :
    IsTamedCorner T₀ T₁ (translates K J₀ J₁) x := by
  obtain ⟨φ, L₀, L₁, Ω, c, r, hxs, hx0, h₀, h₁, hΩ, hΩ₀, hΩ₁, hc, hr, hrT, htame⟩ := hx
  refine ⟨φ, L₀, L₁, Ω, c, r, hxs, hx0, h₀, h₁, hΩ, hΩ₀, hΩ₁, hc, hr, hrT,
    fun q z hz y hy v => ?_⟩
  obtain ⟨τ, hτ, heq⟩ := h.exists_translates_eq q z
  rw [chartCoeff_translates_eq φ heq z.2]
  exact htame ⟨τ, hτ⟩ z hz y hy v

end FloerAnalysis.Continuation
