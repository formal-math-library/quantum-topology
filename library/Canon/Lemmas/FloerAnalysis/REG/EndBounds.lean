/-
Bounds on all derivatives at an end of a strip.
-/
import Canon.Lemmas.FloerAnalysis.REG.EdgeRegularity
import Canon.Lemmas.FloerAnalysis.REG.DecayDerivatives

/-!
# All derivatives are bounded at an end

A solution of `∂u/∂s + A (s, u) ∂u/∂t = 0` on a half strip that is continuous up to the edges,
satisfies linear conditions on both edges and tends to `0` has, further along the half strip, all
derivatives bounded up to both edges.  Both edges are treated by the same argument, the edge
`s = 1` after the reflection `s ↦ 1 - s`; the translates of the solution along the half strip form
an edge family.
-/

open Set Filter Metric
open scoped ContDiff Topology

namespace FloerAnalysis

/-- On a set with unique derivatives the positive order derivatives of an affine map whose linear
part has norm at most one have norm at most one. -/
theorem norm_iteratedFDerivWithin_affine_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Φ : X →L[ℝ] Y) (hΦ : ‖Φ‖ ≤ 1) (c : Y) {s : Set X}
    (hs : UniqueDiffOn ℝ s) {x : X} (hx : x ∈ s) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedFDerivWithin ℝ n (fun y => c + Φ y) s x‖ ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [← norm_iteratedFDerivWithin_fderivWithin hs hx]
  have hfd : EqOn (fderivWithin ℝ (fun y => c + Φ y) s) (fun _ => Φ) s := fun y hy =>
    (Φ.hasFDerivWithinAt.const_add c).fderivWithin (hs y hy)
  rw [iteratedFDerivWithin_congr hfd hx]
  rcases eq_or_ne m 0 with rfl | hm
  · rwa [norm_iteratedFDerivWithin_zero]
  · rw [iteratedFDerivWithin_const_of_ne hm]
    simp

/-- Transfer of smoothness and bounds: if near `x` the map `u` is a map `g` after an affine map
with linear part of norm at most one, it inherits the bounds of `g`. -/
theorem contDiffWithinAt_and_norm_le_of_affine {X Y G : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {u : X → G} {g : Y → G} {s U : Set X} {t : Set Y} {x : X}
    (hs : UniqueDiffOn ℝ s) (hU : IsOpen U) (hx : x ∈ s ∩ U) (Φ : X →L[ℝ] Y) (hΦ : ‖Φ‖ ≤ 1)
    (c : Y) (hst : MapsTo (fun y => c + Φ y) (s ∩ U) t) (ht : UniqueDiffOn ℝ t)
    (heq : EqOn u (fun y => g (c + Φ y)) (s ∩ U)) (hg : ContDiffOn ℝ ∞ g t) :
    ContDiffWithinAt ℝ ∞ u s x ∧ ∀ n : ℕ, ∀ C : ℝ,
      (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i g t (c + Φ x)‖ ≤ C) →
      ‖iteratedFDerivWithin ℝ n u s x‖ ≤ n.factorial * C := by
  have hφ : ContDiffOn ℝ ∞ (fun y => c + Φ y) (s ∩ U) :=
    (contDiff_const.add Φ.contDiff).contDiffOn
  have hsU := hs.inter hU
  refine ⟨?_, fun n C hC => ?_⟩
  · exact ((contDiffWithinAt_inter (hU.mem_nhds hx.2)).1
      (((hg.comp hφ hst).congr heq) x hx))
  · rw [← iteratedFDerivWithin_inter_open hU hx.2, iteratedFDerivWithin_congr heq hx]
    have h := norm_iteratedFDerivWithin_comp_le (n := n) hg hφ (WithTop.coe_le_coe.2 le_top) ht hsU
      hst hx hC (D := 1) fun i hi _ => by
        rw [one_pow]
        exact norm_iteratedFDerivWithin_affine_le Φ hΦ c hsU hx hi
    simpa [Function.comp_def] using h

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The equation, the condition on the edge `s = 0` and the limit at the end of a half strip. -/
structure IsEndSolution (P : E →L[ℝ] W) (O : Set E) (A : ℝ × E → E →L[ℝ] E) (R : ℝ)
    (u : ℝ × ℝ → E) : Prop where
  isOpen_range : IsOpen O
  zero_mem : (0 : E) ∈ O
  contDiffOn_coeff : ContDiffOn ℝ ∞ A (Icc 0 1 ×ˢ O)
  sq_apply : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ O, ∀ v, A x (A x v) = -v
  injective : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, P v = 0 → P (A (s, 0) v) = 0 → v = 0
  continuousOn : ContinuousOn u (halfStrip R)
  contDiffOn : ContDiffOn ℝ ∞ u (Ioo 0 1 ×ˢ Ioi R)
  equation : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R,
    dirDeriv (1, 0) u z + A (z.1, u z) (dirDeriv (0, 1) u z) = 0
  boundary : ∀ t, R ≤ t → P (u (0, t)) = 0
  tendsto : ∀ ε > 0, ∃ R', ∀ p ∈ halfStrip R', ‖u p‖ ≤ ε

/-- The linear part of `s ↦ 1 - s` on the plane. -/
def reflectPart : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem reflectPart_apply (p : ℝ × ℝ) : reflectPart p = (-p.1, p.2) := rfl

theorem norm_reflectPart_le : ‖reflectPart‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul, reflectPart_apply, Prod.norm_def, Prod.norm_def, norm_neg]

/-- The solution read with `1 - s` in the place of `s`. -/
def reflectStrip (u : ℝ × ℝ → E) : ℝ × ℝ → E := fun p => u (1 - p.1, p.2)

/-- The coefficient of the equation of the reflected solution. -/
def reflectCoeff (A : ℝ × E → E →L[ℝ] E) : ℝ × E → E →L[ℝ] E := fun x => -A (1 - x.1, x.2)

/-- The derivative of the reflected map. -/
theorem fderiv_reflectStrip {u : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u (1 - p.1, p.2)) :
    fderiv ℝ (reflectStrip u) p = (fderiv ℝ u (1 - p.1, p.2)).comp reflectPart := by
  have hφ : HasFDerivAt (fun q : ℝ × ℝ => ((1 : ℝ) - q.1, q.2)) reflectPart p :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub 1).prodMk hasFDerivAt_snd
  exact (hu.hasFDerivAt.comp p hφ).fderiv

namespace IsEndSolution

variable {P : E →L[ℝ] W} {O : Set E} {A : ℝ × E → E →L[ℝ] E} {R : ℝ} {u : ℝ × ℝ → E}

theorem differentiableAt (h : IsEndSolution P O A R u) {z : ℝ × ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R) : DifferentiableAt ℝ u z :=
  (h.contDiffOn.differentiableOn (by simp)).differentiableAt
    ((isOpen_Ioo.prod isOpen_Ioi).mem_nhds hz)

/-- With a condition at the other edge the reflected solution is an end solution as well. -/
theorem reflect {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] {Q : E →L[ℝ] W'}
    (h : IsEndSolution P O A R u)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, Q v = 0 → Q (A (s, 0) v) = 0 → v = 0)
    (hedge : ∀ t, R ≤ t → Q (u (1, t)) = 0) :
    IsEndSolution Q O (reflectCoeff A) R (reflectStrip u) where
  isOpen_range := h.isOpen_range
  zero_mem := h.zero_mem
  contDiffOn_coeff :=
    (h.contDiffOn_coeff.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun x hx => ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, hx.2⟩).neg
  sq_apply x hx v := by
    simp [reflectCoeff, h.sq_apply (1 - x.1, x.2)
      ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, hx.2⟩]
  injective s hs v h1 h2 := hinj (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ v h1 (by
    simpa [reflectCoeff] using h2)
  continuousOn := h.continuousOn.comp (by fun_prop) fun p hp =>
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  contDiffOn := h.contDiffOn.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  equation z hz := by
    have hz' : (1 - z.1, z.2) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R :=
      ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩
    have hf := fderiv_reflectStrip (h.differentiableAt hz')
    have h1 : reflectPart (1, 0) = -((1 : ℝ), (0 : ℝ)) := by simp [reflectPart_apply]
    have h2 : reflectPart (0, 1) = ((0 : ℝ), (1 : ℝ)) := by simp [reflectPart_apply]
    have he := h.equation _ hz'
    simp only [dirDeriv] at he ⊢
    rw [hf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2, map_neg,
      reflectCoeff, neg_apply]
    simp only [reflectStrip]
    rw [← neg_add, he, neg_zero]
  boundary t ht := by simpa [reflectStrip] using hedge t ht
  tendsto ε hε := (h.tendsto ε hε).imp fun R' hR' p hp => hR' _
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩

/-- Far along the half strip the translates of an end solution form an edge family. -/
theorem exists_isEdgeFamily [FiniteDimensional ℝ E] (h : IsEndSolution P O A R u) :
    ∃ δ > 0, ∃ R₀ ≥ R + 1, IsEdgeFamily P (ball (0 : E) δ) 1 1
      (fun (_ : Ici R₀) x => A (x.1.1, x.2)) (fun _ _ => 0)
      (fun T z => u (z.1, z.2 + (T : ℝ))) := by
  obtain ⟨U, hU, hKU, c, -, hb⟩ := exists_isOpen_injective_bound P
    h.contDiffOn_coeff.continuousOn
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_singleton (x := (0 : E))))
    (Set.prod_mono Subset.rfl (singleton_subset_iff.2 h.zero_mem))
    (fun x hx v => by
      rw [show x = (x.1, 0) from Prod.ext rfl (mem_singleton_iff.1 hx.2)]
      exact h.injective x.1 hx.1 v)
  obtain ⟨δ₁, hδ₁, hδU⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open
    hU hKU
  obtain ⟨δ₂, hδ₂, hδO⟩ := Metric.isOpen_iff.1 h.isOpen_range 0 h.zero_mem
  obtain ⟨δ, hδ, hd1, hd2⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ < δ₂ :=
    ⟨min δ₁ δ₂ / 2, by positivity,
      (half_le_self (by positivity)).trans (min_le_left _ _),
      (half_lt_self (by positivity)).trans_le (min_le_right _ _)⟩
  obtain ⟨R', hR'⟩ := h.tendsto (δ / 2) (by positivity)
  refine ⟨δ, hδ, max (R + 1) (R' + 1), le_max_left _ _, ?_⟩
  have hball : closedBall (0 : E) δ ⊆ O := (closedBall_subset_ball hd2).trans hδO
  have hcl : closedRect 1 1 ×ˢ ball (0 : E) δ ⊆ closedRect 1 1 ×ˢ closedBall (0 : E) δ :=
    Set.prod_mono Subset.rfl ball_subset_closedBall
  have hmem : ∀ x ∈ closedRect 1 1 ×ˢ ball (0 : E) δ, (x.1.1, x.2) ∈ Icc (0 : ℝ) 1 ×ˢ O :=
    fun x hx => ⟨hx.1.1, hball (ball_subset_closedBall hx.2)⟩
  have hs := uniqueDiffOn_closedRect_prod (E := E) one_pos one_pos
    (isOpen_ball (x := (0 : E)) (ε := δ))
  have hT : ∀ T : Ici (max (R + 1) (R' + 1)), R + 1 ≤ (T : ℝ) ∧ R' + 1 ≤ (T : ℝ) := fun T =>
    ⟨(le_max_left _ _).trans T.2, (le_max_right _ _).trans T.2⟩
  have hshift : ∀ T : Ici (max (R + 1) (R' + 1)), ∀ z ∈ openRect 1 1,
      ((z.1, z.2 + (T : ℝ)) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R := fun T z hz =>
    ⟨hz.1, mem_Ioi.2 (by linarith [hz.2.1, (hT T).1])⟩
  exact
    { pos_left := one_pos
      pos_right := one_pos
      isOpen_range := isOpen_ball
      convex_range := convex_ball _ _
      isBounded_range := isBounded_ball
      coeff := HasUniformDerivBounds.of_contDiffOn_isCompact (t := closedRect 1 1 ×ˢ O)
        (h.contDiffOn_coeff.comp
          ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
          fun x hx => ⟨hx.1.1, hx.2⟩)
        (uniqueDiffOn_closedRect_prod one_pos one_pos h.isOpen_range)
        (isCompact_closedRect.prod (isCompact_closedBall (0 : E) δ))
        (Set.prod_mono Subset.rfl hball) hcl hs
      inhom := HasUniformDerivBounds.of_const (C := 0) fun _ => by simp
      sq_apply := fun _ x hx => h.sq_apply _ (hmem x hx)
      injective_bound := ⟨c, fun _ x hx => hb _ ⟨hδU (mem_thickening_iff.2
        ⟨(x.1.1, 0), ⟨hx.1.1, rfl⟩, by
          rw [Prod.dist_eq, dist_self]
          exact max_lt hδ₁ ((mem_ball.1 hx.2).trans_le hd1)⟩), hmem x hx⟩⟩
      continuousOn := fun T => h.continuousOn.comp (by fun_prop) fun z hz => by
        obtain ⟨h1, h2, -⟩ := hz
        exact ⟨h1, show R ≤ z.2 + (T : ℝ) by linarith [(hT T).1]⟩
      mapsTo := fun T z hz => by
        rw [mem_ball_zero_iff]
        exact (hR' (z.1, z.2 + (T : ℝ))
          ⟨hz.1, show R' ≤ z.2 + (T : ℝ) by linarith [hz.2.1, (hT T).2]⟩).trans_lt (by linarith)
      contDiffOn := fun T => h.contDiffOn.comp
        (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffOn (hshift T)
      equation := fun T z hz => by
        have hz' := hshift T z hz
        have hf : fderiv ℝ (fun q : ℝ × ℝ => u (q.1, q.2 + (T : ℝ))) z =
            fderiv ℝ u (z.1, z.2 + (T : ℝ)) := by
          have h' : (fun q : ℝ × ℝ => u (q.1, q.2 + (T : ℝ))) =
              fun q => u (q + ((0 : ℝ), (T : ℝ))) :=
            funext fun q => congrArg u (Prod.ext (add_zero q.1).symm rfl)
          rw [h', fderiv_comp_add_right]
          exact congrArg (fderiv ℝ u) (Prod.ext (add_zero z.1) rfl)
        simp only [dirDeriv, hf]
        exact h.equation _ hz'
      boundary := fun T t ht => h.boundary _ (by linarith [ht.1, (hT T).1]) }

/-- Far along the half strip the gradient is bounded on the half next to the edge `s = 0`. -/
theorem exists_gradient_bound [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (h : IsEndSolution P O A R u) :
    ∃ R₁ ≥ R, ∃ L : ℝ, ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < 1 / 2 → R₁ < p.2 → ‖fderiv ℝ u p‖ ≤ L := by
  obtain ⟨δ, hδ, R₀, hR₀, hfam⟩ := h.exists_isEdgeFamily
  obtain ⟨η, hη, L, hL⟩ := hfam.exists_gradient_bound_of_small
  obtain ⟨R', hR'⟩ := h.tendsto (η / (‖P‖ + 1)) (by positivity)
  refine ⟨max R₀ (R' + 1), le_trans (by linarith) (le_max_left _ _), L, fun p h0 h1 h2 => ?_⟩
  have hp0 : R₀ ≤ p.2 := (le_max_left _ _).trans h2.le
  have hpR : R' + 1 ≤ p.2 := (le_max_right _ _).trans h2.le
  have hg := hL ⟨p.2, hp0⟩ 0 1 one_pos le_rfl le_rfl (by norm_num) (fun z hz => by
    refine (P.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hR' (z.1, z.2 + p.2) ⟨hz.1, ?_⟩)
      (norm_nonneg _)).trans ?_)
    · show R' ≤ z.2 + p.2
      linarith [hz.2.1]
    · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg P]) (p.1, 0) ⟨⟨h0, h1⟩, by norm_num⟩
  rw [div_one] at hg
  have heq : (fun q : ℝ × ℝ => u (q.1, q.2 + p.2)) = fun q => u (q + ((0 : ℝ), p.2)) :=
    funext fun q => congrArg u (Prod.ext (add_zero q.1).symm rfl)
  simp only [heq, fderiv_comp_add_right] at hg
  simpa using hg

/-- If the gradient is bounded across a half strip, then further along the translates have bounded
derivatives of all orders up to the edge `s = 0`. -/
theorem exists_hasUniformDerivBounds [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (h : IsEndSolution P O A R u) {R₁ L : ℝ}
    (hL : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R₁, ‖fderiv ℝ u p‖ ≤ L) :
    ∃ R₂ ≥ R, HasUniformDerivBounds ⊤ (fun (T : Ici R₂) z => u (z.1, z.2 + (T : ℝ)))
      (closedRect (3 / 4) (1 / 2)) := by
  obtain ⟨δ, hδ, R₀, hR₀, hfam⟩ := h.exists_isEdgeFamily
  refine ⟨max R₀ (R₁ + 1), le_trans (by linarith) (le_max_left _ _), ?_⟩
  refine (hfam.comp_index fun T : Ici (max R₀ (R₁ + 1)) =>
    (⟨(T : ℝ), mem_Ici.2 ((le_max_left _ _).trans T.2)⟩ : Ici R₀)).hasUniformDerivBounds
    (L := L) (fun T z hz => ?_) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : (fun q : ℝ × ℝ => u (q.1, q.2 + (T : ℝ))) = fun q => u (q + ((0 : ℝ), (T : ℝ))) :=
    funext fun q => congrArg u (Prod.ext (add_zero q.1).symm rfl)
  simp only [heq, fderiv_comp_add_right]
  refine hL _ ⟨by simpa using hz.1, mem_Ioi.2 ?_⟩
  have hT : R₁ + 1 ≤ (T : ℝ) := (le_max_right _ _).trans T.2
  show R₁ < z.2 + (T : ℝ)
  linarith [hz.2.1]

end IsEndSolution

/-- A solution on a half strip with linear conditions on both edges that tends to `0` has, further
along, all derivatives bounded up to the edges. -/
theorem IsEndSolution.exists_hasBoundedDerivs [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    {P : E →L[ℝ] W} {Q : E →L[ℝ] W'} {O : Set E} {A : ℝ × E → E →L[ℝ] E} {R : ℝ}
    {u : ℝ × ℝ → E} (h : IsEndSolution P O A R u)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, Q v = 0 → Q (A (s, 0) v) = 0 → v = 0)
    (hedge : ∀ t, R ≤ t → Q (u (1, t)) = 0) :
    ∃ R' ≥ R, HasBoundedDerivs u R' := by
  have h' := h.reflect hinj hedge
  obtain ⟨R₁, hR₁, L, hL⟩ := h.exists_gradient_bound
  obtain ⟨R₁', -, L', hL'⟩ := h'.exists_gradient_bound
  set R₃ := max R₁ R₁' with hR₃
  set M := max L L' with hM
  have hout : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R₃, p.1 ≠ 1 / 2 → ‖fderiv ℝ u p‖ ≤ M := by
    intro p hp hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hL p hp.1.1 hlt ((le_max_left _ _).trans_lt hp.2)).trans (le_max_left _ _)
    · have hq : DifferentiableAt ℝ (reflectStrip u) (1 - p.1, p.2) :=
        h'.differentiableAt ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
          mem_Ioi.2 ((hR₁.trans (le_max_left _ _)).trans_lt hp.2)⟩
      have hu' : reflectStrip (reflectStrip u) = u := funext fun q => by simp [reflectStrip]
      have hf := fderiv_reflectStrip (p := p) hq
      rw [hu'] at hf
      rw [hf]
      refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_).trans (le_max_right L L')
      refine (mul_le_mul_of_nonneg_left norm_reflectPart_le (norm_nonneg _)).trans ?_
      rw [mul_one]
      exact hL' _ (by linarith [hp.1.2]) (show 1 - p.1 < 1 / 2 by linarith)
        ((le_max_right _ _).trans_lt hp.2)
  have hgrad : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R₃, ‖fderiv ℝ u p‖ ≤ M := by
    intro p hp
    by_cases hne : p.1 = 1 / 2
    · have hRp : R < p.2 := (hR₁.trans (le_max_left _ _)).trans_lt hp.2
      have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioi R) := isOpen_Ioo.prod isOpen_Ioi
      have hcont : ContinuousAt (fderiv ℝ u) p :=
        (h.contDiffOn.continuousOn_fderiv_of_isOpen hopen
          (WithTop.coe_le_coe.2 le_top)).continuousAt (hopen.mem_nhds ⟨hp.1, hRp⟩)
      have hpath : Tendsto (fun r : ℝ => (r, p.2)) (𝓝[<] p.1) (𝓝 p) :=
        ((Continuous.prodMk_left p.2).tendsto p.1).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto ((hcont.tendsto.comp hpath).norm) ?_
      filter_upwards [Ioo_mem_nhdsLT hp.1.1] with r hr
      exact hout (r, p.2) ⟨⟨hr.1, hr.2.trans hp.1.2⟩, hp.2⟩ (by linarith [hr.2] : r < 1 / 2).ne
    · exact hout p hp hne
  have hrefl : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R₃, ‖fderiv ℝ (reflectStrip u) p‖ ≤ M := by
    intro p hp
    have hp' : (1 - p.1, p.2) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R₃ :=
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
    rw [fderiv_reflectStrip (h.differentiableAt
      ⟨hp'.1, mem_Ioi.2 ((hR₁.trans (le_max_left _ _)).trans_lt hp'.2)⟩)]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left norm_reflectPart_le (norm_nonneg _)).trans
      ((mul_one _).trans_le (hgrad _ hp'))
  obtain ⟨R₂, hR₂, hb⟩ := h.exists_hasUniformDerivBounds hgrad
  obtain ⟨R₂', -, hb'⟩ := h'.exists_hasUniformDerivBounds hrefl
  set R' := max R₂ R₂' with hR'
  refine ⟨R', hR₂.trans (le_max_left _ _), ?_⟩
  have hs := uniqueDiffOn_halfStrip R'
  have ht := uniqueDiffOn_closedRect (a := 3 / 4) (b := 1 / 2) (by norm_num) (by norm_num)
  have key : ∀ p ∈ halfStrip R', ContDiffWithinAt ℝ ∞ u (halfStrip R') p ∧
      ∀ n : ℕ, ∀ C : ℝ,
        (∀ i ≤ n, ∀ T : Ici R₂, ∀ z ∈ closedRect (3 / 4) (1 / 2),
          ‖iteratedFDerivWithin ℝ i (fun q => u (q.1, q.2 + (T : ℝ)))
            (closedRect (3 / 4) (1 / 2)) z‖ ≤ C) →
        (∀ i ≤ n, ∀ T : Ici R₂', ∀ z ∈ closedRect (3 / 4) (1 / 2),
          ‖iteratedFDerivWithin ℝ i (fun q => reflectStrip u (q.1, q.2 + (T : ℝ)))
            (closedRect (3 / 4) (1 / 2)) z‖ ≤ C) →
        ‖iteratedFDerivWithin ℝ n u (halfStrip R') p‖ ≤ n.factorial * C := by
    intro p hp
    rcases le_or_gt p.1 (1 / 2) with hle | hgt
    · set T : Ici R₂ := ⟨p.2, mem_Ici.2 ((le_max_left R₂ R₂').trans hp.2)⟩
      set U : Set (ℝ × ℝ) := Iio (3 / 4) ×ˢ Ioo (p.2 - 1 / 2) (p.2 + 1 / 2) with hU
      have hx : p ∈ halfStrip R' ∩ U :=
        ⟨hp, mem_Iio.2 (by linarith), by linarith, by linarith⟩
      have hst : MapsTo (fun q : ℝ × ℝ => ((0 : ℝ), -p.2) + ContinuousLinearMap.id ℝ (ℝ × ℝ) q)
          (halfStrip R' ∩ U) (closedRect (3 / 4) (1 / 2)) := fun q hq => by
        obtain ⟨⟨⟨h1, -⟩, -⟩, h3, h4, h5⟩ := hq
        simp only [closedRect, mem_prod, mem_Icc, ContinuousLinearMap.id_apply, Prod.fst_add,
          Prod.snd_add, zero_add]
        exact ⟨⟨h1, h3.le⟩, by linarith, by linarith⟩
      obtain ⟨hc, hn⟩ := contDiffWithinAt_and_norm_le_of_affine (u := u)
        (g := fun q => u (q.1, q.2 + (T : ℝ))) hs (isOpen_Iio.prod isOpen_Ioo) hx
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) ContinuousLinearMap.norm_id_le ((0 : ℝ), -p.2) hst ht
        (fun q _ => congrArg u (Prod.ext (by simp) (by simp [T]))) (hb.1 T)
      exact ⟨hc, fun n C hC _ => hn n C fun i hi => hC i hi T _ (hst hx)⟩
    · set T : Ici R₂' := ⟨p.2, mem_Ici.2 ((le_max_right R₂ R₂').trans hp.2)⟩
      set U : Set (ℝ × ℝ) := Ioi (1 / 4) ×ˢ Ioo (p.2 - 1 / 2) (p.2 + 1 / 2) with hU
      have hx : p ∈ halfStrip R' ∩ U :=
        ⟨hp, mem_Ioi.2 (by linarith), by linarith, by linarith⟩
      have hst : MapsTo (fun q : ℝ × ℝ => ((1 : ℝ), -p.2) + reflectPart q)
          (halfStrip R' ∩ U) (closedRect (3 / 4) (1 / 2)) := fun q hq => by
        obtain ⟨⟨⟨-, h2⟩, -⟩, h3, h4, h5⟩ := hq
        rw [mem_Ioi] at h3
        simp only [closedRect, mem_prod, mem_Icc, reflectPart_apply, Prod.fst_add, Prod.snd_add]
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      obtain ⟨hc, hn⟩ := contDiffWithinAt_and_norm_le_of_affine (u := u)
        (g := fun q => reflectStrip u (q.1, q.2 + (T : ℝ))) hs (isOpen_Ioi.prod isOpen_Ioo) hx
        reflectPart norm_reflectPart_le ((1 : ℝ), -p.2) hst ht
        (fun q _ => congrArg u (Prod.ext (by simp [reflectPart_apply])
          (by simp [reflectPart_apply, T]))) (hb'.1 T)
      exact ⟨hc, fun n C _ hC => hn n C fun i hi => hC i hi T _ (hst hx)⟩
  refine ⟨fun p hp => (key p hp).1, fun n => ?_⟩
  obtain ⟨C, -, hC⟩ := hb.exists_forall_le n le_top
  obtain ⟨C', -, hC'⟩ := hb'.exists_forall_le n le_top
  exact ⟨n.factorial * max C C', fun p hp => (key p hp).2 n (max C C')
    (fun i hi T z hz => (hC i hi T z hz).trans (le_max_left _ _))
    fun i hi T z hz => (hC' i hi T z hz).trans (le_max_right _ _)⟩

end FloerAnalysis
