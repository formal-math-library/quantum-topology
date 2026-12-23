/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.SurfaceSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Manifold3.OrientedSurgery

/-!
# The surgery along a surface tube, cut into two bodies and a solid torus

Let `U` be a surface tube of a knot on the surface of a splitting `(H₁, H₂)`.  In the surgery along
the parallel of `U` the two bodies, pushed off the tube, meet the new solid torus along two annuli,
which are the halves of its boundary, and elsewhere they meet as before.

## Main definitions and results

* `FloerAnalysis.TwoHandleLink.IsSurfaceSurgery`: the decomposition.
* `FloerAnalysis.TwoHandleLink.upperSide`: the upper body with the solid torus.
* `FloerAnalysis.TwoHandleLink.exists_isSurfaceSurgery`: the surgery has such a decomposition.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function Manifold3 FloerLinks.Greene

noncomputable section

namespace FloerAnalysis.TwoHandleLink

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {M : Type*} [TopologicalSpace M]
  {K : Knot.Link (𝓡 3) Y 1}

/-- The surgery `M` along the surface tube `U` of the splitting `(H₁, H₂)`: the two bodies are
pushed off the tube by `g₁` and `g₂` and meet the new solid torus `v` along annuli; off the tube of
radius two they are where the complement `e` has them. -/
structure IsSurfaceSurgery (H₁ H₂ : Set Y) (U : Knot.Tube K) (e : K.complement → M)
    (g₁ g₂ : Y → M) (v : ℂ × ℝ → M) : Prop where
  /-- The lower body is mapped continuously. -/
  continuousOn_lower : ContinuousOn g₁ H₁
  /-- The upper body is mapped continuously. -/
  continuousOn_upper : ContinuousOn g₂ H₂
  /-- The solid torus is mapped continuously. -/
  continuous_torus : Continuous v
  /-- The lower body is embedded. -/
  injOn_lower : InjOn g₁ H₁
  /-- The upper body is embedded. -/
  injOn_upper : InjOn g₂ H₂
  /-- The solid torus has period `2π` and is embedded. -/
  torus_eq_iff : ∀ {z z' s s'}, v (z, s) = v (z', s') ↔ z = z' ∧ ∃ m : ℤ, s - s' = m * (2 * π)
  /-- The annulus of the lower body is one half of the boundary of the torus. -/
  lower_glue : ∀ t x : ℝ, |x| ≤ 1 → g₁ (tubeAnnulus U t x) = v (Circle.exp t, Real.arccos x)
  /-- The annulus of the upper body is the other half. -/
  upper_glue : ∀ t x : ℝ, |x| ≤ 1 → g₂ (tubeAnnulus U t x) = v (Circle.exp t, -Real.arccos x)
  /-- The lower body meets the torus only there. -/
  lower_meet : ∀ y ∈ H₁, ∀ z s, ‖z‖ ≤ 1 → g₁ y = v (z, s) →
    ∃ t x, |x| ≤ 1 ∧ y = tubeAnnulus U t x ∧ z = Circle.exp t
  /-- The upper body meets the torus only there. -/
  upper_meet : ∀ y ∈ H₂, ∀ z s, ‖z‖ ≤ 1 → g₂ y = v (z, s) →
    ∃ t x, |x| ≤ 1 ∧ y = tubeAnnulus U t x ∧ z = Circle.exp t
  /-- Off the open annulus the bodies meet as before. -/
  eq_of_mem : ∀ y ∈ H₁ ∩ H₂, (∀ t x, |x| < 1 → y ≠ tubeAnnulus U t x) → g₁ y = g₂ y
  /-- They meet nowhere else but in the torus. -/
  meet : ∀ y ∈ H₁, ∀ y' ∈ H₂, g₁ y = g₂ y' → y = y'
  /-- The three pieces are the whole manifold. -/
  cover : g₁ '' H₁ ∪ (g₂ '' H₂ ∪ v '' (closedBall 0 1 ×ˢ univ)) = univ
  /-- Far from the knot the lower body is where the complement has it. -/
  lower_far : ∀ y : K.complement, (y : Y) ∈ H₁ → (y : Y) ∉ U 0 '' (univ ×ˢ ball 0 2) → g₁ y = e y
  /-- Far from the knot the upper body is where the complement has it. -/
  upper_far : ∀ y : K.complement, (y : Y) ∈ H₂ → (y : Y) ∉ U 0 '' (univ ×ˢ ball 0 2) → g₂ y = e y

/-- The upper side of the surgery: the pushed upper body with the solid torus. -/
def upperSide (H₂ : Set Y) (g₂ : Y → M) (v : ℂ × ℝ → M) : Set M :=
  g₂ '' H₂ ∪ v '' (closedBall 0 1 ×ˢ univ)

/-- The identification of the complement of the knot with a part of the oriented manifold. -/
def IsOrientedComplement [IsManifold (𝓡 3) ∞ Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) Y) (oM : Manifold.Orientation (𝓡 3) M)
    (e : K.complement → M) : Prop :=
  Topology.IsOpenEmbedding e ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
    ∃ oU : Manifold.Orientation (𝓡 3) K.complement, oU.Preserves o Subtype.val ∧ oU.Preserves oM e

section Pieces

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Knot.Tube K} {C : Knot.Link (𝓡 3) M 1} {V : Knot.Tube C}
  {s : ℤ} {H : Set Y} {σ : ℝ} {Φ : K.complement ≃ₜ (C.carrierᶜ : Set M)}

/-- A body pushed off the tube, in the surgered manifold. -/
def pushedBody (U : Knot.Tube K) (Φ : K.complement ≃ₜ (C.carrierᶜ : Set M)) (m₀ : M) (σ : ℝ) :
    Y → M :=
  extend Subtype.val (fun y : K.complement => (Φ y : M)) (fun _ => m₀) ∘ tubePush U σ

/-- The new solid torus, turned along its meridian discs. -/
def newTorus (V : Knot.Tube C) (s : ℤ) (p : ℂ × ℝ) : M :=
  V 0 (p.2, p.1 * Circle.exp (-(s * p.2)))

omit [T2Space M] in
/-- A pushed body on the body. -/
theorem pushedBody_apply (m₀ : M) {y : Y} (hy : tubePush U σ y ∈ K.complement) :
    pushedBody U Φ m₀ σ y = Φ ⟨tubePush U σ y, hy⟩ :=
  Subtype.val_injective.extend_apply (fun y : K.complement => (Φ y : M)) (fun _ => m₀)
    ⟨tubePush U σ y, hy⟩

variable (hσ : σ = 1 ∨ σ = -1) (hH : ∀ t w, U 0 (t, w) ∈ H ↔ σ * w.im ≤ 0) (m₀ : M)

include hσ hH

omit [T2Space M] in
/-- It is continuous there. -/
theorem continuousOn_pushedBody : ContinuousOn (pushedBody U Φ m₀ σ) H := by
  have hG : ∀ y : H, tubePush U σ y ∈ K.complement := fun y => tubePush_mem_complement hσ hH y.2
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_subtype_val.comp (Φ.continuous.comp
    (((continuous_tubePush U σ).comp continuous_subtype_val).subtype_mk hG))).congr fun y => ?_
  exact (pushedBody_apply m₀ (hG y)).symm

omit [T2Space M] in
/-- It is injective there. -/
theorem injOn_pushedBody : InjOn (pushedBody U Φ m₀ σ) H := fun y hy y' hy' h => by
  rw [pushedBody_apply m₀ (tubePush_mem_complement hσ hH hy),
    pushedBody_apply m₀ (tubePush_mem_complement hσ hH hy')] at h
  exact injOn_tubePush hσ hH hy hy' (congrArg Subtype.val (Φ.injective (Subtype.ext h)))

omit [T2Space M] in
/-- Its annulus is half of the boundary of the new solid torus. -/
theorem pushedBody_annulus
    (hΦ : ∀ (y : K.complement) (φ ρ ψ : ℝ), 0 < ρ →
      (y : Y) = U 0 (φ, (ρ : ℂ) * Circle.exp ψ) →
      (Φ y : M) = V 0 (-ψ, (ρ : ℂ) * Circle.exp (φ + s * ψ)))
    (t : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    pushedBody U Φ m₀ σ (tubeAnnulus U t x) = newTorus V s (Circle.exp t, σ * Real.arccos x) := by
  have hy : tubeAnnulus U t x ∈ H := (hH _ _).2 (by simp)
  rw [pushedBody_apply m₀ (tubePush_mem_complement hσ hH hy)]
  refine (surgery_apply_eq_iff hΦ _ _ (Circle.coe_ne_zero _)).2 ?_
  show tubePush U σ (tubeAnnulus U t x) = _
  rw [tubeAnnulus, tubePush_apply, discSqueeze_ofReal hσ (abs_le.1 hx), Circle.norm_coe,
    Complex.ofReal_one, one_mul]
  refine U.apply_eq_iff.2 ⟨rfl, rfl, ?_⟩
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  exact ⟨-k, by rw [hk]; push_cast; ring⟩

omit [T2Space M] in
/-- Elsewhere it misses the new solid torus. -/
theorem exists_of_pushedBody_eq
    (hΦ : ∀ (y : K.complement) (φ ρ ψ : ℝ), 0 < ρ →
      (y : Y) = U 0 (φ, (ρ : ℂ) * Circle.exp ψ) →
      (Φ y : M) = V 0 (-ψ, (ρ : ℂ) * Circle.exp (φ + s * ψ)))
    {y : Y} (hy : y ∈ H) {z : ℂ} {τ : ℝ} (hz : ‖z‖ ≤ 1)
    (h : pushedBody U Φ m₀ σ y = newTorus V s (z, τ)) :
    ∃ t x, |x| ≤ 1 ∧ y = tubeAnnulus U t x ∧ z = Circle.exp t := by
  have hG := tubePush_mem_complement hσ hH hy
  rw [pushedBody_apply m₀ hG] at h
  have hz0 : z ≠ 0 := fun h0 => by
    rw [newTorus, h0, zero_mul] at h
    exact surgery_apply_ne_core _ _ h
  have he : tubePush U σ y = _ := (surgery_apply_eq_iff hΦ _ _ hz0).1 h
  obtain ⟨him, h1, w, hw, hwe, hyw⟩ := tubePush_eq_apply hσ hH hy he
  have hn : ‖z‖ = 1 := by
    refine le_antisymm hz ?_
    rwa [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, norm_norm] at h1
  rw [hn, Complex.ofReal_one, one_mul] at hwe him
  have hx : Real.cos τ ∈ Icc (-1 : ℝ) 1 := Real.cos_mem_Icc τ
  have hexp : (Circle.exp (-τ) : ℂ) = discSqueeze σ (Real.cos τ : ℂ) := by
    have hsin : σ * Real.sin τ = √(1 - Real.cos τ ^ 2) := by
      have h0 : 0 ≤ σ * Real.sin τ := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
        linarith
      rw [← Real.sin_sq, Real.sqrt_sq_eq_abs, ← abs_of_nonneg h0, abs_mul]
      rcases hσ with rfl | rfl <;> simp
    rw [discSqueeze_ofReal hσ hx]
    refine Complex.ext ?_ ?_ <;> simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, neg_inj]
    · rcases hσ with rfl | rfl <;> simp [Real.cos_arccos hx.1 hx.2]
    · rcases hσ with rfl | rfl <;> simp [Real.sin_arccos, ← hsin]
  refine ⟨z.arg, Real.cos τ, Real.abs_cos_le_one τ, ?_, ?_⟩
  · rw [hyw, tubeAnnulus, discSqueeze_injOn hσ hw (x₂ := ((Real.cos τ : ℝ) : ℂ)) (by simp)
      (hwe.trans hexp)]
  · conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hn]
    simp [Circle.coe_exp]

omit [T2Space M] in
/-- Far from the knot it is where the complement has it. -/
theorem pushedBody_of_far {y : K.complement} (hy : (y : Y) ∈ H)
    (hfar : (y : Y) ∉ U 0 '' (univ ×ˢ ball 0 2)) : pushedBody U Φ m₀ σ y = Φ y := by
  rw [pushedBody_apply m₀ (tubePush_mem_complement hσ hH hy)]
  exact congrArg (fun p => (Φ p : M)) (Subtype.ext (tubePush_eq_self U σ hfar))

omit [T2Space Y] hσ in
/-- A push that ends on the surface moves nothing. -/
theorem tubePush_eq_self_of_mem (hσ : σ = 1 ∨ σ = -1) {H₁ H₂ : Set Y} (hU : IsSurfaceTube H₁ H₂ U)
    {y : Y} (hy : y ∈ H) (hp : tubePush U σ y ∈ H₁ ∩ H₂) : tubePush U σ y = y := by
  obtain ⟨-, ⟨φ, w, hyw, hw, hq⟩ | ⟨-, hq⟩⟩ := tubePush_spec hσ hH hy
  · rw [hq] at hp ⊢
    have him : (discSqueeze σ w).im = 0 := le_antisymm ((hU _ _).1.1 hp.1) ((hU _ _).2.1 hp.2)
    have h1 := (discSqueeze_mem hσ hw).2
    rw [← Complex.abs_re_eq_norm.2 him] at h1
    rw [hyw, discSqueeze_of_one_le_re σ]
    rw [← discSqueeze_re σ w, one_le_sq_iff_one_le_abs]
    exact h1
  · exact hq

end Pieces

/-- **The surgery along a surface tube, cut into its pieces.** -/
theorem exists_isSurfaceSurgery [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {n : ℕ} {H₁ H₂ : Set Y}
    (hs : IsSmoothHeegaardSplitting n H₁ H₂) {U : Knot.Tube K} (hU : IsSurfaceTube H₁ H₂ U)
    (hM : IsOrientedDehnSurgery o U (fun _ => 0) (fun _ => 1) oM) :
    ∃ e g₁ g₂ v, IsOrientedComplement o oM e ∧ IsSurfaceSurgery H₁ H₂ U e g₁ g₂ v := by
  obtain ⟨hT2, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hM
  have hb := fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨C, V, hV⟩ := SurgeryData.exists_tube he.isEmbedding hhs hb hdet hglue
  have hr := SurgeryData.range_eq_complement he.isInducing (fun i => (hhs i).continuous) hcov hglue
    fun i t => by rw [← V.core, hV]
  obtain hr0 : r 0 = -1 := by
    have := hdet 0
    linarith
  let Φ : K.complement ≃ₜ (C.carrierᶜ : Set M) := SurgeryData.complementHomeomorph he.isEmbedding hr
  have hΦe : ∀ y, (Φ y : M) = e y := fun y => rfl
  have hΦ : ∀ (y : K.complement) (φ ρ ψ : ℝ), 0 < ρ →
      (y : Y) = U 0 (φ, (ρ : ℂ) * Circle.exp ψ) →
      (Φ y : M) = V 0 (-ψ, (ρ : ℂ) * Circle.exp (φ + s 0 * ψ)) := fun y φ ρ ψ hρ hy => by
    have key : ∀ θ : ℝ, (ρ : ℂ) * Circle.exp θ =
        Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I) := fun θ => by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ, Circle.coe_exp]
    rw [key, hV, hΦe]
    refine hglue 0 y (-ψ) (Real.log ρ) (φ + s 0 * ψ) ?_
    rw [hy, key, hr0]
    norm_num
  have h1 : ∀ t w, U 0 (t, w) ∈ H₁ ↔ (1 : ℝ) * w.im ≤ 0 := fun t w => by
    rw [one_mul]
    exact (hU t w).1
  have h2 : ∀ t w, U 0 (t, w) ∈ H₂ ↔ (-1 : ℝ) * w.im ≤ 0 := fun t w => by
    rw [neg_one_mul, neg_nonpos]
    exact (hU t w).2
  have p1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have p2 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  set m₀ : M := V 0 (0, 0)
  have hcore : ∀ t z, ‖z‖ ≤ 1 → V 0 (t, z) ∈ newTorus V (s 0) '' (closedBall 0 1 ×ˢ univ) :=
    fun t z hz => by
      refine ⟨(z * Circle.exp (s 0 * t), t), ⟨by simpa using hz, mem_univ _⟩, ?_⟩
      simp only [newTorus, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
      simp
  refine ⟨e, pushedBody U Φ m₀ 1, pushedBody U Φ m₀ (-1), newTorus V (s 0), ⟨he, hes, heo⟩,
    { continuousOn_lower := continuousOn_pushedBody p1 h1 m₀
      continuousOn_upper := continuousOn_pushedBody p2 h2 m₀
      continuous_torus := (V.continuous 0).comp (by fun_prop)
      injOn_lower := injOn_pushedBody p1 h1 m₀
      injOn_upper := injOn_pushedBody p2 h2 m₀
      torus_eq_iff := fun {z z' t t'} => ?_
      lower_glue := fun t x hx => by
        rw [pushedBody_annulus p1 h1 m₀ hΦ t hx, one_mul]
      upper_glue := fun t x hx => by
        rw [pushedBody_annulus p2 h2 m₀ hΦ t hx, neg_one_mul]
      lower_meet := fun y hy z t hz => exists_of_pushedBody_eq p1 h1 m₀ hΦ hy hz
      upper_meet := fun y hy z t hz => exists_of_pushedBody_eq p2 h2 m₀ hΦ hy hz
      eq_of_mem := fun y hy hout => ?_
      meet := fun y hy y' hy' h => ?_
      cover := ?_
      lower_far := fun y hy hfar => pushedBody_of_far p1 h1 m₀ hy hfar
      upper_far := fun y hy hfar => pushedBody_of_far p2 h2 m₀ hy hfar }⟩
  · have hexp : ∀ k : ℤ, t - t' = k * (2 * π) →
        (Circle.exp (-(s 0 * t)) : ℂ) = Circle.exp (-(s 0 * t')) := fun k hk =>
      congrArg _ (Circle.exp_eq_exp.2 ⟨-(s 0 * k), by
        push_cast
        linear_combination -(s 0 : ℝ) * hk⟩)
    refine V.apply_eq_iff.trans ⟨?_, ?_⟩
    · rintro ⟨-, hz, k, hk⟩
      rw [hexp k hk] at hz
      exact ⟨mul_right_cancel₀ (Circle.coe_ne_zero _) hz, k, hk⟩
    · rintro ⟨rfl, k, hk⟩
      exact ⟨rfl, by rw [hexp k hk], k, hk⟩
  · have hfix : ∀ σ, tubePush U σ y = y := fun σ => tubePush_of_surface hout fun φ w e => by
      subst e
      exact le_antisymm ((hU φ w).1.1 hy.1) ((hU φ w).2.1 hy.2)
    simp only [pushedBody, comp_apply, hfix]
  · rw [pushedBody_apply m₀ (tubePush_mem_complement p1 h1 hy),
      pushedBody_apply m₀ (tubePush_mem_complement p2 h2 hy')] at h
    have h3 : tubePush U 1 y = tubePush U (-1) y' :=
      congrArg Subtype.val (Φ.injective (Subtype.ext h))
    have h4 : tubePush U 1 y ∈ H₁ ∩ H₂ :=
      ⟨(tubePush_spec p1 h1 hy).1, h3 ▸ (tubePush_spec p2 h2 hy').1⟩
    rw [← tubePush_eq_self_of_mem h1 p1 hU hy h4, h3,
      tubePush_eq_self_of_mem h2 p2 hU hy' (h3 ▸ h4)]
  · refine eq_univ_of_forall fun m => ?_
    by_cases hm : m ∈ C.carrier
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hm
      rw [Subsingleton.elim i 0, ← V.core]
      exact Or.inr (Or.inr (hcore t 0 (by simp)))
    obtain ⟨y, hy⟩ := Φ.surjective ⟨m, hm⟩
    rw [show m = (Φ y : M) by rw [hy]]
    by_cases hin : ∃ φ w, ‖w‖ < 1 ∧ (y : Y) = U 0 (φ, w)
    · obtain ⟨φ, w, hw, e⟩ := hin
      have hw0 : w ≠ 0 := fun h0 => by
        refine (K.mem_complement _).1 y.2 0 φ ?_
        rw [e, h0, U.core]
      rw [hΦ y φ ‖w‖ w.arg (norm_pos_iff.2 hw0)
        (by rw [e, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I])]
      refine Or.inr (Or.inr (hcore _ _ ?_))
      simpa using hw.le
    · push Not at hin
      rcases hs.union_eq_univ ▸ mem_univ (y : Y) with h | h
      · obtain ⟨x, hx, e⟩ := exists_tubePush_eq p1 h1 h hin
        exact Or.inl ⟨x, hx, (pushedBody_apply m₀ (e ▸ y.2)).trans
          (congrArg (fun p => (Φ p : M)) (Subtype.ext e))⟩
      · obtain ⟨x, hx, e⟩ := exists_tubePush_eq p2 h2 h hin
        exact Or.inr (Or.inl ⟨x, hx, (pushedBody_apply m₀ (e ▸ y.2)).trans
          (congrArg (fun p => (Φ p : M)) (Subtype.ext e))⟩)

end FloerAnalysis.TwoHandleLink
