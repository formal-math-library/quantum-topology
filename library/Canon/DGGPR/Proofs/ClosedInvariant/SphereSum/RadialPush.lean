/-
Changes of radius in two balls of a manifold.
-/
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Radial
import Canon.Other.Proofs.Lemmas.Manifold.BallPush
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph

/-!
# Radial pushes of two balls

Increasing changes of the radii of two disjoint balls of a manifold are the restrictions of one
positive diffeomorphism that rests off the balls.  The differential of a change of radius scales
the radial vector by the derivative and the vectors normal to it by the quotient of the radii.

## Main results

* `DGGPR.SphereSum.exists_radiusProfile`: changes of radius affine on an interval.
* `DGGPR.SphereSum.fderiv_radial_self`, `DGGPR.SphereSum.fderiv_radial_of_inner_eq_zero`
* `DGGPR.SphereSum.exists_radialPush`, `DGGPR.SphereSum.exists_radialPush_single`
-/

noncomputable section

open Set Function Metric Filter Canon
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DGGPR.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An interval goes affinely onto another, inside a larger one, by a change of radius that fixes
every radius outside the larger interval. -/
theorem exists_radiusProfile {l r a b a' b' : ℝ} (hla : l < a) (hab : a < b) (hbr : b < r)
    (hla' : l < a') (hab' : a' < b') (hbr' : b' < r) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧ (∀ x ∉ Ioo l r, f x = x) ∧
      ∀ x ∈ Icc a b, f x = a' + (b' - a') / (b - a) * (x - a) := by
  set g : ℝ → ℝ := fun x => a' + (b' - a') / (b - a) * (x - a)
  have hg : ContDiff ℝ ∞ g := by fun_prop
  have hg' : ∀ x, 0 < deriv g x := fun x => by
    rw [((((hasDerivAt_id' x).sub_const a).const_mul _).const_add a').deriv, mul_one]
    exact div_pos (sub_pos.2 hab') (sub_pos.2 hab)
  have hid : ∀ x : ℝ, 0 < deriv id x := fun x => by simp
  have hga : g a = a' := by simp [g]
  have hgb : g b = b' := by
    have : b - a ≠ 0 := (sub_pos.2 hab).ne'
    simp only [g]
    field_simp
    ring
  obtain ⟨f, hf, hf', hfl, hfr⟩ := exists_increasing_join hla contDiff_id hg hid hg'
    (by rw [hga]; exact hla')
  obtain ⟨h, hh, hh', hhl, hhr⟩ := exists_increasing_join hbr hf contDiff_id hf' hid
    (by rw [hfr b hab.le, hgb]; exact hbr')
  refine ⟨h, hh, hh', fun x hx => ?_, fun x hx => ?_⟩
  · rcases not_and_or.1 hx with hx | hx <;> rw [not_lt] at hx
    · rw [hhl x (by linarith), hfl x hx, id]
    · exact hhr x hx
  · rw [hhl x hx.2, hfr x hx.1]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Off the centre a change of radius is differentiable. -/
theorem differentiableAt_radial {f : ℝ → ℝ} {v : V} (hv : v ≠ 0)
    (hf : DifferentiableAt ℝ f ‖v‖) :
    DifferentiableAt ℝ (fun x : V => (f ‖x‖ / ‖x‖) • x) v := by
  have hn : DifferentiableAt ℝ (fun x : V => ‖x‖) v :=
    (contDiffAt_norm ℝ hv).differentiableAt one_ne_zero
  exact (DifferentiableAt.fun_mul (hf.comp v hn) (hn.inv (norm_ne_zero_iff.2 hv))).fun_smul
    differentiableAt_id

/-- A change of radius scales the radial vector by its derivative. -/
theorem fderiv_radial_self {f : ℝ → ℝ} {v : V} (hv : v ≠ 0)
    (hf : DifferentiableAt ℝ f ‖v‖) :
    fderiv ℝ (fun x : V => (f ‖x‖ / ‖x‖) • x) v v = deriv f ‖v‖ • v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine ((differentiableAt_radial hv hf).hasFDerivAt.hasLineDerivAt v).unique ?_
  have h : HasDerivAt (fun h : ℝ => (f ((1 + h) * ‖v‖) / ‖v‖) • v) (deriv f ‖v‖ • v) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => (1 + h) * ‖v‖) ‖v‖ 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).mul_const ‖v‖
    have h2 : HasDerivAt f (deriv f ‖v‖) ((1 + 0) * ‖v‖) := by simpa using hf.hasDerivAt
    exact (((h2.comp 0 h1).div_const ‖v‖).smul_const v).congr_deriv (by
      rw [mul_div_assoc, div_self hn, mul_one])
  show HasDerivAt (fun h : ℝ => (f ‖v + h • v‖ / ‖v + h • v‖) • (v + h • v)) _ 0
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with h (hh : -1 < h)
  have e : v + h • v = (1 + h) • v := by rw [add_smul, one_smul]
  rw [e, norm_smul, Real.norm_of_nonneg (by linarith), smul_smul]
  congr 1
  have : (1 + h) ≠ 0 := by linarith
  field_simp

/-- A change of radius scales the vectors normal to the ray by the quotient of the radii. -/
theorem fderiv_radial_of_inner_eq_zero {f : ℝ → ℝ} {v w : V} (hv : v ≠ 0)
    (hf : DifferentiableAt ℝ f ‖v‖) (hw : ⟪v, w⟫ = 0) :
    fderiv ℝ (fun x : V => (f ‖x‖ / ‖x‖) • x) v w = (f ‖v‖ / ‖v‖) • w := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine ((differentiableAt_radial hv hf).hasFDerivAt.hasLineDerivAt w).unique ?_
  show HasDerivAt (fun h : ℝ => (f ‖v + h • w‖ / ‖v + h • w‖) • (v + h • w)) _ 0
  have hline : HasDerivAt (fun h : ℝ => v + h • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v
  have hnorm : HasDerivAt (fun h : ℝ => ‖v + h • w‖) 0 0 := by
    have h := hline.norm_sq.sqrt (by simp [hv])
    simpa [hw] using h
  have hf' : HasDerivAt f (deriv f ‖v‖) ‖v + (0 : ℝ) • w‖ := by simpa using hf.hasDerivAt
  have hq : HasDerivAt (fun h : ℝ => f ‖v + h • w‖ / ‖v + h • w‖) 0 0 :=
    ((hf'.comp 0 hnorm).fun_div hnorm (by simpa using hn)).congr_deriv (by simp)
  exact (hq.smul hline).congr_deriv (by simp)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [T2Space N]

/-- A change of radius below four is carried by a chart to an isotopy inside a ball of radius
less than four. -/
private theorem exists_push_one {φ : E3 → N} (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hi : Injective φ) {l r : ℝ} (hl : 0 < l) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ t, 0 < deriv f t) (hfix : ∀ t ∉ Ioo l r, f t = t) {b : ℝ} (hrb : r < b) :
    ∃ H, IsIsotopicToIdIn (𝓡 3) (φ '' ball 0 b) H ∧
      (∀ v, H (φ v) = φ ((f ‖v‖ / ‖v‖) • v)) ∧
      ∀ v ∈ closedBall (0 : E3) b, (f ‖v‖ / ‖v‖) • v ∈ closedBall (0 : E3) b := by
  obtain ⟨G, hG, hout, hn, hsmul⟩ := exists_radial_family (0 : E3) hl hf hf' hfix
  simp only [sub_zero, zero_add] at hout hn hsmul
  obtain ⟨A, hA⟩ := AmbientIsotopy.exists_of_supported (g := G) hG.smooth
    (isCompact_closedBall (0 : E3) r)
    (fun s v hv => hout s v fun h' => hv (mem_closedBall_zero_iff.2 h'.2.le))
    (fun v => congrFun hG.zero v) hG.injective hG.injective_fderiv
  obtain ⟨H, hH, he⟩ := A.exists_ballPush hφ hi hrb fun s v hv => by
    rw [hA]
    exact hout s v fun h' => h'.2.not_ge hv
  refine ⟨H, hH, fun v => by rw [he, hA, hsmul], fun v hv => ?_⟩
  rw [mem_closedBall_zero_iff] at hv ⊢
  rw [← hsmul, hn]
  calc f ‖v‖ ≤ f b := (strictMono_of_deriv_pos hf').monotone hv
    _ = b := hfix b fun h' => by linarith [h'.2]

/-- **A radial push.** An increasing change of the radius of one ball is made by a positive
diffeomorphism that rests near every point off the ball. -/
theorem exists_radialPush_single {Y : Canon.ClosedOrientedManifold 3} {φ : E3 → Y.carrier}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hi : Injective φ) {l r : ℝ} (hl : 0 < l)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ t, 0 < deriv f t)
    (hfix : ∀ t ∉ Ioo l r, f t = t) :
    ∃ D : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier,
      IsOrientationPreserving Y.orientation Y.orientation D ∧
      (∀ y ∉ φ '' closedBall 0 r, D =ᶠ[𝓝 y] id) ∧
      ∀ v, D ∘ φ =ᶠ[𝓝 v] φ ∘ fun x => (f ‖x‖ / ‖x‖) • x := by
  obtain ⟨H, hH, he, -⟩ := exists_push_one hφ hi hl hf hf' hfix (lt_add_one r)
  have hH' := hH.mono (subset_univ _)
  obtain ⟨D, hD⟩ := hH'.exists_diffeomorph
  refine ⟨D, hD ▸ hH'.isCompactlyIsotopicToId.isOrientationPreserving, fun y hy => ?_,
    fun v => Eventually.of_forall fun z => ?_⟩
  · filter_upwards [((isCompact_closedBall _ r).image hφ.contMDiff.continuous).isClosed
      |>.isOpen_compl.mem_nhds hy] with z hz
    rw [hD]
    by_cases hm : z ∈ φ '' ball 0 (r + 1)
    · obtain ⟨v, -, rfl⟩ := hm
      rcases eq_or_ne v 0 with rfl | hv0
      · simp [he]
      rw [he, hfix _ fun h' => hz (mem_image_of_mem φ (mem_closedBall_zero_iff.2 h'.2.le)),
        div_self (norm_ne_zero_iff.2 hv0), one_smul, id]
    · exact hH.apply_of_notMem hm
  · rw [comp_apply, comp_apply, hD]
    exact he z

/-- **Radial pushes.** Increasing changes of the radii of two disjoint balls are made by one
positive diffeomorphism that rests near every point off the balls. -/
theorem exists_radialPush {Y : Canon.ClosedOrientedManifold 3} {φ₁ φ₂ : E3 → Y.carrier}
    (hφ₁ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ₁) (hi₁ : Injective φ₁)
    (hφ₂ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ₂) (hi₂ : Injective φ₂)
    (hd : Disjoint (φ₁ '' closedBall 0 4) (φ₂ '' closedBall 0 4))
    {l r : ℝ} (hl : 0 < l) (hr : r < 4) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₁' : ∀ t, 0 < deriv f₁ t) (h₁ : ∀ t ∉ Ioo l r, f₁ t = t)
    (hf₂ : ContDiff ℝ ∞ f₂) (hf₂' : ∀ t, 0 < deriv f₂ t) (h₂ : ∀ t ∉ Ioo l r, f₂ t = t) :
    ∃ D : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier,
      IsOrientationPreserving Y.orientation Y.orientation D ∧
      (∀ y ∉ φ₁ '' closedBall 0 r ∪ φ₂ '' closedBall 0 r, D =ᶠ[𝓝 y] id) ∧
      (∀ v ∈ closedBall (0 : E3) 4, D (φ₁ v) = φ₁ ((f₁ ‖v‖ / ‖v‖) • v) ∧
        D (φ₂ v) = φ₂ ((f₂ ‖v‖ / ‖v‖) • v)) ∧
      ∀ v ∈ ball (0 : E3) 4,
        (D ∘ φ₁ =ᶠ[𝓝 v] φ₁ ∘ fun x => (f₁ ‖x‖ / ‖x‖) • x) ∧
          D ∘ φ₂ =ᶠ[𝓝 v] φ₂ ∘ fun x => (f₂ ‖x‖ / ‖x‖) • x := by
  set b := (max r 0 + 4) / 2 with hb
  have hrb : r < b := by linarith [le_max_left r 0, le_max_right r 0]
  have hb4 : b ≤ 4 := by linarith [max_lt hr (zero_lt_four (α := ℝ))]
  obtain ⟨H₁, hH₁, e₁, hm₁⟩ := exists_push_one hφ₁ hi₁ hl hf₁ hf₁' h₁ hrb
  obtain ⟨H₂, hH₂, e₂, hm₂⟩ := exists_push_one hφ₂ hi₂ hl hf₂ hf₂' h₂ hrb
  have hin : ∀ φ : E3 → Y.carrier, φ '' ball 0 b ⊆ φ '' closedBall 0 4 := fun φ =>
    image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hb4))
  have hball : ∀ (f : ℝ → ℝ) (φ : E3 → Y.carrier) (v : E3), (∀ t ∉ Ioo l r, f t = t) →
      v ∉ closedBall (0 : E3) r → φ ((f ‖v‖ / ‖v‖) • v) = φ v := fun f φ v hf hv => by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    rw [hf _ fun h' => hv (mem_closedBall_zero_iff.2 h'.2.le),
      div_self (norm_ne_zero_iff.2 hv0), one_smul]
  have hval : ∀ v ∈ closedBall (0 : E3) 4,
      H₁ (H₂ (φ₁ v)) = φ₁ ((f₁ ‖v‖ / ‖v‖) • v) ∧
        H₁ (H₂ (φ₂ v)) = φ₂ ((f₂ ‖v‖ / ‖v‖) • v) := fun v hv => by
    refine ⟨?_, ?_⟩
    · rw [hH₂.apply_of_notMem fun hm =>
        disjoint_left.1 hd (mem_image_of_mem _ hv) (hin φ₂ hm), e₁]
    · rw [e₂]
      have hmem : (f₂ ‖v‖ / ‖v‖) • v ∈ closedBall (0 : E3) 4 := by
        by_cases hvb : v ∈ closedBall (0 : E3) b
        · exact closedBall_subset_closedBall hb4 (hm₂ v hvb)
        · rwa [hi₂ (hball f₂ φ₂ v h₂ fun hm => hvb (closedBall_subset_closedBall hrb.le hm))]
      exact hH₁.apply_of_notMem fun hm =>
        disjoint_left.1 hd (hin φ₁ hm) (mem_image_of_mem _ hmem)
  have hrest : ∀ y ∉ φ₁ '' closedBall 0 r ∪ φ₂ '' closedBall 0 r, H₁ (H₂ y) = y := fun y hy => by
    have key : ∀ (φ : E3 → Y.carrier) (f : ℝ → ℝ) (H : Y.carrier → Y.carrier),
        IsIsotopicToIdIn (𝓡 3) (φ '' ball 0 b) H → (∀ v, H (φ v) = φ ((f ‖v‖ / ‖v‖) • v)) →
        (∀ t ∉ Ioo l r, f t = t) → y ∉ φ '' closedBall 0 r → H y = y :=
      fun φ f H hH he hf hy => by
        by_cases hm : y ∈ φ '' ball 0 b
        · obtain ⟨v, -, rfl⟩ := hm
          rw [he, hball f φ v hf fun hm => hy (mem_image_of_mem _ hm)]
        · exact hH.apply_of_notMem hm
    rw [key φ₂ f₂ H₂ hH₂ e₂ h₂ fun h => hy (.inr h),
      key φ₁ f₁ H₁ hH₁ e₁ h₁ fun h => hy (.inl h)]
  have hcl : IsClosed (φ₁ '' closedBall 0 r ∪ φ₂ '' closedBall 0 r) :=
    (((isCompact_closedBall _ r).image hφ₁.contMDiff.continuous).union
      ((isCompact_closedBall _ r).image hφ₂.contMDiff.continuous)).isClosed
  have hH := (hH₁.mono (subset_univ _)).comp (hH₂.mono (subset_univ _))
  obtain ⟨D, hD⟩ := hH.exists_diffeomorph
  refine ⟨D, hD ▸ hH.isCompactlyIsotopicToId.isOrientationPreserving, fun y hy => ?_, ?_, ?_⟩
  · filter_upwards [hcl.isOpen_compl.mem_nhds hy] with z hz
    rw [hD]
    exact hrest z hz
  · rw [hD]
    exact hval
  · intro v hv
    have hmem : ball (0 : E3) 4 ∈ 𝓝 v := isOpen_ball.mem_nhds hv
    constructor <;>
      · filter_upwards [hmem] with z hz
        rw [comp_apply, comp_apply, hD]
        first
          | exact (hval z (ball_subset_closedBall hz)).1
          | exact (hval z (ball_subset_closedBall hz)).2

end DGGPR.SphereSum

end
