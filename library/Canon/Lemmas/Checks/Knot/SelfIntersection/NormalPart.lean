/-
Fields along a pushed surface: their normal parts and the winding of their boundary values.
-/
import Canon.Lemmas.Knot.GordonLitherland.EulerSum
import Canon.Lemmas.Knot.GordonLitherland.SectionExistence
import Canon.Lemmas.Knot.GordonLitherland.SectionLift

/-!
# Fields along a pushed surface

A smooth field along a pushed surface is the sum of a normal field and a tangent field.  If it is
tangent to the surface in finitely many points only, in which it vanishes, then the signs of these
points add up to minus the number of turns of the normal field along the link.

## Main results

* `Checks.SelfIntersection.exists_normalPart_winding`
-/

open Filter Knot Set
open scoped ContDiff Gradient InnerProductSpace Manifold Topology

noncomputable section

namespace Checks.SelfIntersection

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
  {s w : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}

/-- **The index sum of a normal field as a winding.**  The signs of the zeros of a field normal to
a pushed surface add up to minus the number of turns of its values along the link. -/
theorem sum_integral_angVel_pushField_eq (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hlt : ∀ y ∈ F, f y < 1) (hs : ContDiff ℝ ∞ s)
    (hnorm : ∀ x ∈ F, ∀ u ∈ tangentConeAt ℝ F x, ⟪pushField f s x, u⟫_ℝ = 0)
    (hL : ∀ j t, s (pushPoint f (L j t)) ≠ 0)
    {Z : Finset (EuclideanSpace ℝ (Fin 4))} {k : EuclideanSpace ℝ (Fin 4) → ℤ}
    (hZ : ∀ p, p ∈ Z ↔ p ∈ pushPoint f '' F ∧ s p = 0)
    (hk : ∀ p ∈ Z, Link.IsEulerNumber.IsLocalIndex (pushPoint f '' F) s p (k p))
    {μ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hμs : ∀ j, ContDiff ℝ ∞ (μ j))
    (hμ : ∀ j t, ‖μ j t‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F (L j t), ⟪μ j t, w⟫_ℝ = 0)
    (hsign : ∀ j t, ∀ w ∈ posTangentConeAt F (L j t), (∀ a : ℝ, w ≠ a • deriv (L j) t) →
      0 < ⟪μ j t, cross (deriv (L j) t) w⟫_ℝ) :
    ∑ j, ∫ t in (0 : ℝ)..2 * Real.pi, Link.AngularForm.angVel
        (fun t => ⟪pushField f s (L j t), μ j t⟫_ℝ) (fun t => pushHeight f s (L j t)) t =
      -(2 * Real.pi * (∑ p ∈ Z, k p : ℤ)) := by
  classical
  have hZF : ∀ p ∈ Z, pullPoint p ∈ F ∧ pushPoint f (pullPoint p) = p := fun p hp => by
    obtain ⟨⟨x, hx, rfl⟩, -⟩ := (hZ p).1 hp
    rw [pullPoint_pushPoint (hlt x hx)]
    exact ⟨hx, rfl⟩
  have hmem : ∀ x, x ∈ Z.image pullPoint ↔ x ∈ F ∧ pushHeight f s x = 0 ∧ pushField f s x = 0 := by
    intro x
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨(hZF p hp).1, (eq_zero_iff_pushHeight_pushField hf (hlt _ (hZF p hp).1)).1 ?_⟩
      rw [(hZF p hp).2]
      exact ((hZ p).1 hp).2
    · rintro ⟨hxF, hx⟩
      exact Finset.mem_image.2 ⟨pushPoint f x, (hZ _).2 ⟨mem_image_of_mem _ hxF,
        (eq_zero_iff_pushHeight_pushField hf (hlt x hxF)).2 hx⟩, pullPoint_pushPoint (hlt x hxF)⟩
  have hoff : ∀ x ∈ Z.image pullPoint, x ∉ L.carrier := fun x hx hxL => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hxL
    obtain ⟨hxF, h0⟩ := (hmem _).1 hx
    exact hL j t ((eq_zero_iff_pushHeight_pushField hf (hlt _ hxF)).2 h0)
  have hk' : ∀ x ∈ Z.image pullPoint, ∃ c : EdgeParam F L.carrier, x ∈ c.chart.source ∧
      ((0 < c.jac (pushField f s) (pushHeight f s) (c.coord x) ∧ -k (pushPoint f x) = 1) ∨
        (c.jac (pushField f s) (pushHeight f s) (c.coord x) < 0 ∧ -k (pushPoint f x) = -1)) := by
    intro x hx
    obtain ⟨hxF, h0⟩ := (hmem x).1 hx
    obtain ⟨c, hc⟩ := exists_edgeParam L.isClosed_carrier hF.2.2.1 hF.2.2.2 hxF
    have hz := (eq_zero_iff_pushHeight_pushField hf (hlt x hxF)).2 h0
    refine ⟨c, hc, ?_⟩
    rcases (isLocalIndex_pushPoint_iff hf hs hlt hnorm c hc hxF (hoff x hx) hz _).1
      (hk _ ((hZ _).2 ⟨mem_image_of_mem _ hxF, hz⟩)) with ⟨h, hi⟩ | ⟨h, hi⟩
    · exact Or.inr ⟨h, by rw [hi]⟩
    · exact Or.inl ⟨h, by rw [hi, neg_neg]⟩
  have hsum := sum_integral_angVel_eq_two_pi_mul_sum_sign hF isOpen_univ (subset_univ F)
    (contDiff_pushField hf hs).contDiffOn (contDiff_pushHeight hf hs).contDiffOn hnorm
    hmem hoff hk' hμs hμ hsign
  rw [hsum, Finset.sum_image fun a ha b hb hab => by rw [← (hZF a ha).2, ← (hZF b hb).2, hab],
    Int.cast_sum, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p hp => by rw [(hZF p hp).2, Int.cast_neg]

/-- A field along a pushed surface is the sum of a normal field and of a tangent field. -/
theorem exists_normalPart (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hlt : ∀ y ∈ F, f y < 1) (hw : ContDiff ℝ ∞ w) :
    ∃ (s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (W : Set (EuclideanSpace ℝ (Fin 3)))
      (P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ ∞ s ∧ IsOpen W ∧ F ⊆ W ∧ ContDiffOn ℝ ∞ P W ∧ ContDiffOn ℝ ∞ u W ∧
      (∀ x ∈ F, ∀ v ∈ tangentConeAt ℝ F x, ⟪pushField f s x, v⟫_ℝ = 0) ∧
      (∀ x ∈ F, ∀ v, P x v = 0 ↔ v ∈ tangentConeAt ℝ F x) ∧ (∀ x ∈ F, P x (u x) = 0) ∧
      ∀ x ∈ F, w (pushPoint f x) = s (pushPoint f x) + fderiv ℝ (pushPoint f) x (u x) := by
  obtain ⟨W₀, P, hW₀, hFW₀, hP, hPN⟩ := hF.exists_normalProjection
  have hdot : ∀ x v, ⟪∇ f x, v⟫_ℝ = fderiv ℝ f x v := fun x v => by simp [gradient]
  have hgs : ContDiff ℝ ∞ fun x => ∇ f x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.contDiff.comp
      (contDiff_infty_iff_fderiv.1 hf).2
  set W := W₀ ∩ {x | f x < 1} with hWdef
  have hW : IsOpen W := hW₀.inter (isOpen_lt hf.continuous continuous_const)
  have hFW : F ⊆ W := fun x hx => ⟨hFW₀ hx, hlt x hx⟩
  have hPW : ContDiffOn ℝ ∞ P W := hP.mono inter_subset_left
  set g := pushField f w with hg
  have hgw : ContDiff ℝ ∞ g := contDiff_pushField hf hw
  set T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => ∇ f x - P x (∇ f x)
    with hT
  set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => g x - P x (g x) with hG
  have hTs : ContDiffOn ℝ ∞ T W := hgs.contDiffOn.sub (hPW.clm_apply hgs.contDiffOn)
  have hGs : ContDiffOn ℝ ∞ G W := hgw.contDiffOn.sub (hPW.clm_apply hgw.contDiffOn)
  set A : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ((1 - f x) * stereoLam x) ^ 2 with hA
  have hAs : ContDiff ℝ ∞ A := ((contDiff_const.sub hf).mul contDiff_stereoLam).pow 2
  have hApos : ∀ x ∈ W, 0 < A x := fun x hx =>
    pow_pos (mul_pos (sub_pos.2 hx.2) (stereoLam_pos x)) 2
  set a : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ⟪T x, G x⟫_ℝ / (A x + ‖T x‖ ^ 2) with ha
  have has : ContDiffOn ℝ ∞ a W := (hTs.inner ℝ hGs).div
    (hAs.contDiffOn.add (hTs.norm_sq ℝ)) fun x hx => by
      have := hApos x hx
      positivity
  set u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    (A x)⁻¹ • (G x - a x • T x) with hu
  have hus : ContDiffOn ℝ ∞ u W := (hAs.contDiffOn.inv fun x hx => (hApos x hx).ne').smul
    (hGs.sub (has.smul hTs))
  -- the projection in a chart
  have hchart : ∀ x ∈ F, ∃ (N : EuclideanSpace ℝ (Fin 3)), ‖N‖ = 1 ∧ (∀ v, P x v = ⟪v, N⟫_ℝ • N) ∧
      ∀ v, v ∈ tangentConeAt ℝ F x ↔ ⟪v, N⟫_ℝ = 0 := fun x hx => by
    obtain ⟨c, hc⟩ := exists_edgeParam L.isClosed_carrier hF.2.2.1 hF.2.2.2 hx
    obtain ⟨hqd, hq0, hqp⟩ := c.coord_mem_dom hc hx
    refine ⟨c.normal (c.coord x), c.norm_normal hqd, fun v => ?_, fun v => ?_⟩
    · have h := hPN c _ hqd hq0 v
      rwa [hqp] at h
    · have h := c.mem_tangentConeAt_iff hqd hq0 (w := v)
      rw [hqp] at h
      rw [h]
      refine ⟨?_, fun h0 => c.mem_range_fderiv_param_of_inner_normal hqd
        ((real_inner_comm _ _).trans h0)⟩
      rintro ⟨ξ, rfl⟩
      rw [real_inner_comm]
      exact c.inner_normal _ ξ
  have hcore : ∀ x ∈ F, P x (u x) = 0 ∧ fderiv ℝ f x (u x) = a x ∧
      ∀ v ∈ tangentConeAt ℝ F x, A x * ⟪u x, v⟫_ℝ = ⟪g x, v⟫_ℝ - a x * fderiv ℝ f x v := by
    intro x hx
    obtain ⟨N, hN, hPx, hTC⟩ := hchart x hx
    have hA0 := hApos x (hFW hx)
    have hTN : ⟪T x, N⟫_ℝ = 0 := by
      simp [hT, hPx, inner_sub_left, inner_smul_left, hN]
    have hGN : ⟪G x, N⟫_ℝ = 0 := by
      simp [hG, hPx, inner_sub_left, inner_smul_left, hN]
    have huN : ⟪u x, N⟫_ℝ = 0 := by
      simp [hu, inner_sub_left, inner_smul_left, hTN, hGN]
    refine ⟨by rw [hPx, huN, zero_smul], ?_, fun v hv => ?_⟩
    · have h1 : fderiv ℝ f x (u x) = ⟪T x, u x⟫_ℝ := by
        rw [← hdot, hT]
        simp only [inner_sub_left, hPx, inner_smul_left, real_inner_comm (u x) N, huN, mul_zero,
          sub_zero]
      have h2 : A x + ‖T x‖ ^ 2 ≠ 0 := by positivity
      rw [h1]
      simp only [hu, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
      simp only [ha]
      field_simp
      ring
    · have hvN := (hTC v).1 hv
      have h1 : ⟪T x, v⟫_ℝ = fderiv ℝ f x v := by
        rw [← hdot, hT]
        simp only [inner_sub_left, hPx, inner_smul_left, real_inner_comm v N, hvN, mul_zero,
          sub_zero]
      have h2 : ⟪G x, v⟫_ℝ = ⟪g x, v⟫_ℝ := by
        simp only [hG, inner_sub_left, hPx, inner_smul_left, real_inner_comm v N, hvN, mul_zero,
          sub_zero]
      simp only [hu, inner_smul_left, inner_sub_left, conj_trivial, h1, h2]
      field_simp
  have hdfu : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x (u x)) W :=
    (hf.fderiv_right (m := ∞) (by simp)).contDiffOn.clm_apply hus
  obtain ⟨s, hs, hlift⟩ := exists_lift_section hF.1 hf hlt hW hFW
    (U := fun x => g x - A x • u x - fderiv ℝ f x (u x) • ∇ f x)
    ((hgw.contDiffOn.sub (hAs.contDiffOn.smul hus)).sub (hdfu.smul hgs.contDiffOn))
    (b := fun x => pushHeight f w x + fderiv ℝ f x (u x))
    ((contDiff_pushHeight hf hw).contDiffOn.add hdfu)
  refine ⟨s, W, P, u, hs, hW, hFW, hPW, hus, fun x hx v hv => ?_, fun x hx v => ?_,
    fun x hx => (hcore x hx).1, fun x hx => ?_⟩
  · obtain ⟨-, h1, h2⟩ := hcore x hx
    rw [(hlift x hx).2.1.eq_of_nhds]
    simp only [inner_sub_left, inner_smul_left, conj_trivial, hdot, h2 v hv, h1]
    ring
  · obtain ⟨N, hN, hPx, hTC⟩ := hchart x hx
    rw [hPx, hTC, smul_eq_zero]
    refine or_iff_left fun h => ?_
    simp [h] at hN
  · have hJ : ∀ v, ⟪fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x v,
        (stereoInv x : EuclideanSpace ℝ (Fin 4))⟫_ℝ = 0 := fun v =>
      (real_inner_comm _ _).trans (inner_stereoInv_fderiv x v)
    have h0 := (eq_zero_iff_pushHeight_pushField (s := fun y => w y - s y -
      fderiv ℝ (pushPoint f) x (u x)) hf (hlt x hx)).2 ⟨?_, ?_⟩
    · rw [sub_eq_zero, sub_eq_iff_eq_add'] at h0
      exact h0
    · have h1 : pushHeight f s x = pushHeight f w x + fderiv ℝ f x (u x) :=
        (hlift x hx).1.eq_of_nhds
      simp only [pushHeight] at h1 ⊢
      rw [inner_sub_left, inner_sub_left, h1, fderiv_pushPoint hf, inner_sub_left, inner_smul_left,
        inner_smul_left, inner_stereoInv_self, hJ]
      simp
    · refine ext_inner_right ℝ fun v => ?_
      have h1 : pushField f s x = g x - A x • u x - fderiv ℝ f x (u x) • ∇ f x :=
        (hlift x hx).2.1.eq_of_nhds
      have h2 := congrArg (fun y => ⟪y, v⟫_ℝ) h1
      simp only [inner_pushField, inner_sub_left, inner_smul_left, conj_trivial, hdot, hg] at h2 ⊢
      rw [h2, fderiv_pushPoint hf, fderiv_pushPoint hf]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
        inner_fderiv_stereoInv_eq_stereoLam, inner_stereoInv_self, inner_stereoInv_fderiv, hJ, hA,
        inner_zero_left]
      ring

/-- Vectors of a plane can be added to the last two rows when the first two rows lie in it. -/
theorem det_add_plane (M : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)) (α β γ δ : ℝ × ℝ)
    (c d : EuclideanSpace ℝ (Fin 4)) :
    (Matrix.of ![(M α).ofLp, (M β).ofLp, (c + M γ).ofLp, (d + M δ).ofLp]).det =
      (Matrix.of ![(M α).ofLp, (M β).ofLp, c.ofLp, d.ofLp]).det := by
  have hlin : ∀ ξ : ℝ × ℝ, M ξ = ξ.1 • M (1, 0) + ξ.2 • M (0, 1) := fun ξ => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have key : ∀ γ δ : ℝ × ℝ,
      (Matrix.of ![(M α).ofLp, (M β).ofLp, (c + M γ).ofLp, (d + M δ).ofLp]).det =
        (α.1 * β.2 - α.2 * β.1) *
          (Matrix.of ![(M (1, 0)).ofLp, (M (0, 1)).ofLp, c.ofLp, d.ofLp]).det := fun γ δ => by
    have h : Matrix.of ![(M α).ofLp, (M β).ofLp, (c + M γ).ofLp, (d + M δ).ofLp] =
        !![α.1, α.2, 0, 0; β.1, β.2, 0, 0; γ.1, γ.2, 1, 0; δ.1, δ.2, 0, 1] *
          Matrix.of ![(M (1, 0)).ofLp, (M (0, 1)).ofLp, c.ofLp, d.ofLp] := by
      rw [hlin α, hlin β, hlin γ, hlin δ]
      ext i j
      fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_four, add_comm]
    rw [h, Matrix.det_mul]
    congr 1
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have h0 := key 0 0
  rw [map_zero, add_zero, add_zero] at h0
  rw [key, h0]

/-- The local index of a field at a zero is that of its normal part. -/
theorem isLocalIndex_normalPart (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hlt : ∀ y ∈ F, f y < 1) {s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hs : ContDiff ℝ ∞ s) {W : Set (EuclideanSpace ℝ (Fin 3))}
    {P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hW : IsOpen W) (hFW : F ⊆ W)
    (hP : ContDiffOn ℝ ∞ P W) (hu : ContDiffOn ℝ ∞ u W)
    (hPT : ∀ x ∈ F, ∀ v, P x v = 0 ↔ v ∈ tangentConeAt ℝ F x) (hPu : ∀ x ∈ F, P x (u x) = 0)
    (hdec : ∀ x ∈ F, w (pushPoint f x) = s (pushPoint f x) + fderiv ℝ (pushPoint f) x (u x))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ F) (hux : u x = 0) {k : ℤ}
    (h : Link.IsEulerNumber.IsLocalIndex (pushPoint f '' F) w (pushPoint f x) k) :
    Link.IsEulerNumber.IsLocalIndex (pushPoint f '' F) s (pushPoint f x) k := by
  obtain ⟨φ, hφ, hφ0, hφF, hD⟩ := h
  refine ⟨φ, hφ, hφ0, hφF, ?_⟩
  obtain ⟨c, hc⟩ := exists_edgeParam L.isClosed_carrier hF.2.2.1 hF.2.2.2 hx
  obtain ⟨hqd, hq0, hqp⟩ := c.coord_mem_dom hc hx
  set q := c.coord x with hq
  have hpull : ContDiffAt ℝ 1 (pullPoint ∘ φ) 0 := by
    have h1 : ContDiffAt ℝ 1 pullPoint (φ 0) := by
      rw [hφ0]
      exact (contDiffAt_pullPoint (hlt x hx)).of_le (by simp)
    exact h1.comp 0 hφ
  have hpull0 : (pullPoint ∘ φ) 0 = x := by
    rw [Function.comp_apply, hφ0, pullPoint_pushPoint (hlt x hx)]
  have hg : ContDiffAt ℝ 1 (c.coord ∘ pullPoint ∘ φ) 0 := by
    have h2 : ContDiffAt ℝ 1 c.coord ((pullPoint ∘ φ) 0) := by
      rw [hpull0]
      exact (c.contDiffOn_coord.contDiffAt (c.chart.open_source.mem_nhds hc)).of_le (by simp)
    exact h2.comp 0 hpull
  set g := c.coord ∘ pullPoint ∘ φ with hgdef
  have hg0 : g 0 = q := by
    rw [hgdef, Function.comp_apply, hpull0]
  -- the parametrisation through the chart
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ × ℝ), c.param (g r) ∈ F ∧ φ r = pushPoint f (c.param (g r)) := by
    have hsrc : ∀ᶠ r in 𝓝 (0 : ℝ × ℝ), (pullPoint ∘ φ) r ∈ c.chart.source :=
      hpull.continuousAt.eventually_mem (c.chart.open_source.mem_nhds (by rwa [hpull0]))
    filter_upwards [hφF, hsrc] with r hrF hrs
    obtain ⟨y, hy, hye⟩ := hrF
    have h1 : (pullPoint ∘ φ) r = y := by
      rw [Function.comp_apply, ← hye, pullPoint_pushPoint (hlt y hy)]
    rw [h1] at hrs
    have h2 : c.param (g r) = y := by
      rw [hgdef, Function.comp_apply, h1]
      exact (c.coord_mem_dom hrs hy).2.2
    exact ⟨h2 ▸ hy, by rw [h2, hye]⟩
  set D := fderiv ℝ (pushPoint f) x with hDdef
  have hΦ : HasFDerivAt (pushPoint f) D x :=
    ((contDiff_pushPoint hf).differentiable (by simp) x).hasFDerivAt
  set A := fderiv ℝ g 0 with hA
  have hψ : HasFDerivAt (fun r => c.param (g r)) ((fderiv ℝ c.param q).comp A) 0 := by
    have h2 := c.hasFDerivAt_param hqd
    rw [← hg0] at h2
    have h3 := h2.comp 0 (hg.differentiableAt one_ne_zero).hasFDerivAt
    rwa [hg0] at h3
  have hψ0 : c.param (g 0) = x := by rw [hg0, hqp]
  set M := D.comp (fderiv ℝ c.param q) with hM
  have hφd : HasFDerivAt φ (M.comp A) 0 := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ (hev.mono fun r hr => hr.2)
    have h4 : HasFDerivAt (pushPoint f) D (c.param (g 0)) := by rwa [hψ0]
    exact h4.comp 0 hψ
  -- the tangent part
  have hud : HasFDerivAt u (fderiv ℝ u x) x :=
    ((hu.contDiffAt (hW.mem_nhds (hFW hx))).differentiableAt (by simp)).hasFDerivAt
  have hUd : HasFDerivAt (fun r => u (c.param (g r)))
      ((fderiv ℝ u x).comp ((fderiv ℝ c.param q).comp A)) 0 := by
    rw [← hψ0] at hud
    have h4 := hud.comp 0 hψ
    rwa [hψ0] at h4
  set B := (fderiv ℝ u x).comp ((fderiv ℝ c.param q).comp A) with hB
  have hPd : HasFDerivAt P (fderiv ℝ P x) x :=
    ((hP.contDiffAt (hW.mem_nhds (hFW hx))).differentiableAt (by simp)).hasFDerivAt
  have hBT : ∀ ξ, ∃ η, fderiv ℝ c.param q η = B ξ := by
    intro ξ
    have h1 : HasFDerivAt (fun r => P (c.param (g r)))
        ((fderiv ℝ P x).comp ((fderiv ℝ c.param q).comp A)) 0 := by
      rw [← hψ0] at hPd
      have h4 := hPd.comp 0 hψ
      rwa [hψ0] at h4
    have h2 := h1.clm_apply hUd
    have h3 : (fun r => P (c.param (g r)) (u (c.param (g r)))) =ᶠ[𝓝 0] fun _ => 0 :=
      hev.mono fun r hr => hPu _ hr.1
    have h4 := congrArg (fun T : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T ξ)
      (h2.unique ((hasFDerivAt_const 0 0).congr_of_eventuallyEq h3))
    simp only [hψ0, hux, ContinuousLinearMap.comp_apply, map_zero, add_zero, zero_apply] at h4
    have h5 := (hPT x hx _).1 h4
    have h6 := c.mem_tangentConeAt_iff hqd hq0 (w := B ξ)
    rw [hqp] at h6
    exact h6.1 h5
  have hsφ : HasFDerivAt (s ∘ φ) ((fderiv ℝ s (pushPoint f x)).comp (M.comp A)) 0 := by
    have hsd := (hs.differentiable (by simp) (pushPoint f x)).hasFDerivAt
    rw [← hφ0] at hsd ⊢
    exact hsd.comp 0 hφd
  have hwφ : HasFDerivAt (w ∘ φ) ((fderiv ℝ s (pushPoint f x)).comp (M.comp A) + D.comp B) 0 := by
    have h1 : HasFDerivAt (fun y => fderiv ℝ (pushPoint f) y)
        (fderiv ℝ (fun y => fderiv ℝ (pushPoint f) y) x) x :=
      (((contDiff_pushPoint hf).fderiv_right (m := ∞) (by simp)).differentiable
        (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt (fun r => fderiv ℝ (pushPoint f) (c.param (g r)))
        ((fderiv ℝ (fun y => fderiv ℝ (pushPoint f) y) x).comp
          ((fderiv ℝ c.param q).comp A)) 0 := by
      rw [← hψ0] at h1
      have h4 := h1.comp 0 hψ
      rwa [hψ0] at h4
    have h3 := hsφ.add (h2.clm_apply hUd)
    refine (h3.congr_of_eventuallyEq (hev.mono fun r hr => ?_)).congr_fderiv ?_
    · simp only [Function.comp_apply, Pi.add_apply]
      rw [hr.2, hdec _ hr.1]
    · exact ContinuousLinearMap.ext fun ξ => by simp [hux, hψ0, hDdef]
  simp only [hφd.fderiv, hsφ.fderiv, hwφ.fderiv] at hD ⊢
  obtain ⟨γ, hγ⟩ := hBT (1, 0)
  obtain ⟨δ, hδ⟩ := hBT (0, 1)
  have hdet := det_add_plane M (A (1, 0)) (A (0, 1)) γ δ
    ((fderiv ℝ s (pushPoint f x)).comp (M.comp A) (1, 0))
    ((fderiv ℝ s (pushPoint f x)).comp (M.comp A) (0, 1))
  have h1 : M γ = D (B (1, 0)) := by rw [← hγ]; rfl
  have h2 : M δ = D (B (0, 1)) := by rw [← hδ]; rfl
  rw [h1, h2] at hdet
  have hD' : (0 < (Matrix.of ![(M (A (1, 0))).ofLp, (M (A (0, 1))).ofLp,
      ((fderiv ℝ s (pushPoint f x)).comp (M.comp A) (1, 0) + D (B (1, 0))).ofLp,
      ((fderiv ℝ s (pushPoint f x)).comp (M.comp A) (0, 1) + D (B (0, 1))).ofLp]).det ∧ k = 1) ∨
      ((Matrix.of ![(M (A (1, 0))).ofLp, (M (A (0, 1))).ofLp,
      ((fderiv ℝ s (pushPoint f x)).comp (M.comp A) (1, 0) + D (B (1, 0))).ofLp,
      ((fderiv ℝ s (pushPoint f x)).comp (M.comp A) (0, 1) + D (B (0, 1))).ofLp]).det < 0 ∧
        k = -1) := hD
  rw [hdet] at hD'
  exact hD'

/-- A field along a pushed surface that is tangent to it in finitely many points only, in which it
vanishes, has a normal part whose turns along the link are counted by the signs of these points. -/
theorem exists_normalPart_winding (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hlt : ∀ y ∈ F, f y < 1) (hw : ContDiff ℝ ∞ w)
    {Z : Finset (EuclideanSpace ℝ (Fin 4))} {k : EuclideanSpace ℝ (Fin 4) → ℤ}
    (hT : ∀ x ∈ F, ∀ v ∈ tangentConeAt ℝ F x,
      w (pushPoint f x) = fderiv ℝ (pushPoint f) x v → pushPoint f x ∈ Z)
    (hZ : ∀ p ∈ Z, p ∈ pushPoint f '' F ∧ w p = 0 ∧
      Link.IsEulerNumber.IsLocalIndex (pushPoint f '' F) w p (k p))
    (hL : ∀ j t, pushPoint f (L j t) ∉ Z)
    {μ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hμs : ∀ j, ContDiff ℝ ∞ (μ j))
    (hμ : ∀ j t, ‖μ j t‖ = 1 ∧ ∀ v ∈ tangentConeAt ℝ F (L j t), ⟪μ j t, v⟫_ℝ = 0)
    (hsign : ∀ j t, ∀ v ∈ posTangentConeAt F (L j t), (∀ a : ℝ, v ≠ a • deriv (L j) t) →
      0 < ⟪μ j t, cross (deriv (L j) t) v⟫_ℝ) :
    ∃ s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ s ∧
      (∀ x ∈ F, ∀ v ∈ tangentConeAt ℝ F x, ⟪pushField f s x, v⟫_ℝ = 0) ∧
      (∀ j t, s (pushPoint f (L j t)) ≠ 0) ∧
      (∀ x ∈ F, ∃ v ∈ tangentConeAt ℝ F x,
        w (pushPoint f x) = s (pushPoint f x) + fderiv ℝ (pushPoint f) x v) ∧
      ∑ j, ∫ t in (0 : ℝ)..2 * Real.pi, Link.AngularForm.angVel
          (fun t => ⟪pushField f s (L j t), μ j t⟫_ℝ) (fun t => pushHeight f s (L j t)) t =
        -(2 * Real.pi * (∑ p ∈ Z, k p : ℤ)) := by
  obtain ⟨s, W, P, u, hs, hW, hFW, hP, hu, hnorm, hPT, hPu, hdec⟩ := exists_normalPart hF hf hlt hw
  have huT : ∀ x ∈ F, u x ∈ tangentConeAt ℝ F x := fun x hx => (hPT x hx _).1 (hPu x hx)
  have hs0 : ∀ x ∈ F, s (pushPoint f x) = 0 → pushPoint f x ∈ Z := fun x hx h =>
    hT x hx _ (huT x hx) (by rw [hdec x hx, h, zero_add])
  have hLF : ∀ j t, L j t ∈ F := fun j t => hF.apply_mem j t
  -- where the field vanishes both parts do
  have hu0 : ∀ x ∈ F, w (pushPoint f x) = 0 → u x = 0 ∧ s (pushPoint f x) = 0 := by
    intro x hx h
    have h1 := hdec x hx
    have h2 : ⟪s (pushPoint f x), fderiv ℝ (pushPoint f) x (u x)⟫_ℝ = 0 := by
      rw [← inner_pushField]
      exact hnorm x hx _ (huT x hx)
    rw [h, eq_comm, add_eq_zero_iff_eq_neg] at h1
    rw [h1, inner_neg_left, neg_eq_zero, inner_self_eq_zero] at h2
    exact ⟨fderiv_pushPoint_injective hf (hlt x hx) (h2.trans (map_zero _).symm),
      by rw [h1, h2, neg_zero]⟩
  refine ⟨s, hs, hnorm, fun j t h => hL j t (hs0 _ (hLF j t) h),
    fun x hx => ⟨u x, huT x hx, hdec x hx⟩, ?_⟩
  refine sum_integral_angVel_pushField_eq hF hf hlt hs hnorm
    (fun j t h => hL j t (hs0 _ (hLF j t) h)) (fun p => ⟨fun hp => ?_, ?_⟩) (fun p hp => ?_)
    hμs hμ hsign
  · obtain ⟨⟨x, hx, rfl⟩, h, -⟩ := hZ p hp
    exact ⟨mem_image_of_mem _ hx, (hu0 x hx h).2⟩
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact hs0 x hx h
  · obtain ⟨⟨x, hx, rfl⟩, h, hi⟩ := hZ p hp
    exact isLocalIndex_normalPart hF hf hlt hs hW hFW hP hu hPT hPu hdec hx (hu0 x hx h).1 hi

end Checks.SelfIntersection
