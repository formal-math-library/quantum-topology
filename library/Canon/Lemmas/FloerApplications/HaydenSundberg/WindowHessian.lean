/-
Seen backwards, a band in a window has no local maximum of the time.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.ImageCobordism
import Canon.Lemmas.FloerApplications.HaydenSundberg.ReverseHessian
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowSaddle
import Canon.Lemmas.Knot.Cobordism.HeightHessian
import Canon.Lemmas.Knot.Cobordism.TimeCritical

/-!
# The critical point of a band in a window

The time on the band of a window is critical only at the middle of the square, where it is
`1 / 2 + 2 x₁² - x₀² / (2 c²)`.  So in every parametrization its second derivative there is
negative on some vector, and the same holds of any image of the band under a diffeomorphism of
space.  So the reverse of such a cobordism has the second derivative positive on some vector at
each critical point of the time.

## Main results

* `FarFloer.HaydenSundberg.exists_hessian_neg_window`;
* `FarFloer.HaydenSundberg.hasPosHessian_reverse_of_imageWindow`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Knot TopologicalFour.BallSurfaces

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Link 𝓘(ℝ, E3) E3 n} {c : ℝ}
  {co : E3 × ℝ → ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)}
  {φ : ℝ × ℝ → E3 × ℝ} {q : ℝ × ℝ}

/-- Outside the square the time on the band of a window is not critical. -/
theorem fderiv_time_ne_zero_of_outside (hL : IsBandWindow L c)
    (hφ : IsPositiveChart (windowCarrier L c) co V φ) (hq : q ∈ V)
    (hout : c < |(φ q).1 0| ∨ 3 / 5 < |(φ q).1 1|) :
    fderiv ℝ (fun r => (φ r).2) q ≠ 0 := by
  have hU : IsOpen {p : E3 × ℝ | c < |p.1 0| ∨ 3 / 5 < |p.1 1|} :=
    (isOpen_lt continuous_const
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst).abs).union
      (isOpen_lt continuous_const
        ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst).abs)
  refine fderiv_time_ne_zero_of_cylinder L hφ hq ?_
  filter_upwards [hφ.isOpen.mem_nhds hq,
    (hφ.differentiableAt hq).continuousAt (hU.mem_nhds hout)] with r hr hrU
  exact (hL.mem_windowCarrier_iff_of_outside hrU).1 (hφ.mapsTo hr)

/-- **At a critical point of the time on the band of a window the second derivative is negative
on some vector.** -/
theorem exists_hessian_neg_window (hL : IsBandWindow L c)
    (hφ : IsPositiveChart (windowCarrier L c) co V φ) (hq : q ∈ V)
    (hcrit : fderiv ℝ (fun r => (φ r).2) q = 0) :
    ∃ v, fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v < 0 := by
  by_cases hout : c < |(φ q).1 0| ∨ 3 / 5 < |(φ q).1 1|
  · exact absurd hcrit (fderiv_time_ne_zero_of_outside hL hφ hq hout)
  rw [not_or, not_lt, not_lt] at hout
  set U : Set (E3 × ℝ) := {p | |p.1 0| < 1 ∧ |p.1 1| < 1}
  have hU : IsOpen U :=
    (isOpen_lt ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst).abs
      continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst).abs
        continuous_const)
  set W := V ∩ φ ⁻¹' U
  have hW : IsOpen W := hφ.contDiffOn.continuousOn.isOpen_inter_preimage hφ.isOpen hU
  have hqW : q ∈ W := ⟨hq, hout.1.trans_lt hL.c_lt, by linarith [hout.2]⟩
  have h : IsPositiveChart (windowCarrier L c ∩ U) co W φ :=
    (hφ.mono inter_subset_left hW).of_inter_eq hU (by rw [inter_assoc, inter_self])
      (fun r hr => hr.2) fun _ _ => rfl
  have hS : ∀ x ∈ windowCarrier L c ∩ U,
      x.1 2 = 0 ∧ x.1 0 ^ 2 = c ^ 2 * bandLevel (x.1 1) x.2 := fun x hx => by
    obtain ⟨a, b⟩ := (hL.mem_windowCarrier_iff_of_inside hx.2.1 hx.2.2).1 hx.1
    exact ⟨a, sub_eq_zero.1 b⟩
  obtain ⟨hc, ht⟩ := h.contDiffAt_coords hqW
  have ha := ((hc 0).differentiableAt (by simp)).hasFDerivAt
  have hb := ((hc 1).differentiableAt (by simp)).hasFDerivAt
  have hu : HasFDerivAt (fun r => (φ r).1 1 ^ 2 + bandShift (φ r).2)
      ((2 * (φ q).1 1) • fderiv ℝ (fun r => (φ r).1 1) q) q := by
    have h2 := ((contDiff_bandShift.differentiable (by simp) _).hasFDerivAt.comp q
      (ht.differentiableAt (by simp)).hasFDerivAt)
    rw [hcrit, ContinuousLinearMap.comp_zero] at h2
    exact ((hb.pow 2).add h2).congr_fderiv (by simp [two_mul, add_smul])
  have hev : (fun r => (φ r).1 0 ^ 2) =ᶠ[𝓝 q]
      fun r => c ^ 2 * bandShape ((φ r).1 1 ^ 2 + bandShift (φ r).2) := by
    filter_upwards [hW.mem_nhds hqW] with r hr
    exact (hS _ (h.mapsTo hr)).2
  have hR := (((contDiff_bandShape.differentiable (by simp) _).hasFDerivAt.comp q hu).const_mul
    (c ^ 2))
  have hD := (ha.pow 2).unique (hR.congr_of_eventuallyEq hev)
  have key : ∀ y : ℝ × ℝ, 2 * (φ q).1 0 * y.1 = c ^ 2 *
      fderiv ℝ bandShape ((φ q).1 1 ^ 2 + bandShift (φ q).2) (2 * (φ q).1 1 * y.2) := by
    intro y
    obtain ⟨x, rfl⟩ := h.exists_apply_coords hqW (fun x hx => (hS x hx).1) hcrit y
    have := DFunLike.congr_fun hD x
    simp [mul_assoc, two_mul, add_smul] at this ⊢
    linarith
  have h0 : (φ q).1 0 = 0 := by simpa using key (1, 0)
  have hz : (φ q).1 1 ^ 2 + bandShift (φ q).2 = 0 := by
    have := (hS _ (h.mapsTo hqW)).2
    rw [h0, zero_pow two_ne_zero, zero_eq_mul] at this
    exact bandShape_eq_zero_iff.1 (this.resolve_left (pow_ne_zero 2 hL.c_pos.ne'))
  have hshape : fderiv ℝ bandShape 0 1 = 4 := by
    have he : bandShape =ᶠ[𝓝 0] fun u => 4 * u := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)] with u hu
      exact bandShape_of_le (le_of_lt hu)
    rw [he.fderiv_eq, fderiv_apply_one_eq_deriv]
    simp
  have h1 : (φ q).1 1 = 0 := by
    have := key (0, 1)
    rw [hz, mul_zero, mul_one,
      show fderiv ℝ bandShape 0 (2 * (φ q).1 1) =
        (2 * (φ q).1 1) * fderiv ℝ bandShape 0 1 from by
          rw [← smul_eq_mul (2 * (φ q).1 1) (fderiv ℝ bandShape 0 1), ← map_smul, smul_eq_mul,
            mul_one], hshape] at this
    simpa [hL.c_pos.ne'] using this.symm
  have ht0 : (φ q).2 = 1 / 2 := bandShift_eq_zero_iff.1 (by simpa [h1] using hz)
  have heq : (fun r => (φ r).2) =ᶠ[𝓝 q] fun r =>
      1 / 2 + (-(1 / (2 * c ^ 2))) * (φ r).1 0 ^ 2 + 2 * (φ r).1 1 ^ 2 := by
    filter_upwards [hev,
      hu.continuousAt.eventually_lt_const (show (φ q).1 1 ^ 2 + bandShift (φ q).2 < 1 / 8 by
        rw [hz]; norm_num),
      ht.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds
        (show (φ q).2 ∈ Ioo (7 / 16 : ℝ) (9 / 16) by rw [ht0]; constructor <;> norm_num))]
      with r he hlt hr2
    rw [bandShape_of_le hlt.le, bandShift_of_mem hr2.1.le hr2.2.le] at he
    have := hL.c_pos
    field_simp
    linarith
  obtain ⟨v, hv⟩ := h.exists_apply_coords hqW (fun x hx => (hS x hx).1) hcrit (1, 0)
  obtain ⟨hv0, hv1⟩ := Prod.mk_inj.1 hv
  refine ⟨v, ?_⟩
  rw [fderiv_fderiv_of_eventuallyEq_squares (hc 0) (hc 1) contDiffAt_const contDiffAt_const
    h0 h1 _ heq, hv0, hv1]
  have : 0 < 1 / (2 * c ^ 2) := by have := hL.c_pos; positivity
  linarith

variable {m₀ m₁ : ℕ} {K₀ : Link 𝓘(ℝ, E3) E3 m₀} {K₁ : Link 𝓘(ℝ, E3) E3 m₁}
  {A A' : Set E3} {g g' : E3 → E3}

/-- **An image of a band in a window, seen backwards**, has at each critical point of the time a
second derivative that is positive on some vector. -/
theorem hasPosHessian_reverse_of_imageWindow (hL : IsBandWindow L c) (hA : IsOpen A)
    (hA' : IsOpen A') (hg : ContDiffOn ℝ ∞ g A) (hg' : ContDiffOn ℝ ∞ g' A')
    (hAA : MapsTo g A A') (hAA' : MapsTo g' A' A) (hl : LeftInvOn g' g A) (hr : LeftInvOn g g' A')
    (hwin : ∀ p ∈ windowCarrier L c, p.1 ∈ A) {S : LinkCobordism K₀ K₁}
    (hS : S.carrier = (fun p : E3 × ℝ => (g p.1, p.2)) '' windowCarrier L c) :
    S.reverse.HasPosHessian := by
  intro V φ hφ q hq hcrit
  set Φ : E3 × ℝ → E3 × ℝ := fun p => (g' p.1, 1 - p.2)
  set Ψ : E3 × ℝ → E3 × ℝ := fun p => (g p.1, 1 - p.2)
  have hmem : ∀ p ∈ S.reverse.carrier, p.1 ∈ A' := by
    rintro ⟨x, t⟩ hp
    obtain ⟨z, hz, e⟩ := hS.subset ((LinkCobordism.mem_reverse_carrier S x t).1 hp)
    rw [show x = g z.1 from (congrArg Prod.fst e).symm]
    exact hAA (hwin z hz)
  have hch := isPositiveChart_comp_of_isOpen hφ (U := Prod.fst ⁻¹' A') (W := Prod.fst ⁻¹' A)
    (Φ := Φ) (Ψ := Ψ) (hA'.preimage continuous_fst) (hA.preimage continuous_fst) hmem
    ((hg'.comp contDiffOn_fst (mapsTo_preimage _ _)).prodMk
      (contDiffOn_const.sub contDiffOn_snd))
    ((hg.comp contDiffOn_fst (mapsTo_preimage _ _)).prodMk
      (contDiffOn_const.sub contDiffOn_snd))
    (fun p hp => hAA' hp) (fun p hp => Prod.ext (hr hp) (sub_sub_cancel 1 p.2))
  have himg : Φ '' S.reverse.carrier = windowCarrier L c := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨y, s⟩, hy, e⟩
      obtain ⟨⟨z, u⟩, hz, e'⟩ := hS.subset ((LinkCobordism.mem_reverse_carrier S y s).1 hy)
      obtain ⟨e1, e2⟩ : g z = y ∧ u = 1 - s := Prod.mk_inj.1 e'
      obtain ⟨e3, e4⟩ : g' y = x ∧ 1 - s = t := Prod.mk_inj.1 e
      rw [← e3, ← e4, ← e1, ← e2, hl (hwin _ hz)]
      exact hz
    · intro hz
      refine ⟨(g x, 1 - t), (LinkCobordism.mem_reverse_carrier S _ _).2 ?_,
        Prod.ext (hl (hwin _ hz)) (sub_sub_cancel 1 t)⟩
      rw [sub_sub_cancel]
      exact hS.symm.subset ⟨_, hz, rfl⟩
  rw [himg] at hch
  have hneg : fderiv ℝ (fun r => ((Φ ∘ φ) r).2) = -fderiv ℝ fun r => (φ r).2 :=
    funext fun r => fderiv_const_sub (f := fun r => (φ r).2) 1
  obtain ⟨v, hv⟩ := exists_hessian_neg_window hL hch hq
    (by rw [hneg, Pi.neg_apply, hcrit, neg_zero])
  rw [hneg, fderiv_neg] at hv
  exact ⟨v, by simpa using hv⟩

end FarFloer.HaydenSundberg

end
