/-
Linear forms on smooth functions that take smooth families to smooth functions: they commute with
integrals and with each other.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Functionals that respect smooth families

A linear form on the smooth functions on a finite-dimensional space that takes smooth families to
smooth functions of the parameter is a distribution with compact support.  Only the defining
property is used here: it makes the form commute with integrals over intervals, and two such
forms in separate variables commute (Fubini's theorem for distributions).

The second statement is proved by induction on the dimension: a function is a limit, along a
smooth family, of integrals of products of a function of one coordinate with a function of the
others.

## Main results

* `SmoothFamily.IsSmoothDual.map_intervalIntegral`: the form commutes with integrals.
* `SmoothFamily.IsSmoothDual.fubini`: two forms in separate variables commute.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff

noncomputable section

namespace SmoothFamily

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A linear form on smooth functions that takes smooth families to smooth functions. -/
structure IsSmoothDual (Λ : (X → ℝ) → ℝ) : Prop where
  /-- It is additive. -/
  map_add : ∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → Λ (f + g) = Λ f + Λ g
  /-- It commutes with scalars. -/
  map_smul : ∀ (c : ℝ) f, ContDiff ℝ ∞ f → Λ (c • f) = c * Λ f
  /-- Smooth families give smooth functions. -/
  contDiff_family : ∀ (m : ℕ) (g : EuclideanSpace ℝ (Fin m) × X → ℝ), ContDiff ℝ ∞ g →
    ContDiff ℝ ∞ fun t => Λ fun x => g (t, x)

variable {Λ : (X → ℝ) → ℝ}

omit [FiniteDimensional ℝ X] in
/-- The value at the zero function is zero. -/
theorem IsSmoothDual.map_zero (hΛ : IsSmoothDual Λ) : Λ (fun _ => 0) = 0 := by
  have h := hΛ.map_smul 0 (fun _ => 0) contDiff_const
  rwa [zero_smul, zero_mul] at h

omit [FiniteDimensional ℝ X] in
/-- A smooth family with parameters in any finite-dimensional space gives a smooth function. -/
theorem IsSmoothDual.contDiff_param (hΛ : IsSmoothDual Λ) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {g : P × X → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p => Λ fun x => g (p, x) := by
  let e : P ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ P)) := toEuclidean
  have h := (hΛ.contDiff_family _ (fun q => g (e.symm q.1, q.2))
    (hg.comp ((e.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd))).comp e.contDiff
  simpa [Function.comp_def] using h

/-- The integral over an interval of a smooth family is smooth. -/
theorem contDiff_intervalIntegral {g : ℝ × X → ℝ} (hg : ContDiff ℝ ∞ g) (a b : ℝ) :
    ContDiff ℝ ∞ fun x => ∫ u in a..b, g (u, x) :=
  contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral (f := fun q : X × ℝ => g (q.2, q.1))
    isOpen_univ (hg.comp (contDiff_snd.prodMk contDiff_fst)).contDiffOn)

/-- **The form commutes with integrals over intervals.** -/
theorem IsSmoothDual.map_intervalIntegral (hΛ : IsSmoothDual Λ) {g : ℝ × X → ℝ}
    (hg : ContDiff ℝ ∞ g) (a b : ℝ) :
    Λ (fun x => ∫ u in a..b, g (u, x)) = ∫ u in a..b, Λ fun x => g (u, x) := by
  let Φ : ℝ → ℝ := fun c => Λ fun x => ∫ u in a..c, g (u, x)
  have hc : ∀ x, Continuous fun u => g (u, x) := fun x =>
    hg.continuous.comp (continuous_id.prodMk continuous_const)
  have hd : ∀ c, HasDerivAt Φ (Λ fun x => g (c, x)) c := fun c => by
    have hψ : ContDiff ℝ ∞ fun q : (ℝ × X) × ℝ => g (c + q.1.1 * q.2, q.1.2) :=
      hg.comp ((contDiff_const.add (((contDiff_fst.comp contDiff_fst)).mul contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_fst))
    have hI : ContDiff ℝ ∞ fun q : ℝ × X => ∫ u in (0 : ℝ)..1, g (c + q.1 * u, q.2) :=
      contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral isOpen_univ hψ.contDiffOn)
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht := ((hΛ.contDiff_param hI).continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [zero_mul, add_zero, intervalIntegral.integral_const, sub_zero, one_smul] at ht
    refine ht.congr' (eventually_nhdsWithin_of_forall fun h (hh : h ≠ 0) => ?_)
    have e : (fun x => ∫ u in a..(c + h), g (u, x)) = (fun x => ∫ u in a..c, g (u, x)) +
        h • fun x => ∫ u in (0 : ℝ)..1, g (c + h * u, x) := funext fun x => by
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [intervalIntegral.smul_integral_comp_add_mul (fun u => g (u, x)), mul_zero, add_zero,
        mul_one, intervalIntegral.integral_add_adjacent_intervals
          ((hc x).intervalIntegrable _ _) ((hc x).intervalIntegrable _ _)]
    have hJ : ContDiff ℝ ∞ fun x => ∫ u in (0 : ℝ)..1, g (c + h * u, x) :=
      hI.comp (contDiff_const.prodMk contDiff_id)
    have hJ' : ContDiff ℝ ∞ (h • fun x => ∫ u in (0 : ℝ)..1, g (c + h * u, x)) := hJ.const_smul h
    simp only [Φ, e]
    rw [hΛ.map_add _ _ (contDiff_intervalIntegral hg a c) hJ', hΛ.map_smul h _ hJ,
      add_sub_cancel_left, smul_eq_mul, inv_mul_cancel_left₀ hh]
  have hcont : Continuous fun c => Λ fun x => g (c, x) := (hΛ.contDiff_param hg).continuous
  have h0 : Φ a = 0 := by simpa [Φ] using hΛ.map_zero
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun c _ => hd c)
    (hcont.intervalIntegrable a b)
  rw [h, h0, sub_zero]

/-- The two ways of applying two forms to a family agree at `0` if they agree at positive
parameters. -/
theorem apply_comm_of_forall_pos {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (hΛ : IsSmoothDual Λ) {Γ : (Y → ℝ) → ℝ} (hΓ : IsSmoothDual Γ)
    {g : ℝ × X × Y → ℝ} (hg : ContDiff ℝ ∞ g)
    (h : ∀ t, 0 < t → Λ (fun x => Γ fun y => g (t, x, y)) = Γ (fun y => Λ fun x => g (t, x, y))) :
    Λ (fun x => Γ fun y => g (0, x, y)) = Γ fun y => Λ fun x => g (0, x, y) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × X => Γ fun y => g (q.1, q.2, y) :=
    hΓ.contDiff_param (g := fun q : (ℝ × X) × Y => g (q.1.1, q.1.2, q.2))
      (hg.comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))
  have h2 : ContDiff ℝ ∞ fun q : ℝ × Y => Λ fun x => g (q.1, x, q.2) :=
    hΛ.contDiff_param (g := fun q : (ℝ × Y) × X => g (q.1.1, q.2, q.1.2))
      (hg.comp ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))))
  exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] (0 : ℝ))
    (((hΛ.contDiff_param h1).continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
    (((hΓ.contDiff_param h2).continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall h)

/-- A form on functions of `q + 1` coordinates restricted to the products with a fixed function
of the first coordinate. -/
theorem IsSmoothDual.mul_head {q : ℕ} {Γ : ((Fin (q + 1) → ℝ) → ℝ) → ℝ} (hΓ : IsSmoothDual Γ)
    {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) :
    IsSmoothDual fun h : (Fin q → ℝ) → ℝ => Γ fun y => e (y 0) * h (Fin.tail y) := by
  have htail : ContDiff ℝ ∞ fun y : Fin (q + 1) → ℝ => Fin.tail y :=
    contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ
  have h0 : ContDiff ℝ ∞ fun y : Fin (q + 1) → ℝ => e (y 0) := he.comp (contDiff_apply ℝ ℝ 0)
  refine ⟨fun f g hf hg => ?_, fun c f hf => ?_, fun m g hg => ?_⟩
  · exact (congrArg Γ (funext fun y => mul_add _ _ _)).trans
      (hΓ.map_add (fun y => e (y 0) * f (Fin.tail y)) (fun y => e (y 0) * g (Fin.tail y))
        (h0.mul (hf.comp htail)) (h0.mul (hg.comp htail)))
  · exact (congrArg Γ (funext fun y => by simp [mul_left_comm])).trans
      (hΓ.map_smul c (fun y => e (y 0) * f (Fin.tail y)) (h0.mul (hf.comp htail)))
  · exact hΓ.contDiff_param (g := fun p : EuclideanSpace ℝ (Fin m) × (Fin (q + 1) → ℝ) =>
      e (p.2 0) * g (p.1, Fin.tail p.2))
      ((h0.comp contDiff_snd).mul (hg.comp (contDiff_fst.prodMk (htail.comp contDiff_snd))))

/-- A smoothing of a function with bounded support in the first coordinate is an integral, over a
fixed interval, of products. -/
theorem smoothing_eq_integral (ψ : ContDiffBump (0 : ℝ)) {φ : ℝ → ℝ}
    {R t : ℝ} (ht : 0 < t) (hsupp : Function.support φ ⊆ Ioc (-R) R) (z : ℝ) :
    ∫ w in (-ψ.rOut)..ψ.rOut, ψ w * φ (z - t * w) =
      ∫ b in (-R)..R, t⁻¹ * (ψ ((z - b) / t) * φ b) := by
  have hball : Function.support (ψ : ℝ → ℝ) ⊆ Ioo (-ψ.rOut) ψ.rOut := by
    rw [ψ.support_eq, Real.ball_eq_Ioo]
    simp
  have hs : Function.support (fun b => ψ ((z - b) / t) * φ b) ⊆
      Ioc (z - t * ψ.rOut) (z - t * -ψ.rOut) := fun b hb => by
    have h := hball (left_ne_zero_of_mul hb)
    rw [mem_Ioo, div_lt_iff₀ ht, lt_div_iff₀ ht] at h
    constructor <;> nlinarith
  calc ∫ w in (-ψ.rOut)..ψ.rOut, ψ w * φ (z - t * w)
      = ∫ w in (-ψ.rOut)..ψ.rOut, (fun b => ψ ((z - b) / t) * φ b) (z - t * w) := by
        simp [ht.ne']
    _ = t⁻¹ * ∫ b in (z - t * ψ.rOut)..(z - t * -ψ.rOut), ψ ((z - b) / t) * φ b := by
        rw [intervalIntegral.integral_comp_sub_mul (fun b => ψ ((z - b) / t) * φ b) ht.ne',
          smul_eq_mul]
    _ = t⁻¹ * ∫ b in (-R)..R, ψ ((z - b) / t) * φ b := by
        rw [intervalIntegral.integral_eq_integral_of_support_subset hs,
          intervalIntegral.integral_eq_integral_of_support_subset
            (fun b hb => hsupp (right_ne_zero_of_mul (Function.mem_support.1 hb)))]
    _ = _ := (intervalIntegral.integral_const_mul _ _).symm

/-- **Fubini's theorem**: two forms in separate variables commute. -/
theorem IsSmoothDual.fubini (hΛ : IsSmoothDual Λ) :
    ∀ {q : ℕ} {Γ : ((Fin q → ℝ) → ℝ) → ℝ}, IsSmoothDual Γ →
      ∀ {f : X × (Fin q → ℝ) → ℝ}, ContDiff ℝ ∞ f →
        Λ (fun x => Γ fun y => f (x, y)) = Γ fun y => Λ fun x => f (x, y) := by
  intro q
  induction q with
  | zero =>
    intro Γ hΓ f hf
    have hf0 : ContDiff ℝ ∞ fun x => f (x, 0) := hf.comp (contDiff_id.prodMk contDiff_const)
    have e1 : ∀ (c : ℝ), (Γ fun _ => c) = c * Γ fun _ => 1 := fun c => by
      rw [← hΓ.map_smul c _ contDiff_const]
      exact congrArg Γ (funext fun y => by simp)
    have e2 : ∀ x (y : Fin 0 → ℝ), f (x, y) = f (x, 0) := fun x y => by
      rw [Subsingleton.elim y 0]
    simp only [e2]
    rw [e1 (Λ fun x => f (x, 0)), mul_comm, ← hΛ.map_smul _ _ hf0]
    exact congrArg Λ (funext fun x => by rw [e1 (f (x, 0))]; simp [mul_comm])
  | succ q ih =>
    intro Γ hΓ
    -- products with a function of the first coordinate
    have hprod : ∀ {e : ℝ → ℝ}, ContDiff ℝ ∞ e → ∀ {h : X × (Fin q → ℝ) → ℝ}, ContDiff ℝ ∞ h →
        Λ (fun x => Γ fun y => e (y 0) * h (x, Fin.tail y)) =
          Γ fun y => Λ fun x => e (y 0) * h (x, Fin.tail y) := by
      intro e he h hh
      refine (ih (hΓ.mul_head he) hh).trans (congrArg Γ (funext fun y => ?_))
      exact (hΛ.map_smul (e (y 0)) (fun x => h (x, Fin.tail y))
        (hh.comp (contDiff_id.prodMk contDiff_const))).symm.trans
        (congrArg Λ (funext fun x => by simp))
    obtain ⟨ψ⟩ : Nonempty (ContDiffBump (0 : ℝ)) := inferInstance
    have htail : ContDiff ℝ ∞ fun y : Fin (q + 1) → ℝ => Fin.tail y :=
      contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ
    have hhead : ContDiff ℝ ∞ fun y : Fin (q + 1) → ℝ => y 0 := contDiff_apply ℝ ℝ 0
    have hcons : ContDiff ℝ ∞ fun p : ℝ × (Fin q → ℝ) => (Fin.cons p.1 p.2 : Fin (q + 1) → ℝ) :=
      contDiff_pi.2 fun i => Fin.cases (by simpa using contDiff_fst)
        (fun j => by simpa [Function.comp_def] using (contDiff_apply ℝ ℝ j).comp contDiff_snd) i
    -- functions with bounded support in the first coordinate
    have hbdd : ∀ {R : ℝ}, 0 < R → ∀ {f : X × (Fin (q + 1) → ℝ) → ℝ}, ContDiff ℝ ∞ f →
        (∀ x y, y 0 ∉ Ioc (-R) R → f (x, y) = 0) →
        Λ (fun x => Γ fun y => f (x, y)) = Γ fun y => Λ fun x => f (x, y) := by
      intro R hR f hf hfR
      let c := ∫ w in (-ψ.rOut)..ψ.rOut, ψ w
      have hc : 0 < c := intervalIntegral.intervalIntegral_pos_of_pos_on
        (ψ.continuous.intervalIntegrable _ _)
        (fun w hw => ψ.pos_of_mem_ball (by rw [Real.ball_eq_Ioo]; simpa using hw))
        (by linarith [ψ.rOut_pos])
      let g : ℝ × X × (Fin (q + 1) → ℝ) → ℝ := fun p => ∫ w in (-ψ.rOut)..ψ.rOut,
        ψ w * f (p.2.1, Fin.cons (p.2.2 0 - p.1 * w) (Fin.tail p.2.2))
      have hg : ContDiff ℝ ∞ g := contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral
        (f := fun r : (ℝ × X × (Fin (q + 1) → ℝ)) × ℝ =>
          ψ r.2 * f (r.1.2.1, Fin.cons (r.1.2.2 0 - r.1.1 * r.2) (Fin.tail r.1.2.2)))
        isOpen_univ (((ψ.contDiff).comp contDiff_snd).mul (hf.comp
          ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk (hcons.comp
            (((hhead.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).sub
              ((contDiff_fst.comp contDiff_fst).mul contDiff_snd)).prodMk
              (htail.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))))))).contDiffOn)
      have h0 : ∀ x y, g (0, x, y) = c * f (x, y) := fun x y => by
        simp only [g, c, zero_mul, sub_zero, Fin.cons_self_tail]
        exact intervalIntegral.integral_mul_const _ _
      have key := apply_comm_of_forall_pos hΛ hΓ hg fun t ht => by
        let h : ℝ × X × (Fin (q + 1) → ℝ) → ℝ := fun p =>
          t⁻¹ * (ψ ((p.2.2 0 - p.1) / t) * f (p.2.1, Fin.cons p.1 (Fin.tail p.2.2)))
        have hh : ContDiff ℝ ∞ h := contDiff_const.mul ((ψ.contDiff.comp
          (((hhead.comp (contDiff_snd.comp contDiff_snd)).sub contDiff_fst).div_const t)).mul
          (hf.comp ((contDiff_fst.comp contDiff_snd).prodMk (hcons.comp
            (contDiff_fst.prodMk (htail.comp (contDiff_snd.comp contDiff_snd)))))))
        have e : ∀ x y, g (t, x, y) = ∫ b in (-R)..R, h (b, x, y) := fun x y =>
          smoothing_eq_integral ψ (φ := fun b => f (x, Fin.cons b (Fin.tail y))) ht
            (fun b hb => by_contra fun hn => hb (hfR x _ (by simpa using hn))) (y 0)
        simp only [e]
        have h1 : ∀ b, Λ (fun x => Γ fun y => h (b, x, y)) = Γ fun y => Λ fun x => h (b, x, y) :=
          fun b => by
            simpa [h, mul_assoc] using hprod (e := fun z => t⁻¹ * ψ ((z - b) / t))
              (contDiff_const.mul (ψ.contDiff.comp ((contDiff_id.sub contDiff_const).div_const t)))
              (h := fun p => f (p.1, Fin.cons b p.2))
              (hf.comp (contDiff_fst.prodMk (hcons.comp (contDiff_const.prodMk contDiff_snd))))
        have hΓh : ContDiff ℝ ∞ fun p : ℝ × X => Γ fun y => h (p.1, p.2, y) :=
          hΓ.contDiff_param (g := fun r : (ℝ × X) × (Fin (q + 1) → ℝ) => h (r.1.1, r.1.2, r.2))
            (hh.comp ((contDiff_fst.comp contDiff_fst).prodMk
              ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))
        have hΛh : ContDiff ℝ ∞ fun p : ℝ × (Fin (q + 1) → ℝ) => Λ fun x => h (p.1, x, p.2) :=
          hΛ.contDiff_param (g := fun r : (ℝ × (Fin (q + 1) → ℝ)) × X => h (r.1.1, r.2, r.1.2))
            (hh.comp ((contDiff_fst.comp contDiff_fst).prodMk
              (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))))
        have a1 : ∀ x, (Γ fun y => ∫ b in (-R)..R, h (b, x, y)) =
            ∫ b in (-R)..R, Γ fun y => h (b, x, y) := fun x =>
          hΓ.map_intervalIntegral (g := fun p => h (p.1, x, p.2))
            (hh.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))) _ _
        have a2 : ∀ y, (Λ fun x => ∫ b in (-R)..R, h (b, x, y)) =
            ∫ b in (-R)..R, Λ fun x => h (b, x, y) := fun y =>
          hΛ.map_intervalIntegral (g := fun p => h (p.1, p.2, y))
            (hh.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))) _ _
        simp only [a1, a2, hΛ.map_intervalIntegral hΓh, hΓ.map_intervalIntegral hΛh, h1]
      simp only [h0] at key
      have hfx : ContDiff ℝ ∞ fun x => Γ fun y => f (x, y) := hΓ.contDiff_param hf
      have hfy : ContDiff ℝ ∞ fun y => Λ fun x => f (x, y) :=
        hΛ.contDiff_param (g := fun p => f (p.2, p.1)) (hf.comp (contDiff_snd.prodMk contDiff_fst))
      have b1 : ∀ x, (Γ fun y => c * f (x, y)) = c * Γ fun y => f (x, y) := fun x =>
        hΓ.map_smul c (fun y => f (x, y)) (hf.comp (contDiff_const.prodMk contDiff_id))
      have b2 : ∀ y, (Λ fun x => c * f (x, y)) = c * Λ fun x => f (x, y) := fun y =>
        hΛ.map_smul c (fun x => f (x, y)) (hf.comp (contDiff_id.prodMk contDiff_const))
      simp only [b1, b2] at key
      exact mul_left_cancel₀ hc.ne'
        (((hΛ.map_smul c _ hfx).symm.trans key).trans (hΓ.map_smul c _ hfy))
    -- cut the first coordinate off
    intro f hf
    have key := apply_comm_of_forall_pos hΛ hΓ
      (g := fun p => ψ (p.1 * p.2.2 0) * f (p.2.1, p.2.2))
      ((ψ.contDiff.comp (contDiff_fst.mul (hhead.comp (contDiff_snd.comp contDiff_snd)))).mul
        (hf.comp contDiff_snd)) fun t ht =>
      hbdd (R := ψ.rOut / t) (div_pos ψ.rOut_pos ht)
        (f := fun p => ψ (t * p.2 0) * f p)
        ((ψ.contDiff.comp (contDiff_const.mul (hhead.comp contDiff_snd))).mul hf)
        fun x y hy => by
          rw [ψ.zero_of_le_dist (le_of_not_gt fun hd => hy ?_), zero_mul]
          rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos ht, ← lt_div_iff₀' ht, abs_lt] at hd
          exact ⟨hd.1, hd.2.le⟩
    simpa [ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le)] using key

end SmoothFamily
