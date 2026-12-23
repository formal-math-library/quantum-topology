/-
Complex forms with few antiholomorphic factors.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The types of complex forms

On a real normed space `E` with an endomorphism `J`, such as the multiplication by `i` on a complex
space, the complex alternating forms are filtered by the number of their antiholomorphic factors.
A form has fewer than `b` of them if all `b`-fold contractions with antiholomorphic vectors
`v + i J v` vanish.

## Main definitions

* `FurtherNotions.DeligneWeight.barContract J v`: the contraction with `v + i J v`.
* `FurtherNotions.DeligneWeight.antiLT J b n`: the `n`-forms with fewer than `b` antiholomorphic
  factors.
* `FurtherNotions.DeligneWeight.holFiltration J a n`: the Hodge filtration, the `n`-forms with at least
  `a` holomorphic factors.

## Main results

* `FurtherNotions.DeligneWeight.mem_antiLT_one`: the forms without antiholomorphic factors.
* `FurtherNotions.DeligneWeight.compContinuousLinearMap_mem_antiLT`: pull-backs.
* `FurtherNotions.DeligneWeight.extDeriv_mem_holFiltration`: the exterior derivative keeps the Hodge
  filtration.
-/

open Complex ContinuousAlternatingMap Topology

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E →L[ℝ] E} {b n : ℕ}

theorem curryLeft_curryLeft_swap (η : E [⋀^Fin (n + 2)]→L[ℝ] ℂ) (u v : E) :
    (η.curryLeft u).curryLeft v = -(η.curryLeft v).curryLeft u := by
  have h := η.curryLeft_same (u + v)
  simp only [map_add, curryLeft_add, _root_.add_apply, curryLeft_same, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by rw [← h]; abel)

/-- The contraction of a complex form with the antiholomorphic vector `v + i J v`. -/
def barContract (J : E →L[ℝ] E) (v : E) :
    (E [⋀^Fin (n + 1)]→L[ℝ] ℂ) →L[ℂ] E [⋀^Fin n]→L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun η => η.curryLeft v + I • η.curryLeft (J v)
      map_add' := fun η θ => by
        simp only [curryLeft_add, _root_.add_apply, smul_add]
        abel
      map_smul' := fun c η => by
        ext w
        simp
        ring }
    (‖v‖ + ‖J v‖) fun η => by
      have h : ∀ u, ‖η.curryLeft u‖ ≤ ‖η‖ * ‖u‖ := fun u =>
        (η.curryLeft.le_opNorm u).trans_eq (by rw [norm_curryLeft])
      calc ‖η.curryLeft v + I • η.curryLeft (J v)‖
          ≤ ‖η.curryLeft v‖ + ‖I • η.curryLeft (J v)‖ := norm_add_le _ _
        _ ≤ (‖v‖ + ‖J v‖) * ‖η‖ := by
          rw [norm_smul, norm_I, one_mul]
          linarith [h v, h (J v)]

theorem barContract_apply (v : E) (η : E [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    barContract J v η = η.curryLeft v + I • η.curryLeft (J v) := rfl

theorem barContract_curryLeft (u v : E) (η : E [⋀^Fin (n + 2)]→L[ℝ] ℂ) :
    barContract J v (η.curryLeft u) = -(barContract J v η).curryLeft u := by
  simp only [barContract_apply, curryLeft_curryLeft_swap η u]
  ext w
  simp
  ring

/-- The contraction of the alternating sum of a linear map with an antiholomorphic vector. -/
theorem barContract_alternatizeUncurryFin (f : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] ℂ) (v : E) :
    barContract J v (alternatizeUncurryFin f) = f v + I • f (J v) -
      alternatizeUncurryFin (((barContract J v).restrictScalars ℝ).comp f) := by
  have h : ∀ (u : E) (w : Fin (n + 1) → E), alternatizeUncurryFin f (Matrix.vecCons u w) =
      f u w - ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) • f (w i) (Matrix.vecCons u (i.removeNth w)) := by
    intro u w
    have h1 : ∀ i : Fin (n + 1), Fin.removeNth i.succ (Matrix.vecCons u w) =
        Matrix.vecCons u (i.removeNth w) := fun i => by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j <;> simp [Fin.removeNth]
    have h2 : Fin.removeNth 0 (Matrix.vecCons u w) = w := by simp [Fin.removeNth_zero]
    rw [alternatizeUncurryFin_apply, Fin.sum_univ_succ]
    simp [h1, h2, pow_succ, sub_eq_add_neg]
  ext w
  simp only [barContract_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, curryLeft_apply_apply,
    h, alternatizeUncurryFin_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.smul_sum, smul_comm I]
  abel

variable (J) in
/-- The forms of degree `n` with **fewer than `b` antiholomorphic factors**: all `b`-fold
contractions with antiholomorphic vectors vanish. -/
def antiLT : ℕ → (n : ℕ) → Submodule ℂ (E [⋀^Fin n]→L[ℝ] ℂ)
  | 0, _ => ⊥
  | _ + 1, 0 => ⊤
  | b + 1, n + 1 => ⨅ v, (antiLT b n).comap (barContract J v).toLinearMap

variable (J) in
/-- The **Hodge filtration**: the forms of degree `n` with at least `a` holomorphic factors. -/
def holFiltration (a : ℤ) (n : ℕ) : Submodule ℂ (E [⋀^Fin n]→L[ℝ] ℂ) :=
  antiLT J (n + 1 - a).toNat n

theorem mem_antiLT_zero {η : E [⋀^Fin n]→L[ℝ] ℂ} : η ∈ antiLT J 0 n ↔ η = 0 := by
  rw [antiLT, Submodule.mem_bot]

theorem mem_antiLT_succ_zero (η : E [⋀^Fin 0]→L[ℝ] ℂ) : η ∈ antiLT J (b + 1) 0 := by
  rw [antiLT]
  exact Submodule.mem_top

theorem mem_antiLT_succ {η : E [⋀^Fin (n + 1)]→L[ℝ] ℂ} :
    η ∈ antiLT J (b + 1) (n + 1) ↔ ∀ v, barContract J v η ∈ antiLT J b n := by
  simp only [antiLT, Submodule.mem_iInf, Submodule.mem_comap, ContinuousLinearMap.coe_coe]

/-- The forms without antiholomorphic factors are those that are linear for `J` and `i`. -/
theorem mem_antiLT_one {η : E [⋀^Fin (n + 1)]→L[ℝ] ℂ} :
    η ∈ antiLT J 1 (n + 1) ↔ ∀ v, η.curryLeft (J v) = I • η.curryLeft v := by
  refine mem_antiLT_succ.trans (forall_congr' fun v => ?_)
  have h : I • barContract J v η = I • η.curryLeft v - η.curryLeft (J v) := by
    ext w
    simp [barContract_apply, ← mul_assoc, sub_eq_add_neg]
  rw [mem_antiLT_zero, ← smul_eq_zero_iff_right I_ne_zero, h, sub_eq_zero, eq_comm]

theorem antiLT_le_succ (b n : ℕ) : antiLT J b n ≤ antiLT J (b + 1) n := by
  induction b generalizing n with
  | zero => exact fun η h => by rw [mem_antiLT_zero.1 h]; exact zero_mem _
  | succ b ih =>
    cases n with
    | zero => exact fun η _ => mem_antiLT_succ_zero η
    | succ n => exact fun η h => mem_antiLT_succ.2 fun v => ih n (mem_antiLT_succ.1 h v)

theorem antiLT_mono (J : E →L[ℝ] E) (n : ℕ) : Monotone fun b => antiLT J b n :=
  monotone_nat_of_le_succ fun b => antiLT_le_succ b n

theorem antiLT_eq_top (h : n < b) : antiLT J b n = ⊤ := by
  refine top_unique fun η _ => ?_
  induction n generalizing b with
  | zero =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    exact mem_antiLT_succ_zero η
  | succ n ih =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
    exact mem_antiLT_succ.2 fun v => ih (by omega) _ trivial

/-- Pull-backs along maps that commute with the endomorphisms keep the bound on the number of
antiholomorphic factors. -/
theorem compContinuousLinearMap_mem_antiLT {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {J' : E' →L[ℝ] E'} {L : E' →L[ℝ] E} (hL : ∀ v, L (J' v) = J (L v)) {η : E [⋀^Fin n]→L[ℝ] ℂ}
    (h : η ∈ antiLT J b n) : η.compContinuousLinearMap L ∈ antiLT J' b n := by
  induction n generalizing b with
  | zero =>
    cases b with
    | zero => rw [mem_antiLT_zero.1 h]; exact zero_mem _
    | succ b => exact mem_antiLT_succ_zero _
  | succ n ih =>
    cases b with
    | zero => rw [mem_antiLT_zero.1 h]; exact zero_mem _
    | succ b =>
      refine mem_antiLT_succ.2 fun v => ?_
      have h1 := ih (mem_antiLT_succ.1 h (L v))
      convert h1 using 1
      ext w
      simp [barContract_apply, hL]

theorem alternatizeUncurryFin_eq_zero {f : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ} (h : ∀ v, f v = 0) :
    alternatizeUncurryFin f = 0 := by
  ext w
  simp [alternatizeUncurryFin_apply, h]

/-- The alternating sum of a linear map with values in the forms with fewer than `b` antiholomorphic
factors has fewer than `b + 1` of them. -/
theorem alternatizeUncurryFin_mem_antiLT {f : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ}
    (h : ∀ v, f v ∈ antiLT J b n) : alternatizeUncurryFin f ∈ antiLT J (b + 1) (n + 1) := by
  induction n generalizing b with
  | zero =>
    cases b with
    | zero =>
      rw [alternatizeUncurryFin_eq_zero fun v => mem_antiLT_zero.1 (h v)]
      exact zero_mem _
    | succ b => exact (antiLT_eq_top (J := J) (b := b + 2) (n := 1) (by omega)).ge trivial
  | succ n ih =>
    refine mem_antiLT_succ.2 fun v => ?_
    rw [barContract_alternatizeUncurryFin]
    refine sub_mem (add_mem (h v) (Submodule.smul_mem _ _ (h _))) ?_
    cases b with
    | zero =>
      rw [alternatizeUncurryFin_eq_zero fun u => by simp [mem_antiLT_zero.1 (h u)]]
      exact zero_mem _
    | succ b => exact ih fun u => mem_antiLT_succ.1 (h u) v

theorem isClosed_antiLT (J : E →L[ℝ] E) (b n : ℕ) :
    IsClosed (antiLT J b n : Set (E [⋀^Fin n]→L[ℝ] ℂ)) := by
  induction b generalizing n with
  | zero =>
    rw [antiLT, Submodule.bot_coe]
    exact isClosed_singleton
  | succ b ih =>
    cases n with
    | zero =>
      rw [antiLT, Submodule.top_coe]
      exact isClosed_univ
    | succ n =>
      rw [antiLT, Submodule.coe_iInf]
      exact isClosed_iInter fun v => (ih n).preimage (barContract J v).continuous

/-- The derivative of a function with values in a closed subspace has values there. -/
theorem fderiv_mem_of_isClosed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {S : Submodule ℂ V} (hS : IsClosed (S : Set V)) {f : E → V} {x : E}
    (h : ∀ᶠ y in 𝓝 x, f y ∈ S) (v : E) : fderiv ℝ f x v ∈ S := by
  by_cases hf : DifferentiableAt ℝ f x
  · have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h2 : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := f) 0 (by simpa using hf.hasFDerivAt) h1
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), f (x + t • v) ∈ S :=
      h1.continuousAt.eventually (by simpa using h)
    refine hS.mem_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.1 h2)
      ((h3.filter_mono nhdsWithin_le_nhds).mono fun t ht => ?_)
    simp only [zero_add, zero_smul, add_zero]
    exact S.smul_of_tower_mem t⁻¹ (sub_mem ht h.self_of_nhds)
  · rw [fderiv_zero_of_not_differentiableAt hf]
    exact zero_mem _

/-- The exterior derivative raises the number of antiholomorphic factors by one at most. -/
theorem extDeriv_mem_antiLT {w : E → E [⋀^Fin n]→L[ℝ] ℂ} {x : E}
    (h : ∀ᶠ y in 𝓝 x, w y ∈ antiLT J b n) : extDeriv w x ∈ antiLT J (b + 1) (n + 1) :=
  alternatizeUncurryFin_mem_antiLT (fderiv_mem_of_isClosed (isClosed_antiLT J b n) h)

theorem holFiltration_anti (J : E →L[ℝ] E) (n : ℕ) : Antitone fun a => holFiltration J a n :=
  fun _ _ h => antiLT_mono J n (by omega)

theorem holFiltration_eq_top {a : ℤ} (h : a ≤ 0) : holFiltration J a n = ⊤ :=
  antiLT_eq_top (by omega)

theorem holFiltration_eq_bot {a : ℤ} (h : n < a) : holFiltration J a n = ⊥ := by
  rw [holFiltration, show (n + 1 - a).toNat = 0 by omega]
  rfl

/-- The exterior derivative keeps the Hodge filtration. -/
theorem extDeriv_mem_holFiltration {a : ℤ} {w : E → E [⋀^Fin n]→L[ℝ] ℂ} {x : E}
    (h : ∀ᶠ y in 𝓝 x, w y ∈ holFiltration J a n) : extDeriv w x ∈ holFiltration J a (n + 1) := by
  rcases le_or_gt a (n + 1) with ha | ha
  · exact antiLT_mono J (n + 1) (by omega) (extDeriv_mem_antiLT h)
  · rw [holFiltration_eq_bot (by omega)] at h
    rw [extDeriv, alternatizeUncurryFin_eq_zero fun v =>
      (Submodule.mem_bot ℂ).1 (fderiv_mem_of_isClosed isClosed_singleton h v)]
    exact zero_mem _

end FurtherNotions.DeligneWeight

end
