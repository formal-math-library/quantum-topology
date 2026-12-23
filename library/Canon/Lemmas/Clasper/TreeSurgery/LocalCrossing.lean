/-
Resolving the transverse meetings of a moving family of points with a fixed one, one at a time.
-/
import Canon.Lemmas.Clasper.TreeSurgery.Carry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic

/-!
# Resolving simultaneous crossings one at a time

An isotopy `k` of `ℝ × ℂ` moves points `α x` over a compact set of parameters, and at the time
`v₀` some of them meet fixed points `b y`, transversally in the time and the two parameters.
There are then finitely many meeting points.  Near each of them a small isotopy pushes along the
velocity of `k`, to either side.  With all meetings pushed forwards or all backwards one gets, up
to an isotopy avoiding the fixed points, the positions shortly after or shortly before `v₀`; and
changing the side at one meeting point crosses exactly once.

## Main results

* `Clasper.TreeSurgery.eventually_meet`: the local uniqueness of a transverse meeting.
* `Clasper.TreeSurgery.exists_resolution`: the resolution.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper.TreeSurgery

/-- The rate of the push at the time `c`, normalised to be `1` at `1`. -/
def pushRate (c : ℝ) : ℝ := Real.arctan c / Real.arctan 1

/-- The rate of the push is smooth. -/
theorem contDiff_pushRate : ContDiff ℝ ∞ pushRate := Real.contDiff_arctan.div_const _

/-- The rate of the push at the time one. -/
@[simp] theorem pushRate_one : pushRate 1 = 1 :=
  div_self (by rw [Real.arctan_one]; positivity)

/-- The rate of the push is odd. -/
@[simp] theorem pushRate_neg (c : ℝ) : pushRate (-c) = -pushRate c := by
  rw [pushRate, Real.arctan_neg, neg_div, pushRate]

/-- The rate of the push at the time zero. -/
@[simp] theorem pushRate_zero : pushRate 0 = 0 := by rw [pushRate, Real.arctan_zero, zero_div]

/-- The rate of the push vanishes only at the time zero. -/
theorem pushRate_eq_zero {c : ℝ} : pushRate c = 0 ↔ c = 0 := by
  rw [pushRate, div_eq_zero_iff, Real.arctan_eq_zero_iff,
    or_iff_left (by rw [Real.arctan_one]; positivity)]

/-- The rate of the push is less than two in absolute value. -/
theorem abs_pushRate_le (c : ℝ) : |pushRate c| ≤ 2 := by
  rw [pushRate, abs_div, Real.arctan_one, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4),
    div_le_iff₀ (by positivity)]
  have h := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan c, Real.arctan_lt_pi_div_two c⟩
  linarith

/-- The rate of the push is not negative at times that are not negative. -/
theorem pushRate_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ pushRate c :=
  div_nonneg (Real.arctan_nonneg.2 hc) (Real.arctan_nonneg.2 zero_le_one)

/-- A zero of a family of maps of a finite-dimensional space which is a regular zero for each
value of the parameter is locally the only one, uniformly in the parameter. -/
theorem eventually_eq_zero_imp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {F : ℝ × V → V} {τ : ℝ} (hF : ContDiffAt ℝ 1 F (τ, 0))
    (hinj : Injective fun w => fderiv ℝ F (τ, 0) ((0 : ℝ), w))
    (h0 : ∀ᶠ τ' in 𝓝 τ, F (τ', 0) = 0) : ∀ᶠ q in 𝓝 (τ, (0 : V)), F q = 0 → q.2 = 0 := by
  set L : ℝ × V →L[ℝ] ℝ × V := (ContinuousLinearMap.fst ℝ ℝ V).prod (fderiv ℝ F (τ, 0))
  have hL : Injective L := by
    rintro ⟨r, w⟩ ⟨r', w'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 h
    obtain rfl : r = r' := h1
    have h3 : fderiv ℝ F (τ, 0) ((0 : ℝ), w - w') = 0 := by
      rw [show ((0 : ℝ), w - w') = (r, w) - (r, w') by simp, map_sub]
      exact sub_eq_zero.2 h2
    have h4 := hinj (a₁ := w - w') (a₂ := 0) (by
      show fderiv ℝ F (τ, 0) ((0 : ℝ), w - w') = fderiv ℝ F (τ, 0) ((0 : ℝ), (0 : V))
      rw [h3, show ((0 : ℝ), (0 : V)) = 0 from rfl, map_zero])
    rw [sub_eq_zero.1 h4]
  let e : (ℝ × V) ≃L[ℝ] ℝ × V :=
    (LinearEquiv.ofInjectiveEndo (L : ℝ × V →ₗ[ℝ] ℝ × V) hL).toContinuousLinearEquiv
  have hG : HasStrictFDerivAt (fun q => (q.1, F q)) (e : ℝ × V →L[ℝ] ℝ × V) (τ, 0) := by
    have := (hasStrictFDerivAt_fst (p := ((τ, (0 : V)) : ℝ × V))).prodMk
      (hF.hasStrictFDerivAt (by simp))
    exact this
  have hl := hG.eventually_left_inverse
  have hl0 : ∀ᶠ q in 𝓝 (τ, (0 : V)), F (q.1, 0) = 0 ∧
      hG.localInverse (fun q : ℝ × V => (q.1, F q)) e (τ, 0)
        ((fun q : ℝ × V => (q.1, F q)) (q.1, 0)) = (q.1, 0) := by
    have hc : Tendsto (fun q : ℝ × V => (q.1, (0 : V))) (𝓝 (τ, 0)) (𝓝 (τ, 0)) :=
      (continuous_fst.prodMk continuous_const).continuousAt
    filter_upwards [continuousAt_fst.eventually h0, hc.eventually hl] with q h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hl, hl0] with q h1 h2 hq
  have h2' := h2.2
  simp only [h2.1, hq] at h1 h2'
  rw [h2'] at h1
  rw [← h1]

/-- **A transverse meeting is locally unique**, also for the moving points pushed along their
velocity while the time changes. -/
theorem eventually_meet {K : ℝ × (ℝ × ℂ) → ℝ × ℂ} (hK : ContDiff ℝ ∞ K) {a b : ℝ → ℝ × ℂ}
    {v₀ t₀ t₀' : ℝ} (ha : ContDiffAt ℝ ∞ a t₀) (hb : ContDiffAt ℝ ∞ b t₀')
    (hmeet : K (v₀, a t₀) = b t₀')
    (hreg : LinearIndependent ℝ
      ![fderiv ℝ K (v₀, a t₀) (1, 0), fderiv ℝ K (v₀, a t₀) (0, deriv a t₀), deriv b t₀'])
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ q in 𝓝 (τ, (0 : ℝ), t₀, t₀'),
      K (v₀ + q.1 * q.2.1, a q.2.2.1) +
          (q.2.1 * pushRate (1 - q.1)) • fderiv ℝ K (v₀, a t₀) (1, 0) = b q.2.2.2 →
        q.2.1 = 0 ∧ q.2.2 = (t₀, t₀') := by
  set d := fderiv ℝ K (v₀, a t₀) (1, 0) with hd
  set F : ℝ × (ℝ × ℂ) → ℝ × ℂ := fun q =>
    K (v₀ + q.1 * q.2.1, a (t₀ + q.2.2.re)) + (q.2.1 * pushRate (1 - q.1)) • d -
      b (t₀' + q.2.2.im) with hFdef
  have hre : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.2.re :=
    Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have him : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.2.im :=
    Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have ha' : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℂ) => a (t₀ + q.2.2.re)) (τ, 0) :=
    ContDiffAt.comp (τ, (0 : ℝ × ℂ)) (g := a) (f := fun q : ℝ × (ℝ × ℂ) => t₀ + q.2.2.re)
      (by simpa using ha) (contDiff_const.add hre).contDiffAt
  have hb' : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℂ) => b (t₀' + q.2.2.im)) (τ, 0) :=
    ContDiffAt.comp (τ, (0 : ℝ × ℂ)) (g := b) (f := fun q : ℝ × (ℝ × ℂ) => t₀' + q.2.2.im)
      (by simpa using hb) (contDiff_const.add him).contDiffAt
  have hv : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => v₀ + q.1 * q.2.1 :=
    contDiff_const.add (contDiff_fst.mul (contDiff_fst.comp contDiff_snd))
  have hrate : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => (q.2.1 * pushRate (1 - q.1)) • d :=
    ((contDiff_fst.comp contDiff_snd).mul
      (contDiff_pushRate.comp (contDiff_const.sub contDiff_fst))).smul contDiff_const
  have hF : ContDiffAt ℝ ∞ F (τ, 0) :=
    ((hK.contDiffAt.comp _ (hv.contDiffAt.prodMk ha')).add hrate.contDiffAt).sub hb'
  -- the derivative in the three variables
  set c := τ + pushRate (1 - τ)
  have hder : ∀ w : ℝ × ℂ, fderiv ℝ F (τ, 0) ((0 : ℝ), w) =
      (c * w.1) • d + w.2.re • fderiv ℝ K (v₀, a t₀) (0, deriv a t₀) -
        w.2.im • deriv b t₀' := by
    intro w
    have hl : HasDerivAt (fun s : ℝ => F (τ, s • w)) (fderiv ℝ F (τ, 0) ((0 : ℝ), w)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => ((τ, s • w) : ℝ × ℝ × ℂ)) ((0 : ℝ), w) 0 :=
        (hasDerivAt_const 0 τ).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w)
      exact ((hF.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq 0 h1 (by simp)
    refine hl.unique ?_
    have h1 : HasDerivAt (fun s : ℝ => v₀ + τ * (s * w.1)) (τ * w.1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_mul τ).const_add v₀
    have h2 : HasDerivAt (fun s : ℝ => a (t₀ + s * w.2.re)) (w.2.re • deriv a t₀) 0 :=
      HasDerivAt.scomp_of_eq (h := fun s : ℝ => t₀ + s * w.2.re) 0
        (ha.differentiableAt (by simp)).hasDerivAt
        (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2.re).const_add t₀) (by simp)
    have h3 : HasDerivAt (fun s : ℝ => b (t₀' + s * w.2.im)) (w.2.im • deriv b t₀') 0 :=
      HasDerivAt.scomp_of_eq (h := fun s : ℝ => t₀' + s * w.2.im) 0
        (hb.differentiableAt (by simp)).hasDerivAt
        (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2.im).const_add t₀') (by simp)
    have h4 : HasDerivAt (fun s : ℝ => K (v₀ + τ * (s * w.1), a (t₀ + s * w.2.re)))
        (fderiv ℝ K (v₀, a t₀) (τ * w.1, w.2.re • deriv a t₀)) 0 :=
      ((hK.differentiable (by simp) (v₀, a t₀)).hasFDerivAt).comp_hasDerivAt_of_eq 0
        (h1.prodMk h2) (by simp)
    have h5 : HasDerivAt (fun s : ℝ => (s * w.1 * pushRate (1 - τ)) • d)
        ((w.1 * pushRate (1 - τ)) • d) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const w.1).mul_const
          (pushRate (1 - τ))).smul_const d
    have e : (c * w.1) • d + w.2.re • fderiv ℝ K (v₀, a t₀) (0, deriv a t₀) -
        w.2.im • deriv b t₀' =
        fderiv ℝ K (v₀, a t₀) (τ * w.1, w.2.re • deriv a t₀) + (w.1 * pushRate (1 - τ)) • d -
          w.2.im • deriv b t₀' := by
      rw [show ((τ * w.1, w.2.re • deriv a t₀) : ℝ × ℝ × ℂ) =
          (τ * w.1) • ((1 : ℝ), (0 : ℝ × ℂ)) + w.2.re • ((0 : ℝ), deriv a t₀) by simp,
        map_add, map_smul, map_smul, ← hd]
      simp only [c]
      module
    rw [e]
    refine ((h4.add h5).sub h3).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [hFdef, mul_comm]
  have hc : c ≠ 0 := by
    rcases eq_or_lt_of_le hτ.1 with h | h
    · simp [c, ← h]
    · exact (add_pos_of_pos_of_nonneg h (pushRate_nonneg (by linarith [hτ.2]))).ne'
  have hinj : Injective fun w => fderiv ℝ F (τ, 0) ((0 : ℝ), w) := by
    intro w w' h
    simp only [hder] at h
    have key := Fintype.linearIndependent_iff.1 hreg
      ![c * (w.1 - w'.1), w.2.re - w'.2.re, w'.2.im - w.2.im] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [← sub_eq_zero] at h
        rw [← h]
        module)
    have k0 := key 0
    have k1 := key 1
    have k2 := key 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_eq_zero, sub_eq_zero] at k0 k1 k2
    exact Prod.ext (k0.resolve_left hc) (Complex.ext k1 k2.symm)
  have hzero : ∀ᶠ τ' in 𝓝 τ, F (τ', 0) = 0 := Eventually.of_forall fun τ' => by
    simp [hFdef, hmeet]
  have key := eventually_eq_zero_imp (hF.of_le (by simp)) hinj hzero
  set sh : ℝ × ℝ × ℝ × ℝ → ℝ × (ℝ × ℂ) := fun q =>
    (q.1, (q.2.1, ((q.2.2.1 - t₀ : ℝ) : ℂ) + ((q.2.2.2 - t₀' : ℝ) : ℂ) * Complex.I))
  have hsh : Tendsto sh (𝓝 (τ, (0 : ℝ), t₀, t₀')) (𝓝 (τ, 0)) := by
    have h : Continuous sh := by fun_prop
    exact h.tendsto' _ _ (by simp [sh])
  filter_upwards [hsh.eventually key] with q hq h
  have hz : (sh q).2 = 0 := hq (by simpa [hFdef, sh, sub_eq_zero] using h)
  simp only [sh, Prod.mk_eq_zero, Complex.ext_iff] at hz
  simp at hz
  exact ⟨hz.1, Prod.ext (by linarith [hz.2.1]) (by linarith [hz.2.2])⟩

/-- The displacement by disjointly supported pushes is one push at most. -/
theorem exists_composite {ι : Type*} (T : Finset ι) (ρ : ι → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ))
    (hdisj : ∀ q ∈ T, ∀ q' ∈ T, q ≠ q' → Disjoint (ρ q).support (ρ q').support) (c : ι → ℝ) :
    ∃ Φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), Φ.support ⊆ ⋃ q ∈ T, (ρ q).support ∧
      (∀ q ∈ T, ∀ x ∈ (ρ q).support, ∀ t, Φ.toFun t x = (ρ q).toFun (c q * t) x) ∧
      ∀ x, (∀ q ∈ T, x ∉ (ρ q).support) → ∀ t, Φ.toFun t x = x := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨SupportedIsotopy.refl, empty_subset _, fun q hq => absurd hq (Finset.notMem_empty q),
      fun _ _ _ => rfl⟩
  | insert r T hr ih =>
    obtain ⟨Φ, h1, h2, h3⟩ := ih fun q hq q' hq' =>
      hdisj q (Finset.mem_insert_of_mem hq) q' (Finset.mem_insert_of_mem hq')
    have hrT : ∀ q ∈ T, Disjoint (ρ r).support (ρ q).support := fun q hq =>
      hdisj r (Finset.mem_insert_self r T) q (Finset.mem_insert_of_mem hq) fun e => hr (e ▸ hq)
    refine ⟨Φ.trans ((ρ r).reparam (s := fun t => c r * t) (contDiff_const.mul contDiff_id)
      (mul_zero _)), ?_, ?_, ?_⟩
    · rw [SupportedIsotopy.trans_support, SupportedIsotopy.reparam_support,
          Finset.set_biUnion_insert]
      exact union_subset (h1.trans subset_union_right) subset_union_left
    · intro q hq x hx t
      rw [SupportedIsotopy.trans_toFun, SupportedIsotopy.reparam_toFun]
      rcases Finset.mem_insert.1 hq with rfl | hqT
      · rw [h3 x (fun q' hq' h => disjoint_left.1 (hrT q' hq') hx h) t]
      · rw [h2 q hqT x hx t]
        exact (ρ r).fixed _ _ fun h => disjoint_left.1 (hrT q hqT) h ((ρ q).mapsTo_support _ hx)
    · intro x hx t
      rw [SupportedIsotopy.trans_toFun, SupportedIsotopy.reparam_toFun,
        h3 x (fun q hq => hx q (Finset.mem_insert_of_mem hq)) t]
      exact (ρ r).fixed _ _ (hx r (Finset.mem_insert_self r T))

/-- A meeting is regular: near it both parameters run along smooth curves, and the velocity of the
isotopy and the velocities of the two curves are independent. -/
def IsRegularMeeting {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (k : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) (v₀ : ℝ) (α : X → ℝ × ℂ) (b : Y → ℝ × ℂ)
    (SX : Set X) (SY : Set Y) (x : X) (y : Y) : Prop :=
  ∃ (σ : X → ℝ) (a : ℝ → ℝ × ℂ) (σ' : Y → ℝ) (a' : ℝ → ℝ × ℂ),
    ContinuousAt σ x ∧ ContinuousAt σ' y ∧ ContDiffAt ℝ ∞ a (σ x) ∧ ContDiffAt ℝ ∞ a' (σ' y) ∧
    (∀ᶠ z in 𝓝[SX] x, α z = a (σ z)) ∧ (∀ᶠ z in 𝓝[SY] y, b z = a' (σ' z)) ∧
    LinearIndependent ℝ ![fderiv ℝ (uncurry k.toFun) (v₀, α x) (1, 0),
      fderiv ℝ (uncurry k.toFun) (v₀, α x) (0, deriv a (σ x)), deriv a' (σ' y)]

/-- The velocity of an isotopy at the point which is at `q` at the time `v₀`. -/
def pointVelocity (k : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) (v₀ : ℝ) (q : ℝ × ℂ) : ℝ × ℂ :=
  fderiv ℝ (uncurry k.toFun) (v₀, k.invFun v₀ q) (1, 0)

/-- The family of maps of a supported isotopy of a vector space is smooth. -/
theorem contDiff_uncurry (k : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) :
    ContDiff ℝ ∞ (uncurry k.toFun) := by
  have h := k.contMDiff_toFun
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiff

/-- The family of inverse maps of a supported isotopy of a vector space is smooth. -/
theorem contDiff_uncurry_inv (k : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) :
    ContDiff ℝ ∞ (uncurry k.invFun) :=
  contDiff_uncurry k.symm

section Resolution

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {k : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)} {v₀ : ℝ} {α : X → ℝ × ℂ} {b : Y → ℝ × ℂ}
  {SX : Set X} {SY : Set Y}

/-- A compact set of regular meetings has finitely many meeting points. -/
theorem finite_meetingPoints (hSX : IsCompact SX) (hSY : IsCompact SY)
    (hα : ContinuousOn α SX) (hb : ContinuousOn b SY)
    (hreg : ∀ x ∈ SX, ∀ y ∈ SY, k.toFun v₀ (α x) = b y → IsRegularMeeting k v₀ α b SX SY x y) :
    (b '' {y | y ∈ SY ∧ ∃ x ∈ SX, k.toFun v₀ (α x) = b y}).Finite := by
  set P : Set (X × Y) := {p ∈ SX ×ˢ SY | k.toFun v₀ (α p.1) = b p.2}
  have hkc : Continuous (k.toFun v₀) := (k.contMDiff v₀).continuous
  have hP : IsCompact P := by
    have hf : ContinuousOn (fun p : X × Y => k.toFun v₀ (α p.1) - b p.2) (SX ×ˢ SY) :=
      (hkc.comp_continuousOn (hα.comp continuousOn_fst fun p hp => hp.1)).sub
        (hb.comp continuousOn_snd fun p hp => hp.2)
    obtain ⟨u, hu, hueq⟩ := continuousOn_iff_isClosed.1 hf {0} isClosed_singleton
    have e : P = (SX ×ˢ SY) ∩ u := by
      ext p
      have h1 : p ∈ (fun p : X × Y => k.toFun v₀ (α p.1) - b p.2) ⁻¹' {0} ∩ SX ×ˢ SY ↔
          p ∈ u ∩ SX ×ˢ SY := by rw [hueq]
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, sub_eq_zero] at h1
      simp only [P, mem_ofPred_eq, mem_inter_iff]
      tauto
    exact e ▸ (hSX.prod hSY).inter_right hu
  have hloc : ∀ p ∈ P, ∀ᶠ p' in 𝓝[P] p, b p'.2 = b p.2 := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, he⟩
    obtain ⟨σ, a, σ', a', hσ, hσ', ha, ha', hea, heb, hli⟩ := hreg x hx y hy he
    have ex : α x = a (σ x) := hea.self_of_nhdsWithin hx
    have ey : b y = a' (σ' y) := heb.self_of_nhdsWithin hy
    have hm := eventually_meet (contDiff_uncurry k) (v₀ := v₀) (τ := 0) ha ha'
      (show k.toFun v₀ (a (σ x)) = _ by rw [← ex, ← ey]; exact he) (by rwa [← ex])
      ⟨le_rfl, zero_le_one⟩
    have hc : Tendsto (fun p : X × Y => ((0 : ℝ), (0 : ℝ), σ p.1, σ' p.2)) (𝓝[P] (x, y))
        (𝓝 ((0 : ℝ), (0 : ℝ), σ x, σ' y)) :=
      ((continuousAt_const.prodMk (continuousAt_const.prodMk
        ((hσ.comp continuousAt_fst).prodMk (hσ'.comp continuousAt_snd)))).tendsto).mono_left
        nhdsWithin_le_nhds
    have h1 : Tendsto Prod.fst (𝓝[P] (x, y)) (𝓝[SX] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun p hp => hp.1.1)
    have h2 : Tendsto Prod.snd (𝓝[P] (x, y)) (𝓝[SY] y) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun p hp => hp.1.2)
    filter_upwards [hc.eventually hm, h1.eventually hea, h2.eventually heb,
      self_mem_nhdsWithin] with p hp hpx hpy hpP
    have hh := hpP.2
    rw [hpx, hpy] at hh
    obtain ⟨-, h3⟩ := hp (by simpa using hh)
    rw [hpy, (Prod.mk_inj.1 h3).2, ← ey]
  choose! W hW hWeq using fun p hp => (eventually_iff_exists_mem.1 (hloc p hp))
  obtain ⟨t, htP, htc⟩ := hP.elim_nhdsWithin_subcover W hW
  refine (t.finite_toSet.image fun p => b p.2).subset ?_
  rintro _ ⟨y, ⟨hy, x, hx, he⟩, rfl⟩
  obtain ⟨p, hp, hpW⟩ := mem_iUnion₂.1 (htc (show (x, y) ∈ P from ⟨⟨hx, hy⟩, he⟩))
  exact ⟨p, hp, (hWeq p (htP p hp) (x, y) hpW).symm⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The positions of a state are carried to those of the isotopy at a nearby time. -/
theorem exists_carry_state {V : Set (ℝ × ℂ)} (hV : IsOpen V) (hkV : k.support ⊆ V)
    (hαV : ∀ x ∈ SX, α x ∈ k.support) (hA : IsCompact (α '' SX)) (hB : IsClosed (b '' SY))
    (Φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) {Yf : Finset (ℝ × ℂ)} {N : ℝ × ℂ → Set (ℝ × ℂ)}
    (hΦ : Φ.support ⊆ ⋃ q ∈ Yf, N q) (hN : ∀ q ∈ Yf, N q ⊆ V) (s : ℝ)
    (hfree : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ SX, ∀ y ∈ SY,
      Φ.toFun (1 - τ) (k.toFun (v₀ + τ * s) (α x)) ≠ b y)
    {S : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)}
    (hS : ∀ p, S.toFun 1 p = Φ.toFun 1 (k.toFun v₀ p)) {v : ℝ} (hv : v = v₀ + s) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), ψ.support ⊆ V ∧
      (∀ t, ∀ y ∈ SY, ψ.toFun t (b y) = b y) ∧
      (∀ t p, p ∉ k.support → (∀ q ∈ Yf, p ∉ N q) → ψ.toFun t p = p) ∧
      ∀ x ∈ SX, ψ.toFun 1 (S.toFun 1 (α x)) = k.toFun v (α x) := by
  have ht : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => 1 - p.1 := contDiff_const.sub contDiff_fst
  have hv' : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => v₀ + p.1 * s :=
    contDiff_const.add (contDiff_fst.mul contDiff_const)
  obtain ⟨ψ, h1, h2, h3, h4⟩ := SupportedIsotopy.exists_carry
    (κ := fun τ p => Φ.toFun (1 - τ) (k.toFun (v₀ + τ * s) p))
    (κ' := fun τ p => k.invFun (v₀ + τ * s) (Φ.invFun (1 - τ) p))
    ((contDiff_uncurry Φ).comp (ht.prodMk ((contDiff_uncurry k).comp (hv'.prodMk contDiff_snd))))
    ((contDiff_uncurry_inv k).comp (hv'.prodMk ((contDiff_uncurry_inv Φ).comp
      (ht.prodMk contDiff_snd))))
    (fun τ p => by simp only [Φ.left_inv, k.left_inv])
    (fun τ p => by simp only [Φ.right_inv, k.right_inv])
    zero_le_one hA hB hV
    (by
      rintro τ hτ _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
      exact hfree τ hτ x hx y hy he.symm)
    (by
      rintro τ - _ ⟨x, hx, rfl⟩
      have hk : k.toFun (v₀ + τ * s) (α x) ∈ V := hkV (k.mapsTo_support _ (hαV x hx))
      by_cases hm : k.toFun (v₀ + τ * s) (α x) ∈ Φ.support
      · obtain ⟨q, hq, hq'⟩ := mem_iUnion₂.1 (hΦ (Φ.mapsTo_support _ hm))
        exact hN q hq hq'
      · rwa [Φ.fixed _ _ hm])
  refine ⟨ψ, h1, fun t y hy => h2 t _ ⟨y, hy, rfl⟩, fun t p hp hpN => h3 t p fun τ _ => ?_,
    fun x hx => ?_⟩
  · rw [k.fixed _ _ hp, Φ.fixed _ _ fun h => ?_]
    obtain ⟨q, hq, hq'⟩ := mem_iUnion₂.1 (hΦ h)
    exact hpN q hq hq'
  · have h5 := h4 (α x) ⟨x, hx, rfl⟩
    simp only [sub_zero, zero_mul, add_zero, sub_self, Φ.map_zero, one_mul] at h5
    rw [hS, h5, hv]


/-- The displacement by pushes of given sizes at the points of a finite set. -/
def pushed (Yf : Finset (ℝ × ℂ)) (χ : ℝ × ℂ → ℝ × ℂ → ℝ) (d : ℝ × ℂ → ℝ × ℂ) (co : ℝ × ℂ → ℝ)
    (p : ℝ × ℂ) : ℝ × ℂ :=
  p + ∑ q ∈ Yf, (co q * χ q p) • d q

/-- Cut-off functions at the points of a finite set, one near their point and with disjoint
supports. -/
def IsCutoffs (Yf : Finset (ℝ × ℂ)) (χ : ℝ × ℂ → ℝ × ℂ → ℝ) (r : ℝ) : Prop :=
  (∀ q, Continuous (χ q)) ∧ ∀ q ∈ Yf, ∀ p ∈ ball q r, χ q p = 1 ∧ ∀ q' ∈ Yf, q' ≠ q → χ q' p = 0

/-- Near one of the points only its own push acts. -/
theorem pushed_near {Yf : Finset (ℝ × ℂ)} {χ : ℝ × ℂ → ℝ × ℂ → ℝ} {d : ℝ × ℂ → ℝ × ℂ} {r : ℝ}
    (hχ : IsCutoffs Yf χ r) {q : ℝ × ℂ} (hq : q ∈ Yf) {p : ℝ × ℂ} (hp : p ∈ ball q r)
    {co : ℝ × ℂ → ℝ} : pushed Yf χ d co p = p + co q • d q := by
  obtain ⟨h1, h2⟩ := hχ.2 q hq p hp
  rw [pushed, Finset.sum_eq_single_of_mem q hq fun q' hq' hne => by
    rw [h2 q' hq' hne, mul_zero, zero_smul], h1, mul_one]

/-- A radius for disjoint balls inside given neighbourhoods of finitely many points. -/
theorem exists_radius (Yf : Finset (ℝ × ℂ)) (N : ℝ × ℂ → Set (ℝ × ℂ))
    (hNn : ∀ q ∈ Yf, N q ∈ 𝓝 q) : ∃ rad : ℝ, 0 < rad ∧
      (∀ q ∈ Yf, closedBall q rad ⊆ N q) ∧
      ∀ q ∈ Yf, ∀ q' ∈ Yf, q ≠ q' → 2 * rad < dist q q' := by
  classical
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q ∈ Yf, closedBall q r ⊆ N q :=
    (Finset.eventually_all Yf).2 fun q hq => by
      obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hNn q hq)
      exact eventually_of_mem (Ioc_mem_nhdsGT hε) fun r hr =>
        (closedBall_subset_closedBall hr.2).trans hsub
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q ∈ Yf, ∀ q' ∈ Yf, q ≠ q' → 2 * r < dist q q' :=
    (Finset.eventually_all Yf).2 fun q _ => (Finset.eventually_all Yf).2 fun q' _ => by
      by_cases h : q = q'
      · exact Eventually.of_forall fun r hn => absurd h hn
      · exact eventually_of_mem (Ioo_mem_nhdsGT (show (0 : ℝ) < dist q q' / 2 from by
          have := dist_pos.2 h; positivity)) fun r hr _ => by linarith [hr.2]
  obtain ⟨r, hr0, hr1, hr2⟩ := (eventually_mem_nhdsWithin.and (h1.and h2)).exists
  exact ⟨r, hr0, hr1, hr2⟩

/-- Small multiples of a bump times a vector are contractions. -/
theorem eventually_small_push {q : ℝ × ℂ} (χ : ContDiffBump q) (d : ℝ × ℂ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ om x,
      ‖fderiv ℝ (fun p => (δ * pushRate om * χ p) • d) x‖ ≤ 1 / 2 := by
  obtain ⟨Cq, hCq⟩ := (χ.contDiff (n := 1)).continuous_fderiv one_ne_zero
    |>.bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (hCq q)
  have hlim : Tendsto (fun δ : ℝ => 2 * |δ| * (Cq * ‖d‖)) (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (by fun_prop : Continuous fun δ : ℝ => 2 * |δ| * (Cq * ‖d‖)).tendsto' 0 0 (by simp)
  filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with δ hδ om x
  have hdx : DifferentiableAt ℝ χ x := (χ.contDiff (n := 1)).differentiable one_ne_zero x
  have hder : HasFDerivAt (fun p => (δ * pushRate om * χ p) • d)
      (((δ * pushRate om) • fderiv ℝ χ x).smulRight d) x :=
    (hdx.hasFDerivAt.const_mul _).smul_const _
  rw [hder.fderiv, ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
    abs_mul]
  refine le_trans ?_ hδ
  calc |δ| * |pushRate om| * ‖fderiv ℝ χ x‖ * ‖d‖ ≤ |δ| * 2 * Cq * ‖d‖ := by
        gcongr
        · exact abs_pushRate_le om
        · exact hCq x
    _ = 2 * |δ| * (Cq * ‖d‖) := by ring

/-- At a meeting the moving point pushed along its velocity meets only at the meeting itself. -/
theorem eventually_near (hα : ContinuousOn α SX)
    (hreg : ∀ x ∈ SX, ∀ y ∈ SY, k.toFun v₀ (α x) = b y → IsRegularMeeting k v₀ α b SX SY x y)
    (d : ℝ × ℂ → ℝ × ℂ) (hd : ∀ q, d q = pointVelocity k v₀ q) {r : ℝ} (hr0 : 0 < r) {x : X}
    (hx : x ∈ SX) {y : Y} (hy : y ∈ SY) (he : k.toFun v₀ (α x) = b y) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ z in 𝓝 τ ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y)),
      k.toFun (v₀ + z.1 * z.2.1) (α z.2.2.1) ∈ ball (b y) r ∧
      (k.toFun (v₀ + z.1 * z.2.1) (α z.2.2.1) + (z.2.1 * pushRate (1 - z.1)) • d (b y) =
          b z.2.2.2 →
        z.2.1 = 0 ∧ k.toFun v₀ (α z.2.2.1) = b y ∧ b z.2.2.2 = b y) := by
  have hkc : Continuous fun p : ℝ × (ℝ × ℂ) => k.toFun p.1 p.2 := (contDiff_uncurry k).continuous
  obtain ⟨σ, a, σ', a', hσ, hσ', ha, ha', hea, heb, hli⟩ := hreg x hx y hy he
  have ex : α x = a (σ x) := hea.self_of_nhdsWithin hx
  have ey : b y = a' (σ' y) := heb.self_of_nhdsWithin hy
  have hm := eventually_meet (contDiff_uncurry k) (v₀ := v₀) ha ha'
    (show k.toFun v₀ (a (σ x)) = _ by rw [← ex, ← ey]; exact he) (by rwa [← ex]) hτ
  have hd' : fderiv ℝ (uncurry k.toFun) (v₀, a (σ x)) (1, 0) = d (b y) := by
    rw [hd, pointVelocity, ← he, k.left_inv, ex]
  have t1 : Tendsto (fun z : ℝ × ℝ × X × Y => (z.1, z.2.1, σ z.2.2.1, σ' z.2.2.2))
      (𝓝 τ ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y))) (𝓝 (τ, (0 : ℝ), σ x, σ' y)) := by
    simp only [nhds_prod_eq]
    exact tendsto_fst.prodMk ((tendsto_fst.comp tendsto_snd).prodMk
      (((hσ.tendsto.mono_left nhdsWithin_le_nhds).comp
          (tendsto_fst.comp (tendsto_snd.comp tendsto_snd))).prodMk
        ((hσ'.tendsto.mono_left nhdsWithin_le_nhds).comp
          (tendsto_snd.comp (tendsto_snd.comp tendsto_snd)))))
  have t2 : Tendsto (fun z : ℝ × ℝ × X × Y => k.toFun (v₀ + z.1 * z.2.1) (α z.2.2.1))
      (𝓝 τ ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y))) (𝓝 (b y)) := by
    have u1 : Tendsto (fun z : ℝ × ℝ × X × Y => v₀ + z.1 * z.2.1)
        (𝓝 τ ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y))) (𝓝 v₀) := by
      have f1 : Tendsto (fun z : ℝ × ℝ × X × Y => z.1)
          (𝓝 τ ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y))) (𝓝 τ) := tendsto_fst
      have f2 : Tendsto (fun z : ℝ × ℝ × X × Y => z.2.1)
          (𝓝 τ ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y))) (𝓝 0) := tendsto_fst.comp tendsto_snd
      simpa using (f1.mul f2).const_add v₀
    have u2 : Tendsto (fun z : ℝ × ℝ × X × Y => α z.2.2.1)
        (𝓝 τ ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y))) (𝓝 (α x)) :=
      (hα x hx).tendsto.comp (tendsto_fst.comp (tendsto_snd.comp tendsto_snd))
    have := (hkc.continuousAt (x := (v₀, α x))).tendsto.comp (u1.prodMk_nhds u2)
    rwa [he] at this
  have t3 := (tendsto_fst.comp (tendsto_snd.comp
    (tendsto_snd (f := 𝓝 τ) (g := 𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y))))).eventually hea
  have t4 := (tendsto_snd.comp (tendsto_snd.comp
    (tendsto_snd (f := 𝓝 τ) (g := 𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y))))).eventually heb
  filter_upwards [t1.eventually hm, t2.eventually (ball_mem_nhds _ hr0), t3, t4]
    with z hz hball hzx hzy
  refine ⟨hball, fun h => ?_⟩
  simp only [comp_apply] at hzx hzy
  rw [hd'] at hz
  obtain ⟨h1, h2⟩ := hz (by rw [← hzy, ← h, hzx]; rfl)
  obtain ⟨h3, h4⟩ := Prod.mk_inj.1 h2
  exact ⟨h1, by rw [hzx, h3, ← ex, he], by rw [hzy, h4, ← ey]⟩

/-- Away from the meetings small pushes and small changes of the time create none. -/
theorem eventually_far (hα : ContinuousOn α SX) (hb : ContinuousOn b SY)
    {Yf : Finset (ℝ × ℂ)} {χ : ℝ × ℂ → ℝ × ℂ → ℝ} {r : ℝ} (hχ : IsCutoffs Yf χ r)
    (d : ℝ × ℂ → ℝ × ℂ) (co : ℝ × ℝ → ℝ × ℂ → ℝ) (hco : ∀ q, Continuous fun z => co z q)
    (hco0 : ∀ τ q, co (τ, 0) q = 0) (τ : ℝ) {x : X} (hx : x ∈ SX) {y : Y} (hy : y ∈ SY)
    (hne : k.toFun v₀ (α x) ≠ b y) :
    ∀ᶠ z in 𝓝 τ ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y)),
      pushed Yf χ d (co (z.1, z.2.1)) (k.toFun (v₀ + z.1 * z.2.1) (α z.2.2.1)) ≠ b z.2.2.2 := by
  have hkc : Continuous fun p : ℝ × (ℝ × ℂ) => k.toFun p.1 p.2 := (contDiff_uncurry k).continuous
  have hH : Continuous fun z : ℝ × ℝ × (ℝ × ℂ) =>
      pushed Yf χ d (co (z.1, z.2.1)) (k.toFun (v₀ + z.1 * z.2.1) z.2.2) := by
    have hp : Continuous fun z : ℝ × ℝ × (ℝ × ℂ) => k.toFun (v₀ + z.1 * z.2.1) z.2.2 :=
      hkc.comp ((continuous_const.add (continuous_fst.mul continuous_snd.fst)).prodMk
        continuous_snd.snd)
    exact hp.add (continuous_finsetSum _ fun q _ => (((hco q).comp
      (continuous_fst.prodMk continuous_snd.fst)).mul ((hχ.1 q).comp hp)).smul
        continuous_const)
  have u : Tendsto (fun z : ℝ × ℝ × X × Y => (z.1, z.2.1, α z.2.2.1))
      (𝓝 τ ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y))) (𝓝 (τ, (0 : ℝ), α x)) :=
    tendsto_fst.prodMk_nhds ((tendsto_fst.comp tendsto_snd).prodMk_nhds
      ((hα x hx).tendsto.comp (tendsto_fst.comp (tendsto_snd.comp tendsto_snd))))
  have u' : Tendsto (fun z : ℝ × ℝ × X × Y => b z.2.2.2)
      (𝓝 τ ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y))) (𝓝 (b y)) :=
    (hb y hy).tendsto.comp (tendsto_snd.comp (tendsto_snd.comp tendsto_snd))
  refine (((hH.continuousAt (x := (τ, (0 : ℝ), α x))).tendsto.comp u).prodMk_nhds
    u').eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds ?_)
  simpa [pushed, hco0, zero_mul] using hne

/-- A local property near the time zero, at each time and each pair of parameters of compact
sets, holds for small times everywhere. -/
theorem eventually_forall_of_compact (hSX : IsCompact SX) (hSY : IsCompact SY)
    {P : ℝ → ℝ → X → Y → Prop} (hP : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ SX, ∀ y ∈ SY,
      ∀ᶠ z in 𝓝 τ ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y)), P z.1 z.2.1 z.2.2.1 z.2.2.2) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ SX, ∀ y ∈ SY, P τ s x y := by
  have hc := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod (hSX.prod hSY)
  refine (hc.induction_on (p := fun S => ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z ∈ S, z.1 ∈ Icc (0 : ℝ) 1 →
    z.2.1 ∈ SX → z.2.2 ∈ SY → P z.1 s z.2.1 z.2.2) ?_ ?_ ?_ ?_).mono
    fun s hs τ hτ x hx y hy => hs (τ, x, y) ⟨hτ, hx, hy⟩ hτ hx hy
  · exact Eventually.of_forall fun _ _ h => absurd h (notMem_empty _)
  · exact fun S T hST hT => hT.mono fun s hs z hz => hs z (hST hz)
  · intro S T hS hT
    filter_upwards [hS, hT] with s h1 h2 z hz
    exact hz.elim (h1 z) (h2 z)
  · rintro ⟨τ, x, y⟩ ⟨hτ, hx, hy⟩
    obtain ⟨u, hu, w, hw, huw⟩ := mem_prod_iff.1 (hP τ hτ x hx y hy)
    obtain ⟨w1, hw1, w2, hw2, hw12⟩ := mem_prod_iff.1 hw
    obtain ⟨ux, hux, uy, huy, hxy⟩ := mem_prod_iff.1 hw2
    refine ⟨(u ∩ univ) ×ˢ (ux ×ˢ uy), ?_, ?_⟩
    · rw [nhdsWithin_prod_eq, nhdsWithin_prod_eq]
      exact prod_mem_prod (nhdsWithin_le_nhds (inter_mem hu univ_mem)) (prod_mem_prod hux huy)
    · filter_upwards [hw1] with s hs z hz _ _ _
      exact huw (mk_mem_prod hz.1.1 (hw12 (mk_mem_prod hs (hxy hz.2))))

/-- For small times the blend from the pushed positions to the moved ones does not meet. -/
theorem eventually_blend (hSX : IsCompact SX) (hSY : IsCompact SY) (hα : ContinuousOn α SX)
    (hb : ContinuousOn b SY)
    (hreg : ∀ x ∈ SX, ∀ y ∈ SY, k.toFun v₀ (α x) = b y → IsRegularMeeting k v₀ α b SX SY x y)
    {Yf : Finset (ℝ × ℂ)}
    (hYf : ∀ q, q ∈ Yf ↔ ∃ x ∈ SX, ∃ y ∈ SY, k.toFun v₀ (α x) = q ∧ b y = q)
    {χ : ℝ × ℂ → ℝ × ℂ → ℝ} {r : ℝ} (hr0 : 0 < r) (hχ : IsCutoffs Yf χ r)
    (d : ℝ × ℂ → ℝ × ℂ) (hd : ∀ q, d q = pointVelocity k v₀ q) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ SX, ∀ y ∈ SY, s ≠ 0 →
      pushed Yf χ d (fun _ => s * pushRate (1 - τ)) (k.toFun (v₀ + τ * s) (α x)) ≠ b y := by
  refine eventually_forall_of_compact hSX hSY fun τ hτ x hx y hy => ?_
  by_cases he : k.toFun v₀ (α x) = b y
  · have hq : b y ∈ Yf := (hYf _).2 ⟨x, hx, y, hy, he, rfl⟩
    filter_upwards [eventually_near hα hreg d hd hr0 hx hy he hτ] with z ⟨hball, himp⟩ hs h
    rw [pushed_near hχ hq hball] at h
    exact hs (himp h).1
  · filter_upwards [eventually_far hα hb hχ d (fun z _ => z.2 * pushRate (1 - z.1))
        (fun _ => continuous_snd.mul
      (contDiff_pushRate.continuous.comp (continuous_const.sub continuous_fst)))
      (fun _ _ => zero_mul _) τ hx hy he] with z hz _
    exact hz

/-- For small sizes, with the push at one point free and all the others to given sides, only
that point meets, and only when its push vanishes. -/
theorem eventually_single (hSX : IsCompact SX) (hSY : IsCompact SY) (hα : ContinuousOn α SX)
    (hb : ContinuousOn b SY)
    (hreg : ∀ x ∈ SX, ∀ y ∈ SY, k.toFun v₀ (α x) = b y → IsRegularMeeting k v₀ α b SX SY x y)
    {Yf : Finset (ℝ × ℂ)}
    (hYf : ∀ q, q ∈ Yf ↔ ∃ x ∈ SX, ∃ y ∈ SY, k.toFun v₀ (α x) = q ∧ b y = q)
    {χ : ℝ × ℂ → ℝ × ℂ → ℝ} {rad : ℝ} (hr0 : 0 < rad) (hχ : IsCutoffs Yf χ rad)
    (d : ℝ × ℂ → ℝ × ℂ) (hd : ∀ q, d q = pointVelocity k v₀ q) (r : ℝ × ℂ)
    (T : Finset (ℝ × ℂ)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ c ∈ Icc (-2 : ℝ) 2, ∀ x ∈ SX, ∀ y ∈ SY, s ≠ 0 →
      pushed Yf χ d (fun q => if q = r then s * c else if q ∈ T then s else -s)
          (k.toFun v₀ (α x)) = b y →
        c = 0 ∧ k.toFun v₀ (α x) = r ∧ b y = r := by
  classical
  have h := eventually_forall_of_compact hSX hSY (P := fun u s x y => s ≠ 0 → pushed Yf χ d
      (fun q => if q = r then s * (4 * u - 2) else
    if q ∈ T then s else -s) (k.toFun v₀ (α x)) = b y →
      4 * u - 2 = 0 ∧ k.toFun v₀ (α x) = r ∧ b y = r) fun u _ x hx y hy => ?_
  · filter_upwards [h] with s hs c hc x hx y hy h0 he
    have hu : (c + 2) / 4 ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hc.1, hc.2]
    have e : 4 * ((c + 2) / 4) - 2 = c := by ring
    have := hs _ hu x hx y hy h0
    rw [e] at this
    exact this he
  by_cases he : k.toFun v₀ (α x) = b y
  · have hq : b y ∈ Yf := (hYf _).2 ⟨x, hx, y, hy, he, rfl⟩
    set q := b y
    have hmap : Tendsto (fun z : ℝ × ℝ × X × Y => ((0 : ℝ),
        (if q = r then z.2.1 * (4 * z.1 - 2) else if q ∈ T then z.2.1 else -z.2.1), z.2.2))
        (𝓝 u ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y)))
        (𝓝 (0 : ℝ) ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y))) := by
      refine tendsto_const_nhds.prodMk ((?_ : Tendsto _ _ _).prodMk
        (tendsto_snd.comp tendsto_snd))
      have hs : Tendsto (fun z : ℝ × ℝ × X × Y => z.2.1)
          (𝓝 u ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y))) (𝓝 0) :=
        tendsto_fst.comp tendsto_snd
      by_cases h1 : q = r
      · simp only [if_pos h1]
        simpa using hs.mul ((tendsto_fst.const_mul (4 : ℝ)).sub_const 2)
      · by_cases h2 : q ∈ T
        · simp only [if_neg h1, if_pos h2]; exact hs
        · simp only [if_neg h1, if_neg h2]; simpa using hs.neg
    filter_upwards [hmap.eventually (eventually_near hα hreg d hd hr0 hx hy he (τ := 0)
        ⟨le_rfl, zero_le_one⟩)] with z
      ⟨hball, himp⟩ hs0 h
    simp only [zero_mul, add_zero, sub_zero, pushRate_one, mul_one] at hball himp
    rw [pushed_near hχ hq hball] at h
    obtain ⟨h1, h2, h3⟩ := himp h
    split_ifs at h1 with g1 g2
    · exact ⟨(mul_eq_zero.1 h1).resolve_left hs0, g1 ▸ h2, g1 ▸ h3⟩
    · exact absurd h1 hs0
    · exact absurd (neg_eq_zero.1 h1) hs0
  · have hmap : Tendsto (fun z : ℝ × ℝ × X × Y => ((0 : ℝ), z.2.1, z.2.2))
        (𝓝 u ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y)))
        (𝓝 (0 : ℝ) ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y))) :=
      tendsto_const_nhds.prodMk tendsto_snd
    have hu' : Continuous fun z : ℝ × ℝ => z.2 := continuous_snd
    obtain ⟨w, hw, w', hw', hsub⟩ := mem_prod_iff.1 (show {z : ℝ × ℝ × X × Y |
        k.toFun v₀ (α z.2.2.1) ≠ b z.2.2.2} ∈ 𝓝 u ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y)) from by
      filter_upwards [hmap.eventually (eventually_far hα hb hχ d (fun _ _ => 0)
          (fun _ => continuous_const)
        (fun _ _ => rfl) 0 hx hy he)] with z hz
      simpa [pushed] using hz)
    have hmap' : Tendsto (fun z : ℝ × ℝ × X × Y => ((z.1, z.2.1), k.toFun v₀ (α z.2.2.1)))
        (𝓝 u ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y)))
        (𝓝 ((u, (0 : ℝ)), k.toFun v₀ (α x))) :=
      (tendsto_fst.prodMk_nhds (tendsto_fst.comp tendsto_snd)).prodMk_nhds
        (((k.contMDiff v₀).continuous.continuousAt.tendsto).comp
          ((hα x hx).tendsto.comp (tendsto_fst.comp (tendsto_snd.comp tendsto_snd))))
    have hHc : Continuous fun w : (ℝ × ℝ) × (ℝ × ℂ) => pushed Yf χ d (fun q => if q = r then
        w.1.2 * (4 * w.1.1 - 2) else if q ∈ T then w.1.2 else -w.1.2) w.2 :=
      continuous_snd.add (continuous_finsetSum _ fun q _ => (((by
        by_cases h1 : q = r
        · simp only [if_pos h1]; fun_prop
        · by_cases h2 : q ∈ T
          · simp only [if_neg h1, if_pos h2]; fun_prop
          · simp only [if_neg h1, if_neg h2]; fun_prop) : Continuous _).mul
        ((hχ.1 q).comp continuous_snd)).smul continuous_const)
    have hby : Tendsto (fun z : ℝ × ℝ × X × Y => b z.2.2.2)
        (𝓝 u ×ˢ (𝓝 (0 : ℝ) ×ˢ (𝓝[SX] x ×ˢ 𝓝[SY] y))) (𝓝 (b y)) :=
      (hb y hy).tendsto.comp (tendsto_snd.comp (tendsto_snd.comp tendsto_snd))
    have hne : pushed Yf χ d (fun q => if q = r then (0 : ℝ) * (4 * u - 2) else if q ∈ T then
        (0 : ℝ)
        else -0) (k.toFun v₀ (α x)) ≠ b y := by simpa [pushed] using he
    filter_upwards [((hHc.continuousAt.tendsto.comp hmap').prodMk_nhds hby).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)] with z hz _ h
    exact absurd h hz

/-- **Resolution of the meetings at one time.**  For every small `δ > 0` there are pushes `ρ q`
near the meeting points, states `St ε` with chosen sides, and at each point `r` an isotopy `Rest`
which is the state without the push at `r`, such that the pushed point meets only at the time
zero, and the extreme states are carried to the times `v₀ ± δ` without meeting. -/
theorem exists_resolution (hSX : IsCompact SX) (hSY : IsCompact SY)
    (hα : ContinuousOn α SX) (hb : ContinuousOn b SY)
    (hreg : ∀ x ∈ SX, ∀ y ∈ SY, k.toFun v₀ (α x) = b y → IsRegularMeeting k v₀ α b SX SY x y)
    {V : Set (ℝ × ℂ)} (hV : IsOpen V) (hkV : k.support ⊆ V) (hαV : ∀ x ∈ SX, α x ∈ k.support)
    (N : ℝ × ℂ → Set (ℝ × ℂ))
    (hN : ∀ y ∈ SY, ∀ x ∈ SX, k.toFun v₀ (α x) = b y → N (b y) ∈ 𝓝 (b y))
    (hNV : ∀ q, N q ⊆ V) :
    ∃ Yf : Finset (ℝ × ℂ),
      (∀ q, q ∈ Yf ↔ ∃ x ∈ SX, ∃ y ∈ SY, k.toFun v₀ (α x) = q ∧ b y = q) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ∃ (ρ : ℝ × ℂ → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ))
          (St : Finset (ℝ × ℂ) → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ))
          (Rest : ℝ × ℂ → Finset (ℝ × ℂ) → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)),
        (∀ q ∈ Yf, (ρ q).support ⊆ N q) ∧
        (∀ T, (St T).support ⊆ k.support ∪ ⋃ q ∈ Yf, N q) ∧
        (∀ r T, (Rest r T).support ⊆ k.support ∪ ⋃ q ∈ Yf, N q) ∧
        (∀ r ∈ Yf, ∀ T, r ∉ T → ∀ p, (St (insert r T)).toFun 1 p =
            (ρ r).toFun 1 ((Rest r T).toFun 1 p) ∧
          (St T).toFun 1 p = (ρ r).toFun (-1) ((Rest r T).toFun 1 p)) ∧
        (∀ r ∈ Yf, ∀ T, (Rest r T).toFun 1 =ᶠ[𝓝 (k.invFun v₀ r)] k.toFun v₀ ∧
          (∀ om, (ρ r).toFun om r = r + (δ * pushRate om) • pointVelocity k v₀ r) ∧
          ∀ om, ∀ x ∈ SX, ∀ y ∈ SY, ((ρ r).toFun om ((Rest r T).toFun 1 (α x)) = b y ↔
            om = 0 ∧ k.toFun v₀ (α x) = r ∧ b y = r)) ∧
        (∀ x ∈ SX, ∀ y ∈ SY, k.toFun (v₀ + δ) (α x) ≠ b y ∧ k.toFun (v₀ - δ) (α x) ≠ b y) ∧
        (∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), ψ.support ⊆ V ∧
          (∀ t, ∀ y ∈ SY, ψ.toFun t (b y) = b y) ∧
          (∀ t p, p ∉ k.support → (∀ q ∈ Yf, p ∉ N q) → ψ.toFun t p = p) ∧
          ∀ x ∈ SX, ψ.toFun 1 ((St Yf).toFun 1 (α x)) = k.toFun (v₀ + δ) (α x)) ∧
        (∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), ψ.support ⊆ V ∧
          (∀ t, ∀ y ∈ SY, ψ.toFun t (b y) = b y) ∧
          (∀ t p, p ∉ k.support → (∀ q ∈ Yf, p ∉ N q) → ψ.toFun t p = p) ∧
          ∀ x ∈ SX, ψ.toFun 1 ((St ∅).toFun 1 (α x)) = k.toFun (v₀ - δ) (α x)) := by
  classical
  set Yf := (finite_meetingPoints hSX hSY hα hb hreg).toFinset
  have hYf : ∀ q, q ∈ Yf ↔ ∃ x ∈ SX, ∃ y ∈ SY, k.toFun v₀ (α x) = q ∧ b y = q := fun q => by
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨y, ⟨hy, x, hx, he⟩, rfl⟩
      exact ⟨x, hx, y, hy, he, rfl⟩
    · rintro ⟨x, hx, y, hy, h1, h2⟩
      exact ⟨y, ⟨hy, x, hx, h1.trans h2.symm⟩, h2⟩
  refine ⟨Yf, hYf, ?_⟩
  -- disjoint bumps at the meeting points
  have hNn : ∀ q ∈ Yf, N q ∈ 𝓝 q := fun q hq => by
    obtain ⟨x, hx, y, hy, h1, rfl⟩ := (hYf q).1 hq
    exact hN y hy x hx h1
  obtain ⟨rad, hrad, hradN, hraddisj⟩ := exists_radius Yf N hNn
  let χ : ∀ q : ℝ × ℂ, ContDiffBump q := fun q => ⟨rad / 2, rad, by positivity, by linarith⟩
  have hχdisj : ∀ q ∈ Yf, ∀ q' ∈ Yf, q ≠ q' → Disjoint (closedBall q rad) (closedBall q' rad) :=
    fun q hq q' hq' h => closedBall_disjoint_closedBall (by linarith [hraddisj q hq q' hq' h])
  set d := pointVelocity k v₀ with hddef
  have hχzero : ∀ q p, p ∉ closedBall q rad → χ q p = 0 := fun q p hp =>
    (χ q).zero_of_le_dist (le_of_lt (not_le.1 hp))
  have hcut : IsCutoffs Yf (fun q => χ q) (rad / 2) := by
    refine ⟨fun q => (χ q).continuous, fun q hq p hp => ⟨(χ q).one_of_mem_closedBall
      (ball_subset_closedBall hp), fun q' hq' hne => hχzero q' p (disjoint_left.1
        (hχdisj q hq q' hq' (Ne.symm hne))
        (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hp)))⟩⟩
  set H := pushed Yf (fun q => χ q) d with hHdef
  have hB := eventually_blend hSX hSY hα hb hreg hYf (half_pos hrad) hcut d fun _ => rfl
  have hA : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ r ∈ Yf, ∀ T ∈ Yf.powerset, ∀ c ∈ Icc (-2 : ℝ) 2,
      ∀ x ∈ SX, ∀ y ∈ SY, s ≠ 0 →
      H (fun q => if q = r then s * c else if q ∈ T then s else -s) (k.toFun v₀ (α x)) = b y →
        c = 0 ∧ k.toFun v₀ (α x) = r ∧ b y = r :=
    (Finset.eventually_all _).2 fun r _ => (Finset.eventually_all _).2 fun T _ =>
      eventually_single hSX hSY hα hb hreg hYf (half_pos hrad) hcut d (fun _ => rfl) r T
  have hsize := (Finset.eventually_all Yf).2 fun q _ => eventually_small_push (χ q) (d q)
  -- choice of the size
  have htend : Tendsto (fun δ : ℝ => -δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [hsize, nhdsWithin_le_nhds hA, nhdsWithin_le_nhds hB, htend.eventually hB,
    self_mem_nhdsWithin] with δ hδsize hδA hδB hδB' (hδ : 0 < δ)
  have hρ : ∀ q, ∃ ρ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), q ∈ Yf →
      ρ.support = closedBall q rad ∧
      ∀ om x, ρ.toFun om x = x + (δ * pushRate om * χ q x) • d q := by
    intro q
    by_cases hq : q ∈ Yf
    · obtain ⟨ρ, h1, h2⟩ := SupportedIsotopy.exists_ofDisplacement
        (g := fun p : ℝ × (ℝ × ℂ) => (δ * pushRate p.1 * χ q p.2) • d q)
        (((contDiff_const.mul (contDiff_pushRate.comp contDiff_fst)).mul
          ((χ q).contDiff.comp contDiff_snd)).smul contDiff_const)
        (isCompact_closedBall q rad) (fun x => by simp)
        (fun t x hx => by simp [hχzero q x hx]) fun t x => hδsize q hq t x
      exact ⟨ρ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨SupportedIsotopy.refl, fun h => absurd h hq⟩
  choose ρ hρ using hρ
  have hρdisj : ∀ q ∈ Yf, ∀ q' ∈ Yf, q ≠ q' → Disjoint (ρ q).support (ρ q').support :=
    fun q hq q' hq' h => by rw [(hρ q hq).1, (hρ q' hq').1]; exact hχdisj q hq q' hq' h
  have hρcl : ∀ q ∈ Yf, (ρ q).support ⊆ N q := fun q hq => (hρ q hq).1 ▸ hradN q hq
  -- composites
  have hcomp : ∀ (T : Finset (ℝ × ℂ)) (c : ℝ × ℂ → ℝ), T ⊆ Yf →
      ∃ Φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), Φ.support ⊆ ⋃ q ∈ T, (ρ q).support ∧
      ∀ t x, Φ.toFun t x = x + ∑ q ∈ T, (δ * pushRate (c q * t) * χ q x) • d q := by
    intro T c hT
    obtain ⟨Φ, h1, h2, h3⟩ := exists_composite T ρ
      (fun q hq q' hq' => hρdisj q (hT hq) q' (hT hq')) c
    refine ⟨Φ, h1, fun t x => ?_⟩
    by_cases h : ∃ q ∈ T, x ∈ (ρ q).support
    · obtain ⟨q, hq, hx⟩ := h
      rw [h2 q hq x hx, (hρ q (hT hq)).2, Finset.sum_eq_single_of_mem q hq fun q' hq' hne => ?_]
      rw [hχzero q' x fun hm => disjoint_left.1 (hρdisj q' (hT hq') q (hT hq) hne)
        ((hρ q' (hT hq')).1.symm ▸ hm) hx, mul_zero, zero_smul]
    · simp only [not_exists, not_and] at h
      rw [h3 x h, Finset.sum_eq_zero fun q hq => ?_, add_zero]
      rw [hχzero q x fun hm => h q hq ((hρ q (hT hq)).1.symm ▸ hm), mul_zero, zero_smul]
  choose Φ hΦs hΦ using hcomp
  set kv := k.reparam (s := fun t : ℝ => v₀ * t) (contDiff_const.mul contDiff_id) (mul_zero v₀)
  have hkv : ∀ p, kv.toFun 1 p = k.toFun v₀ p := fun p => by simp [kv]
  set sgn : Finset (ℝ × ℂ) → ℝ × ℂ → ℝ := fun T q => if q ∈ T then 1 else -1
  set St := fun T => kv.trans (Φ Yf (sgn T) Finset.Subset.rfl)
  set Rest := fun r T => kv.trans (Φ (Yf.erase r) (sgn T) (Finset.erase_subset r Yf))
  have hsuppΦ : ∀ {T c} (hT : T ⊆ Yf), (Φ T c hT).support ⊆ ⋃ q ∈ Yf, N q := fun {T c} hT =>
    (hΦs T c hT).trans (iUnion₂_subset fun q hq => (hρcl q (hT hq)).trans
      (subset_iUnion₂ (s := fun q _ => N q) q (hT hq)))
  have hsgn : ∀ T q, pushRate (sgn T q * 1) = sgn T q := fun T q => by
    simp only [sgn, mul_one]; split_ifs <;> simp
  have hsplit : ∀ r ∈ Yf, ∀ (c : ℝ × ℂ → ℝ) (om : ℝ) p,
      (ρ r).toFun om ((Φ (Yf.erase r) c (Finset.erase_subset r Yf)).toFun 1 p) =
        H (fun q => if q = r then δ * pushRate om else δ * pushRate (c q * 1)) p := by
    intro r hr c om p
    have e : H (fun q => if q = r then δ * pushRate om else δ * pushRate (c q * 1)) p =
        p + (δ * pushRate om * χ r p) • d r +
          ∑ q ∈ Yf.erase r, (δ * pushRate (c q * 1) * χ q p) • d q := by
      simp only [hHdef, pushed]
      rw [← Finset.add_sum_erase _ _ hr, if_pos rfl, ← add_assoc]
      congr 1
      exact Finset.sum_congr rfl fun q hq => by rw [if_neg (Finset.ne_of_mem_erase hq)]
    rw [e, (hρ r hr).2]
    by_cases hp : p ∈ (ρ r).support
    · have hz : ∑ q ∈ Yf.erase r, (δ * pushRate (c q * 1) * χ q p) • d q = 0 :=
        Finset.sum_eq_zero fun q hq => by
          rw [hχzero q p fun hm => disjoint_left.1 (hρdisj q (Finset.mem_of_mem_erase hq) r hr
            (Finset.ne_of_mem_erase hq)) ((hρ q (Finset.mem_of_mem_erase hq)).1.symm ▸ hm) hp,
            mul_zero, zero_smul]
      rw [hΦ, hz, add_zero, add_zero]
    · have hp' : χ r p = 0 := hχzero r p ((hρ r hr).1 ▸ hp)
      have hp'' : χ r ((Φ (Yf.erase r) c (Finset.erase_subset r Yf)).toFun 1 p) = 0 := by
        refine hχzero r _ fun hm => ?_
        by_cases hs : p ∈ (Φ (Yf.erase r) c (Finset.erase_subset r Yf)).support
        · obtain ⟨q, hq, hq'⟩ := mem_iUnion₂.1
            (hΦs _ _ _ (SupportedIsotopy.mapsTo_support _ 1 hs))
          exact disjoint_left.1 (hρdisj r hr q (Finset.mem_of_mem_erase hq)
            (Finset.ne_of_mem_erase hq).symm) ((hρ r hr).1.symm ▸ hm) hq'
        · rw [SupportedIsotopy.fixed _ 1 p hs] at hm
          exact hp ((hρ r hr).1.symm ▸ hm)
      rw [hp', hp'']
      simp only [mul_zero, zero_smul, add_zero, hΦ]
  have hStH : ∀ T p, (St T).toFun 1 p = H (fun q => δ * sgn T q) (k.toFun v₀ p) := by
    intro T p
    simp only [St, SupportedIsotopy.trans_toFun, hkv, hΦ, hHdef, pushed, hsgn]
  refine ⟨ρ, St, Rest, hρcl, fun T => union_subset_union le_rfl (hsuppΦ _),
    fun r T => union_subset_union le_rfl (hsuppΦ _), ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr T hrT p
    simp only [hStH, Rest, SupportedIsotopy.trans_toFun, hkv, hsplit r hr, hsgn]
    constructor <;> congr 1 <;> funext q <;> by_cases hq : q = r <;>
      simp [sgn, hq, hrT]
  · intro r hr T
    refine ⟨?_, fun om => ?_, fun om x hx y hy => ?_⟩
    · have hc : ContinuousAt (k.toFun v₀) (k.invFun v₀ r) :=
          (k.contMDiff v₀).continuous.continuousAt
      have hev : ∀ᶠ p in 𝓝 (k.invFun v₀ r), k.toFun v₀ p ∈ ball r rad :=
        hc.eventually (by rw [k.right_inv]; exact ball_mem_nhds _ hrad)
      filter_upwards [hev] with p hp
      simp only [Rest, SupportedIsotopy.trans_toFun, hkv, hΦ]
      rw [Finset.sum_eq_zero fun q hq => ?_, add_zero]
      rw [hχzero q _ (disjoint_left.1 (hχdisj r hr q (Finset.mem_of_mem_erase hq)
        (Finset.ne_of_mem_erase hq).symm) (ball_subset_closedBall hp)), mul_zero, zero_smul]
    · rw [(hρ r hr).2, (χ r).one_of_mem_closedBall (mem_closedBall_self (half_pos hrad).le),
        mul_one]
    · have e : (ρ r).toFun om ((Rest r T).toFun 1 (α x)) =
          H (fun q => if q = r then δ * pushRate om else δ * sgn T q) (k.toFun v₀ (α x)) := by
        simp only [Rest, SupportedIsotopy.trans_toFun, hkv, hsplit r hr, hsgn]
      constructor
      · intro h
        rw [e] at h
        have hco : ∀ p, H (fun q => if q = r then δ * pushRate om else δ * sgn T q) p =
            H (fun q => if q = r then δ * pushRate om else if q ∈ Yf ∩ T then δ else -δ) p := by
          intro p
          simp only [hHdef, pushed]
          congr 1
          refine Finset.sum_congr rfl fun q hq => ?_
          congr 2
          simp only [sgn, Finset.mem_inter, hq, true_and]
          split_ifs <;> simp
        rw [hco] at h
        obtain ⟨h1, h2, h3⟩ := hδA r hr (Yf ∩ T)
          (Finset.mem_powerset.2 Finset.inter_subset_left) (pushRate om)
          (abs_le.1 (abs_pushRate_le om)) x hx y hy hδ.ne' h
        exact ⟨pushRate_eq_zero.1 h1, h2, h3⟩
      · rintro ⟨rfl, h2, h3⟩
        rw [e, h3, h2, hHdef, pushed_near hcut hr (mem_ball_self (half_pos hrad))]
        simp
  · intro x hx y hy
    constructor
    · have := hδB 1 ⟨zero_le_one, le_rfl⟩ x hx y hy hδ.ne'
      simpa [hHdef, pushed] using this
    · have := hδB' 1 ⟨zero_le_one, le_rfl⟩ x hx y hy (neg_ne_zero.2 hδ.ne')
      simpa [hHdef, pushed, ← sub_eq_add_neg] using this
  all_goals
    have hclSY : IsClosed (b '' SY) := (hSY.image_of_continuousOn hb).isClosed
  · exact exists_carry_state (k := k) hV hkV hαV (hSX.image_of_continuousOn hα) hclSY
      (Φ Yf (sgn Yf) Finset.Subset.rfl) (hsuppΦ _) (fun q hq => hNV q) δ
      (fun τ hτ x hx y hy => by
        have h := hδB τ hτ x hx y hy hδ.ne'
        intro he
        refine h ?_
        rw [← he, hΦ]
        simp only [pushed]
        congr 1
        exact Finset.sum_congr rfl fun q hq => by simp [sgn, hq])
      (fun p => by simp only [St, SupportedIsotopy.trans_toFun, hkv]) rfl
  · exact exists_carry_state (k := k) hV hkV hαV (hSX.image_of_continuousOn hα) hclSY
      (Φ Yf (sgn ∅) Finset.Subset.rfl) (hsuppΦ _) (fun q hq => hNV q) (-δ)
      (fun τ hτ x hx y hy => by
        have h := hδB' τ hτ x hx y hy (neg_ne_zero.2 hδ.ne')
        intro he
        refine h ?_
        rw [← he, hΦ]
        simp only [pushed]
        congr 1
        exact Finset.sum_congr rfl fun q _ => by
          simp [sgn, pushRate_neg, -neg_sub])
      (fun p => by simp only [St, SupportedIsotopy.trans_toFun, hkv]) (sub_eq_add_neg v₀ δ)


end Resolution

end Clasper.TreeSurgery
