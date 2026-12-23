/-
Parametrices are not supported on the diagonal.
-/
import Canon.FieldTheory.BV.Parametrix
import Canon.Lemmas.Analysis.JetCutoff
import Canon.Lemmas.Analysis.SmoothDualOrder
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Admissible
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.Coordinates
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelProperties
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.PowerChart
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.TransposeSymbol
import Canon.Lemmas.FurtherTheory.BV.LinearTheory
import Canon.Lemmas.Manifold.InteriorInfinite
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Parametrices and neighbourhoods of the diagonal

A sequence of parametrices tends to zero when over each compact set its supports shrink to the
diagonal.  On a compact manifold the supports then end inside every neighbourhood of the diagonal.
On a noncompact one no sequence does that, in positive dimension and with fields outside every
compact set: a parametrix is supported off the diagonal near every point with fields, so one point
of each support, chosen further and further out, can be left out of a neighbourhood.

If a parametrix were supported on the diagonal over an open set, it would invert the Laplacian
exactly there.  Functions that vanish on the support of a functional are nilpotent on it, and the
Laplacian, of second order, lowers the power that is killed by two while its inverse does not raise
it: so the parametrix would be zero there.

## Main results

* `Checks.SmallParametrices.exists_pow_smul_eq_zero`: functions that vanish on the support.
* `Checks.SmallParametrices.exists_mem_distSupport_ne`: the support is not in the diagonal.
* `Checks.SmallParametrices.exists_isDiagonalNhd_forall_not_isWithin`: noncompact manifolds.
* `Checks.SmallParametrices.tendsToZero_iff_of_compactSpace`: compact manifolds.
-/

open scoped Manifold ContDiff Topology
open Set Filter BVTheory

noncomputable section

universe u

namespace Checks.SmallParametrices

/-- Functions with small derivatives up to order `N` that are the power `N + 1` near zero. -/
theorem exists_small_power (N : ℕ) : ∃ (φ : ℝ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 →
    ContDiff ℝ ∞ (φ ε) ∧ (∀ᶠ r in 𝓝 0, φ ε r = r ^ (N + 1)) ∧
      ∀ i ≤ N, ∀ r, ‖iteratedFDeriv ℝ i (φ ε) r‖ ≤ C * ε := by
  let θ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let χ : ℝ → ℝ := fun r => θ r * r ^ (N + 1)
  have hχ : ContDiff ℝ ∞ χ := θ.contDiff.mul (contDiff_id.pow _)
  have hχc : HasCompactSupport χ := θ.hasCompactSupport.mul_right
  choose C hC using fun i : ℕ => (hχc.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
    (hχ.continuous_iteratedFDeriv (m := i) (WithTop.coe_le_coe.2 le_top))
  have hC0 (i : ℕ) : 0 ≤ C i := (norm_nonneg _).trans (hC i 0)
  refine ⟨fun ε r => ε ^ (N + 1) * χ (ε⁻¹ * r), ∑ i ∈ Finset.range (N + 1), C i,
    Finset.sum_nonneg fun i _ => hC0 i, fun ε hε hε1 =>
      ⟨contDiff_const.mul (hχ.comp (contDiff_const.mul contDiff_id)), ?_, fun i hi r => ?_⟩⟩
  · have ht : Tendsto (fun r : ℝ => ε⁻¹ * r) (𝓝 0) (𝓝 0) :=
      (continuous_const.mul continuous_id).tendsto' _ _ (mul_zero _)
    filter_upwards [ht.eventually θ.eventuallyEq_one] with r hr
    simp only [χ, Pi.one_apply] at hr ⊢
    rw [hr, one_mul, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow, one_mul]
  · have h := iteratedDeriv_comp_const_mul (n := i) (hχ.of_le (WithTop.coe_le_coe.2 le_top)) ε⁻¹
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field, h, norm_mul,
      norm_mul, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have h1 : ε ^ (N + 1) * ε⁻¹ ^ i ≤ ε := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_succ']
      exact pow_le_pow_of_le_one hε.le hε1 (by omega)
    calc ε ^ (N + 1) * (ε⁻¹ ^ i * ‖iteratedFDeriv ℝ i χ (ε⁻¹ * r)‖)
        = ε ^ (N + 1) * ε⁻¹ ^ i * ‖iteratedFDeriv ℝ i χ (ε⁻¹ * r)‖ := (mul_assoc _ _ _).symm
      _ ≤ ε * C i := mul_le_mul h1 (hC i _) (norm_nonneg _) hε.le
      _ ≤ (∑ i ∈ Finset.range (N + 1), C i) * ε := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_range.2 (by omega))) hε.le

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {k : ℕ}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- A product with a function has no larger support. -/
theorem tsupport_fun_smul_subset (φ : (Fin k → M) → ℝ) (w : Kernel E k) :
    tsupport (φ • w) ⊆ tsupport w :=
  closure_mono fun x hx h0 => hx (by rw [Pi.smul_apply', h0, smul_zero])

/-- **A function that vanishes on the support is nilpotent**: some power of it is killed by the
functional, whatever the smooth array. -/
theorem exists_pow_smul_eq_zero {F : Functional E k} (hF : IsDistribution F)
    (hc : IsCompact (distSupport F)) {h : (Fin k → M) → ℝ}
    (hh : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ h) (h0 : ∀ x ∈ distSupport F, h x = 0) :
    ∃ m, ∀ w : Kernel E k, IsSmoothKernel w → F (h ^ m • w) = 0 := by
  obtain ⟨P, g, Γ, ρ, hg, hρ, -, hloc⟩ := exists_localisation (n := n) (E := E) hc
  obtain ⟨hdual, hsum⟩ := hloc F hF Subset.rfl
  choose! N K hK0 hK using fun p hp α => (hdual p hp α).exists_bound
  let m := P.sup fun p => Finset.univ.sup fun α => N p α
  have hNm {p} (hp : p ∈ P) (α) : N p α ≤ m :=
    (Finset.le_sup (f := fun α => N p α) (Finset.mem_univ α)).trans
      (Finset.le_sup (f := fun p => Finset.univ.sup fun α => N p α) hp)
  obtain ⟨φ, C, hC0, hφ⟩ := exists_small_power m
  refine ⟨m + 1, fun w hw => ?_⟩
  have key : ∀ p ∈ P, ∀ α, ∃ B : ℝ, ∀ ε, 0 < ε → ε ≤ 1 →
      |F (Γ p α fun a => φ ε (h (g p a)) * w (g p a) α)| ≤ B * ε := fun p hp α => by
    obtain ⟨hρd, hρc, hρΓ⟩ := hρ p hp
    have hH : ContDiff ℝ ∞ fun a => h (g p a) := (hh.comp (hg p)).contDiff
    have hW : ContDiff ℝ ∞ fun a => w (g p a) α :=
      ((contMDiff_pi_space.1 hw α).comp (hg p)).contDiff
    let χ : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ := fun a => ρ p a * w (g p a) α
    have hχ : ContDiff ℝ ∞ χ := hρd.mul hW
    have hχc : HasCompactSupport χ := hρc.mul_right
    obtain ⟨A, hA, hAb⟩ := exists_cutoff_jet_bound (V := ℝ) hχ hχc m
    choose D hD using fun i : ℕ => hχc.isCompact.exists_bound_of_continuousOn
      (hH.continuous_iteratedFDeriv (m := i) (WithTop.coe_le_coe.2 le_top)).continuousOn
    let D' := 1 + ∑ i ∈ Finset.range (m + 1), |D i|
    have hD1 : 1 ≤ D' := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hD' : ∀ i, 1 ≤ i → i ≤ m → ∀ x ∈ tsupport χ,
        ‖iteratedFDeriv ℝ i (fun a => h (g p a)) x‖ ≤ D' ^ i := fun i hi him x hx =>
      calc _ ≤ |D i| := (hD i x hx).trans (le_abs_self _)
        _ ≤ ∑ i ∈ Finset.range (m + 1), |D i| := Finset.single_le_sum
          (f := fun i => |D i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
        _ ≤ D' := le_add_of_nonneg_left zero_le_one
        _ ≤ D' ^ i := le_self_pow₀ hD1 (by omega)
    refine ⟨K p α * (A * (m.factorial * C * D' ^ m)), fun ε hε hε1 => ?_⟩
    obtain ⟨hφd, -, hφb⟩ := hφ ε hε hε1
    have hcomp : ∀ i ≤ m, ∀ x ∈ tsupport χ,
        ‖iteratedFDeriv ℝ i (φ ε ∘ fun a => h (g p a)) x‖ ≤
          m.factorial * (C * ε) * D' ^ m := fun i hi x hx => by
      refine (norm_iteratedFDeriv_comp_le hφd hH (WithTop.coe_le_coe.2 le_top) x
        (fun j hj => hφb j (hj.trans hi) _) fun j hj hji => hD' j hj (hji.trans hi) x hx).trans ?_
      gcongr
    have h1 := hK p hp α (fun a => χ a • (φ ε ∘ fun a => h (g p a)) a)
      (hχ.smul (hφd.comp hH)) (A * (m.factorial * (C * ε) * D' ^ m)) (by positivity)
      fun i hi x => hAb _ (hφd.comp hH) _ (by positivity) hcomp i (hi.trans (hNm hp α)) x
    have h2 : (fun a => χ a • (φ ε ∘ fun a => h (g p a)) a) =
        fun a => ρ p a • (φ ε (h (g p a)) * w (g p a) α) := funext fun a => by
      simp only [χ, smul_eq_mul, Function.comp_apply]
      ring
    rw [h2, hρΓ] at h1
    exact h1.trans_eq (by ring)
  choose! B hB using key
  have hbound : ∀ ε, 0 < ε → ε ≤ 1 → |F (h ^ (m + 1) • w)| ≤ (∑ p ∈ P, ∑ α, B p α) * ε :=
    fun ε hε hε1 => by
    obtain ⟨hφd, hφ0, -⟩ := hφ ε hε hε1
    have hs : IsSmoothKernel (E := E) ((fun x => φ ε (h x)) • w) :=
      hw.mul_fun (hφd.contMDiff.comp hh)
    have e : F (h ^ (m + 1) • w) = F ((fun x => φ ε (h x)) • w) :=
      hF.apply_congr hc (hw.mul_fun (hh.pow _)) hs fun x hx => by
        have ht : Tendsto h (𝓝 x) (𝓝 0) := hh.continuous.tendsto' _ _ (h0 x hx)
        filter_upwards [ht.eventually hφ0] with y hy
        simp [hy]
    rw [e, hsum _ hs, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => hB p hp α ε hε hε1)
  have hlim : Tendsto (fun ε : ℝ => (∑ p ∈ P, ∑ α, B p α) * ε) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).tendsto' _ _ (mul_zero _)).mono_left nhdsWithin_le_nhds
  exact abs_nonpos_iff.1 (ge_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using hbound ε hε.1 hε.2))

section Commutator

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {L : (X → V) → X → W} {r : ℕ} {h : X → ℝ} {s : X → V}

/-- Constants commute with a differential operator. -/
theorem commutator_sub_const (hL : IsDiffOpOfOrder IX r L) (hh : ContMDiff IX 𝓘(ℝ, ℝ) ∞ h)
    (c : ℝ) (hs : ContMDiff IX 𝓘(ℝ, V) ∞ s) :
    commutator (fun y => h y - c) L s = commutator h L s := by
  have e : (fun y => h y - c) • s = h • s + (-c) • s := funext fun y => by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply']
    module
  have e' : (fun y => h y - c) • L s = h • L s + (-c) • L s := funext fun y => by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply']
    module
  have hcs : ContMDiff IX 𝓘(ℝ, V) ∞ ((-c) • s) :=
    (contMDiff_const : ContMDiff IX 𝓘(ℝ, ℝ) ∞ fun _ => -c).smul hs
  rw [BVTheory.commutator, BVTheory.commutator, e, e', hL.map_add _ _ (hh.smul hs) hcs,
    hL.map_smul _ _ hs]
  abel

/-- The second commutator at a point is the value on the product with the square of a function
that vanishes there. -/
theorem second_commutator_apply (hL : IsDiffOpOfOrder IX (r + 1) L)
    (hh : ContMDiff IX 𝓘(ℝ, ℝ) ∞ h) (hs : ContMDiff IX 𝓘(ℝ, V) ∞ s) (x : X) :
    commutator h (commutator h L) s x =
      L (((fun y => h y - h x) * fun y => h y - h x) • s) x := by
  have hh' : ContMDiff IX 𝓘(ℝ, ℝ) ∞ fun y => h y - h x := hh.sub contMDiff_const
  have e := iteratedCommutator_apply_of_eq_zero (A := L) [fun y => h y - h x, fun y => h y - h x]
    x (by simp) s
  rw [show [fun y => h y - h x, fun y => h y - h x].prod =
    (fun y => h y - h x) * fun y => h y - h x by simp] at e
  rw [← e, ← commutator_sub_const (hL.commutator_right hh) hh (h x) hs]
  show (commutator h L ((fun y => h y - h x) • s) - (fun y => h y - h x) • commutator h L s) x =
    (commutator (fun y => h y - h x) L ((fun y => h y - h x) • s) -
      (fun y => h y - h x) • commutator (fun y => h y - h x) L s) x
  rw [commutator_sub_const hL hh (h x) hs, commutator_sub_const hL hh (h x) (hh'.smul hs)]

/-- **An operator of second order on a power of a function**: up to a multiple of the next lower
power it is the second commutator. -/
theorem apply_pow_smul (hL : IsDiffOpOfOrder IX 2 L) (hh : ContMDiff IX 𝓘(ℝ, ℝ) ∞ h)
    (hs : ContMDiff IX 𝓘(ℝ, V) ∞ s) (m : ℕ) : L (h ^ (m + 2) • s) =
      h ^ (m + 1) • (h • L s + (m + 2 : ℝ) • commutator h L s) +
        (((m + 2) * (m + 1) / 2 : ℝ)) • h ^ m • commutator h (commutator h L) s := by
  have e (A : (X → V) → X → W) (u : X → V) : A (h • u) = h • A u + commutator h A u := by
    simp [BVTheory.commutator]
  have h0 : ∀ j : ℕ, commutator h (commutator h L) (h ^ j • s) =
      h ^ j • commutator h (commutator h L) s := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have hz : commutator h (commutator h (commutator h L)) (h ^ j • s) = 0 :=
        ((hL.commutator_right hh).commutator_right hh).commutator_eq_zero hh ((hh.pow j).smul hs)
      rw [pow_succ', mul_smul, e (commutator h (commutator h L)), ih, hz, add_zero, mul_smul]
  have h1 : ∀ j : ℕ, commutator h L (h ^ (j + 1) • s) =
      h ^ (j + 1) • commutator h L s + (j + 1 : ℝ) • h ^ j • commutator h (commutator h L) s :=
    fun j => by
    induction j with
    | zero => simp [e (commutator h L)]
    | succ j ih =>
      rw [pow_succ', mul_smul, e (commutator h L), ih, h0]
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply', Pi.pow_apply, Pi.mul_apply]
      push_cast
      module
  induction m with
  | zero =>
    rw [zero_add, pow_succ', pow_one, mul_smul, e L, e L]
    have := h1 0
    rw [zero_add, pow_one] at this
    rw [this]
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply', Pi.pow_apply]
    push_cast
    module
  | succ m ih =>
    rw [pow_succ', mul_smul, e L, ih, h1]
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply', Pi.pow_apply]
    push_cast
    module

end Commutator

omit [T2Space M] in
/-- In positive dimension no point is isolated. -/
theorem exists_mem_ne (hn : 0 < n) {x : M} {U : Set M} (hU : U ∈ 𝓝 x) : ∃ y ∈ U, y ≠ x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : IsManifold (𝓡 n) 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨W, hW, ⟨w, hw⟩, hWt, hWU⟩ := (𝓡 n).exists_isOpen_symm_mem_interior x hU
  have : (𝓝[≠] w).NeBot := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin n)) w
  obtain ⟨w', hw', hne⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hw)) (self_mem_nhdsWithin (s := {w}ᶜ)))
  by_cases h : (extChartAt (𝓡 n) x).symm w = x
  · refine ⟨_, (hWU w' hw').1, fun h' => hne ?_⟩
    exact (extChartAt (𝓡 n) x).symm.injOn (hWt hw') (hWt hw) (h'.trans h.symm)
  · exact ⟨_, (hWU w hw).1, h⟩

section Support

variable [MeasurableSpace M] [BorelSpace M] {μ : MeasureTheory.Measure M} {D : FieldOp E}

/-- **The second commutators of a transposed Laplacian** with a function, on fields and in the first
place of an array with the difference of its values at the two points. -/
theorem exists_second_commutator (hμ : IsSmoothPositiveDensity n μ)
    (hD : IsGeneralisedLaplacian D) (hDf : IsFieldOperator 0 (transpose μ D)) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ q : M → ℝ, (∀ x, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0 → q x ≠ 0) ∧
      (∀ u : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ x,
        commutator f (commutator f (transpose μ D)) u x = q x • (E.proj x).mulVec (u x)) ∧
      ∀ s : Kernel E 2, IsSmoothKernel s → ∀ x,
        commutator (fun x => f (x 0) - f (x 1)) (commutator (fun x => f (x 0) - f (x 1))
          (applyAt 0 (transpose μ D) 0)) s x = q (x 0) • E.slotProject x 0 (s x) := by
  choose g hg hsymb using hD.exists_transpose_symbol hμ
  have hD2 := (hD.isDiffOp.transpose_spec hμ).2.1
  refine ⟨fun x => -2 * g x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => f y - f x) x), fun x hx => ?_,
    fun u hu x => ?_, fun s hs x => ?_⟩
  · have h := ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.sub
      (hasMFDerivAt_const (f x) x)).mfderiv
    have h' : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => f y - f x) x = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x :=
      h.trans (sub_zero (G := EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) _)
    exact mul_ne_zero (by norm_num) (hg x _ (h' ▸ hx)).ne'
  · rw [second_commutator_apply hD2 hf hu]
    exact hsymb x _ (hf.sub contMDiff_const) (sub_self _) u hu
  · have hL := hDf.isDiffOpOfOrder_applyAt hD2 0 (0 : Fin 2)
    have hh : ContMDiff (powModel n 2) 𝓘(ℝ, ℝ) ∞ fun x : Fin 2 → M => f (x 0) - f (x 1) :=
      (hf.comp (contMDiff_pow_apply 0)).sub (hf.comp (contMDiff_pow_apply 1))
    rw [second_commutator_apply hL hh hs]
    funext α
    have e : slotField 0 x α (((fun y : Fin 2 → M => f (y 0) - f (y 1) - (f (x 0) - f (x 1))) *
        fun y => f (y 0) - f (y 1) - (f (x 0) - f (x 1))) • s) =
        ((fun y => f y - f (x 0)) * fun y => f y - f (x 0)) • slotField 0 x α s := by
      funext y c
      simp [slotField]
    rw [applyAt_eq, e, hsymb (x 0) _ (hf.sub contMDiff_const) (sub_self _) _
      (hs.contMDiff_slotField 0 x α)]
    simp [FieldBundle.slotProject, Matrix.mulVec, dotProduct, slotField]

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [BorelSpace M] in
/-- The functional of the pairing sees an array on the diagonal only. -/
theorem diagonalIntegral_eq_zero {c : M → Matrix (Fin E.size) (Fin E.size) ℝ} {t : Kernel E 2}
    (h : ∀ x, t ![x, x] = 0) : diagonalIntegral μ c t = 0 := by
  simp [diagonalIntegral, h]

variable [SecondCountableTopology M] {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- **Where it is supported on the diagonal a parametrix inverts the Laplacian exactly.** -/
theorem apply_laplacian_eq_diagonalIntegral (hn : 0 < n) (Φ : Parametrix G)
    {O : Set (Fin 2 → M)} (hO : IsOpen O) (hd : ∀ p ∈ distSupport Φ.1, p ∈ O → p 0 = p 1)
    {t : Kernel T.bundle 2} (ht : IsTestKernel t) (htO : tsupport t ⊆ O) :
    Φ.1 (applyAt 0 (transpose T.density G.laplacian) 0 t) =
      diagonalIntegral T.density T.coevaluation t := by
  have hμ := T.isSmoothPositiveDensity
  have hDf := G.isFieldOperator_laplacian.2
  obtain ⟨k, hk, hkΦ⟩ := Φ.2.exists_smooth
  let W : Set (Fin 2 → M) := O ∩ {x | x 0 ≠ x 1}
  have hW : IsOpen W := hO.inter
    (isOpen_ne_fun (continuous_apply (0 : Fin 2)) (continuous_apply (1 : Fin 2)))
  have hkW : EqOn k 0 W := eqOn_of_kernelIntegral_eq hμ hk isSmoothKernel_zero hW
    fun s hs hsW => by
      rw [kernelIntegral_zero_left, ← hkΦ s hs, diagonalIntegral_eq_zero fun x =>
        image_eq_zero_of_notMem_tsupport fun h => (hsW h).2 rfl, sub_zero]
      exact Φ.2.isDistribution.apply_of_disjoint _
        ((hDf.isTestKernel_applyAt 0 0 hs).isAdmissible _)
        (disjoint_left.2 fun x hx hxΦ => by
          have h := hsW (hDf.tsupport_applyAt 0 0 hs.1 hx)
          exact h.2 (hd x hxΦ h.1))
  have hOW : O ⊆ closure W := fun x hx => by
    by_cases h01 : x 0 = x 1
    · refine mem_closure_iff_nhds.2 fun U hU => ?_
      have hc : Continuous fun z => Function.update x 1 z := continuous_const.update 1 continuous_id
      obtain ⟨z, hz, hne⟩ := exists_mem_ne (n := n) hn (x := x 1)
        (hc.continuousAt.preimage_mem_nhds (by
          rw [Function.update_eq_self]
          exact inter_mem hU (hO.mem_nhds hx)))
      exact ⟨_, hz.1, hz.2, by simpa [h01] using hne.symm⟩
    · exact subset_closure ⟨hx, h01⟩
  have hkO : EqOn k 0 O := (hkW.closure hk.continuous continuous_zero).mono hOW
  have hz : kernelIntegral T.density k t = 0 := by
    have h (x : Fin 2 → M) (α) : k x α * t x α = 0 := by
      by_cases hx : x ∈ O
      · simp [hkO hx]
      · simp [image_eq_zero_of_notMem_tsupport fun h => hx (htO h)]
    simp [kernelIntegral, h]
  exact sub_eq_zero.1 ((hkΦ t ht).trans hz)

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- A functional supported on the diagonal over `V` kills some power of the difference of the values
of a function at the two points, uniformly over a compact subset. -/
theorem exists_forall_pow_smul_eq_zero {F : Functional E 2} (hF : IsDistribution F) {V : Set M}
    (hV : IsOpen V) (hd : ∀ p ∈ distSupport F, p 0 ∈ V → p 1 ∈ V → p 0 = p 1) {K : Set M}
    (hK : IsCompact K) (hKV : K ⊆ V) {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ m, ∀ w : Kernel E 2, IsTestKernel w → tsupport w ⊆ univ.pi (fun _ => K) →
      F ((fun x : Fin 2 → M => f (x 0) - f (x 1)) ^ m • w) = 0 := by
  obtain ⟨χ, hχ, hχc, hχV, hχ1⟩ := exists_pow_cutoff (n := n)
    (isCompact_univ_pi fun _ : Fin 2 => hK) (isOpen_set_pi finite_univ fun _ _ => hV)
    (pi_mono fun _ _ => hKV)
  obtain ⟨hF', hFs⟩ := hF.cutoff_spec hχ hχc
  have hh : ContMDiff (powModel n 2) 𝓘(ℝ, ℝ) ∞ fun x : Fin 2 → M => f (x 0) - f (x 1) :=
    (hf.comp (contMDiff_pow_apply 0)).sub (hf.comp (contMDiff_pow_apply 1))
  obtain ⟨m, hm⟩ := exists_pow_smul_eq_zero hF'
    (hχc.of_isClosed_subset (isClosed_distSupport _) (hFs.trans inter_subset_right)) hh
    fun x hx => sub_eq_zero.2 (congrArg f (hd x (hFs hx).1 (hχV (hFs hx).2 0 trivial)
      (hχV (hFs hx).2 1 trivial)))
  refine ⟨m, fun w hw hwO => ?_⟩
  have hs : IsSmoothKernel (E := E) ((fun x : Fin 2 → M => f (x 0) - f (x 1)) ^ m • w) :=
    hw.1.mul_fun (hh.pow m)
  rw [← hm w hw.1, mulFunctional_apply hs, mul_fun_eq_self
    (fun x hx => (hχ1 x hx).eq_of_nhds) ((tsupport_fun_smul_subset _ _).trans hwO)]

/-- Near a point with fields some function has an invertible second commutator. -/
theorem exists_inverse_symbol (hn : 0 < n) (hμ : IsSmoothPositiveDensity n μ)
    (hD : IsGeneralisedLaplacian D) (hDf : IsFieldOperator 0 (transpose μ D)) {x₀ : M}
    (hE : E.proj x₀ ≠ 0) :
    ∃ f q r : M → ℝ, ∃ U : Set M, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ IsOpen U ∧ x₀ ∈ U ∧
      (∀ x ∈ U, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ r x ∧ q x * r x = 1) ∧
      ∀ s : Kernel E 2, IsSmoothKernel s → ∀ x,
        commutator (fun x => f (x 0) - f (x 1)) (commutator (fun x => f (x 0) - f (x 1))
          (applyAt 0 (transpose μ D) 0)) s x = q (x 0) • E.slotProject x 0 (s x) := by
  have hD2 := (hD.isDiffOp.transpose_spec hμ).2.1
  obtain ⟨C⟩ := exists_powerChart (k := 1) hμ isOpen_univ (mem_univ fun _ => x₀)
  let ξ : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  let f : M → ℝ := fun y => ∑ l, ξ l * C.coord 0 y l + 0
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f :=
    (by fun_prop : ContDiff ℝ ∞ fun w : Fin n → ℝ => ∑ l, ξ l * w l + 0).contMDiff.comp
      (C.contMDiff_coord 0)
  have hfx : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x₀ ≠ 0 := C.mfderiv_coord_ne_zero 0 ξ (by simp [ξ]) 0
  obtain ⟨q, hq0, hq, hqL⟩ := exists_second_commutator hμ hD hDf hf
  obtain ⟨a, b, hab⟩ : ∃ a b, E.proj x₀ a b ≠ 0 := by
    by_contra h
    push Not at h
    exact hE (Matrix.ext h)
  let v : Fin E.size → ℝ := Pi.single b 1
  let γ : M → ℝ := fun x => ∑ c, E.proj x c b ^ 2
  let β : M → ℝ := fun x => ∑ c, commutator f (commutator f (transpose μ D)) (fun _ => v) x c *
    E.proj x c b
  have hβ (x) : β x = q x * γ x := by
    have e (c) : (E.proj x).mulVec v c = E.proj x c b := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    show ∑ c, commutator f (commutator f (transpose μ D)) (fun _ => v) x c * E.proj x c b =
      q x * ∑ c, E.proj x c b ^ 2
    rw [hq _ contMDiff_const x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [Pi.smul_apply, e, smul_eq_mul]; ring
  have hγs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ γ :=
    contMDiff_finsetSum fun c _ => (E.contMDiff_proj c b).pow 2
  have hβs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ β :=
    contMDiff_finsetSum fun c _ => ContMDiff.mul (contMDiff_pi_space.1
      (((hD2.commutator_right hf).commutator_right hf).contMDiff_apply _ contMDiff_const) c)
      (E.contMDiff_proj c b)
  refine ⟨f, q, fun x => γ x / β x, {x | β x ≠ 0}, hf,
    isOpen_ne_fun hβs.continuous continuous_const, ?_, fun x hx =>
      ⟨(hγs x).div₀ (hβs x) hx, ?_⟩, hqL⟩
  · rw [mem_ofPred_eq, hβ]
    exact mul_ne_zero (hq0 _ hfx) (Finset.sum_pos' (fun c _ => sq_nonneg _)
      ⟨a, Finset.mem_univ a, by positivity⟩).ne'
  · rw [← mul_div_assoc, ← hβ, div_self hx]

/-- Where a parametrix is supported on the diagonal and kills a power of a function that vanishes
there, it kills the next lower one. -/
theorem pow_smul_eq_zero_of_succ (hn : 0 < n) (Φ : Parametrix G) {O : Set (Fin 2 → M)}
    (hO : IsOpen O) (hd : ∀ p ∈ distSupport Φ.1, p ∈ O → p 0 = p 1) {h : (Fin 2 → M) → ℝ}
    (hh : ContMDiff (powModel n 2) 𝓘(ℝ, ℝ) ∞ h) (h0 : ∀ x, h ![x, x] = 0) {q r : M → ℝ}
    (hqr : ∀ x ∈ O, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ r (x 0) ∧ q (x 0) * r (x 0) = 1)
    (hL : ∀ s : Kernel T.bundle 2, IsSmoothKernel s → ∀ x,
      commutator h (commutator h (applyAt 0 (transpose T.density G.laplacian) 0)) s x =
        q (x 0) • T.bundle.slotProject x 0 (s x)) {m : ℕ}
    (hm : ∀ w : Kernel T.bundle 2, IsTestKernel w → tsupport w ⊆ O → Φ.1 (h ^ (m + 1) • w) = 0)
    {w : Kernel T.bundle 2} (hw : IsTestKernel w) (hwO : tsupport w ⊆ O) :
    Φ.1 (h ^ m • w) = 0 := by
  have hμ := T.isSmoothPositiveDensity
  have hD : IsGeneralisedLaplacian G.laplacian := G.isGeneralisedLaplacian
  have hDf := G.isFieldOperator_laplacian.2
  have hL2 := hDf.isDiffOpOfOrder_applyAt (hD.isDiffOp.transpose_spec hμ).2.1 0 (0 : Fin 2)
  let s : Kernel T.bundle 2 := (fun x : Fin 2 → M => r (x 0)) • w
  have hsw : tsupport s ⊆ tsupport w := tsupport_fun_smul_subset _ _
  have hs : IsTestKernel s := ⟨contMDiff_of_tsupport fun x hx =>
    ContMDiffAt.smul ((hqr x (hwO (hsw hx))).1.comp x (contMDiff_pow_apply 0 x)) (hw.1 x),
    hw.2.of_isClosed_subset (isClosed_tsupport _) hsw⟩
  let L : Kernel T.bundle 2 → Kernel T.bundle 2 :=
    applyAt 0 (transpose T.density G.laplacian) 0
  have hLt {t : Kernel T.bundle 2} (ht : IsTestKernel t) : IsTestKernel (L t) :=
    hDf.isTestKernel_applyAt 0 0 ht
  have hLw {t : Kernel T.bundle 2} (ht : IsTestKernel t) (hts : tsupport t ⊆ tsupport w) {x}
      (hx : x ∉ tsupport w) : L t x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hts (hDf.tsupport_applyAt 0 0 ht.1 h))
  have hhs : IsTestKernel (h • s : Kernel T.bundle 2) := hs.mul_fun hh
  -- the terms with higher powers
  let R : Kernel T.bundle 2 := h • L s + (m + 2 : ℝ) • commutator h L s
  have hRw : tsupport R ⊆ tsupport w := closure_minimal (fun x hx => by
    by_contra hxw
    refine hx ?_
    show h x • L s x + (m + 2 : ℝ) • (L (h • s) x - h x • L s x) = 0
    rw [hLw hs hsw hxw, hLw hhs ((tsupport_fun_smul_subset _ _).trans hsw) hxw]
    simp) (isClosed_tsupport _)
  have hR : IsTestKernel R := ⟨((hLt hs).1.mul_fun hh).add
    (IsSmoothKernel.const_smul ((hL2.commutator_right hh).contMDiff_apply s hs.1) _),
    hw.2.of_isClosed_subset (isClosed_tsupport _) hRw⟩
  -- the second commutator
  let P : Kernel T.bundle 2 := fun x => T.bundle.slotProject x 0 (w x)
  have hP : commutator h (commutator h L) s = P := funext fun x => by
    rw [hL s hs.1 x]
    funext α
    by_cases hx : x ∈ O
    · simp only [s, P, FieldBundle.slotProject, Pi.smul_apply, Pi.smul_apply', smul_eq_mul,
        mul_left_comm _ (r (x 0)), ← Finset.mul_sum]
      rw [← mul_assoc, mul_comm (r (x 0)), (hqr x hx).2, one_mul]
    · have hwx : w x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hwO h)
      simp [s, P, FieldBundle.slotProject, hwx]
  have hPw : tsupport P ⊆ tsupport w := closure_mono fun x hx hwx => hx <| by
    funext α
    simp [P, FieldBundle.slotProject, hwx]
  have hPt : IsTestKernel P :=
    ⟨hP ▸ ((hL2.commutator_right hh).commutator_right hh).contMDiff_apply s hs.1,
      hw.2.of_isClosed_subset (isClosed_tsupport _) hPw⟩
  have key : L (h ^ (m + 2) • s) = h ^ (m + 1) • R + ((m + 2) * (m + 1) / 2 : ℝ) • h ^ m • P := by
    rw [← hP]
    exact apply_pow_smul hL2 hh hs.1 m
  have h1 : Φ.1 (L (h ^ (m + 2) • s)) = 0 := by
    refine (apply_laplacian_eq_diagonalIntegral hn Φ hO hd (hs.mul_fun (hh.pow _))
      ((tsupport_fun_smul_subset _ _).trans (hsw.trans hwO))).trans
      (diagonalIntegral_eq_zero fun x => ?_)
    show h ![x, x] ^ (m + 2) • s ![x, x] = 0
    rw [h0, zero_pow (by omega), zero_smul]
  have hF := Φ.2.isDistribution
  have hhP : IsTestKernel (h ^ m • P : Kernel T.bundle 2) := hPt.mul_fun (hh.pow m)
  have hhR : IsTestKernel (h ^ (m + 1) • R : Kernel T.bundle 2) := hR.mul_fun (hh.pow _)
  have hhw : IsTestKernel (h ^ m • w : Kernel T.bundle 2) := hw.mul_fun (hh.pow m)
  rw [key, hF.map_add _ _ (hhR.isAdmissible _) ((hhP.const_smul _).isAdmissible _),
    hm R hR (hRw.trans hwO), zero_add, hF.map_smul _ _ (hhP.isAdmissible _)] at h1
  have e : T.bundle.projectKernel P = T.bundle.projectKernel w :=
    funext fun x => projectKernel_slotProject x 0 (w x)
  rw [← hF.apply_projectKernel _ (hhw.isAdmissible _), projectKernel_mul_fun, ← e,
    ← projectKernel_mul_fun, hF.apply_projectKernel _ (hhP.isAdmissible _)]
  exact (mul_eq_zero.1 h1).resolve_left (by positivity)

omit [SecondCountableTopology M] in
/-- The kernel of the identity sees every open set with fields. -/
theorem exists_diagonalIntegral_ne_zero {V : Set M} (hV : IsOpen V) {x₀ : M} (hx₀ : x₀ ∈ V)
    (hE : T.bundle.proj x₀ ≠ 0) :
    ∃ t : Kernel T.bundle 2, IsTestKernel t ∧ tsupport t ⊆ univ.pi (fun _ => V) ∧
      diagonalIntegral T.density T.coevaluation t ≠ 0 := by
  have hμ := T.isSmoothPositiveDensity
  have := hμ.isLocallyFiniteMeasure
  have := hμ.isOpenPosMeasure
  obtain ⟨ψ, hψ, hψc, hψV, hψ1⟩ := exists_bump_eq_one (n := n) hV (finite_singleton x₀)
    (singleton_subset_iff.2 hx₀)
  obtain ⟨a, b, hab⟩ : ∃ a b, T.coevaluation x₀ a b ≠ 0 := by
    by_contra h
    push Not at h
    exact hE (Matrix.ext fun a c => by simp [← T.coevaluation_pairing, h])
  let t : Kernel T.bundle 2 := fun x α => ψ (x 0) * ψ (x 1) * T.coevaluation (x 0) (α 0) (α 1)
  have htV : tsupport t ⊆ univ.pi fun _ => tsupport ψ := closure_minimal (fun x hx i _ => by
    by_contra h
    have h0 : ψ (x i) = 0 := image_eq_zero_of_notMem_tsupport h
    refine hx (funext fun α => ?_)
    fin_cases i <;> simp_all [t]) (isClosed_set_pi fun _ _ => isClosed_tsupport _)
  have ht : IsTestKernel t := ⟨contMDiff_pi_space.2 fun α =>
    ((hψ.comp (contMDiff_pow_apply 0)).mul (hψ.comp (contMDiff_pow_apply 1))).mul
      ((T.contMDiff_coevaluation _ _).comp (contMDiff_pow_apply 0)),
    (isCompact_univ_pi fun _ => hψc).of_isClosed_subset (isClosed_tsupport _) htV⟩
  refine ⟨t, ht, htV.trans (pi_mono fun _ _ => hψV), ?_⟩
  have e : diagonalIntegral T.density T.coevaluation t =
      ∫ x, ∑ a, ∑ b, (ψ x * T.coevaluation x a b) ^ 2 ∂T.density := by
    refine MeasureTheory.integral_congr_ae (.of_forall fun x => ?_)
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp [t]; ring
  rw [e]
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x₀)
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (hψ.continuous.mul (T.contMDiff_coevaluation a b).continuous).pow 2)
    (HasCompactSupport.intro hψc fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
    (fun x => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) ?_).ne'
  refine (Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
    ⟨a, Finset.mem_univ a, Finset.sum_pos' (fun b _ => sq_nonneg _) ⟨b, Finset.mem_univ b, ?_⟩⟩).ne'
  rw [Pi.mul_apply, (hψ1 x₀ rfl).eq_of_nhds, Pi.one_apply, one_mul]
  positivity

/-- **A parametrix is not supported on the diagonal** near any point that has fields, in positive
dimension. -/
theorem exists_mem_distSupport_ne (hn : 0 < n) (Φ : Parametrix G) {V : Set M} (hV : IsOpen V)
    {x₀ : M} (hx₀ : x₀ ∈ V) (hE : T.bundle.proj x₀ ≠ 0) :
    ∃ p ∈ distSupport Φ.1, p 0 ∈ V ∧ p 1 ∈ V ∧ p 0 ≠ p 1 := by
  by_contra hne
  push Not at hne
  have hDf := G.isFieldOperator_laplacian.2
  obtain ⟨f, q, r, U, hf, hU, hxU, hqr, hL⟩ :=
    exists_inverse_symbol hn T.isSmoothPositiveDensity
      (show IsGeneralisedLaplacian G.laplacian from G.isGeneralisedLaplacian) hDf hE
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_subset (hV.inter hU) ⟨hx₀, hxU⟩
  let O : Set (Fin 2 → M) := univ.pi fun _ => interior K
  have hO : IsOpen O := isOpen_set_pi finite_univ fun _ _ => isOpen_interior
  have hOK {p} (hp : p ∈ O) (i) : p i ∈ V ∩ U := hKV (interior_subset (hp i trivial))
  have hd : ∀ p ∈ distSupport Φ.1, p ∈ O → p 0 = p 1 := fun p hp hpO =>
    hne p hp (hOK hpO 0).1 (hOK hpO 1).1
  have hall : ∀ w : Kernel T.bundle 2, IsTestKernel w → tsupport w ⊆ O → Φ.1 w = 0 := by
    obtain ⟨m, hm⟩ := exists_forall_pow_smul_eq_zero Φ.2.isDistribution hV hne hK
      (hKV.trans inter_subset_left) hf
    replace hm := fun w hw (h : tsupport w ⊆ O) =>
      hm w hw (h.trans (pi_mono fun _ _ => interior_subset))
    induction m with
    | zero => simpa using hm
    | succ m ih =>
      exact ih fun w hw hwO => pow_smul_eq_zero_of_succ hn Φ hO hd
        ((hf.comp (contMDiff_pow_apply 0)).sub (hf.comp (contMDiff_pow_apply 1)))
        (fun x => sub_self (f x)) (fun x hx => hqr _ (hOK hx 0).2) hL hm hw hwO
  obtain ⟨t, ht, htO, hne⟩ := exists_diagonalIntegral_ne_zero (T := T) isOpen_interior hxK hE
  exact hne ((apply_laplacian_eq_diagonalIntegral hn Φ hO hd ht htO).symm.trans
    (hall _ (hDf.isTestKernel_applyAt 0 0 ht) ((hDf.tsupport_applyAt 0 0 ht.1).trans htO)))

/-- **Off a compact manifold no sequence of parametrices ends inside every neighbourhood of the
diagonal**, in positive dimension and with fields outside every compact set: some neighbourhood
contains none of the supports. -/
theorem exists_isDiagonalNhd_forall_not_isWithin (hn : 0 < n)
    (hE : ∀ K : Set M, IsCompact K → ∃ x ∉ K, T.bundle.proj x ≠ 0) (Φ : ℕ → Parametrix G) :
    ∃ W, IsDiagonalNhd W ∧ ∀ j, ¬(Φ j).IsWithin W := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let K := CompactExhaustion.choice M
  choose x hxK hx using fun j => hE (K j) (K.isCompact j)
  choose p hp h0 h1 hne using fun j =>
    exists_mem_distSupport_ne hn (Φ j) (K.isCompact j).isClosed.isOpen_compl (hxK j) (hx j)
  have hfin : LocallyFinite fun j => {p j} := fun y => by
    obtain ⟨m, hm⟩ := K.exists_mem_nhds (y 0)
    refine ⟨_, (continuous_apply (0 : Fin 2)).continuousAt.preimage_mem_nhds hm,
      (finite_lt_nat m).subset fun j hj => ?_⟩
    obtain ⟨_, rfl, hjm⟩ := hj
    by_contra h
    exact h0 j (K.subset (not_lt.1 h) hjm)
  refine ⟨(⋃ j, {p j})ᶜ, ⟨(hfin.isClosed_iUnion fun _ => isClosed_singleton).isOpen_compl,
    fun y hy => ?_⟩, fun j hj => hj (hp j) (mem_iUnion_of_mem j rfl)⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hy
  exact hne j (by rw [← mem_singleton_iff.1 hj])

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [BorelSpace M] [SecondCountableTopology M] in
/-- On a compact manifold a sequence of parametrices tends to zero exactly when it ends inside
every neighbourhood of the diagonal. -/
theorem tendsToZero_iff_of_compactSpace [CompactSpace M] {Φ : ℕ → Parametrix G} :
    TendsToZero Φ ↔ ∀ W, IsDiagonalNhd W → ∀ᶠ j in atTop, (Φ j).IsWithin W :=
  ⟨fun h W hW => (h W univ hW isCompact_univ).mono fun _ hj _ hx => hj ⟨hx, trivial⟩,
    fun h W _ hW _ => (h W hW).mono fun _ hj => inter_subset_left.trans hj⟩

end Support

end Checks.SmallParametrices
