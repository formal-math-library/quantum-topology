/-
Weak derivatives and weak images under first order systems.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Weak derivatives and weak images under first order systems

Square integrable functions with values in a finite-dimensional inner product space are tested
against smooth functions with compact support.

## Main definitions

* `DiracSystem.HasWeakDeriv μ w v g`: `g` is the derivative of `w` along `v`, weakly.
* `DiracSystem.IsWeakImage μ v a w f`: `f = ∑ i, a i (∂ᵢ w)`, weakly.
* `DiracSystem.MemSobolevOn μ v K k w`: `w` vanishes outside `K` and has `k` weak derivatives
  along the vectors `v i`, square integrable.

## Main results

* `DiracSystem.HasWeakDeriv.ae_eq_zero`: a weak derivative vanishes outside the support.
* `DiracSystem.HasWeakDeriv.clm_apply`: the rule of Leibniz.
* `DiracSystem.MemSobolevOn.clm_apply`: smooth coefficients preserve the classes.
* `DiracSystem.IsWeakImage.deriv`: the equation satisfied by a derivative of a solution.
-/

open MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]

variable (μ) in
/-- The function `g` is a weak derivative of `w` along the vector `v`. -/
def HasWeakDeriv (w : E → F) (v : E) (g : E → F) : Prop :=
  ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ x, ⟪fderiv ℝ ψ x v, w x⟫ ∂μ = -∫ x, ⟪ψ x, g x⟫ ∂μ

variable (μ) in
/-- The function `f` is `∑ i, a i (∂ᵢ w)` weakly, the derivatives being taken along the `v i`. -/
def IsWeakImage (v : ι → E) (a : ι → E → F →L[ℝ] F) (w f : E → F) : Prop :=
  ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ x, ⟪ψ x, f x⟫ ∂μ = -∑ i, ∫ x, (⟪fderiv ℝ ψ x (v i), a i x (w x)⟫ +
      ⟪ψ x, fderiv ℝ (a i) x (v i) (w x)⟫) ∂μ

variable (μ) in
/-- The function `w` is square integrable, vanishes outside `K`, and has weak derivatives of the
same kind along the vectors `v i` up to the order `k`. -/
def MemSobolevOn (v : ι → E) (K : Set E) : ℕ → (E → F) → Prop
  | 0, w => MemLp w 2 μ ∧ ∀ x ∉ K, w x = 0
  | k + 1, w => (MemLp w 2 μ ∧ ∀ x ∉ K, w x = 0) ∧
      ∀ i, ∃ g, HasWeakDeriv μ w (v i) g ∧ MemSobolevOn v K k g

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The pairing of a continuous function with compact support and a square integrable one. -/
theorem integrable_inner_test {ψ w : E → F} (hψ : Continuous ψ) (hs : HasCompactSupport ψ)
    (hw : MemLp w 2 μ) : Integrable (fun x => ⟪ψ x, w x⟫) μ :=
  (hψ.norm.memLp_of_hasCompactSupport (p := 2) (μ := μ) hs.norm).integrable_mul hw.norm |>.mono'
    (hψ.aestronglyMeasurable.inner hw.aestronglyMeasurable)
    (ae_of_all _ fun x => by simpa using norm_inner_le_norm (𝕜 := ℝ) (ψ x) (w x))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A continuous family of operators preserves square integrability of functions that vanish
outside a compact set. -/
theorem memLp_clm_apply {K : Set E} (hK : IsCompact K) {a : E → F →L[ℝ] F} (ha : Continuous a)
    {w : E → F} (hw : MemLp w 2 μ) (h0 : ∀ x ∉ K, w x = 0) :
    MemLp (fun x => a x (w x)) 2 μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  refine hw.of_le_mul (c := C)
    ((isBoundedBilinearMap_apply.continuous).comp_aestronglyMeasurable
      (ha.aestronglyMeasurable.prodMk hw.aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ K
  · exact ((a x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))
  · simp [h0 x hx]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of a smooth function along a vector is smooth. -/
theorem contDiff_fderiv_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ψ : E → G}
    (hψ : ContDiff ℝ ∞ ψ) (v : E) : ContDiff ℝ ∞ fun x => fderiv ℝ ψ x v :=
  (hψ.fderiv_right le_rfl).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a family of operators `a` and a test function `ψ` there is a test function `aᵀ ψ`: its
pairing with a vector is that of `ψ` with the image, and its derivative follows by Leibniz. -/
theorem exists_transpose {a : E → F →L[ℝ] F} (ha : ContDiff ℝ ∞ a) {ψ : E → F}
    (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∃ χ : E → F, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x q, ⟪χ x, q⟫ = ⟪ψ x, a x q⟫) ∧
      ∀ x v q, ⟪fderiv ℝ χ x v, q⟫ = ⟪fderiv ℝ ψ x v, a x q⟫ + ⟪ψ x, fderiv ℝ a x v q⟫ := by
  set e := stdOrthonormalBasis ℝ F
  refine ⟨fun x => ∑ k, ⟪ψ x, a x (e k)⟫ • e k, ContDiff.sum fun k _ =>
    (hψ.inner ℝ (ha.clm_apply contDiff_const)).smul contDiff_const,
    hs.mono fun x hx => by contrapose! hx; simp [Function.notMem_support.1 hx], ?_, ?_⟩
  · intro x q
    conv_rhs => rw [← e.sum_repr' q, map_sum, inner_sum]
    simp only [sum_inner, inner_smul_left, map_smul, inner_smul_right, conj_trivial]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · intro x v q
    have hd := (hψ.differentiable (by simp) x).hasFDerivAt
    have hda := (ha.differentiable (by simp) x).hasFDerivAt
    have key : ∀ k, HasFDerivAt (fun x => ⟪ψ x, a x (e k)⟫ • e k) _ x := fun k =>
      (hd.inner ℝ (hda.clm_apply (hasFDerivAt_const (e k) x))).smul_const (e k)
    rw [(HasFDerivAt.fun_sum fun k _ => key k).fderiv]
    conv_rhs => rw [← e.sum_repr' q, map_sum, map_sum, inner_sum, inner_sum,
      ← Finset.sum_add_distrib]
    simp only [sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [inner_smul_left, inner_smul_right]
    ring

/-- A weak derivative of a function that vanishes outside a closed set vanishes there almost
everywhere. -/
theorem HasWeakDeriv.ae_eq_zero {K : Set E} (hK : IsClosed K) {w g : E → F} {v : E}
    (h : HasWeakDeriv μ w v g) (hg : MemLp g 2 μ) (h0 : ∀ x ∉ K, w x = 0) :
    ∀ᵐ x ∂μ, x ∉ K → g x = 0 := by
  refine hK.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hg.locallyIntegrable one_le_two).locallyIntegrableOn _) fun φ hφ hφs hφK => ?_
  have hint : Integrable (fun x => φ x • g x) μ :=
    (hg.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport hφ.continuous hφs
  refine ext_inner_left ℝ fun e => ?_
  rw [← integral_inner hint, inner_zero_right]
  have := h (fun x => φ x • e) (hφ.smul contDiff_const) hφs.smul_right
  have hz : ∀ x, ⟪fderiv ℝ (fun x => φ x • e) x v, w x⟫ = 0 := fun x => by
    by_cases hx : x ∈ K
    · rw [fderiv_of_notMem_tsupport ℝ fun hm => hφK (tsupport_smul_subset_left _ _ hm) hx]
      simp
    · simp [h0 x hx]
  simp only [hz, integral_zero, zero_eq_neg, inner_smul_left, conj_trivial] at this
  simpa [inner_smul_right] using this

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] in
/-- A weak derivative can be replaced by an almost everywhere equal one. -/
theorem HasWeakDeriv.congr {w g g' : E → F} {v : E} (h : HasWeakDeriv μ w v g)
    (hg : g =ᵐ[μ] g') : HasWeakDeriv μ w v g' := fun ψ hψ hs => by
  rw [h ψ hψ hs]
  exact congrArg _ (integral_congr_ae (hg.mono fun x hx => by simp [hx]))

omit [FiniteDimensional ℝ E] in
/-- The rule of Leibniz for weak derivatives and smooth coefficients. -/
theorem HasWeakDeriv.clm_apply {K : Set E} (hK : IsCompact K) {a : E → F →L[ℝ] F}
    (ha : ContDiff ℝ ∞ a) {w g : E → F} {v : E} (h : HasWeakDeriv μ w v g) (hw : MemLp w 2 μ)
    (hw0 : ∀ x ∉ K, w x = 0) (hg : MemLp g 2 μ) (hg0 : ∀ x ∉ K, g x = 0) :
    HasWeakDeriv μ (fun x => a x (w x)) v fun x => a x (g x) + fderiv ℝ a x v (w x) := by
  intro ψ hψ hs
  obtain ⟨χ, hχ, hχs, hχ1, hχ2⟩ := exists_transpose ha hψ hs
  have h1 := h χ hχ hχs
  have i2 := integrable_inner_test hψ.continuous hs (memLp_clm_apply hK ha.continuous hg hg0)
  have i3 := integrable_inner_test hψ.continuous hs
    (memLp_clm_apply hK (contDiff_fderiv_apply ha v).continuous hw hw0)
  have i1 := integrable_inner_test (contDiff_fderiv_apply hψ v).continuous (hs.fderiv_apply ℝ v)
    (memLp_clm_apply hK ha.continuous hw hw0)
  simp only [hχ2] at h1
  simp only [hχ1] at h1
  rw [integral_add i1 i3] at h1
  simp only [inner_add_right]
  rw [integral_add i2 i3]
  linarith

variable {v : ι → E} {K : Set E}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]
  [Fintype ι] in
/-- The members of a class are square integrable and vanish outside the set. -/
theorem MemSobolevOn.memLp_and_eq_zero {k : ℕ} {w : E → F} (h : MemSobolevOn μ v K k w) :
    MemLp w 2 μ ∧ ∀ x ∉ K, w x = 0 := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]
  [Fintype ι] in
/-- The classes decrease. -/
theorem MemSobolevOn.of_succ {k : ℕ} {w : E → F} (h : MemSobolevOn μ v K (k + 1) w) :
    MemSobolevOn μ v K k w := by
  induction k generalizing w with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1, fun i => (h.2 i).imp fun g hg => ⟨hg.1, ih hg.2⟩⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]
  [Fintype ι] in
/-- The zero function belongs to every class. -/
theorem memSobolevOn_zero (k : ℕ) : MemSobolevOn μ v K k (fun _ => (0 : F)) := by
  induction k with
  | zero => exact ⟨MemLp.zero', fun _ _ => rfl⟩
  | succ k ih => exact ⟨⟨MemLp.zero', fun _ _ => rfl⟩, fun i => ⟨_, fun _ _ _ => by simp, ih⟩⟩

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- The classes are closed under sums. -/
theorem MemSobolevOn.add {k : ℕ} {w w' : E → F} (h : MemSobolevOn μ v K k w)
    (h' : MemSobolevOn μ v K k w') : MemSobolevOn μ v K k fun x => w x + w' x := by
  induction k generalizing w w' with
  | zero => exact ⟨h.1.add h'.1, fun x hx => by simp [h.2 x hx, h'.2 x hx]⟩
  | succ k ih =>
    refine ⟨⟨h.1.1.add h'.1.1, fun x hx => by simp [h.1.2 x hx, h'.1.2 x hx]⟩, fun i => ?_⟩
    obtain ⟨g, hg, hgk⟩ := h.2 i
    obtain ⟨g', hg', hgk'⟩ := h'.2 i
    refine ⟨_, fun ψ hψ hs => ?_, ih hgk hgk'⟩
    simp only [inner_add_right]
    have cψ := contDiff_fderiv_apply hψ (v i)
    rw [integral_add (integrable_inner_test cψ.continuous (hs.fderiv_apply ℝ _) h.1.1)
        (integrable_inner_test cψ.continuous (hs.fderiv_apply ℝ _) h'.1.1),
      integral_add (integrable_inner_test hψ.continuous hs hgk.memLp_and_eq_zero.1)
        (integrable_inner_test hψ.continuous hs hgk'.memLp_and_eq_zero.1),
      hg ψ hψ hs, hg' ψ hψ hs]
    ring

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- The classes are closed under finite sums. -/
theorem MemSobolevOn.sum {κ : Type*} {k : ℕ} (s : Finset κ) {w : κ → E → F}
    (h : ∀ j ∈ s, MemSobolevOn μ v K k (w j)) :
    MemSobolevOn μ v K k fun x => ∑ j ∈ s, w j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memSobolevOn_zero k
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- Smooth coefficients preserve the classes. -/
theorem MemSobolevOn.clm_apply (hK : IsCompact K) {k : ℕ} {w : E → F}
    (h : MemSobolevOn μ v K k w) {a : E → F →L[ℝ] F} (ha : ContDiff ℝ ∞ a) :
    MemSobolevOn μ v K k fun x => a x (w x) := by
  induction k generalizing w a with
  | zero => exact ⟨memLp_clm_apply hK ha.continuous h.1 h.2, fun x hx => by simp [h.2 x hx]⟩
  | succ k ih =>
    refine ⟨⟨memLp_clm_apply hK ha.continuous h.1.1 h.1.2, fun x hx => by simp [h.1.2 x hx]⟩,
      fun i => ?_⟩
    obtain ⟨g, hg, hgk⟩ := h.2 i
    exact ⟨_, hg.clm_apply hK ha h.1.1 h.1.2 hgk.memLp_and_eq_zero.1 hgk.memLp_and_eq_zero.2,
      (ih hgk ha).add (ih h.of_succ (contDiff_fderiv_apply ha (v i)))⟩

omit [FiniteDimensional ℝ E] in
/-- If `w` has weak derivatives, so does the weak equation: the derivative `g k` of a solution
of `∑ i, a i (∂ᵢ w) = f` solves the equation with the right hand side
`∂ₖ f - ∑ i, (∂ₖ a i) (g i)`. -/
theorem IsWeakImage.deriv (hK : IsCompact K) {a : ι → E → F →L[ℝ] F}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) {w f f' : E → F} {g : ι → E → F}
    (h : IsWeakImage μ v a w f)
    (hg : ∀ i, HasWeakDeriv μ w (v i) (g i)) (hg2 : ∀ i, MemLp (g i) 2 μ)
    (hg0 : ∀ i, ∀ x ∉ K, g i x = 0) (k : ι) (hf : HasWeakDeriv μ f (v k) f')
    (hf2 : MemLp f' 2 μ) :
    IsWeakImage μ v a (g k) fun x => f' x - ∑ i, fderiv ℝ (a i) x (v k) (g i x) := by
  intro ψ hψ hs
  choose χ hχ hχs hχ1 hχ2 using fun i => exists_transpose (ha i) hψ hs
  have cψ := contDiff_fderiv_apply hψ (v k)
  have key : ∀ i, ∫ x, (⟪fderiv ℝ ψ x (v i), a i x (g k x)⟫ +
      ⟪ψ x, fderiv ℝ (a i) x (v i) (g k x)⟫) ∂μ =
      ∫ x, (⟪fderiv ℝ ψ x (v k), a i x (g i x)⟫ +
        ⟪ψ x, fderiv ℝ (a i) x (v k) (g i x)⟫) ∂μ := by
    intro i
    simp only [← hχ2]
    have e1 := hg k _ (contDiff_fderiv_apply (hχ i) (v i)) ((hχs i).fderiv_apply ℝ _)
    have e2 := hg i _ (contDiff_fderiv_apply (hχ i) (v k)) ((hχs i).fderiv_apply ℝ _)
    have hsymm : ∀ x, fderiv ℝ (fun y => fderiv ℝ (χ i) y (v i)) x (v k) =
        fderiv ℝ (fun y => fderiv ℝ (χ i) y (v k)) x (v i) := fun x => by
      have hd : DifferentiableAt ℝ (fderiv ℝ (χ i)) x :=
        ((hχ i).fderiv_right (m := ∞) le_rfl).differentiable (by simp) x
      rw [fderiv_clm_apply hd (differentiableAt_const _),
        fderiv_clm_apply hd (differentiableAt_const _)]
      have h2 : ContDiff ℝ 2 (χ i) := (hχ i).of_le (WithTop.coe_le_coe.2 le_top)
      simpa using ((h2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (v k) (v i)
    simp only [hsymm] at e1
    linarith
  simp only [key]
  have hL : ∫ x, ⟪fderiv ℝ ψ x (v k), f x⟫ ∂μ =
      ∑ i, ∫ x, ⟪fderiv ℝ ψ x (v k), a i x (g i x)⟫ ∂μ := by
    rw [h _ cψ (hs.fderiv_apply ℝ _), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨η, hη, hηs, hη1, hη2⟩ := exists_transpose (ha i) cψ (hs.fderiv_apply ℝ _)
    have e := hg i η hη hηs
    simp only [hη1, hη2] at e
    linarith
  rw [hf ψ hψ hs] at hL
  have iA : ∀ i, Integrable (fun x => ⟪fderiv ℝ ψ x (v k), a i x (g i x)⟫) μ := fun i =>
    integrable_inner_test cψ.continuous (hs.fderiv_apply ℝ _)
      (memLp_clm_apply hK (ha i).continuous (hg2 i) (hg0 i))
  have iB : ∀ i, Integrable (fun x => ⟪ψ x, fderiv ℝ (a i) x (v k) (g i x)⟫) μ := fun i =>
    integrable_inner_test hψ.continuous hs
      (memLp_clm_apply hK (contDiff_fderiv_apply (ha i) _).continuous (hg2 i) (hg0 i))
  simp only [inner_sub_right, inner_sum]
  rw [integral_sub (integrable_inner_test hψ.continuous hs hf2)
      (integrable_finsetSum _ fun i _ => iB i), integral_finsetSum _ fun i _ => iB i]
  simp_rw [integral_add (iA _) (iB _), Finset.sum_add_distrib]
  linarith

end DiracSystem
