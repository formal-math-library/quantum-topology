import Canon.Lemmas.DiscEmbedding.Generic.Transversality
import Canon.Lemmas.DiscEmbedding.Good.TraceSign
import Canon.Lemmas.DiscEmbedding.Plumbing.Normal
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# General position of finitely many thickened discs relative to fixed parts

Positive thickened discs whose fixed parts, where given functions vanish, are in general position
become a transverse family by an arbitrarily small quadratic push off those parts: all discs are
placed in one plane, where the general position of a single surface applies.

## Main results

* `DiscEmbedding.exists_transverse_push`: the pushed family.
-/

open Set Filter Function Metric Module MeasureTheory Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- The push of the disc `x` of a family placed about `c`. -/
def discPush (χ : ℂ → ℝ) (c : ℂ) (A : Fin 6 → ℂ × ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  z + ∑ j, (χ z.1 * monomials (c + z.1) j) • A j

theorem discPush_of_eq_zero {χ : ℂ → ℝ} (c : ℂ) (A : Fin 6 → ℂ × ℂ) {z : ℂ × ℂ}
    (h : χ z.1 = 0) : discPush χ c A z = z := by
  simp [discPush, h]

theorem discPush_zero (χ : ℂ → ℝ) (c : ℂ) : discPush χ c 0 = id :=
  funext fun z => by simp [discPush]

theorem contDiff_discPush {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (c : ℂ) :
    ContDiff ℝ ∞ (uncurry (discPush χ c)) := by
  have h1 : ContDiff ℝ ∞ fun p : (Fin 6 → ℂ × ℂ) × (ℂ × ℂ) => p.2.1 :=
    contDiff_fst.comp contDiff_snd
  exact contDiff_snd.add (ContDiff.sum fun j _ => ((hχ.comp h1).mul
    ((contDiff_pi.1 contDiff_monomials j).comp (contDiff_const.add h1))).smul
      ((contDiff_apply ℝ (ℂ × ℂ) j).comp contDiff_fst))

/-- Where a function which is nowhere negative vanishes, the push is the identity to first
order. -/
theorem fderiv_discPush_of_eq_zero {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hpos : ∀ x, 0 ≤ χ x)
    (c : ℂ) (A : Fin 6 → ℂ × ℂ) {z : ℂ × ℂ} (h : χ z.1 = 0) :
    fderiv ℝ (discPush χ c A) z = ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  have hd0 : fderiv ℝ χ z.1 = 0 :=
    IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => by rw [h]; exact hpos y)
  have hm : ∀ j, HasFDerivAt (fun y : ℂ × ℂ => χ y.1 * monomials (c + y.1) j)
      (0 : ℂ × ℂ →L[ℝ] ℝ) z := fun j => by
    have h1 : HasFDerivAt (fun y : ℂ × ℂ => χ y.1) (0 : ℂ × ℂ →L[ℝ] ℝ) z := by
      have := ((hχ.differentiable (by simp) z.1).hasFDerivAt).comp z (hasFDerivAt_fst (𝕜 := ℝ))
      rwa [hd0, ContinuousLinearMap.zero_comp] at this
    have h2 : DifferentiableAt ℝ (fun y : ℂ × ℂ => monomials (c + y.1) j) z :=
      (((contDiff_pi.1 (contDiff_monomials (n := ∞)) j).comp
        (contDiff_const.add contDiff_fst)).differentiable (by simp)) z
    exact (h1.fun_mul h2.hasFDerivAt).congr_fderiv (by simp [h])
  refine ((hasFDerivAt_id z).add (HasFDerivAt.fun_sum fun j _ => (hm j).smul_const (A j))
    ).fderiv.trans ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp

variable {ι : Type*} [Finite ι] {o : Orientation (𝓡∂ 4) M}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}

/-- **General position relative to fixed parts.** Positive thickened discs, whose fixed parts
`χ i = 0` meet only transversely in the open discs, in the finite set `P`, with no triple point,
become a transverse family, equal to the given one on the fixed parts and keeping finitely many
given compact sets in given open sets. Off the fixed parts the pushed discs are transverse to
given surfaces `S k`, have no double point on them and miss given curves `γ t`. -/
theorem exists_transverse_push {h : ι → ℂ × ℂ → M} {r : ℝ} (hr : 0 < r)
    (hh : ∀ i, ∀ z ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (h i) z ∧ h i z ∈ (𝓡∂ 4).interior M ∧
        (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (h i) z)
    {χ : ι → ℂ → ℝ} (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hχ0 : ∀ i x, 0 ≤ χ i x) {η : ℝ} (hη : 0 < η)
    (hrim : ∀ i x, 1 - η ≤ ‖x‖ → χ i x = 0) {P : Set M} (hP : P.Finite)
    (hfix : ∀ z ∈ Plumbing.coincidences h, χ z.1.1 z.1.2 = 0 → χ z.2.1 z.2.2 = 0 →
      ‖z.1.2‖ < 1 ∧ h z.1.1 (z.1.2, 0) ∈ P ∧
      ∀ u w : ℂ, (show EuclideanSpace ℝ (Fin 4) from
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (h z.1.1) (z.1.2, 0) (u, 0)) =
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (h z.2.1) (z.2.2, 0) (w, 0) → u = 0 ∧ w = 0)
    (huniq : ∀ z ∈ Plumbing.coincidences h, ∀ z' ∈ Plumbing.coincidences h, z.1 = z'.1 →
      χ z.1.1 z.1.2 = 0 → χ z.2.1 z.2.2 = 0 → χ z'.2.1 z'.2.2 = 0 → z.2 = z'.2)
    {κ : Type*} [Finite κ] {a : κ → ι} {K : κ → Set ℂ} (hK : ∀ k, IsCompact (K k))
    (hKb : ∀ k, K k ⊆ closedBall 0 1) {O : κ → Set M} (hO : ∀ k, IsOpen (O k))
    (hKO : ∀ k, ∀ x ∈ K k, h (a k) (x, 0) ∈ O k)
    {σ τ : Type*} [Finite σ] [Finite τ] {S : σ → ℂ → M} {Ω : σ → Set ℂ}
    (hΩ : ∀ k, IsOpen (Ω k)) (hS : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 4) 1 (S k) (Ω k))
    {γ : τ → ℝ → M} {Θ : τ → Set ℝ} (hΘ : ∀ t, IsOpen (Θ t))
    (hγ : ∀ t, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 4) 1 (γ t) (Θ t)) :
    ∃ (h' : ι → ℂ × ℂ → M) (r' : ℝ), Plumbing.IsTransverseFamily (𝓡∂ 4) h' r' ∧
      (∀ i (x v : ℂ), χ i x = 0 → h' i (x, v) = h i (x, v)) ∧
      (∀ k, ∀ x ∈ K k, h' (a k) (x, 0) ∈ O k) ∧
      (∀ t i (x : ℂ), ‖x‖ ≤ 1 → χ i x ≠ 0 → ∀ s ∈ Θ t, h' i (x, 0) ≠ γ t s) ∧
      (∀ k i (x : ℂ), ‖x‖ ≤ 1 → χ i x ≠ 0 → ∀ s ∈ Ω k, h' i (x, 0) = S k s →
        ∀ u w : ℂ, (show EuclideanSpace ℝ (Fin 4) from
            mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (h' i) (x, 0) (u, 0)) =
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (S k) s w → u = 0 ∧ w = 0) ∧
      ∀ k, ∀ z ∈ Plumbing.coincidences h', χ z.1.1 z.1.2 ≠ 0 → χ z.2.1 z.2.2 ≠ 0 →
        ∀ s ∈ Ω k, h' z.1.1 (z.1.2, 0) ≠ S k s := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨h, r, ⟨hr, isEmptyElim, isEmptyElim, isEmptyElim, fun z => (IsEmpty.false z.1.1).elim,
      fun z => (IsEmpty.false z.1.1).elim, fun z => (IsEmpty.false z.1.1).elim,
      fun z => (IsEmpty.false z.1.1).elim⟩, fun i => isEmptyElim i, hKO, fun _ i => isEmptyElim i,
      fun _ i => isEmptyElim i, fun _ z => (IsEmpty.false z.1.1).elim⟩
  obtain ⟨i₀⟩ := hι
  have := Fintype.ofFinite ι
  -- all discs in one plane
  set e := Fintype.equivFin ι
  set c : ι → ℂ := fun i => ((5 * (e i : ℕ) : ℝ) : ℂ) with hc
  have hsep : ∀ {i l : ι}, i ≠ l → ∀ {x y : ℂ}, ‖x‖ < 12 / 5 → ‖y‖ < 12 / 5 →
      c i + x ≠ c l + y := fun {i l} hil {x y} hx hy he => by
    have hne : (e i : ℕ) ≠ e l := fun h' => hil (e.injective (Fin.ext h'))
    have h1 : (1 : ℝ) ≤ |((e i : ℕ) : ℝ) - (e l : ℕ)| := by
      rcases lt_or_gt_of_ne hne with h' | h'
      · have : ((e i : ℕ) : ℝ) + 1 ≤ (e l : ℕ) := by exact_mod_cast h'
        rw [abs_of_nonpos (by linarith)]; linarith
      · have : ((e l : ℕ) : ℝ) + 1 ≤ (e i : ℕ) := by exact_mod_cast h'
        rw [abs_of_nonneg (by linarith)]; linarith
    have h2 := congrArg Complex.re he
    simp only [hc, Complex.add_re, Complex.ofReal_re] at h2
    have h3 := abs_sub (y.re) (x.re)
    rw [show y.re - x.re = 5 * (((e i : ℕ) : ℝ) - (e l : ℕ)) by linarith, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 5)] at h3
    linarith [Complex.abs_re_le_norm x, Complex.abs_re_le_norm y]
  set N₀ : Set (ℂ × ℂ) := ⋃ i, (fun z : ℂ × ℂ => (z.1 - c i, z.2)) ⁻¹'
    (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r)
  have hN₀ : IsOpen N₀ := isOpen_iUnion fun i =>
    (isOpen_ball.prod isOpen_ball).preimage (by fun_prop)
  set q : ℂ × ℂ → M := fun z => if hz : ∃ i, ‖z.1 - c i‖ < 12 / 5
    then h hz.choose (z.1 - c hz.choose, z.2) else h i₀ (z.1 - c i₀, z.2) with hq
  have hqi : ∀ i (z : ℂ × ℂ), ‖z.1 - c i‖ < 12 / 5 → q z = h i (z.1 - c i, z.2) := fun i z hz => by
    have hz' : ∃ i, ‖z.1 - c i‖ < 12 / 5 := ⟨i, hz⟩
    simp only [hq, dif_pos hz']
    have : hz'.choose = i := by
      by_contra hne
      exact hsep hne hz'.choose_spec hz (by abel)
    rw [this]
  have hqloc : ∀ z ∈ N₀, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ q z := fun z hz => by
    obtain ⟨i, hzi⟩ := mem_iUnion.1 hz
    have hlt : ‖z.1 - c i‖ < 12 / 5 :=
      (mem_ball_zero_iff.1 hzi.1).trans (by norm_num)
    have hsm : ∀ᶠ w in 𝓝 z, ‖w.1 - c i‖ < 12 / 5 :=
      (continuous_fst.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const hlt
    have he : q =ᶠ[𝓝 z] h i ∘ fun w : ℂ × ℂ => (w.1 - c i, w.2) :=
      hsm.mono fun w hw => hqi i w hw
    have hd : HasFDerivAt (fun w : ℂ × ℂ => (w.1 - c i, w.2))
        (ContinuousLinearMap.id ℝ (ℂ × ℂ)) z :=
      (((hasFDerivAt_fst (𝕜 := ℝ)).sub_const (c i)).prodMk (hasFDerivAt_snd (𝕜 := ℝ))
        ).congr_fderiv (by ext v <;> simp)
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp
      (f := fun w : ℂ × ℂ => (w.1 - c i, w.2)) (g := h i) _ _
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun w =>
          ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contMDiff.contMDiffAt) ?_)
      (hh i _ hzi).1) he
    rw [mfderiv_eq_fderiv, hd.fderiv]
    exact bijective_id
  set X : ℂ → ℝ := fun z => ∑ i, χ i (z - c i) with hX
  have hXs : ContDiff ℝ ∞ X :=
    ContDiff.sum fun i _ => (hχ i).comp (contDiff_id.sub contDiff_const)
  have hXi : ∀ i x, ‖x‖ < 12 / 5 → X (c i + x) = χ i x := fun i x hx => by
    simp only [hX]
    rw [Finset.sum_eq_single i (fun l _ hl => ?_) (fun h' => absurd (Finset.mem_univ i) h'),
      add_sub_cancel_left]
    refine hrim l _ ?_
    by_contra hlt
    exact hsep hl (x := c i + x - c l) (y := x) (by linarith [not_le.1 hlt]) hx (by ring)
  have hpush : ∀ i A (x : ℂ), ‖x‖ < 12 / 5 →
      push X A (c i + x) = ((discPush (χ i) (c i) A (x, 0)).1 + c i,
        (discPush (χ i) (c i) A (x, 0)).2) := fun i A x hx => by
    simp only [push, featurePerturb, discPush, quadFeatures, Pi.smul_apply, smul_eq_mul,
      hXi i x hx]
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
    ring
  -- small coefficients
  set G : ι → (Fin 6 → ℂ × ℂ) → ℂ × ℂ → ℂ × ℂ := fun i => discPush (χ i) (c i) with hG
  have hGs : ∀ i, ContDiff ℝ ∞ (uncurry (G i)) := fun i => contDiff_discPush (hχ i) (c i)
  have hmem : ∀ᶠ A in 𝓝 (0 : Fin 6 → ℂ × ℂ), ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1,
      G i A (x, 0) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r ∧
        Injective (fderiv ℝ (G i A) (x, 0)) := by
    refine eventually_all.2 fun i =>
      (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
      fun x hx => ?_
    have hc0 : ContinuousAt (fun p : (Fin 6 → ℂ × ℂ) × ℂ => G i p.1 (p.2, 0)) (0, x) :=
      ((hGs i).continuous.comp (continuous_fst.prodMk
        (continuous_snd.prodMk continuous_const))).continuousAt
    have hd : ContinuousAt (fun p : (Fin 6 → ℂ × ℂ) × ℂ => fderiv ℝ (G i p.1) (p.2, 0)) (0, x) :=
      ((ContDiff.fderiv (f := fun p : (Fin 6 → ℂ × ℂ) × ℂ => G i p.1)
        (g := fun p : (Fin 6 → ℂ × ℂ) × ℂ => (p.2, (0 : ℂ)))
        (n := 0) ?_ ?_ le_rfl).continuous.continuousAt)
    rotate_left
    · exact ((hGs i).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).of_le (by simp)
    · exact contDiff_snd.prodMk contDiff_const
    refine (hc0.eventually_mem ((isOpen_ball.prod isOpen_ball).mem_nhds ?_)).and
      (hd.eventually_mem (ContinuousLinearMap.isOpen_injective.mem_nhds ?_))
    · show G i 0 (x, 0) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r
      simp only [hG, discPush_zero, id_eq]
      exact ⟨mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hx]), mem_ball_self hr⟩
    · show Injective (fderiv ℝ (G i 0) (x, 0))
      simp only [hG, discPush_zero, fderiv_id]
      exact injective_id
  have hkeep : ∀ᶠ A in 𝓝 (0 : Fin 6 → ℂ × ℂ), ∀ k, ∀ x ∈ K k,
      h (a k) (G (a k) A (x, 0)) ∈ O k := by
    refine eventually_all.2 fun k => (hK k).eventually_forall_of_forall_eventually fun x hx => ?_
    have h0 : G (a k) 0 (x, 0) = (x, 0) := by simp only [hG, discPush_zero, id_eq]
    have hb : (x, (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r :=
      ⟨mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 (hKb k hx)]), mem_ball_self hr⟩
    have hcont : ContinuousAt (fun p : (Fin 6 → ℂ × ℂ) × ℂ => h (a k) (G (a k) p.1 (p.2, 0)))
        (0, x) := by
      refine ContinuousAt.comp_of_eq (g := h (a k)) ((hh _ _ hb).1.contMDiffAt.continuousAt)
        ((hGs _).continuous.comp (continuous_fst.prodMk
          (continuous_snd.prodMk continuous_const))).continuousAt ?_
      exact h0
    exact hcont.preimage_mem_nhds ((hO k).mem_nhds (by
      show h (a k) (G (a k) 0 (x, 0)) ∈ O k
      rw [h0]; exact hKO k x hx))
  -- generic coefficients
  set μ : Measure (Fin 6 → ℂ × ℂ) := Measure.addHaar
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hX1 : ContDiff ℝ 1 X := hXs.of_le (by simp)
  have hrimc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 4) 1
      (fun s : ℝ => h i (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), 0)) univ :=
    fun i s _ => by
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine ((hh i _ ⟨mem_ball_zero_iff.2 (by rw [Complex.norm_exp_ofReal_mul_I]; norm_num),
      mem_ball_self hr⟩).1.contMDiffAt.of_le (by simp)).comp s ?_
    exact (((Complex.contDiff_exp (𝕜 := ℝ)).comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)).mul contDiff_const)).prodMk
        contDiff_const).contMDiff.contMDiffAt
  have hpts : ∀ᵐ A ∂μ, ∀ p ∈ P, ∀ x : ℂ, X x ≠ 0 → push X A x ∈ N₀ → q (push X A x) ≠ p :=
    (ae_ball_iff hP.countable).2 fun p _ =>
      (ae_ne_of_finrank_lt (I := 𝓡∂ 4) (EC := EuclideanSpace ℝ (Fin 0)) hN₀ hqloc hdim hX1 μ
        isOpen_univ (c := fun _ => p) contMDiffOn_const (by simp)).mono
          fun A hA x hx hxN => hA x hx hxN 0 (mem_univ _)
  have hcurves : ∀ᵐ A ∂μ, ∀ i, ∀ x : ℂ, X x ≠ 0 → push X A x ∈ N₀ → ∀ s ∈ (univ : Set ℝ),
      q (push X A x) ≠ h i (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), 0) :=
    eventually_all.2 fun i =>
      ae_ne_of_finrank_lt (I := 𝓡∂ 4) hN₀ hqloc hdim hX1 μ isOpen_univ (hrimc i) (by simp)
  have hgiven : ∀ᵐ A ∂μ, (∀ t, ∀ x : ℂ, X x ≠ 0 → push X A x ∈ N₀ →
        ∀ s ∈ Θ t, q (push X A x) ≠ γ t s) ∧
      (∀ k, ∀ x : ℂ, X x ≠ 0 → push X A x ∈ N₀ → ∀ s ∈ Ω k, q (push X A x) = S k s →
        ∀ u w : ℂ, (show EuclideanSpace ℝ (Fin 4) from
            mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (fun z => q (push X A z)) x u) =
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (S k) s w → u = 0 ∧ w = 0) ∧
      ∀ k, ∀ x y : ℂ, x ≠ y → X x ≠ 0 → X y ≠ 0 → push X A x ∈ N₀ → push X A y ∈ N₀ →
        ∀ s ∈ Ω k, q (push X A x) = S k s → q (push X A y) ≠ S k s :=
    (eventually_all.2 fun t =>
      ae_ne_of_finrank_lt (I := 𝓡∂ 4) hN₀ hqloc hdim hX1 μ (hΘ t) (hγ t) (by simp)).and
    ((eventually_all.2 fun k => ae_transverse_surface (I := 𝓡∂ 4) hN₀ hqloc hdim hX1 μ (hΩ k)
      (hS k) Complex.finrank_real_complex).and
    (eventually_all.2 fun k => ae_not_double_on_surface (I := 𝓡∂ 4) hN₀ hqloc hdim hX1 μ (hΩ k)
      (hS k) Complex.finrank_real_complex.le))
  obtain ⟨A, ⟨hA1, hA2⟩, hAd, hAt, hAp, hAc, hAγ, hAS, hASd⟩ :=
    mem_closure_iff_nhds.1 ((Measure.dense_of_ae
      ((ae_transverse_double (I := 𝓡∂ 4) hN₀ hqloc hdim hX1 μ).and
        ((ae_not_triple (I := 𝓡∂ 4) hN₀ hqloc hdim hX1 μ).and
          (hpts.and (hcurves.and hgiven))))) 0) _ (hmem.and hkeep)
  -- the pushed family
  set h' : ι → ℂ × ℂ → M := fun i z => h i (G i A z) with hh'
  have hsame : ∀ i (z : ℂ × ℂ), χ i z.1 = 0 → h' i z = h i z := fun i z hz => by
    show h i (G i A z) = h i z
    simp only [hG]
    rw [discPush_of_eq_zero _ _ hz]
  have hGi : ∀ i, ContDiff ℝ ∞ (G i A) := fun i => (hGs i).comp (contDiff_const.prodMk contDiff_id)
  have hid : ∀ i (z : ℂ × ℂ), 1 - η < ‖z.1‖ → h' i =ᶠ[𝓝 z] h i := fun i z hz => by
    filter_upwards [continuous_fst.norm.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hz)]
      with w hw
    exact hsame i w (hrim i _ (le_of_lt hw))
  have hpt : ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (h' i) (x, 0) := fun i x hx => by
    refine IsLocalDiffeomorphAt.comp (f := G i A) (g := h i) _ _
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun w => (hGi i).contMDiff.contMDiffAt) ?_) (hh i _ (hA1 i x hx).1).1
    rw [mfderiv_eq_fderiv]
    exact ⟨(hA1 i x hx).2, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (G i A) (x, 0) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).1 (hA1 i x hx).2⟩
  have hsign : ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1,
      (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (h' i) (x, 0) := fun i x hx =>
    Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      ((convex_closedBall (0 : ℂ) 1).isPreconnected.prod isPreconnected_singleton)
      (fun z hz => by rw [show z = (z.1, 0) from Prod.ext rfl hz.2]; exact hpt i z.1 hz.1)
      (x₀ := ((1 : ℂ), (0 : ℂ))) ⟨by simp, rfl⟩
      ((hh i _ ⟨mem_ball_zero_iff.2 (by simp), mem_ball_self hr⟩).2.2.congr_of_eventuallyEq
        (hid i (1, 0) (by simp [hη])).symm) ⟨hx, rfl⟩
  have hev : ∀ z ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℂ), ∀ᶠ y in 𝓝 z, ∀ i,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (h' i) y ∧ h' i y ∈ (𝓡∂ 4).interior M ∧
        (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (h' i) y := by
    rintro ⟨x, v⟩ ⟨hx, rfl : v = 0⟩
    refine eventually_all.2 fun i => ?_
    obtain ⟨Φ, hxΦ, hΦ⟩ := hpt i x hx
    filter_upwards [Φ.open_source.mem_nhds hxΦ, (hGi i).continuous.continuousAt.preimage_mem_nhds
      ((isOpen_ball.prod isOpen_ball).mem_nhds (hA1 i x hx).1),
      (hsign i x hx).eventually ((hpt i x hx).contMDiffAt.of_le (by simp))] with y hy hy' hy''
    exact ⟨⟨Φ, hy, hΦ⟩, (hh i _ hy').2.1, hy''⟩
  obtain ⟨U', V', hU', hV', hsU, hsV, hUV⟩ := generalized_tube_lemma
    (isCompact_closedBall (0 : ℂ) 1) isCompact_singleton isOpen_interior
    (fun z hz => mem_interior_iff_mem_nhds.2 (hev z hz))
  obtain ⟨r₁, hr₁, hr₁V⟩ := Metric.isOpen_iff.1 hV' 0 (hsV rfl)
  have hall : ∀ i, ∀ z ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) (min r r₁),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (h' i) z ∧ h' i z ∈ (𝓡∂ 4).interior M ∧
        (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (h' i) z := fun i z hz => by
    by_cases h1 : ‖z.1‖ ≤ 1
    · have := interior_subset (hUV ⟨hsU (mem_closedBall_zero_iff.2 h1),
        hr₁V (ball_subset_ball (min_le_right _ _) hz.2)⟩)
      exact this i
    · have he := hid i z (by linarith [not_le.1 h1])
      obtain ⟨h1', h2', h3'⟩ := hh i z ⟨hz.1, ball_subset_ball (min_le_left _ _) hz.2⟩
      exact ⟨h1'.congr_of_eventuallyEq he, he.self_of_nhds ▸ h2',
        h3'.congr_of_eventuallyEq he.symm⟩
  have hdom : ∀ x : ℂ, ‖x‖ ≤ 1 → ((x, 0) : ℂ × ℂ) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) (min r r₁) :=
    fun x hx => ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self (lt_min hr hr₁)⟩
  -- the pushed discs read in the plane
  have hN : ∀ i (x : ℂ), ‖x‖ ≤ 1 → push X A (c i + x) ∈ N₀ ∧
      q (push X A (c i + x)) = h' i (x, 0) := fun i x hx => by
    have hg := (hA1 i x (mem_closedBall_zero_iff.2 hx)).1
    have hn : ‖(G i A (x, 0)).1‖ < 12 / 5 := by
      linarith [mem_ball_zero_iff.1 hg.1]
    rw [hpush i A x (by linarith)]
    refine ⟨mem_iUnion.2 ⟨i, ?_⟩, ?_⟩
    · simpa using hg
    · rw [hqi i _ (by simpa using hn)]
      simp [hh', hG]
  have hne : ∀ {i l : ι} {x y : ℂ}, ((i, x) : ι × ℂ) ≠ (l, y) → ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      c i + x ≠ c l + y := fun {i l x y} h' hx hy he => by
    by_cases hil : i = l
    · subst hil
      exact h' (Prod.ext rfl (add_left_cancel he))
    · exact hsep hil (by linarith) (by linarith) he
  have hXne : ∀ {i : ι} {x : ℂ}, ‖x‖ ≤ 1 → χ i x ≠ 0 → X (c i + x) ≠ 0 := fun {i x} hx h' => by
    rwa [hXi i x (by linarith)]
  have hcore : ∀ i (x : ℂ), ‖x‖ ≤ 1 → ∀ u : ℂ,
      (show EuclideanSpace ℝ (Fin 4) from
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (h' i) (x, 0) (u, 0)) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (fun z => q (push X A z)) (c i + x) u := fun i x hx u => by
    have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 4) (fun z => q (push X A z)) (c i + x) :=
      ((hqloc _ (hN i x hx).1).mdifferentiableAt (by simp)).comp _
        ((contDiff_push hX1 A).differentiable one_ne_zero _).mdifferentiableAt
    have hev' : (fun t : ℂ => h' i (t, 0)) =ᶠ[𝓝 x] fun t => q (push X A (c i + t)) := by
      have hn : ∀ᶠ t in 𝓝 x, ‖t‖ < 12 / 5 ∧ ‖(G i A (t, 0)).1‖ < 12 / 5 := by
        refine (continuous_norm.continuousAt.eventually_lt continuousAt_const (by linarith)).and
          ((((hGi i).continuous.comp (continuous_id.prodMk continuous_const)).fst.norm
            ).continuousAt.eventually_lt continuousAt_const ?_)
        show ‖(G i A (x, 0)).1‖ < 12 / 5
        exact (mem_ball_zero_iff.1 (hA1 i x (mem_closedBall_zero_iff.2 hx)).1.1).trans (by norm_num)
      filter_upwards [hn] with t ht
      rw [hpush i A t ht.1, hqi i _ (by simpa using ht.2)]
      simp [hh', hG]
    have e1 := mfderiv_comp x ((hpt i x (mem_closedBall_zero_iff.2 hx)).mdifferentiableAt (by simp))
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : ℂ)).differentiableAt.mdifferentiableAt
    have ht : HasFDerivAt (fun t : ℂ => c i + t) (ContinuousLinearMap.id ℝ ℂ) x :=
      (hasFDerivAt_id x).const_add (c i)
    have e2 := mfderiv_comp x hd1 ht.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : ℂ)).fderiv] at e1
    rw [mfderiv_eq_fderiv, ht.fderiv] at e2
    have e3 := hev'.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓡∂ 4)
    have e4 := congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => L u)
      ((e1.symm.trans e3).trans e2)
    exact e4
  have hcoinc : ∀ z ∈ Plumbing.coincidences h', χ z.1.1 z.1.2 = 0 → χ z.2.1 z.2.2 = 0 →
      z ∈ Plumbing.coincidences h := fun z hz h1 h2 =>
    ⟨hz.1, hz.2.1, hz.2.2.1, by
      rw [← hsame z.1.1 (z.1.2, 0) h1, ← hsame z.2.1 (z.2.2, 0) h2]; exact hz.2.2.2⟩
  have hderiv : ∀ i (x : ℂ), ‖x‖ ≤ 1 → χ i x = 0 → ∀ v,
      (show EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (h' i) (x, 0) v) =
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (h i) (x, 0) v := fun i x hx hx0 v => by
    have h0 : G i A (x, 0) = (x, 0) := discPush_of_eq_zero _ _ hx0
    have e1 := mfderiv_comp (x, 0) (g := h i) (f := G i A)
      ((hh i _ (by rw [h0]; exact ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self hr⟩)
        ).1.mdifferentiableAt (by simp))
      (((hGi i).differentiable (by simp)) _).mdifferentiableAt
    rw [mfderiv_eq_fderiv, show fderiv ℝ (G i A) (x, 0) = ContinuousLinearMap.id ℝ (ℂ × ℂ) from
      fderiv_discPush_of_eq_zero (hχ i) (hχ0 i) (c i) A hx0] at e1
    show mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (h i ∘ G i A) (x, 0) v = _
    rw [e1]
    show (show ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (h i) (G i A (x, 0))) v = _
    rw [h0]
    rfl
  have hmoved : ∀ z ∈ Plumbing.coincidences h', χ z.1.1 z.1.2 ≠ 0 → ∀ u w : ℂ,
      (show EuclideanSpace ℝ (Fin 4) from
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (h' z.1.1) (z.1.2, 0) (u, 0)) =
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (h' z.2.1) (z.2.2, 0) (w, 0) → u = 0 ∧ w = 0 := by
    intro z hz hmv u w he
    obtain ⟨hn1, he1⟩ := hN z.1.1 z.1.2 hz.2.1
    obtain ⟨hn2, he2⟩ := hN z.2.1 z.2.2 hz.2.2.1
    refine hAd _ _ (hne (by simpa using hz.1) hz.2.1 hz.2.2.1) (hXne hz.2.1 hmv) hn1 hn2
      (by rw [he1, he2]; exact hz.2.2.2) u w ?_
    exact (hcore _ _ hz.2.1 u).symm.trans (he.trans (hcore _ _ hz.2.2.1 w))
  refine ⟨h', min r r₁, ⟨lt_min hr hr₁, fun i z hz => (hall i z hz).1.contMDiffAt.contMDiffWithinAt,
    fun i z hz => ((hall i z hz).1.mfderivToContinuousLinearEquiv (by simp)).bijective,
    fun i z hz => (hall i z hz).2.1, fun z hz => ?_, fun z hz u w he => ?_,
    fun z hz B hB => ?_, fun z hz z' hz' he => ?_⟩, fun i x v hx => hsame i (x, v) hx, hA2,
    fun t i x hx hmv s hs => ?_, fun k i x hx hmv s hs he u w huw => ?_,
    fun k z hz hm1 hm2 s hs he => ?_⟩
  · -- in the open discs
    refine hz.2.1.lt_of_ne fun hn => ?_
    have h1 : χ z.1.1 z.1.2 = 0 := hrim _ _ (by linarith)
    by_cases h2 : χ z.2.1 z.2.2 = 0
    · exact absurd hn (hfix z (hcoinc z hz h1 h2) h1 h2).1.ne
    obtain ⟨hn2, he2⟩ := hN z.2.1 z.2.2 hz.2.2.1
    refine hAc z.1.1 _ (hXne hz.2.2.1 h2) hn2 (Complex.arg z.1.2 / (2 * Real.pi)) (mem_univ _) ?_
    rw [he2, ← hz.2.2.2, hsame z.1.1 (z.1.2, 0) h1]
    congr 2
    rw [show (2 * Real.pi * (Complex.arg z.1.2 / (2 * Real.pi)) : ℝ) = Complex.arg z.1.2 by
      field_simp]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z.1.2, hn, Complex.ofReal_one, one_mul]
  · -- transversality
    by_cases h1 : χ z.1.1 z.1.2 = 0
    · by_cases h2 : χ z.2.1 z.2.2 = 0
      · refine (hfix z (hcoinc z hz h1 h2) h1 h2).2.2 u w ?_
        exact (hderiv _ _ hz.2.1 h1 _).symm.trans (he.trans (hderiv _ _ hz.2.2.1 h2 _))
      · exact (hmoved (z.2, z.1) ⟨hz.1.symm, hz.2.2.1, hz.2.1, hz.2.2.2.symm⟩ h2 w u he.symm).symm
    · exact hmoved z hz h1 u w he
  · exact det_pos_of_preservesAt (ν := ν) (hall _ _ (hdom _ hz.2.1)).2.2
      (hall _ _ (hdom _ hz.2.2.1)).2.2 hz.2.2.2 hB
  · -- no triple points
    by_contra hne'
    have hz12 : h' z.1.1 (z.1.2, 0) = h' z'.2.1 (z'.2.2, 0) := by rw [he]; exact hz'.2.2.2
    have htriple : ∀ p₁ p₂ p₃ : ι × ℂ, p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → ‖p₁.2‖ ≤ 1 → ‖p₂.2‖ ≤ 1 →
        ‖p₃.2‖ ≤ 1 → χ p₁.1 p₁.2 ≠ 0 → χ p₂.1 p₂.2 ≠ 0 →
        h' p₁.1 (p₁.2, 0) = h' p₃.1 (p₃.2, 0) → h' p₂.1 (p₂.2, 0) ≠ h' p₃.1 (p₃.2, 0) :=
      fun p₁ p₂ p₃ h12 h13 h23 b1 b2 b3 m1 m2 e13 e23 => by
        obtain ⟨n1, q1⟩ := hN p₁.1 p₁.2 b1
        obtain ⟨n2, q2⟩ := hN p₂.1 p₂.2 b2
        obtain ⟨n3, q3⟩ := hN p₃.1 p₃.2 b3
        exact hAt _ _ _ (hne h12 b1 b2) (hne h13 b1 b3) (hne h23 b2 b3) (hXne b1 m1) (hXne b2 m2)
          n1 n2 n3 (by rw [q1, q3]; exact e13) (by rw [q2, q3]; exact e23)
    have hsingle : ∀ z₀ ∈ Plumbing.coincidences h', χ z₀.1.1 z₀.1.2 = 0 → χ z₀.2.1 z₀.2.2 = 0 →
        ∀ p : ι × ℂ, ‖p.2‖ ≤ 1 → χ p.1 p.2 ≠ 0 → h' p.1 (p.2, 0) ≠ h' z₀.1.1 (z₀.1.2, 0) :=
      fun z₀ hz₀ h1 h2 p hp hm e => by
        obtain ⟨n1, q1⟩ := hN p.1 p.2 hp
        refine hAp _ (hfix z₀ (hcoinc z₀ hz₀ h1 h2) h1 h2).2.1 _ (hXne hp hm) n1 ?_
        rw [q1, e, hsame z₀.1.1 (z₀.1.2, 0) h1]
    have hd13 : z.1 ≠ z'.2 := he ▸ hz'.1
    have h23 : h' z.2.1 (z.2.2, 0) = h' z'.2.1 (z'.2.2, 0) := hz.2.2.2.symm.trans hz12
    by_cases h1 : χ z.1.1 z.1.2 = 0 <;> by_cases h2 : χ z.2.1 z.2.2 = 0 <;>
      by_cases h3 : χ z'.2.1 z'.2.2 = 0
    · refine hne' (huniq z (hcoinc z hz h1 h2) z' (hcoinc z' hz' ?_ h3) he h1 h2 h3)
      rw [← he]; exact h1
    · exact hsingle z hz h1 h2 z'.2 hz'.2.2.1 h3 hz12.symm
    · exact hsingle (z.1, z'.2) ⟨hd13, hz.2.1, hz'.2.2.1, hz12⟩ h1 h3 z.2 hz.2.2.1 h2
        hz.2.2.2.symm
    · exact htriple z.2 z'.2 z.1 hne' hz.1.symm hd13.symm hz.2.2.1 hz'.2.2.1 hz.2.1 h2 h3
        hz.2.2.2.symm hz12.symm
    · exact hsingle (z.2, z'.2) ⟨hne', hz.2.2.1, hz'.2.2.1, h23⟩ h2 h3 z.1 hz.2.1 h1 hz.2.2.2
    · exact htriple z.1 z'.2 z.2 hd13 hz.1 (Ne.symm hne') hz.2.1 hz'.2.2.1 hz.2.2.1 h1 h3 hz.2.2.2
        h23.symm
    · exact htriple z.1 z.2 z'.2 hz.1 hd13 hne' hz.2.1 hz.2.2.1 hz'.2.2.1 h1 h2 hz12 h23
    · exact htriple z.1 z.2 z'.2 hz.1 hd13 hne' hz.2.1 hz.2.2.1 hz'.2.2.1 h1 h2 hz12 h23
  · -- given curves
    obtain ⟨hn, hq'⟩ := hN i x hx
    exact hq' ▸ hAγ t _ (hXne hx hmv) hn s hs
  · -- given surfaces
    obtain ⟨hn, hq'⟩ := hN i x hx
    exact hAS k _ (hXne hx hmv) hn s hs (hq'.trans he) u w ((hcore i x hx u).symm.trans huw)
  · obtain ⟨hn1, hq1⟩ := hN z.1.1 z.1.2 hz.2.1
    obtain ⟨hn2, hq2⟩ := hN z.2.1 z.2.2 hz.2.2.1
    exact hASd k _ _ (hne (by simpa using hz.1) hz.2.1 hz.2.2.1) (hXne hz.2.1 hm1)
      (hXne hz.2.2.1 hm2) hn1 hn2 s hs (hq1.trans he) (hq2.trans (hz.2.2.2.symm.trans he))

end DiscEmbedding
