/-
The ends of the Lagrangians of knots, as families of parametrised threefolds.
-/
import Canon.Lemmas.BareCurves.EndForm
import Canon.Lemmas.BareCurves.ScaledTorus
import Canon.Lemmas.EmbeddedContact.Flat.TubeDerivatives
import Canon.Lemmas.Manifold.AmbientFlow

/-!
# The ends of the Lagrangians of knots

Far out a deformation of Lagrangians of knots looks, at the scale of the distance, like a compact
family of cones. So there are parametrisations with uniform bounds.

## Main results

* `BareCurves.exists_forall_parametrization`: the parametrisations.
-/

open ConifoldTransition Filter Set SkeinCount Topology
open Supplements (IsTorusDeformation)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- Linear maps near an injective one have left inverses with a common bound. -/
theorem exists_eventually_leftInverse {α V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {l : Filter α} {A : α → V →L[ℝ] W} {A₁ : V →L[ℝ] W} (hA : Tendsto A l (𝓝 A₁))
    (hi : Function.Injective A₁) :
    ∃ B, ∀ᶠ i in l, ∃ P : W →L[ℝ] V, (∀ x, P (A i x) = x) ∧ ‖P‖ ≤ B := by
  obtain ⟨Q, hQ⟩ := Manifold.exists_leftInverse_clm A₁ hi
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have h1 : Tendsto (fun i => Q.comp (A i)) l (𝓝 (1 : V →L[ℝ] V)) := by
    have h2 := ((ContinuousLinearMap.compL ℝ V W V Q).continuous.tendsto A₁).comp hA
    exact (show Q.comp A₁ = 1 from ContinuousLinearMap.ext hQ) ▸ h2
  have h2 := (NormedRing.inverse_continuousAt (1 : (V →L[ℝ] V)ˣ)).tendsto.comp h1
  rw [Ring.inverse_unit] at h2
  refine ⟨(‖((1 : (V →L[ℝ] V)ˣ)⁻¹ : (V →L[ℝ] V)ˣ).val‖ + 1) * ‖Q‖, ?_⟩
  filter_upwards [h1.eventually (Units.nhds (1 : (V →L[ℝ] V)ˣ)),
    h2.norm.eventually_le_const (lt_add_one _)] with i h3 h4
  refine ⟨(Ring.inverse (Q.comp (A i))).comp Q, fun x => ?_,
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact h4)⟩
  exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ h3) x

/-- The matrices of the torus near a point, at the scale of the distance. -/
def scaledMatrix (F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (p : ℝ × ℂ)
    (y : ℝ × ℝ × ℝ) : Fin 2 → Fin 2 → ℂ :=
  (conifoldMap (scaledTorus F p y)).2

/-- They are multiples of the matrices of the torus. -/
theorem smul_scaledMatrix {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (p : ℝ × ℂ) (y : ℝ × ℝ × ℝ) : Real.exp (Real.log ‖p.2‖ / 2) • scaledMatrix F p y =
      (conifoldMap (F (p.1 + y.1, p.2 * Complex.exp (y.2.2 + y.2.1 * Complex.I)))).2 := by
  rw [scaledMatrix, scaledTorus, conifoldMap_liouvilleFlow, conifoldFlow, smul_smul,
    ← Real.exp_add]
  ring_nf
  simp

/-- `B` bounds the matrices near the point `p`, their first two derivatives at `y`, and a left
inverse of the first derivative at `p`. -/
def IsMatrixBound (F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (p : ℝ × ℂ)
    (y : ℝ × ℝ × ℝ) (B : ℝ) : Prop :=
  ‖scaledMatrix F p 0‖ ≤ B ∧ ‖scaledMatrix F p 0‖⁻¹ ≤ B ∧ ‖fderiv ℝ (scaledMatrix F p) y‖ ≤ B ∧
    ‖fderiv ℝ (fderiv ℝ (scaledMatrix F p)) y‖ ≤ B ∧
    ∃ P : (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ × ℝ × ℝ,
      (∀ x, P (fderiv ℝ (scaledMatrix F p) 0 x) = x) ∧ ‖P‖ ≤ B

/-- Larger numbers are bounds, too. -/
theorem IsMatrixBound.mono {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    {p : ℝ × ℂ} {y : ℝ × ℝ × ℝ} {B B' : ℝ} (h : IsMatrixBound F p y B) (hB : B ≤ B') :
    IsMatrixBound F p y B' := by
  obtain ⟨h1, h2, h3, h4, P, h5, h6⟩ := h
  exact ⟨h1.trans hB, h2.trans hB, h3.trans hB, h4.trans hB, P, h5, h6.trans hB⟩

variable {F : ℝ → ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
  {η : ℝ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 4)} {δ : ℝ} {C : ℕ → ℝ} {α : Type*} {l : Filter α}
  {s θ : α → ℝ} {v : α → ℂ} {y : α → ℝ × ℝ × ℝ} {s₁ θ₁ : ℝ} {u : ℂ} {y₁ : ℝ × ℝ × ℝ}

/-- Smoothness of the matrix. -/
theorem contDiffAt_conifoldMap_snd {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere ∧ a.2 ≠ 0) : ContDiffAt ℝ ∞ (fun a => (conifoldMap a).2) a :=
  (contDiffAt_conifoldMap ha.1 ha.2).snd

/-- The matrix is not zero. -/
theorem conifoldMap_snd_ne_zero {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere ∧ a.2 ≠ 0) : (conifoldMap a).2 ≠ 0 := by
  intro h
  have h1 := sum_normSq_conifoldMap ha.1 ha.2
  simp [h, ha.2] at h1

/-- The points of the torus are covectors that are not zero. -/
theorem scaledTorus_mem {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hF : ∀ x, F x ∈ cotangentSphere ∧ (F x).2 ≠ 0) (p : ℝ × ℂ) (y : ℝ × ℝ × ℝ) :
    scaledTorus F p y ∈ cotangentSphere ∧ (scaledTorus F p y).2 ≠ 0 := by
  obtain ⟨h1, h2⟩ := hF (p.1 + y.1, p.2 * Complex.exp (y.2.2 + y.2.1 * Complex.I))
  refine ⟨⟨h1.1, ?_⟩, smul_ne_zero (Real.exp_pos _).ne' h2⟩
  have h3 := h1.2
  simp [scaledTorus, liouvilleFlow, inner_smul_right, h3]

set_option maxSynthPendingDepth 3 in
/-- **The bounds** along a sequence of points with a limit. -/
theorem exists_eventually_isMatrixBound
    (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => F q.1 q.2.1 q.2.2)
    (h : ∀ s, IsTorusDeformation (η s) (γ s) δ C (F s)) (hs : Tendsto s l (𝓝 s₁))
    (hθ : Tendsto θ l (𝓝 θ₁)) (hv : Tendsto (fun i => ‖v i‖) l atTop)
    (hu : Tendsto (fun i => (‖v i‖⁻¹ : ℝ) • v i) l (𝓝 u)) (hu0 : u ≠ 0) (hy : Tendsto y l (𝓝 y₁))
    (hy1 : ∀ᶠ i in l, ‖y i‖ ≤ 1) :
    ∃ B, ∀ᶠ i in l, IsMatrixBound (F (s i) 1) (θ i, v i) (y i) B := by
  let g (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) := (conifoldMap a).2
  let a (i : α) := scaledTorus (F (s i) 1) (θ i, v i)
  let b := coneTorus (F s₁ 0) (θ₁, u, 0)
  have hb (y : ℝ × ℝ × ℝ) : b y ∈ cotangentSphere ∧ (b y).2 ≠ 0 := coneTorus_mem (h s₁) θ₁ hu0 y
  have ha (i : α) (y : ℝ × ℝ × ℝ) : a i y ∈ cotangentSphere ∧ (a i y).2 ≠ 0 :=
    scaledTorus_mem ((h (s i)).mem_cotangentSphere 1 (by simp)) _ y
  have hac (i : α) : ContDiff ℝ ∞ (a i) :=
    contDiff_scaledTorus ((h (s i)).isProperSolidTorus 1 (by simp)).1 _
  have hbc : ContDiff ℝ ∞ b := (contDiff_coneTorus hF).comp
    ((contDiff_const (c := (s₁, θ₁, u, (0 : ℝ)))).prodMk contDiff_id)
  have hg {a} (ha : a ∈ cotangentSphere ∧ a.2 ≠ 0) : ContDiffAt ℝ ∞ g a :=
    contDiffAt_conifoldMap_snd ha
  obtain ⟨t0, t0', -⟩ := tendsto_scaledTorus hF h hs hθ hv hu (tendsto_const_nhds (x := 0))
    (by simp)
  obtain ⟨t1, t1', t1''⟩ := tendsto_scaledTorus hF h hs hθ hv hu hy hy1
  have h1 := ((hg (hb 0)).continuousAt.tendsto.comp t0).norm
  have h2 := h1.inv₀ (norm_ne_zero_iff.2 (conifoldMap_snd_ne_zero (hb 0)))
  have hg1 {a} (ha : a ∈ cotangentSphere ∧ a.2 ≠ 0) : ContDiffAt ℝ ∞ (fderiv ℝ g) a :=
    (hg ha).fderiv_right (by simp)
  have hg2 {a} (ha : a ∈ cotangentSphere ∧ a.2 ≠ 0) : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ g)) a :=
    (hg1 ha).fderiv_right (by simp)
  have h3 := ((hg1 (hb y₁)).continuousAt.tendsto.comp t1).norm
  have h4 := ((hg2 (hb y₁)).continuousAt.tendsto.comp t1).norm
  have hd (i : α) (y : ℝ × ℝ × ℝ) : fderiv ℝ (scaledMatrix (F (s i) 1) (θ i, v i)) y =
      (fderiv ℝ g (a i y)).comp (fderiv ℝ (a i) y) :=
    fderiv_comp y ((hg (ha i y)).differentiableAt (by simp)) ((hac i).differentiable (by simp) y)
  have h5 : Tendsto (fun i => fderiv ℝ (scaledMatrix (F (s i) 1) (θ i, v i)) 0) l
      (𝓝 ((fderiv ℝ g (b 0)).comp (fderiv ℝ b 0))) := by
    simp only [hd]
    exact (isBoundedBilinearMap_comp.continuous.tendsto (fderiv ℝ g (b 0), fderiv ℝ b 0)).comp
      (((hg1 (hb 0)).continuousAt.tendsto.comp t0).prodMk_nhds t0')
  have h6 : Function.Injective ((fderiv ℝ g (b 0)).comp (fderiv ℝ b 0)) := by
    have h7 := (contDiffAt_conifoldInverse_mk
      (conifoldMap_snd_ne_zero (hb 0))).differentiableAt (by simp) |>.hasFDerivAt.comp 0
        (((hg (hb 0)).differentiableAt (by simp)).hasFDerivAt.comp 0
          (hbc.differentiable (by simp) 0).hasFDerivAt)
    have h8 : fderiv ℝ b 0 = _ := (h7.congr_of_eventuallyEq (Eventually.of_forall fun y =>
      (conifoldInverse_conifoldMap (hb y).1 (hb y).2).symm)).fderiv
    refine Function.Injective.of_comp (f := fderiv ℝ (fun W => conifoldInverse (0, W)) (g (b 0))) ?_
    have h9 := injective_fderiv_coneTorus (h s₁) θ₁ hu0
    change Function.Injective (fderiv ℝ b 0) at h9
    rw [h8] at h9
    exact h9
  obtain ⟨B, hB⟩ := exists_eventually_leftInverse h5 h6
  have h7 (i : α) : ‖fderiv ℝ (scaledMatrix (F (s i) 1) (θ i, v i)) (y i)‖ ≤
      ‖fderiv ℝ g (a i (y i))‖ * ‖fderiv ℝ (a i) (y i)‖ :=
    (congrArg norm (hd i (y i))).trans_le (ContinuousLinearMap.opNorm_comp_le _ _)
  have h8 (i : α) := EmbeddedContact.Flat.norm_fderiv_fderiv_comp_le
    (contDiffAt_infty.1 (hg (ha i (y i))) 2) (contDiffAt_infty.1 (hac i).contDiffAt 2)
  obtain ⟨B₁, e1⟩ := h1.isBoundedUnder_le.eventually_le
  obtain ⟨B₂, e2⟩ := h2.isBoundedUnder_le.eventually_le
  obtain ⟨B₃, e3⟩ := (h3.mul t1'.norm).isBoundedUnder_le.eventually_le
  obtain ⟨B₄, e4⟩ := ((h4.mul (t1'.norm.pow 2)).add
    (h3.mul t1''.norm)).isBoundedUnder_le.eventually_le
  refine ⟨max B (max B₁ (max B₂ (max B₃ B₄))), ?_⟩
  filter_upwards [hB, e1, e2, e3, e4] with i ⟨P, hP, hP'⟩ e1 e2 e3 e4
  refine ⟨e1.trans ?_, e2.trans ?_, (h7 i).trans (e3.trans ?_), (h8 i).trans (e4.trans ?_), P, hP,
    hP'.trans (le_max_left _ _)⟩ <;> simp

/-- Points far out have, in the sense of an ultrafilter, a limit at infinity. -/
theorem exists_tendsto_hyperfilter {s₀ s₁ : ℝ} {s : ℕ → ℝ} {p : ℕ → ℝ × ℂ}
    (hs : ∀ n, s n ∈ Icc s₀ s₁) (hp : ∀ n, (p n).1 ∈ Icc 0 (2 * Real.pi))
    (hv : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (p n).2 ≠ 0) :
    ∃ s' θ' u, ‖u‖ = 1 ∧ Tendsto s (hyperfilter ℕ) (𝓝 s') ∧
      Tendsto (fun n => (p n).1) (hyperfilter ℕ) (𝓝 θ') ∧
      Tendsto (fun n => (‖(p n).2‖⁻¹ : ℝ) • (p n).2) (hyperfilter ℕ) (𝓝 u) := by
  obtain ⟨s', -, h1⟩ := isCompact_Icc.ultrafilter_le_nhds ((hyperfilter ℕ).map s)
    (tendsto_principal.2 (Eventually.of_forall hs))
  obtain ⟨θ', -, h2⟩ := isCompact_Icc.ultrafilter_le_nhds ((hyperfilter ℕ).map fun n => (p n).1)
    (tendsto_principal.2 (Eventually.of_forall hp))
  obtain ⟨u, hu, h3⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun n => (‖(p n).2‖⁻¹ : ℝ) • (p n).2) (tendsto_principal.2 (by
      filter_upwards [hv] with n hn
      simp [hn]))
  exact ⟨s', θ', u, mem_sphere_zero_iff_norm.1 hu, h1, h2, h3⟩

/-- **Uniform bounds** far out. -/
theorem exists_forall_isMatrixBound (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => F q.1 q.2.1 q.2.2)
    (h : ∀ s, IsTorusDeformation (η s) (γ s) δ C (F s)) (s₀ s₁ : ℝ) :
    ∃ B R, ∀ s ∈ Icc s₀ s₁, ∀ p : ℝ × ℂ, p.1 ∈ Icc 0 (2 * Real.pi) → R ≤ ‖p.2‖ → ∀ y, ‖y‖ ≤ 1 →
      IsMatrixBound (F s 1) p y B := by
  by_contra hc
  have h1 (n : ℕ) : ∃ (s : ℝ) (p : ℝ × ℂ) (y : ℝ × ℝ × ℝ), s ∈ Icc s₀ s₁ ∧
      p.1 ∈ Icc 0 (2 * Real.pi) ∧ n ≤ ‖p.2‖ ∧ ‖y‖ ≤ 1 ∧ ¬ IsMatrixBound (F s 1) p y n := by
    by_contra h'
    exact hc ⟨n, n, fun s hs p hp hR y hy => by_contra fun h'' =>
      h' ⟨s, p, y, hs, hp, hR, hy, h''⟩⟩
  choose s p y hs hp hv hy hn using h1
  have hU : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hv' : Tendsto (fun n => ‖(p n).2‖) (hyperfilter ℕ) atTop :=
    (tendsto_atTop_mono hv tendsto_natCast_atTop_atTop).mono_left hU
  obtain ⟨s', θ', u, hu, h1, h2, h3⟩ := exists_tendsto_hyperfilter hs hp
    ((hv'.eventually_gt_atTop 0).mono fun n => norm_pos_iff.1)
  obtain ⟨y', -, h4⟩ := (isCompact_closedBall (0 : ℝ × ℝ × ℝ) 1).ultrafilter_le_nhds
    ((hyperfilter ℕ).map y) (tendsto_principal.2 (Eventually.of_forall fun n =>
      mem_closedBall_zero_iff.2 (hy n)))
  obtain ⟨B, hB⟩ := exists_eventually_isMatrixBound hF h h1 h2 hv' h3
    (ne_zero_of_norm_ne_zero (hu.trans_ne one_ne_zero)) h4 (Eventually.of_forall hy)
  obtain ⟨n, h5, h6⟩ := (hB.and (hU (tendsto_natCast_atTop_atTop.eventually_ge_atTop B))).exists
  exact hn n (h5.mono h6)

/-- The part over a bounded set is bounded. -/
theorem exists_forall_norm_conifoldMap_le
    (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => F q.1 q.2.1 q.2.2)
    (h : ∀ s, IsTorusDeformation (η s) (γ s) δ C (F s)) (s₀ s₁ R : ℝ) :
    ∃ K, ∀ s ∈ Icc s₀ s₁, ∀ p : ℝ × ℂ, p.1 ∈ Icc 0 (2 * Real.pi) → ‖p.2‖ ≤ R →
      ‖(conifoldMap (F s 1 p)).2‖ ≤ K := by
  have h1 : Continuous fun q : ℝ × ℝ × ℂ => F q.1 1 q.2 :=
    hF.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_closedBall (0 : ℂ) R))).exists_bound_of_continuousOn
      (s := Icc s₀ s₁ ×ˢ Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) R)
      (f := fun q : ℝ × ℝ × ℂ => (conifoldMap (F q.1 1 q.2)).2) fun q _ =>
        (ContinuousAt.comp (f := fun q : ℝ × ℝ × ℂ => F q.1 1 q.2) (contDiffAt_conifoldMap_snd
          ((h q.1).mem_cotangentSphere 1 (by simp) q.2)).continuousAt
            h1.continuousAt).continuousWithinAt
  exact ⟨K, fun s hs p hp hR => hK (s, p) ⟨hs, hp, mem_closedBall_zero_iff.2 hR⟩⟩

/-- Points whose matrices are close at the scale of the distance have the same limit. -/
theorem tendsto_liouvilleFlow_of_norm_sub_le {p p' : α → ℝ × ℂ}
    (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => F q.1 q.2.1 q.2.2)
    (h : ∀ s, IsTorusDeformation (η s) (γ s) δ C (F s)) (hs : Tendsto s l (𝓝 s₁))
    (hθ : Tendsto (fun i => (p i).1) l (𝓝 θ₁)) (hv : Tendsto (fun i => ‖(p i).2‖) l atTop)
    (hu : Tendsto (fun i => (‖(p i).2‖⁻¹ : ℝ) • (p i).2) l (𝓝 u)) (hu0 : u ≠ 0) {ε : α → ℝ}
    (hε : Tendsto ε l (𝓝 0)) (hp : ∀ i, ‖(conifoldMap (F (s i) 1 (p' i))).2 -
      (conifoldMap (F (s i) 1 (p i))).2‖ ≤ ε i * ‖(conifoldMap (F (s i) 1 (p i))).2‖) :
    Tendsto (fun i => liouvilleFlow (-Real.log ‖(p i).2‖) (F (s i) 1 (p' i))) l
        (𝓝 (coneTorus (F s₁ 0) (θ₁, u, 0) 0)) ∧
      Tendsto (fun i => ‖(conifoldMap (F (s i) 1 (p' i))).2‖) l atTop := by
  obtain ⟨t0, -, -⟩ := tendsto_scaledTorus hF h hs hθ hv hu (tendsto_const_nhds (x := 0)) (by simp)
  have hb := coneTorus_mem (h s₁) θ₁ hu0 0
  have h0 := conifoldMap_snd_ne_zero hb
  let M (i : α) (q : ℝ × ℂ) := Real.exp (-Real.log ‖(p i).2‖ / 2) • (conifoldMap (F (s i) 1 q)).2
  have h1 (i : α) (q : ℝ × ℂ) :
      (conifoldMap (liouvilleFlow (-Real.log ‖(p i).2‖) (F (s i) 1 q))).2 = M i q := by
    rw [conifoldMap_liouvilleFlow]
    rfl
  have h2 (i : α) (q : ℝ × ℂ) : conifoldInverse (0, M i q) =
      liouvilleFlow (-Real.log ‖(p i).2‖) (F (s i) 1 q) := by
    obtain ⟨h2, h3⟩ := (h (s i)).mem_cotangentSphere 1 (by simp) q
    rw [conifoldInverse_smul]
    exact congrArg _ (conifoldInverse_conifoldMap h2 h3)
  have h3 : Tendsto (fun i => M i (p i)) l
      (𝓝 (conifoldMap (coneTorus (F s₁ 0) (θ₁, u, 0) 0)).2) := by
    refine ((contDiffAt_conifoldMap_snd hb).continuousAt.tendsto.comp t0).congr fun i => ?_
    simp only [← h1, Function.comp_apply, scaledTorus]
    simp
  have h4 : Tendsto (fun i => M i (p' i) - M i (p i)) l (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) ((hε.mul h3.norm).trans_eq (by simp))
    rw [← smul_sub, norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hp i) (norm_nonneg _)
  have h5 : Tendsto (fun i => M i (p' i)) l
      (𝓝 (conifoldMap (coneTorus (F s₁ 0) (θ₁, u, 0) 0)).2) := by
    simpa using h4.add h3
  constructor
  · have h6 := (contDiffAt_conifoldInverse_mk h0).continuousAt.tendsto.comp h5
    rw [show conifoldInverse (0, (conifoldMap (coneTorus (F s₁ 0) (θ₁, u, 0) 0)).2) = _ from
      conifoldInverse_conifoldMap hb.1 hb.2] at h6
    exact h6.congr fun i => h2 i (p' i)
  · have h6 : Tendsto (fun i => Real.exp (Real.log ‖(p i).2‖ / 2)) l atTop :=
      Real.tendsto_exp_atTop.comp ((Real.tendsto_log_atTop.comp hv).atTop_div_const two_pos)
    refine (h6.atTop_mul_pos (norm_pos_iff.2 h0) h5.norm).congr fun i => ?_
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, ← mul_assoc, ← Real.exp_add]
    ring_nf
    simp

/-- **Near points far out** have close parameters. -/
theorem exists_forall_eq_conifoldMap (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => F q.1 q.2.1 q.2.2)
    (h : ∀ s, IsTorusDeformation (η s) (γ s) δ C (F s)) (s₀ s₁ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ c > 0, ∃ R, ∀ s ∈ Icc s₀ s₁, ∀ p p' : ℝ × ℂ, p.1 ∈ Icc 0 (2 * Real.pi) →
      p'.1 ∈ Icc 0 (2 * Real.pi) → R ≤ ‖p.2‖ → ‖(conifoldMap (F s 1 p')).2 -
        (conifoldMap (F s 1 p)).2‖ < c * ‖(conifoldMap (F s 1 p)).2‖ →
      ∃ y : ℝ × ℝ × ℝ, ‖y‖ < r ∧
        F s 1 p' = F s 1 (p.1 + y.1, p.2 * Complex.exp (y.2.2 + y.2.1 * Complex.I)) := by
  by_contra hc
  have h1 (n : ℕ) : ∃ (s : ℝ) (p p' : ℝ × ℂ), s ∈ Icc s₀ s₁ ∧ p.1 ∈ Icc 0 (2 * Real.pi) ∧
      p'.1 ∈ Icc 0 (2 * Real.pi) ∧ n ≤ ‖p.2‖ ∧ ‖(conifoldMap (F s 1 p')).2 -
        (conifoldMap (F s 1 p)).2‖ < 1 / ((n : ℝ) + 1) * ‖(conifoldMap (F s 1 p)).2‖ ∧
      ¬ ∃ y : ℝ × ℝ × ℝ, ‖y‖ < r ∧
        F s 1 p' = F s 1 (p.1 + y.1, p.2 * Complex.exp (y.2.2 + y.2.1 * Complex.I)) := by
    by_contra h'
    exact hc ⟨1 / ((n : ℝ) + 1), by positivity, n, fun s hs p p' hp hp' hR hn =>
      by_contra fun h'' => h' ⟨s, p, p', hs, hp, hp', hR, hn, h''⟩⟩
  choose s p p' hs hp hp' hv hd hn using h1
  have hU : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hv1 : Tendsto (fun n => ‖(p n).2‖) (hyperfilter ℕ) atTop :=
    (tendsto_atTop_mono hv tendsto_natCast_atTop_atTop).mono_left hU
  have hv0 := hv1.eventually_gt_atTop 0
  obtain ⟨s', θ, u, hu, h1, h2, h3⟩ := exists_tendsto_hyperfilter hs hp
    (hv0.mono fun n => norm_pos_iff.1)
  obtain ⟨h4, h5⟩ := tendsto_liouvilleFlow_of_norm_sub_le hF h h1 h2 hv1 h3
    (ne_zero_of_norm_ne_zero (hu.trans_ne one_ne_zero))
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU) fun n => (hd n).le
  have hv2 : Tendsto (fun n => ‖(p' n).2‖) (hyperfilter ℕ) atTop := by
    refine tendsto_atTop.2 fun R => ?_
    obtain ⟨K, hK⟩ := exists_forall_norm_conifoldMap_le hF h s₀ s₁ R
    filter_upwards [h5.eventually_gt_atTop K] with n hn
    exact (lt_of_not_ge fun h => hn.not_ge (hK _ (hs n) _ (hp' n) h)).le
  have hv0' := hv2.eventually_gt_atTop 0
  obtain ⟨s'', θ', u', hu', h6, h7, h8⟩ := exists_tendsto_hyperfilter hs hp'
    (hv0'.mono fun n => norm_pos_iff.1)
  obtain rfl := tendsto_nhds_unique h1 h6
  obtain ⟨h9, -, -⟩ := tendsto_scaledTorus hF h h1 h7 hv2 h8 (tendsto_const_nhds (x := 0)) (by simp)
  have h9' : Tendsto (fun n => liouvilleFlow (-Real.log ‖(p' n).2‖) (F (s n) 1 (p' n)))
      (hyperfilter ℕ) (𝓝 (coneTorus (F s' 0) (θ', u', 0) 0)) :=
    h9.congr fun n => by simp [scaledTorus]
  have hl {v : ℂ} (hv : 0 < ‖v‖) : Real.exp (-Real.log ‖v‖) = ‖v‖⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hv]
  have hA := (norm_coneTorus_snd (h s') θ (u := u)).trans hu
  have hA' := (norm_coneTorus_snd (h s') θ' (u := u')).trans hu'
  have hρ : Tendsto (fun n => ‖(p' n).2‖ / ‖(p n).2‖) (hyperfilter ℕ) (𝓝 1) := by
    have h10 := h4.snd_nhds.norm.div h9'.snd_nhds.norm (hA'.trans_ne one_ne_zero)
    rw [hA, hA', div_one] at h10
    refine h10.congr' ?_
    filter_upwards [hv0, hv0'] with n hn hn'
    have h11 := norm_pos_iff.2 ((h (s n)).mem_cotangentSphere 1 (by simp) (p' n)).2
    simp only [Pi.div_apply, liouvilleFlow, hl hn, hl hn', norm_smul, norm_inv, norm_norm]
    field_simp
  have h10 : coneTorus (F s' 0) (θ', u', 0) 0 = coneTorus (F s' 0) (θ, u, 0) 0 := by
    refine Prod.ext (tendsto_nhds_unique h9'.fst_nhds h4.fst_nhds) ?_
    have h11 := hρ.smul h9'.snd_nhds
    rw [one_smul] at h11
    refine tendsto_nhds_unique (h11.congr' ?_) h4.snd_nhds
    filter_upwards [hv0, hv0'] with n hn hn'
    simp only [liouvilleFlow, hl hn, hl hn', smul_smul]
    congr 1
    field_simp
  obtain ⟨rfl, k, hk⟩ := coneTorus_eq (h s') θ h10
  have h11 : Tendsto (fun n => (p' n).2 / (p n).2) (hyperfilter ℕ) (𝓝 1) := by
    have hu0 : u' ≠ 0 := ne_zero_of_norm_ne_zero (hu.trans_ne one_ne_zero)
    have h12 := hρ.smul (h8.div h3 hu0)
    rw [div_self hu0, one_smul] at h12
    refine h12.congr' ?_
    filter_upwards [hv0, hv0'] with n hn hn'
    have h14 := norm_pos_iff.1 hn
    have h15 := Complex.ofReal_ne_zero.2 hn.ne'
    have h16 := Complex.ofReal_ne_zero.2 hn'.ne'
    simp only [Complex.real_smul, Pi.div_apply]
    push_cast
    field_simp
  have h12 := (continuousAt_clog (x := 1) (by simp)).tendsto.comp h11
  rw [Complex.log_one] at h12
  let y (n : ℕ) : ℝ × ℝ × ℝ := ((p' n).1 - (p n).1 - k * (2 * Real.pi),
    (Complex.log ((p' n).2 / (p n).2)).im, (Complex.log ((p' n).2 / (p n).2)).re)
  have h13 : Tendsto y (hyperfilter ℕ) (𝓝 0) := by
    have h14 := (h7.sub h2).sub_const (k * (2 * Real.pi))
    rw [hk, sub_self] at h14
    exact h14.prodMk_nhds (((Complex.continuous_im.tendsto 0).comp h12).prodMk_nhds
      ((Complex.continuous_re.tendsto 0).comp h12))
  obtain ⟨n, h14, h15, h16⟩ := ((h13.norm.eventually_lt_const (by simpa using hr)).and
    (hv0.and hv0')).exists
  refine hn n ⟨y n, h14, ?_⟩
  have h17 : (p n).2 * Complex.exp ((y n).2.2 + (y n).2.1 * Complex.I) = (p' n).2 := by
    rw [Complex.re_add_im, Complex.exp_log (div_ne_zero (norm_pos_iff.1 h16) (norm_pos_iff.1 h15)),
      mul_div_cancel₀ _ (norm_pos_iff.1 h15)]
  have h18 : Function.Periodic (fun t => F (s n) 1 (t, (p' n).2)) (2 * Real.pi) :=
    fun t => ((h (s n)).isProperSolidTorus 1 (by simp)).2.1 t _
  rw [h17]
  refine ((h18.int_mul k).sub_eq (p' n).1).symm.trans (congrArg (F (s n) 1) (Prod.ext ?_ rfl))
  simp only [y]
  ring

/-- Coordinates of the Euclidean space. -/
private theorem exists_coordinates : ∃ (ι : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ)
    (κ : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)),
    (∀ y, κ (ι y) = y) ∧ (∀ y, ι (κ y) = y) ∧ ∀ y, ‖ι y‖ ≤ ‖y‖ := by
  let ι : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
    (EuclideanSpace.proj 0).prod ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))
  have hi : Function.Injective ι := fun y y' h => by
    obtain ⟨h0, h1⟩ := Prod.mk_inj.1 h
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 h1
    ext k
    fin_cases k
    exacts [h0, h1, h2]
  obtain ⟨κ, hκ⟩ := Manifold.exists_leftInverse_clm ι hi
  refine ⟨ι, κ, hκ, fun y => ?_, fun y => max_le (PiLp.norm_apply_le y 0)
    (max_le (PiLp.norm_apply_le y 1) (PiLp.norm_apply_le y 2))⟩
  have h1 : ι !₂[y.1, y.2.1, y.2.2] = y := rfl
  rw [← h1, hκ]

/-- The matrices are smooth. -/
theorem contDiff_scaledMatrix {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hF : ContDiff ℝ ∞ F) (hF' : ∀ x, F x ∈ cotangentSphere ∧ (F x).2 ≠ 0) (p : ℝ × ℂ) :
    ContDiff ℝ ∞ (scaledMatrix F p) :=
  contDiff_iff_contDiffAt.2 fun y => ContDiffAt.comp (g := fun a => (conifoldMap a).2) y
    (contDiffAt_conifoldMap_snd (scaledTorus_mem hF' p y)) (contDiff_scaledTorus hF p).contDiffAt

set_option maxSynthPendingDepth 3 in
/-- The parametrisation near a point. -/
theorem exists_parametrization {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hF : ContDiff ℝ ∞ F) (hF' : ∀ x, F x ∈ cotangentSphere ∧ (F x).2 ≠ 0) {p : ℝ × ℂ} {B : ℝ}
    (hB : ∀ y, ‖y‖ ≤ 1 → IsMatrixBound F p y B) {ι : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ}
    {κ : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hκ : ∀ y, κ (ι y) = y)
    (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) :
    ∃ (G : EuclideanSpace ℝ (Fin 3) → Fin 2 → Fin 2 → ℂ)
      (P : (Fin 2 → Fin 2 → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)), ContDiff ℝ ∞ G ∧
      (∀ y ∈ Metric.ball 0 1, ‖fderiv ℝ G y‖ ≤ B * B ∧ ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ B * B) ∧
      (∀ v, P (fderiv ℝ G 0 v) = v) ∧ ‖P‖ ≤ B * (‖κ‖ * B) ∧
      ∀ y, ‖(conifoldMap (F p)).2‖ • G y = (conifoldMap (F (p.1 + (ι y).1,
        p.2 * Complex.exp ((ι y).2.2 + (ι y).2.1 * Complex.I)))).2 := by
  let m := scaledMatrix F p
  have hm : ContDiff ℝ ∞ m := contDiff_scaledMatrix hF hF' p
  obtain ⟨h1, h2, -, -, P, h3, h4⟩ := hB 0 (by simp)
  have hm0 : ‖m 0‖ ≠ 0 := norm_ne_zero_iff.2 (conifoldMap_snd_ne_zero (scaledTorus_mem hF' p 0))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans h1
  have h5 (y) : HasFDerivAt (fun y => ‖m 0‖⁻¹ • m (ι y)) (‖m 0‖⁻¹ • (fderiv ℝ m (ι y)).comp ι) y :=
    HasFDerivAt.fun_const_smul (f := fun y => m (ι y))
      ((hm.differentiable (by simp) (ι y)).hasFDerivAt.comp y ι.hasFDerivAt) _
  have h6 : ‖ι‖ ≤ 1 := ι.opNorm_le_bound zero_le_one fun y => (hι y).trans_eq (one_mul _).symm
  refine ⟨fun y => ‖m 0‖⁻¹ • m (ι y), ‖m 0‖ • κ.comp P, (hm.comp ι.contDiff).const_smul _,
    fun y hy => ?_, fun v => ?_, ?_, fun y => ?_⟩
  · obtain ⟨-, -, h7, h8, -⟩ := hB (ι y) ((hι y).trans (mem_ball_zero_iff.1 hy).le)
    constructor
    · rw [(h5 y).fderiv, norm_smul, norm_inv, norm_norm]
      refine mul_le_mul h2 ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (norm_nonneg _) hB0
      exact (mul_le_of_le_one_right (norm_nonneg _) h6).trans h7
    · have h9 : fderiv ℝ (fun z => ‖m 0‖⁻¹ • m z) = fun z => ‖m 0‖⁻¹ • fderiv ℝ m z :=
        funext fun z => fderiv_fun_const_smul (hm.differentiable (by simp) z) _
      have h10 : fderiv ℝ (fun z => ‖m 0‖⁻¹ • fderiv ℝ m z) (ι y) =
          ‖m 0‖⁻¹ • fderiv ℝ (fderiv ℝ m) (ι y) := fderiv_fun_const_smul
        (((hm.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _) _
      have h11 : fderiv ℝ ι = fun _ => ι := funext fun y => ι.fderiv
      have h12 := EmbeddedContact.Flat.norm_fderiv_fderiv_comp_le
        (f := fun z => ‖m 0‖⁻¹ • m z) (g := ι) (x := y)
        (contDiffAt_infty.1 (hm.const_smul ‖m 0‖⁻¹).contDiffAt 2) ι.contDiff.contDiffAt
      rw [h9, h10, h11, fderiv_const_apply, norm_zero, mul_zero, add_zero, norm_smul, norm_inv,
        norm_norm] at h12
      refine h12.trans ((mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg _) h6)).trans ?_)
      exact mul_le_mul h2 h8 (norm_nonneg _) hB0
  · rw [(h5 0).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul, map_zero, smul_smul,
      inv_mul_cancel₀ hm0, one_smul]
    exact (congrArg κ (h3 (ι v))).trans (hκ v)
  · rw [norm_smul, norm_norm]
    exact mul_le_mul h1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))) (norm_nonneg _) hB0
  · have h7 := smul_scaledMatrix (F := F) p 0
    have h8 := congrArg norm h7
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp] at h8
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one, Prod.mk.eta] at h8
    rw [← h8, smul_smul, mul_assoc, mul_inv_cancel₀ hm0, mul_one]
    exact smul_scaledMatrix p (ι y)

/-- The form vanishes on the parametrised threefold. -/
theorem endForm_parametrization {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
    {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hF' : ∀ x, F x ∈ cotangentSphere ∧ (F x).2 ≠ 0)
    (hL : IsLagrangianImmersion cotangentSphereTangent (canonicalForm + conifoldDiscrepancy η) F)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ψ : V → ℝ × ℂ} (hψ : ContDiff ℝ ∞ ψ)
    {G : V → Fin 2 → Fin 2 → ℂ} (hG : ContDiff ℝ ∞ G) {ρ : ℝ} (hρ : ρ ≠ 0)
    (h : ∀ y, ρ • G y = (conifoldMap (F (ψ y))).2) (y v v' : V) :
    endForm η (ρ • G y) ![fderiv ℝ G y v, fderiv ℝ G y v'] = 0 := by
  have h2 : HasFDerivAt (fun y => conifoldMap (F (ψ y)))
      ((fderiv ℝ (fun x => conifoldMap (F x)) (ψ y)).comp (fderiv ℝ ψ y)) y :=
    ((contDiff_conifoldMap_comp hL.1 hF').differentiable (by simp) (ψ y)).hasFDerivAt.comp y
      (hψ.differentiable (by simp) y).hasFDerivAt
  have h3 := fderiv_mem_resolvedConifoldTangent h2.differentiableAt
    (Eventually.of_forall fun y => (conifoldMap_mem (hF' (ψ y)).1 (hF' (ψ y)).2).1)
  have h4 (v : V) : (fderiv ℝ (fun y => conifoldMap (F (ψ y))) y v).2 = ρ • fderiv ℝ G y v := by
    have h5 := ((hG.differentiable (by simp) y).hasFDerivAt.fun_const_smul ρ).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (h y).symm)
    exact DFunLike.congr_fun (h2.differentiableAt.hasFDerivAt.snd.unique h5) v
  have h5 := endForm_apply (η := η) (conifoldMap_mem (hF' (ψ y)).1 (hF' (ψ y)).2).1
    (conifoldMap_snd_ne_zero (hF' (ψ y))) (h3 v) (h3 v')
  have h6 := (endForm η (ρ • G y)).map_smul_univ (fun _ => ρ) ![fderiv ℝ G y v, fderiv ℝ G y v']
  have h7 := hL.isotropic (ψ y) (fderiv ℝ ψ y v) (fderiv ℝ ψ y v')
  rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, conifoldDiscrepancy_tangent η
    (hF' (ψ y)).1 (hF' (ψ y)).2 (fderiv_mem_tangent hL.1 hF' _ _)
    (fderiv_mem_tangent hL.1 hF' _ _), add_sub_cancel] at h7
  rw [h4, h4, ← h, h2.fderiv, fderiv_conifoldMap_comp hL.1 hF'] at h5
  have h8 : (fun i => ρ • ![fderiv ℝ G y v, fderiv ℝ G y v'] i) =
      ![ρ • fderiv ℝ G y v, ρ • fderiv ℝ G y v'] := funext fun i => by fin_cases i <;> rfl
  rw [h8] at h6
  exact (smul_eq_zero.1 (h6.symm.trans (h5.trans h7))).resolve_left (by simp [hρ])

/-- The points of the solid torus have angles in a period. -/
theorem exists_torusPoint_eq (m : thickening Homfly.Annulus.region) :
    ∃ p : ℝ × ℂ, p.1 ∈ Icc 0 (2 * Real.pi) ∧ torusPoint p = m := by
  obtain ⟨p, rfl⟩ := torusPoint_surjective m
  have h1 : Function.Periodic (fun t => torusPoint (t, p.2)) (2 * Real.pi) := fun t =>
    torusPoint_eq_iff.2 ⟨-1, Prod.ext (by simp) (by simp)⟩
  obtain ⟨t, ht, h2⟩ := h1.exists_mem_Ico₀ Real.two_pi_pos p.1
  exact ⟨(t, p.2), Ico_subset_Icc_self ht, h2.symm⟩

/-- **Near each of its points far out** the Lagrangian has a parametrisation with bounds that do not
depend on the point nor on the time, up to the scale. -/
theorem exists_forall_parametrization
    (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => F q.1 q.2.1 q.2.2)
    (h : ∀ s, IsTorusDeformation (η s) (γ s) δ C (F s)) {X : Type*}
    {e : ℝ → X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {j : thickening Homfly.Annulus.region → X}
    (hj : ∀ s x, conifoldMap (F s 1 x) = e s (j (torusPoint x))) (s₀ s₁ : ℝ) :
    ∃ B, ∀ r > 0, ∃ c > 0, ∃ R, 0 < R ∧
    ∀ s ∈ Icc s₀ s₁, ∀ x ∈ range j, R ≤ ‖(e s x).2‖ →
    ∃ (G : EuclideanSpace ℝ (Fin 3) → Fin 2 → Fin 2 → ℂ)
      (P : (Fin 2 → Fin 2 → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)), ContDiffOn ℝ ∞ G (Metric.ball 0 1) ∧
      (∀ y ∈ Metric.ball 0 1, ‖fderiv ℝ G y‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ B) ∧
      (∀ v, P (fderiv ℝ G 0 v) = v) ∧ ‖P‖ ≤ B ∧ (e s x).2 = ‖(e s x).2‖ • G 0 ∧
      (∀ y ∈ Metric.ball 0 1, ∀ v v',
        endForm (η s) (‖(e s x).2‖ • G y) ![fderiv ℝ G y v, fderiv ℝ G y v'] = 0) ∧
      ∀ x' ∈ range j, ‖(e s x').2 - (e s x).2‖ < c * ‖(e s x).2‖ →
        ∃ y ∈ Metric.ball 0 r, (e s x').2 = ‖(e s x).2‖ • G y := by
  obtain ⟨B, R, hB⟩ := exists_forall_isMatrixBound hF h s₀ s₁
  obtain ⟨ι, κ, hκ, hκ', hι⟩ := exists_coordinates
  refine ⟨max (B * B) (B * (‖κ‖ * B)), fun r hr => ?_⟩
  obtain ⟨c, hc, R', hR'⟩ := exists_forall_eq_conifoldMap hF h s₀ s₁
    (r := r / (‖κ‖ + 1)) (by positivity)
  obtain ⟨K, hK⟩ := exists_forall_norm_conifoldMap_le hF h s₀ s₁ (max R R')
  refine ⟨c, hc, |K| + 1, by positivity, fun s hs x hx hxR => ?_⟩
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨p, hp, rfl⟩ := exists_torusPoint_eq m
  have hp' : max R R' ≤ ‖p.2‖ := by
    refine le_of_not_ge fun h' => ?_
    have h1 := hK s hs p hp h'
    rw [hj] at h1
    linarith [le_abs_self K]
  have hF1 := (h s).mem_cotangentSphere 1 (by simp)
  have hs1 := ((h s).isProperSolidTorus 1 (by simp)).1
  obtain ⟨G, P, h1, h2, h3, h4, h5⟩ := exists_parametrization hs1 hF1
    (fun y hy => hB s hs p hp (le_of_max_le_left hp') y hy) hκ hι
  have hψ : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => (p.1 + (ι y).1,
      p.2 * Complex.exp ((ι y).2.2 + (ι y).2.1 * Complex.I)) :=
    (contDiff_const.add ι.contDiff.fst).prodMk (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp ι.contDiff.snd.snd).add
        ((Complex.ofRealCLM.contDiff.comp ι.contDiff.snd.fst).mul contDiff_const)).cexp)
  refine ⟨G, P, h1.contDiffOn, fun y hy => ?_, h3, h4.trans (le_max_right _ _), ?_,
    fun y _ => ?_, fun x' hx' h6 => ?_⟩
  · exact ⟨(h2 y hy).1.trans (le_max_left _ _), (h2 y hy).2.trans (le_max_left _ _)⟩
  · rw [← hj, h5]
    simp
  · rw [← hj]
    exact endForm_parametrization hF1
      (by simpa using (h s).isLagrangianImmersion 1 (by simp)) hψ h1
      (norm_ne_zero_iff.2 (conifoldMap_snd_ne_zero (hF1 p))) h5 y
  · obtain ⟨m, rfl⟩ := hx'
    obtain ⟨p', hp'', rfl⟩ := exists_torusPoint_eq m
    rw [← hj, ← hj] at h6
    obtain ⟨y, h7, h8⟩ := hR' s hs p p' hp hp'' (le_of_max_le_right hp') h6
    refine ⟨κ y, mem_ball_zero_iff.2 ?_, ?_⟩
    · refine (κ.le_opNorm y).trans_lt ?_
      rw [lt_div_iff₀ (by positivity)] at h7
      linarith [norm_nonneg y, mul_comm ‖κ‖ ‖y‖]
    · rw [← hj, ← hj, h5, hκ', h8]

end BareCurves
