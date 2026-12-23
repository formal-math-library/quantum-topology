/-
Families of solutions of semilinear equations.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.GreenOperator
import Canon.Lemmas.Analysis.SemilinearFlow.LineLimits
import Canon.Lemmas.Analysis.SemilinearFlow.MovingProjection
import Canon.Lemmas.Analysis.SemilinearFlow.Superposition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Families of solutions

Consider the bounded solutions of an equation `z' + D z + f(e(t), z) = 0`, where the path `e` and
all its derivatives are bounded.  If the linearised equation is onto at a solution with limits, then
the solutions near it form a family with finitely many parameters, which is smooth in the parameters
and the time.  The derivatives of the family are the bounded solutions of the linearised equation.
The same holds for the solutions of the equations with small right sides.

## Main results

* `SemilinearFlow.isCompact_closure_range`: bounded solutions lie in compact sets.
* `SemilinearFlow.exists_forcedFamily`: the family, also with right sides.
* `SemilinearFlow.exists_family`: the family without right sides.
-/

open Filter Function Set Topology
open FarTopology.InstantonClosed.Cylinder (IsBddSmooth IsSolution mulOp mulOp_apply)
open FurtherProofs.InstantonKnot (IsEigenvalueAt)
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace SemilinearFlow

/-- The inverse function theorem for smooth maps: nearby, wherever the map is smooth, its derivative
is injective and the inverse is smooth. -/
private theorem exists_openPartialHomeomorph {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {Φ : X → Y} {a : X}
    (h : ContDiffAt ℝ ∞ Φ a) (hΦ : Bijective (fderiv ℝ Φ a)) :
    ∃ Ψ : OpenPartialHomeomorph X Y, ⇑Ψ = Φ ∧ a ∈ Ψ.source ∧ ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ Φ x →
      ContDiffAt ℝ ∞ Ψ.symm (Φ x) ∧ Injective (fderiv ℝ Φ x) := by
  set L : X ≃L[ℝ] Y := .ofBijective (fderiv ℝ Φ a) (LinearMap.ker_eq_bot.2 hΦ.1)
    (LinearMap.range_eq_top.2 hΦ.2)
  have hL : (L : X →L[ℝ] Y) = fderiv ℝ Φ a := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have h1 : HasFDerivAt Φ (L : X →L[ℝ] Y) a := by
    rw [hL]
    exact (h.differentiableAt (by simp)).hasFDerivAt
  set Ψ := h.toOpenPartialHomeomorph Φ h1 (by simp)
  have ha : a ∈ Ψ.source := h.mem_toOpenPartialHomeomorph_source h1 (by simp)
  refine ⟨Ψ, rfl, ha, ?_⟩
  have h2 : ∀ᶠ x in 𝓝 a, fderiv ℝ Φ x ∈ range ((↑) : (X ≃L[ℝ] Y) → X →L[ℝ] Y) :=
    (h.fderiv_right (m := 0) (by simp)).continuousAt.eventually (hL ▸ L.nhds)
  filter_upwards [h2, Ψ.open_source.mem_nhds ha] with x ⟨L', hL'⟩ hx hxs
  have h3 : Ψ.symm (Φ x) = x := Ψ.left_inv hx
  refine ⟨Ψ.contDiffAt_symm (f₀' := L') (Ψ.map_source hx) ?_ ?_, hL' ▸ L'.injective⟩
  · rw [h3, hL']
    exact (hxs.differentiableAt (by simp)).hasFDerivAt
  · rwa [h3]

variable {ι H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}

/-- **The derivatives of a family of solutions** solve the linearised equation. -/
private theorem isSolution_fderiv [CompleteSpace H]
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {O : Set (E × H)} (hO : IsOpen O)
    {f : E × H → H} (hf : ContDiffOn ℝ ∞ f O) {e : ℝ →ᵇ E} {K : Set (E × H)} (hK : IsCompact K)
    (hKO : K ⊆ O) {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {Z : S → ℝ →ᵇ H} {s : S}
    (hZ : DifferentiableAt ℝ Z s)
    (hs : ∀ᶠ s in 𝓝 s, IsSolution b lam (fun t => -f (e t, Z s t)) (Z s))
    (hZK : ∀ t, (e t, Z s t) ∈ K) (w : S) :
    IsSolution b lam (fun t => -fderiv ℝ f (e t, Z s t) (0, fderiv ℝ Z s w t))
      (fderiv ℝ Z s w) := by
  obtain ⟨m, G, hG, -⟩ := exists_green (b := b) hfin
  have hp (t : ℝ) : pairPath (e, Z s) t ∈ K := by
    rw [pairPath_apply]
    exact hZK t
  obtain ⟨h1, h2⟩ := (eventually_hasFDerivAt_superpose hO hf hK hKO hp).self_of_nhds
  have h3 := hZ.hasFDerivAt
  have h4 := h1.comp s (pairPath.hasFDerivAt.comp s ((hasFDerivAt_const e s).prodMk h3))
  -- the solutions are fixed points
  have h5 : Z =ᶠ[𝓝 s] fun s => G (m • Z s - superpose f (pairPath (e, Z s))) := by
    have h6 : ContinuousAt (fun s => pairPath (e, Z s)) s :=
      pairPath.continuous.continuousAt.comp (continuousAt_const.prodMk hZ.continuousAt)
    filter_upwards [hs, h6.eventually (eventually_superpose_apply hO hf hK hKO hp)] with s hs hs'
    refine ((hG _ _).1 ?_).symm
    convert hs using 2 with t
    simp [(hs' t).2, pairPath_apply]
  have h6 := h3.unique ((G.hasFDerivAt.comp s ((h3.const_smul m).sub h4)).congr_of_eventuallyEq h5)
  convert (hG _ _).2 (congrArg (fun L : S →L[ℝ] (ℝ →ᵇ H) => L w) h6).symm using 2 with t
  simp [h2, pairPath_apply, mulOp_apply]

/-- The term of order zero of the equation, as a map of the path and a translation in time. -/
private def term (f : E × H → H) (e : ℝ →ᵇ E) (q : (ℝ →ᵇ H) × ℝ) : ℝ →ᵇ H :=
  superpose f (pairPath (translate e q.2, q.1))

section Term

variable {O : Set (E × H)} (hO : IsOpen O) {f : E × H → H} (hf : ContDiffOn ℝ ∞ f O)
  {e : ℝ →ᵇ E} (he : ∀ j, IsBddSmooth j e) {K : Set (E × H)} (hK : IsCompact K) (hKO : K ⊆ O)
  {q : (ℝ →ᵇ H) × ℝ} (hq : ∀ t, (e (t + q.2), q.1 t) ∈ K)
include hO hf he hK hKO hq

private theorem contDiffAt_term : ContDiffAt ℝ ∞ (term f e) q := by
  refine ContDiffAt.comp (g := superpose f) q (contDiffAt_superpose hO hf hK hKO fun t => ?_) ?_
  · rw [pairPath_apply]
    exact hq t
  · exact ((pairPath (E := E) (F := H)).contDiff.comp
      (((contDiff_translate he).comp contDiff_snd).prodMk contDiff_fst)).contDiffAt

private theorem eventually_term_apply : ∀ᶠ p in 𝓝 q,
    ∀ t, (e (t + p.2), p.1 t) ∈ O ∧ term f e p t = f (e (t + p.2), p.1 t) := by
  have h1 : Continuous fun p : (ℝ →ᵇ H) × ℝ => pairPath (translate e p.2, p.1) :=
    pairPath.continuous.comp
      (((contDiff_translate he).continuous.comp continuous_snd).prodMk continuous_fst)
  filter_upwards [h1.continuousAt.eventually (eventually_superpose_apply hO hf hK hKO fun t => by
    rw [pairPath_apply]
    exact hq t)] with p hp t
  have h2 := hp t
  rwa [pairPath_apply] at h2

private theorem fderiv_term (u : ℝ →ᵇ H) (t : ℝ) :
    fderiv ℝ (term f e) q (u, 0) t = fderiv ℝ f (e (t + q.2), q.1 t) (0, u t) := by
  obtain ⟨h1, h2⟩ := (eventually_hasFDerivAt_superpose hO hf hK hKO
    (c₀ := pairPath (translate e q.2, q.1)) fun t => by
      rw [pairPath_apply]
      exact hq t).self_of_nhds
  have h3 := ((contDiffAt_term hO hf he hK hKO hq).differentiableAt (by simp)).hasFDerivAt.comp q.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)
  have h4 := h1.comp q.1 (pairPath.hasFDerivAt.comp q.1
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (translate e q.2) q.1))
  have h5 := congrArg (fun L : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) => L u t) (h3.unique h4)
  refine h5.trans ?_
  simp [h2, pairPath_apply]

end Term

/-- **The values of a bounded solution** lie in a compact set if the right hand side is bounded. -/
theorem isCompact_closure_range [CompleteSpace H]
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {f v : ℝ →ᵇ H}
    (h : IsSolution b lam f v) : IsCompact (closure (range v)) := by
  have key (t : ℕ → ℝ) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x, Tendsto (fun n => v (t (φ n))) atTop (𝓝 x) := by
    obtain ⟨φ, hφ, w, -, hw⟩ := exists_subseq_tendstoLocallyUniformly hfin
      (f := fun n s => f (s + t n)) (v := fun n s => v (s + t n)) (fun n => by fun_prop)
      (fun n => by fun_prop) (fun n k s => (h k (s + t n)).comp_add_const s (t n))
      (fun T => ⟨‖v‖, fun n s _ => v.norm_coe_le_norm _⟩) fun T => by
        refine ⟨‖f‖ ^ 2 * |T - -T|, fun n => (le_abs_self _).trans
          (intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) fun s _ => ?_)⟩
        rw [norm_pow, norm_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm _) 2
    refine ⟨φ, hφ, w 0, ?_⟩
    simpa using (tendstoLocallyUniformlyOn_univ.2 hw).tendsto_at (mem_univ 0)
  refine isCompact_iff_isSeqCompact.2 fun x hx => ?_
  choose y hy hxy using fun n =>
    Metric.mem_closure_iff.1 (hx n) (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose t ht using hy
  obtain ⟨φ, hφ, l, hl⟩ := key t
  simp only [ht] at hl
  refine ⟨l, mem_closure_of_tendsto hl (.of_forall fun n => ht (φ n) ▸ mem_range_self _), φ, hφ,
    hl.congr_dist (squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))⟩
  rw [dist_comm]
  exact (hxy (φ n)).le

/-- **Solutions near a path** with values in a compact set have values in compact sets, for all
bounded right sides. -/
theorem eventually_exists_isCompact [CompleteSpace H]
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {O : Set (E × H)} (hO : IsOpen O)
    {f : E × H → H} (hf : ContDiffOn ℝ ∞ f O) {e : ℝ →ᵇ E} {z₀ : ℝ →ᵇ H} {K : Set (E × H)}
    (hK : IsCompact K) (hKO : K ⊆ O) (hzK : ∀ t, (e t, z₀ t) ∈ K) :
    ∀ᶠ z : ℝ →ᵇ H in 𝓝 z₀, ∀ g : ℝ →ᵇ H, IsSolution b lam (fun t => g t - f (e t, z t)) z →
      ∃ K ⊆ O, IsCompact K ∧ ∀ t, (e t, z t) ∈ K := by
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open hO hKO
  have h1 : Continuous fun z : ℝ →ᵇ H => pairPath (e, z) :=
    pairPath.continuous.comp (continuous_const.prodMk continuous_id)
  filter_upwards [Metric.closedBall_mem_nhds z₀ hδ, h1.continuousAt.eventually
    (eventually_superpose_apply hO hf hK hKO fun t => by
      rw [pairPath_apply]
      exact hzK t)] with z hz hzf g h
  have h2 : IsSolution b lam (⇑(g - superpose f (pairPath (e, z)))) z := by
    convert h using 2 with t
    rw [BoundedContinuousFunction.sub_apply, (hzf t).2, pairPath_apply]
  refine ⟨((Prod.fst '' K) ×ˢ closure (range z)) ∩ Metric.cthickening δ K,
    inter_subset_right.trans hδO, ((hK.image continuous_fst).prod
      (isCompact_closure_range hfin h2)).inter_right Metric.isClosed_cthickening, fun t =>
        ⟨⟨⟨_, hzK t, rfl⟩, subset_closure (mem_range_self t)⟩,
          Metric.mem_cthickening_of_dist_le _ _ _ _ (hzK t) ?_⟩⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact (BoundedContinuousFunction.dist_coe_le_dist t).trans hz

/-- The equation together with coordinates `M` of the solution and the time. -/
private def chartMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : E × H → H)
    (e : ℝ →ᵇ E) (m : ℝ) (G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) (M : ℝ → (ℝ →ᵇ H) →L[ℝ] V)
    (p : (ℝ →ᵇ H) × ℝ) : ((ℝ →ᵇ H) × V) × ℝ :=
  ((p.1 - m • G p.1 + term f e (G p.1, p.2), M p.2 (G p.1)), p.2)

private theorem contDiffAt_chartMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E × H → H} {e : ℝ →ᵇ E} {m : ℝ} {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    {M : ℝ → (ℝ →ᵇ H) →L[ℝ] V} (hM : ContDiff ℝ ∞ M) {p : (ℝ →ᵇ H) × ℝ}
    (h : ContDiffAt ℝ ∞ (term f e) (G p.1, p.2)) : ContDiffAt ℝ ∞ (chartMap f e m G M) p := by
  have h1 : ContDiff ℝ ∞ fun p : (ℝ →ᵇ H) × ℝ => G p.1 := G.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : (ℝ →ᵇ H) × ℝ => p.1 - m • G p.1 :=
    contDiff_fst.sub (h1.const_smul m)
  have h3 : ContDiff ℝ ∞ fun p : (ℝ →ᵇ H) × ℝ => M p.2 (G p.1) :=
    (hM.comp contDiff_snd).clm_apply h1
  exact ((h2.contDiffAt.add (h.comp (f := fun p => (G p.1, p.2)) p
    (h1.prodMk contDiff_snd).contDiffAt)).prodMk h3.contDiffAt).prodMk contDiffAt_snd

private theorem fderiv_chartMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E × H → H} {e : ℝ →ᵇ E} {m : ℝ} {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    {M : ℝ → (ℝ →ᵇ H) →L[ℝ] V} (hM : ContDiff ℝ ∞ M) {z p : ℝ →ᵇ H} (hz : G p = z)
    (h : ContDiffAt ℝ ∞ (term f e) (z, 0)) (u : ℝ →ᵇ H) :
    fderiv ℝ (chartMap f e m G M) (p, 0) (u, 0) =
      ((u - m • G u + fderiv ℝ (term f e) (z, 0) (G u, 0), M 0 (G u)), 0) := by
  subst hz
  have h2 := ((contDiffAt_chartMap (m := m) (p := (p, 0)) hM h).differentiableAt
    (by simp)).hasFDerivAt.comp (f := fun g => (g, (0 : ℝ))) p
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p (0 : ℝ))
  have h3 := HasFDerivAt.comp (f := fun g => (G g, (0 : ℝ))) p
    (h.differentiableAt (by simp)).hasFDerivAt (G.hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℝ) _))
  have h4 : HasFDerivAt (fun g => chartMap f e m G M (g, 0)) _ p :=
    ((((hasFDerivAt_id _).sub (G.hasFDerivAt.const_smul m)).add h3).prodMk
      ((M 0).hasFDerivAt.comp _ G.hasFDerivAt)).prodMk (hasFDerivAt_const (0 : ℝ) _)
  exact congrArg (fun L : (ℝ →ᵇ H) →L[ℝ] ((ℝ →ᵇ H) × V) × ℝ => L u) (h2.unique h4)

/-- **Families of solutions** near a solution at which the linearised equation is onto, for right
sides `g r` which depend linearly on parameters `r`.  The family is smooth in the parameters and the
time, it contains all solutions nearby, and each solution of the linearised equation along a member
is a derivative of the family there. -/
theorem exists_forcedFamily [CompleteSpace H] (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    {O : Set (E × H)} (hO : IsOpen O) {f : E × H → H} (hf : ContDiffOn ℝ ∞ f O) {e : ℝ →ᵇ E}
    (he : ∀ j, IsBddSmooth j e) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P →L[ℝ] (ℝ →ᵇ H)} (hg : ContDiff ℝ ∞ fun p : P × ℝ => translate (g p.1) p.2)
    {z₀ : ℝ →ᵇ H} (hz₀ : IsSolution b lam (fun t => -f (e t, z₀ t)) z₀)
    {x x' : H} (hx : Tendsto z₀ atBot (𝓝 x)) (hx' : Tendsto z₀ atTop (𝓝 x'))
    {K : Set (E × H)} (hKc : IsCompact K) (hKO : K ⊆ O) (hzK : ∀ t, (e t, z₀ t) ∈ K)
    {B : ℝ →ᵇ (H →L[ℝ] H)} (hB : ∀ t u, B t u = fderiv ℝ f (e t, z₀ t) (0, u)) {B₀ B₁ : H →L[ℝ] H}
    (h₀ : Tendsto B atBot (𝓝 B₀)) (h₁ : Tendsto B atTop (𝓝 B₁))
    (hB₀ : ∀ τ, ¬ IsEigenvalueAt b lam B₀ 0 τ) (hB₁ : ∀ τ, ¬ IsEigenvalueAt b lam B₁ 0 τ)
    (hs : ∀ g : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsSolution b lam (fun t => g t - B t (v t)) v) :
    ∃ (k : ℕ) (Z : EuclideanSpace ℝ (Fin k) × P → ℝ →ᵇ H)
      (ℓ : (ℝ →ᵇ H) →L[ℝ] EuclideanSpace ℝ (Fin k)), Z 0 = z₀ ∧
      (∀ᶠ q : (ℝ →ᵇ H) × P in 𝓝 (z₀, 0),
        IsSolution b lam (fun t => g q.2 t - f (e t, q.1 t)) q.1 → Z (ℓ (q.1 - z₀), q.2) = q.1) ∧
      ∀ᶠ s in 𝓝 0, IsSolution b lam (fun t => g s.2 t - f (e t, Z s t)) (Z s) ∧
        ℓ (Z s - z₀) = s.1 ∧ ContDiffAt ℝ ∞ Z s ∧
        (∀ t, ContDiffAt ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin k) × P) × ℝ => Z p.1 p.2) (s, t)) ∧
        ∀ (r : P) (w : ℝ →ᵇ H),
          IsSolution b lam (fun t => g r t - fderiv ℝ f (e t, Z s t) (0, w t)) w →
            fderiv ℝ Z s (ℓ w, r) = w := by
  have hK := eventually_exists_isCompact (b := b) hfin hO hf hKc hKO hzK
  obtain ⟨m, G, hG, hfred⟩ := exists_green (b := b) hfin
  have hA := hfred B B₀ B₁ h₀ h₁ hB₀ hB₁
  set A : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := ContinuousLinearMap.id ℝ (ℝ →ᵇ H) - m • G + mulOp B ∘L G
  have hzK' (t : ℝ) : (e (t + ((z₀, (0 : ℝ)) : (ℝ →ᵇ H) × ℝ).2), z₀ t) ∈ K := by simpa using hzK t
  have hT := contDiffAt_term hO hf he hKc hKO hzK'
  have hg0 (r : P) : translate (g r) 0 = g r := DFunLike.ext _ _ fun t => by simp
  -- the solutions of the equation moved in time are fixed points
  set γ : ((ℝ →ᵇ H) × ℝ) × P → (ℝ →ᵇ H) := fun q =>
    m • q.1.1 - term f e q.1 + translate (g q.2) q.1.2
  have hγ : ∀ᶠ q in 𝓝 (z₀, (0 : ℝ)), ∀ r,
      IsSolution b lam (fun t => g r (t + q.2) - f (e (t + q.2), q.1 t)) q.1 ↔
        G (γ (q, r)) = q.1 := by
    filter_upwards [eventually_term_apply hO hf he hKc hKO hzK'] with q hq r
    rw [← hG]
    refine iff_of_eq (congrArg (fun g => IsSolution b lam g q.1) (funext fun t => ?_))
    simp only [γ, BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_sub,
      BoundedContinuousFunction.coe_smul, Pi.add_apply, Pi.sub_apply, (hq t).2, translate_apply]
    abel
  have hγc : ContinuousAt γ ((z₀, 0), 0) := by
    have h1 : ContinuousAt (fun q : ((ℝ →ᵇ H) × ℝ) × P => term f e q.1) ((z₀, 0), 0) :=
      ContinuousAt.comp (g := term f e) (f := fun q : ((ℝ →ᵇ H) × ℝ) × P => q.1) hT.continuousAt
        continuousAt_fst
    have h2 : Continuous fun q : ((ℝ →ᵇ H) × ℝ) × P => translate (g q.2) q.1.2 :=
      hg.continuous.comp (f := fun q : ((ℝ →ᵇ H) × ℝ) × P => (q.2, q.1.2)) (by fun_prop)
    exact ((by fun_prop : Continuous fun q : ((ℝ →ᵇ H) × ℝ) × P => m • q.1.1).continuousAt.sub
      h1).add h2.continuousAt
  have hγ₀ : G (γ ((z₀, 0), 0)) = z₀ := (hγ.self_of_nhds 0).1 (by simpa using hz₀)
  -- coordinates on the kernel of the linearised equation
  have := hA.finite_ker
  set V : Submodule ℝ (ℝ →ᵇ H) := A.ker.map G.toLinearMap
  obtain ⟨M, hM, hMV, hMτ⟩ := exists_movingProjection V
  set Φ : (ℝ →ᵇ H) × ℝ → ((ℝ →ᵇ H) × V) × ℝ := chartMap f e m G M
  have hΦγ {q : ((ℝ →ᵇ H) × ℝ) × P} (h : G (γ q) = q.1.1) :
      Φ (γ q, q.1.2) = ((translate (g q.2) q.1.2, M q.1.2 q.1.1), q.1.2) := by
    refine Prod.ext (Prod.ext ?_ (congrArg (M q.1.2) h)) rfl
    show γ q - m • G (γ q) + term f e (G (γ q), q.1.2) = _
    rw [h]
    simp only [γ]
    abel
  have hΦ₀ : ContDiffAt ℝ ∞ Φ (γ ((z₀, 0), 0), 0) := contDiffAt_chartMap hM (by rwa [hγ₀])
  -- the derivative is bijective
  have hd2 (p : (ℝ →ᵇ H) × ℝ) : (fderiv ℝ Φ (γ ((z₀, 0), 0), 0) p).2 = p.2 :=
    congrArg (fun L : (ℝ →ᵇ H) × ℝ →L[ℝ] ℝ => L p)
      ((hΦ₀.differentiableAt (by simp)).hasFDerivAt.snd.unique hasFDerivAt_snd)
  have hd1 (h : ℝ →ᵇ H) : fderiv ℝ Φ (γ ((z₀, 0), 0), 0) (h, 0) = ((A h, M 0 (G h)), 0) := by
    rw [fderiv_chartMap hM hγ₀ hT]
    refine Prod.ext (Prod.ext (congrArg (h - m • G h + ·) (DFunLike.ext _ _ fun t => ?_)) rfl) rfl
    refine (fderiv_term hO hf he hKc hKO hzK' (G h) t).trans ?_
    simp [mulOp_apply, hB]
  have hbij : Bijective (fderiv ℝ Φ (γ ((z₀, 0), 0), 0)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨h, σ⟩ h1 => ?_, fun ⟨⟨g, v⟩, σ⟩ => ?_⟩
    · obtain rfl : σ = 0 := (hd2 _).symm.trans (congrArg Prod.snd h1)
      rw [hd1] at h1
      have h2 : A h = 0 := congrArg (fun p => p.1.1) h1
      have h3 : M 0 (G h) = 0 := congrArg (fun p => p.1.2) h1
      have h4 : G h = 0 := by
        have h5 := hMV ⟨G h, Submodule.mem_map_of_mem h2⟩
        rw [h3] at h5
        exact (congrArg Subtype.val h5).symm
      have h5 : A h = h := by simp [A, h4]
      rw [← h5, h2]
      rfl
    · have hAs (g : ℝ →ᵇ H) : ∃ h, A h = g := by
        obtain ⟨u, hu⟩ := hs g
        have h1 : G (g - mulOp B u + m • u) = u := (hG _ u).1 (by
          convert hu using 2 with t
          simp [mulOp_apply])
        refine ⟨g - mulOp B u + m • u, ?_⟩
        show g - mulOp B u + m • u - m • G _ + mulOp B (G _) = g
        rw [h1]
        abel
      set r := fderiv ℝ Φ (γ ((z₀, 0), 0), 0) (0, σ) with hr
      obtain ⟨h₁, h2⟩ := hAs (g - r.1.1)
      obtain ⟨h₂, h3, h4⟩ := (v - r.1.2 - M 0 (G h₁)).2
      have h5 : M 0 (G h₂) = v - r.1.2 - M 0 (G h₁) := by
        rw [← hMV (v - r.1.2 - M 0 (G h₁)), ← h4]
        rfl
      have h6 : A h₂ = 0 := h3
      refine ⟨(h₁ + h₂, σ), ?_⟩
      have h7 : (h₁ + h₂, σ) = (h₁ + h₂, 0) + (0, σ) := by simp
      rw [h7, map_add, hd1, ← hr, map_add, map_add, map_add, h2, h5, h6]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · simp
      · simp
      · simpa using hd2 (0, σ)
  obtain ⟨Ψ, hΨ, hΨs, hΨc⟩ := exists_openPartialHomeomorph hΦ₀ hbij
  obtain ⟨k, ⟨L⟩⟩ : ∃ k, Nonempty (V ≃L[ℝ] EuclideanSpace ℝ (Fin k)) := ⟨_, ⟨toEuclidean⟩⟩
  set κ : (EuclideanSpace ℝ (Fin k) × P) × ℝ → ((ℝ →ᵇ H) × V) × ℝ := fun p =>
    ((translate (g p.1.2) p.2, M 0 z₀ + L.symm p.1.1), p.2)
  have hκ : ContDiff ℝ ∞ κ := ((hg.comp ((contDiff_snd.comp contDiff_fst).prodMk
    contDiff_snd)).prodMk (contDiff_const.add
      (L.symm.contDiff.comp (contDiff_fst.comp contDiff_fst)))).prodMk contDiff_snd
  have hκ₀ : κ (0, 0) = Φ (γ ((z₀, 0), 0), 0) := by
    rw [hΦγ (q := ((z₀, 0), 0)) hγ₀]
    simp [κ]
  have hΨκ : Tendsto (fun p => Ψ.symm (κ p)) (𝓝 (0, 0)) (𝓝 (γ ((z₀, 0), 0), 0)) := by
    have h1 := (Ψ.continuousAt_symm (Ψ.map_source hΨs)).tendsto
    rw [Ψ.left_inv hΨs, hΨ, ← hκ₀] at h1
    exact h1.comp hκ.continuous.continuousAt
  set Z' : (EuclideanSpace ℝ (Fin k) × P) × ℝ → ℝ →ᵇ H := fun p => G (Ψ.symm (κ p)).1
  have hZ' : Tendsto Z' (𝓝 (0, 0)) (𝓝 z₀) := by
    have h1 := ((G.continuous.comp continuous_fst).tendsto (γ ((z₀, 0), 0), (0 : ℝ))).comp hΨκ
    rwa [comp_apply, hγ₀] at h1
  have h0 : ∀ᶠ p in 𝓝 ((0 : EuclideanSpace ℝ (Fin k) × P), (0 : ℝ)), Φ (Ψ.symm (κ p)) = κ p := by
    filter_upwards [hκ.continuous.continuousAt.eventually (Ψ.open_target.mem_nhds (by
      rw [hκ₀, ← hΨ]
      exact Ψ.map_source hΨs))] with p hp
    exact hΨ ▸ Ψ.right_inv hp
  -- the members of the family are solutions of the equation moved in time
  have h1 : ∀ᶠ p in 𝓝 ((0 : EuclideanSpace ℝ (Fin k) × P), (0 : ℝ)),
      IsSolution b lam (fun t => g p.1.2 (t + p.2) - f (e (t + p.2), Z' p t)) (Z' p) ∧
        M p.2 (Z' p) = M 0 z₀ + L.symm p.1.1 := by
    filter_upwards [h0, (hZ'.prodMk_nhds continuousAt_snd).eventually hγ] with p h2 hp'
    have h3 : (Ψ.symm (κ p)).2 = p.2 := congrArg Prod.snd h2
    have h4 : (Ψ.symm (κ p)).1 - m • Z' p + term f e (Z' p, (Ψ.symm (κ p)).2) =
        translate (g p.1.2) p.2 := congrArg (fun r => r.1.1) h2
    have h5 : M (Ψ.symm (κ p)).2 (Z' p) = M 0 z₀ + L.symm p.1.1 := congrArg (fun r => r.1.2) h2
    rw [h3] at h4 h5
    have h6 : γ ((Z' p, p.2), p.1.2) = (Ψ.symm (κ p)).1 := by
      show m • Z' p - term f e (Z' p, p.2) + translate (g p.1.2) p.2 = _
      linear_combination (norm := module) -h4
    exact ⟨(hp' _).2 (congrArg G h6), h5⟩
  -- all such solutions are in the family
  have h2 : ∀ᶠ q : ((ℝ →ᵇ H) × ℝ) × P in 𝓝 ((z₀, 0), 0), ∀ s,
      IsSolution b lam (fun t => g q.2 (t + q.1.2) - f (e (t + q.1.2), q.1.1 t)) q.1.1 →
        M q.1.2 q.1.1 = M 0 z₀ + L.symm s → G (γ q) = q.1.1 ∧
          Φ (γ q, q.1.2) = κ ((s, q.2), q.1.2) ∧ Ψ.symm (κ ((s, q.2), q.1.2)) = (γ q, q.1.2) := by
    filter_upwards [continuousAt_fst.eventually hγ, (hγc.tendsto.prodMk_nhds
      (continuousAt_snd.comp continuousAt_fst)).eventually (Ψ.open_source.mem_nhds hΨs)]
      with q hq hq' s h3 h4
    have h5 := (hq _).1 h3
    have h6 : Φ (γ q, q.1.2) = κ ((s, q.2), q.1.2) := by rw [hΦγ h5, h4]
    refine ⟨h5, h6, ?_⟩
    rw [← h6, ← hΨ]
    exact Ψ.left_inv hq'
  have h3 : ∀ᶠ p in 𝓝 ((0 : EuclideanSpace ℝ (Fin k) × P), (0 : ℝ)),
      Z' p = translate (Z' (p.1, 0)) p.2 ∧ ContDiffAt ℝ ∞ Z' p := by
    have h4 : Tendsto (fun p : (EuclideanSpace ℝ (Fin k) × P) × ℝ => (p.1, (0 : ℝ)))
        (𝓝 (0, 0)) (𝓝 (0, 0)) := continuousAt_fst.prodMk_nhds tendsto_const_nhds
    have h5 := tendsto_translate (continuous_translate hx hx') (hZ'.comp h4)
      (continuousAt_snd (p := ((0 : EuclideanSpace ℝ (Fin k) × P), (0 : ℝ))))
    have h6 : translate z₀ 0 = z₀ := DFunLike.ext _ _ fun t => by simp
    rw [h6] at h5
    have h7 := (h5.prodMk_nhds continuousAt_snd).prodMk_nhds (continuousAt_snd.comp
      (continuousAt_fst (p := ((0 : EuclideanSpace ℝ (Fin k) × P), (0 : ℝ)))))
    filter_upwards [h4.eventually h1, h7.eventually h2, continuousAt_snd.eventually hMτ,
      (hZ'.comp h4).eventually hK, ((hγc.tendsto.comp h7).prodMk_nhds continuousAt_snd).eventually
        hΨc] with p hp hp2 hpM hpK hpΨ
    have h8 : IsSolution b lam (fun t => g p.1.2 t - f (e t, Z' (p.1, 0) t)) (Z' (p.1, 0)) := by
      simpa using hp.1
    obtain ⟨K', hKO', hKc', hzK'⟩ := hpK _ h8
    obtain ⟨h9, h10, h11⟩ := hp2 p.1.1 (fun k t => (h8 k (t + p.2)).comp_add_const t p.2)
      ((hpM _).trans hp.2)
    refine ⟨(congrArg (fun p => G p.1) h11).trans h9, ?_⟩
    have h12 := hpΨ (contDiffAt_chartMap hM (by
      rw [comp_apply, h9]
      exact contDiffAt_term hO hf he hKc' hKO' fun t => hzK' (t + p.2)))
    have h13 : ContDiffAt ℝ ∞ Ψ.symm (κ p) := h10 ▸ h12.1
    exact (G.contDiff.comp contDiff_fst).contDiffAt.comp p (h13.comp p hκ.contDiffAt)
  have h4 : Tendsto (fun s : EuclideanSpace ℝ (Fin k) × P => (s, (0 : ℝ))) (𝓝 0)
    (𝓝 (0, 0)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨_, fun s => Z' (s, 0), (L : V →L[ℝ] EuclideanSpace ℝ (Fin k)) ∘L M 0, ?_, ?_, ?_⟩
  · obtain ⟨h5, -, h6⟩ := h2.self_of_nhds 0 (by simpa using hz₀) (by simp)
    exact (congrArg (fun p => G p.1) h6).trans h5
  · have h5 : Tendsto (fun q : (ℝ →ᵇ H) × P => ((q.1, (0 : ℝ)), q.2)) (𝓝 (z₀, 0))
        (𝓝 ((z₀, 0), 0)) :=
      (continuousAt_fst.prodMk_nhds tendsto_const_nhds).prodMk_nhds continuousAt_snd
    filter_upwards [h5.eventually h2] with q hq h
    obtain ⟨h6, -, h7⟩ := hq (((L : V →L[ℝ] EuclideanSpace ℝ (Fin k)) ∘L M 0) (q.1 - z₀))
      (by simpa using h) (by simp)
    exact (congrArg (fun p => G p.1) h7).trans h6
  have h5 := hZ'.comp h4
  have h6 := (h5.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))).prodMk_nhds
    (continuousAt_snd (p := (0 : EuclideanSpace ℝ (Fin k) × P)))
  filter_upwards [h4.eventually h1, h4.eventually h3,
    h4.eventually (eventually_eventually_nhds.2 (h0.and h3)), h6.eventually h2, h5.eventually hK,
    ((hγc.tendsto.comp h6).prodMk_nhds tendsto_const_nhds).eventually hΨc]
    with s hs hs' hs1 hs2 hsK hsΨ
  have hsol : IsSolution b lam (fun t => g s.2 t - f (e t, Z' (s, 0) t)) (Z' (s, 0)) := by
    simpa using hs.1
  refine ⟨hsol, ?_, ContDiffAt.comp (g := Z') (f := fun s => (s, (0 : ℝ))) s hs'.2
    (contDiffAt_id.prodMk contDiffAt_const), fun t => ?_, fun r w hw => ?_⟩
  · show L (M 0 (Z' (s, 0) - z₀)) = s.1
    rw [map_sub, hs.2, add_sub_cancel_left, L.apply_symm_apply]
  · have h7 : Tendsto (fun p : (EuclideanSpace ℝ (Fin k) × P) × ℝ => (p.1, p.2 - t)) (𝓝 (s, t))
        (𝓝 (s, 0)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    refine ((BoundedContinuousFunction.evalCLM ℝ t).contDiff.contDiffAt.comp (s, t)
      (ContDiffAt.comp (g := Z') (f := fun p => (p.1, p.2 - t)) (s, t) (by simpa using hs'.2)
        (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)))).congr_of_eventuallyEq ?_
    filter_upwards [h7.eventually hs1] with p hp
    simp [hp.2.1]
  obtain ⟨K', hKO', hKc', hzK'⟩ := hsK _ hsol
  have hzK₁ (t : ℝ) : (e (t + ((Z' (s, 0), (0 : ℝ)) : (ℝ →ᵇ H) × ℝ).2), Z' (s, 0) t) ∈ K' := by
    simpa using hzK' t
  obtain ⟨h7, h8, h9⟩ : G (γ ((Z' (s, 0), 0), s.2)) = Z' (s, 0) ∧
    Φ (γ ((Z' (s, 0), 0), s.2), 0) = κ (s, 0) ∧ Ψ.symm (κ (s, 0)) = (γ ((Z' (s, 0), 0), s.2), 0) :=
    hs2 s.1 (by simpa using hsol) hs.2
  have hT' := contDiffAt_term hO hf he hKc' hKO' hzK₁
  have h10 : ContDiffAt ℝ ∞ Φ (γ ((Z' (s, 0), 0), s.2), 0) := contDiffAt_chartMap hM (by rwa [h7])
  obtain ⟨h12, h13⟩ : ContDiffAt ℝ ∞ Ψ.symm (Φ (γ ((Z' (s, 0), 0), s.2), 0)) ∧
    Injective (fderiv ℝ Φ (γ ((Z' (s, 0), 0), s.2), 0)) := hsΨ h10
  have h14 : DifferentiableAt ℝ (fun s => Ψ.symm (κ (s, 0))) s :=
    ((h8 ▸ h12 : ContDiffAt ℝ ∞ Ψ.symm (κ (s, 0))).comp s
      (hκ.comp (contDiff_prodMk_left 0)).contDiffAt).differentiableAt (by simp)
  set D := fderiv ℝ (fun s => Ψ.symm (κ (s, 0))) s
  have h15 (v : EuclideanSpace ℝ (Fin k) × P) :
      fderiv ℝ Φ (γ ((Z' (s, 0), 0), s.2), 0) (D v) = ((g v.2, L.symm v.1), 0) := by
    have h1 : HasFDerivAt Φ (fderiv ℝ Φ (γ ((Z' (s, 0), 0), s.2), 0)) (Ψ.symm (κ (s, 0))) := by
      rw [h9]
      exact (h10.differentiableAt (by simp)).hasFDerivAt
    set ℓ₁ : EuclideanSpace ℝ (Fin k) × P →L[ℝ] (ℝ →ᵇ H) := g ∘L .snd ℝ _ P
    set ℓ₂ : EuclideanSpace ℝ (Fin k) × P →L[ℝ] V := (L.symm : _ →L[ℝ] V) ∘L .fst ℝ _ P
    have h2 : HasFDerivAt (fun s : EuclideanSpace ℝ (Fin k) × P => κ (s, 0))
        ((ℓ₁.prod ℓ₂).prod 0) s := by
      have h3 (s : EuclideanSpace ℝ (Fin k) × P) : κ (s, 0) = ((ℓ₁ s, M 0 z₀ + ℓ₂ s), 0) :=
        Prod.ext (Prod.ext (hg0 s.2) rfl) rfl
      simp only [h3]
      exact (ℓ₁.hasFDerivAt.prodMk (ℓ₂.hasFDerivAt.const_add _)).prodMk (hasFDerivAt_const _ _)
    exact congrArg (fun L : EuclideanSpace ℝ (Fin k) × P →L[ℝ] ((ℝ →ᵇ H) × V) × ℝ => L v)
      ((HasFDerivAt.comp (g := Φ) s h1 h14.hasFDerivAt).unique (h2.congr_of_eventuallyEq
        (((tendsto_id.prodMk_nhds tendsto_const_nhds : Tendsto (fun s => (s, (0 : ℝ))) (𝓝 s)
          (𝓝 (s, 0))).eventually hs1).mono fun _ h => h.1)))
  set h := g r + m • w - fderiv ℝ (term f e) (Z' (s, 0), 0) (w, 0) with hh
  have h16 : G h = w := (hG _ _).1 (by
    convert hw using 2 with t
    simp [hh, fderiv_term hO hf he hKc' hKO' hzK₁]
    abel)
  have h17 : D (L (M 0 w), r) = (h, 0) := h13 (by
    rw [h15, fderiv_chartMap hM h7 hT', h16, L.symm_apply_apply]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    simp only [hh]
    abel)
  refine (congrArg (fun D : EuclideanSpace ℝ (Fin k) × P →L[ℝ] (ℝ →ᵇ H) => D (L (M 0 w), r))
    (G.hasFDerivAt.comp s h14.hasFDerivAt.fst).fderiv).trans ?_
  exact (congrArg (fun p => G p.1) h17).trans h16

/-- **Families of solutions** near a solution at which the linearised equation is onto: they contain
all solutions nearby, and their derivatives are all solutions of the linearised equation. -/
theorem exists_family [CompleteSpace H] (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    {O : Set (E × H)} (hO : IsOpen O) {f : E × H → H} (hf : ContDiffOn ℝ ∞ f O) {e : ℝ →ᵇ E}
    (he : ∀ j, IsBddSmooth j e) {z₀ : ℝ →ᵇ H} (hz₀ : IsSolution b lam (fun t => -f (e t, z₀ t)) z₀)
    {x x' : H} (hx : Tendsto z₀ atBot (𝓝 x)) (hx' : Tendsto z₀ atTop (𝓝 x'))
    {K : Set (E × H)} (hKc : IsCompact K) (hKO : K ⊆ O) (hzK : ∀ t, (e t, z₀ t) ∈ K)
    {B : ℝ →ᵇ (H →L[ℝ] H)} (hB : ∀ t u, B t u = fderiv ℝ f (e t, z₀ t) (0, u)) {B₀ B₁ : H →L[ℝ] H}
    (h₀ : Tendsto B atBot (𝓝 B₀)) (h₁ : Tendsto B atTop (𝓝 B₁))
    (hB₀ : ∀ τ, ¬ IsEigenvalueAt b lam B₀ 0 τ) (hB₁ : ∀ τ, ¬ IsEigenvalueAt b lam B₁ 0 τ)
    (hs : ∀ g : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsSolution b lam (fun t => g t - B t (v t)) v) :
    ∃ (k : ℕ) (Z : EuclideanSpace ℝ (Fin k) → ℝ →ᵇ H) (P : (ℝ →ᵇ H) → EuclideanSpace ℝ (Fin k)),
      Z 0 = z₀ ∧ Tendsto P (𝓝 z₀) (𝓝 0) ∧
      (∀ᶠ z : ℝ →ᵇ H in 𝓝 z₀, IsSolution b lam (fun t => -f (e t, z t)) z → Z (P z) = z) ∧
      ∀ᶠ s in 𝓝 0, IsSolution b lam (fun t => -f (e t, Z s t)) (Z s) ∧ ContDiffAt ℝ ∞ Z s ∧
        (∀ t, ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × ℝ => Z p.1 p.2) (s, t)) ∧
        (∀ v, IsSolution b lam (fun t => -fderiv ℝ f (e t, Z s t) (0, fderiv ℝ Z s v t))
          (fderiv ℝ Z s v)) ∧
        ∀ w : ℝ →ᵇ H, IsSolution b lam (fun t => -fderiv ℝ f (e t, Z s t) (0, w t)) w →
          ∃! v, fderiv ℝ Z s v = w := by
  obtain ⟨k, Z, ℓ, hZ₀, hZℓ, hZs⟩ := exists_forcedFamily hfin hO hf he (P := Unit) (g := 0)
    (contDiff_const (c := 0)) hz₀ hx hx' hKc hKO hzK hB h₀ h₁ hB₀ hB₁ hs
  simp only [zero_apply, BoundedContinuousFunction.coe_zero, Pi.zero_apply, zero_sub] at hZℓ hZs
  have h1 (s : EuclideanSpace ℝ (Fin k)) :
      Tendsto (fun s : EuclideanSpace ℝ (Fin k) => (s, ())) (𝓝 s) (𝓝 (s, ())) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h2 : Tendsto (fun s => Z (s, ())) (𝓝 0) (𝓝 z₀) := by
    rw [← hZ₀]
    exact hZs.self_of_nhds.2.2.1.continuousAt.tendsto.comp (h1 0)
  refine ⟨k, fun s => Z (s, ()), fun z => ℓ (z - z₀), hZ₀,
    (ℓ.continuous.comp (continuous_sub_right z₀)).tendsto' z₀ 0 (by simp),
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hZℓ, ?_⟩
  filter_upwards [(h1 0).eventually (eventually_eventually_nhds.2 hZs),
    h2.eventually (eventually_exists_isCompact (b := b) hfin hO hf hKc hKO hzK)] with s hs hsK
  obtain ⟨h3, -, h4, h5, h6⟩ := hs.self_of_nhds
  obtain ⟨K', hKO', hKc', hzK'⟩ := hsK 0 (by simpa using h3)
  have h7 : HasFDerivAt (fun s => Z (s, ())) (fderiv ℝ Z (s, ()) ∘L .inl ℝ _ Unit) s :=
    HasFDerivAt.comp (f := fun s => (s, ())) s (h4.differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_left s ())
  refine ⟨h3, h4.comp (f := fun s => (s, ())) s (by fun_prop), fun t => (h5 t).comp
    (f := fun p : EuclideanSpace ℝ (Fin k) × ℝ => ((p.1, ()), p.2)) (s, t) (by fun_prop),
    isSolution_fderiv hfin hO hf hKc' hKO' h7.differentiableAt
      (((h1 s).eventually hs).mono fun s h => h.1) hzK', fun w hw => ⟨ℓ w, ?_, fun v hv => ?_⟩⟩
  · show fderiv ℝ (fun s => Z (s, ())) s (ℓ w) = w
    rw [h7.fderiv]
    exact h6 () w hw
  · have h8 := (ℓ.hasFDerivAt.comp s (h7.sub_const z₀)).unique
      ((hasFDerivAt_id s).congr_of_eventuallyEq (((h1 s).eventually hs).mono fun s h => h.2.1))
    rw [← hv, h7.fderiv]
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) => L v)
      h8).symm

end SemilinearFlow
