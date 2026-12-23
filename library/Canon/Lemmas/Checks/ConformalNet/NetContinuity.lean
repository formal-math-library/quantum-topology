/-
Continuity of nets for the smooth topology and the norms on the preduals.
-/
import Canon.ConformalNet.Axioms
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# The continuity of a conformal net

The continuity axiom of `ConformalNet.Net.SatisfiesAxioms` speaks of sequences of embeddings and of
vector functionals. It is continuity from the smooth topology, in which embeddings are close when
all their derivatives are uniformly close, to the topology of pointwise norm convergence on the
preduals of the algebras.

## Main results

* `Checks.NetContinuity.tendstoSmooth_iff_tendsto`: convergence in the smooth topology.
* `Checks.NetContinuity.net_continuous_iff`: the axiom `SatisfiesAxioms.continuous`.
-/

open Filter Topology VonNeumannAlgebra ConformalNet UniformConvergence
open scoped InnerProductSpace ContDiff

noncomputable section

namespace Checks.NetContinuity

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {I J : Interval}

/-- The derivatives of an embedding, within its interval, are those of a smooth extension. -/
theorem iteratedDerivWithin_extend {f : Interval.Emb I J} {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (h : ∀ x : I.carrier, F x = f x) (k : ℕ) (t : I.carrier) :
    iteratedDerivWithin k (Set.IccExtend I.lt.le fun x => (f x : ℝ)) I.carrier t =
      iteratedDeriv k F t := by
  rw [iteratedDerivWithin_congr (g := F) (fun s hs => ?_) t.2]
  · exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc I.lt)
      ((hF.of_le (by exact_mod_cast le_top)).contDiffAt) t.2
  · rw [Set.IccExtend_of_mem _ _ hs]
    exact (h ⟨s, hs⟩).symm

/-- **Smooth convergence is convergence in the smooth topology**, the coarsest in which every
derivative depends continuously on the embedding, for uniform convergence on the interval. -/
theorem tendstoSmooth_iff_tendsto {f : ℕ → Interval.Emb I J} {g : Interval.Emb I J} :
    Interval.Emb.TendstoSmooth f g ↔ Tendsto f atTop (@nhds (Interval.Emb I J)
      (.induced (fun f k => UniformFun.ofFun fun x : I.carrier =>
        iteratedDerivWithin k (Set.IccExtend I.lt.le fun x => (f x : ℝ)) I.carrier x)
          inferInstance) g) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  have key : ∀ {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}, (∀ n, ContDiff ℝ ∞ (F n)) → ContDiff ℝ ∞ G →
      (∀ n (x : I.carrier), F n x = f n x) → (∀ x : I.carrier, G x = g x) → ∀ k,
        (TendstoUniformlyOn (fun n => iteratedDeriv k (F n)) (iteratedDeriv k G) atTop I.carrier ↔
          Tendsto (fun n => UniformFun.ofFun fun x : I.carrier => iteratedDerivWithin k
            (Set.IccExtend I.lt.le fun x => (f n x : ℝ)) I.carrier x) atTop
            (𝓝 (UniformFun.ofFun fun x : I.carrier => iteratedDerivWithin k
              (Set.IccExtend I.lt.le fun x => (g x : ℝ)) I.carrier x))) := by
    intro F G hF hG hf hg k
    rw [UniformFun.tendsto_iff_tendstoUniformly,
      tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    simp only [iteratedDerivWithin_extend (hF _) (hf _), iteratedDerivWithin_extend hG hg]
    rfl
  constructor
  · rintro ⟨F, G, hF, hG, hf, hg, h⟩ k
    exact (key hF hG hf hg k).1 (h k)
  · intro h
    choose F hF hf using fun n => (f n).exists_extension
    obtain ⟨G, hG, hg⟩ := g.exists_extension
    exact ⟨F, G, hF, hG, fun n x => (hf n x).1, fun x => (hg x).1, fun k =>
      (key hF hG (fun n x => (hf n x).1) (fun x => (hg x).1) k).2 (h k)⟩

/-- **The continuity axiom is continuity** for the smooth topology on the embeddings and the norm
topology on the predual: for every normal functional `φ` of the algebra of `J`, the functional
`φ ∘ A(f)` depends continuously on the embedding `f`, uniformly on the unit ball. -/
theorem net_continuous_iff (A : Net) (I J : Interval) :
    (∀ (f : ℕ → Interval.Emb I J) (g : Interval.Emb I J), Interval.Emb.TendstoSmooth f g →
      ∀ ξ η : (A.alg J).space, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : (A.alg I).Elements,
        ‖x.1‖ ≤ 1 → ‖⟪ξ, (A.map (f n) x).1 η⟫_ℂ - ⟪ξ, (A.map g x).1 η⟫_ℂ‖ ≤ ε) ↔
      ∀ φ : (A.alg J).Elements →ₗ[ℂ] ℂ, (∀ x : (A.alg J).Elements, ‖x.1‖ ≤ 1 →
        Tendsto φ (comap toWOT (𝓝 (toWOT x)) ⊓ 𝓟 {y | ‖y.1‖ ≤ 1}) (𝓝 (φ x))) →
        @Continuous (Interval.Emb I J) ({x : (A.alg I).Elements // ‖x.1‖ ≤ 1} →ᵤ ℂ)
          (.induced (fun f k => UniformFun.ofFun fun x : I.carrier =>
            iteratedDerivWithin k (Set.IccExtend I.lt.le fun x => (f x : ℝ)) I.carrier x)
              inferInstance) inferInstance
          fun f => UniformFun.ofFun fun x => φ (A.map f x) := by
  let _ : TopologicalSpace (Interval.Emb I J) :=
    .induced (fun f k => UniformFun.ofFun fun x : I.carrier =>
      iteratedDerivWithin k (Set.IccExtend I.lt.le fun x => (f x : ℝ)) I.carrier x) inferInstance
  have _ : FirstCountableTopology (Interval.Emb I J) :=
    TopologicalSpace.firstCountableTopology_induced _ _ _
  constructor
  · intro h φ hφ
    refine SeqContinuous.continuous fun f g hf => ?_
    rw [UniformFun.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
    intro ε hε
    let d : ℕ × {x : (A.alg I).Elements // ‖x.1‖ ≤ 1} → (A.alg J).Elements := fun p =>
      (2⁻¹ : ℂ) • (A.map (f p.1) p.2 - A.map g p.2)
    have hd : Tendsto d ((atTop : Filter ℕ) ×ˢ ⊤)
        (comap toWOT (𝓝 (toWOT (0 : (A.alg J).Elements))) ⊓ 𝓟 {y | ‖y.1‖ ≤ 1}) := by
      refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (.of_forall fun p => ?_)⟩
      · rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
        intro a b
        rw [Metric.tendsto_nhds]
        intro δ hδ
        refine ((h f g (tendstoSmooth_iff_tendsto.2 hf) b a δ hδ).prod_inl ⊤).mono fun p hp => ?_
        have e : ⟪b, (toWOT (d p)) a⟫_ℂ - ⟪b, (toWOT (0 : (A.alg J).Elements)) a⟫_ℂ =
            2⁻¹ * (⟪b, (A.map (f p.1) p.2).1 a⟫_ℂ - ⟪b, (A.map g p.2).1 a⟫_ℂ) := by
          change ⟪b, (2⁻¹ : ℂ) • ((A.map (f p.1) p.2).1 a - (A.map g p.2).1 a)⟫_ℂ - ⟪b, 0⟫_ℂ = _
          rw [inner_zero_right, sub_zero, inner_smul_right, inner_sub_right]
        rw [dist_eq_norm]
        refine (congrArg norm e).trans_lt ?_
        rw [norm_mul, norm_inv, Complex.norm_two]
        linarith [hp p.2.1 p.2.2]
      · change ‖(2⁻¹ : ℂ) • ((A.map (f p.1) p.2).1 - (A.map g p.2).1)‖ ≤ 1
        rw [norm_smul, norm_inv, Complex.norm_two]
        linarith [norm_sub_le (A.map (f p.1) p.2).1 (A.map g p.2).1,
          ((A.map_normal (f p.1)).1 p.2).trans p.2.2, ((A.map_normal g).1 p.2).trans p.2.2]
    have key := (hφ 0 (by simp)).comp hd
    rw [map_zero, Metric.tendsto_nhds] at key
    filter_upwards [(key (ε / 2) (half_pos hε)).curry] with n hn x
    have h₁ : ‖φ ((2⁻¹ : ℂ) • (A.map (f n) x - A.map g x)) - 0‖ < ε / 2 :=
      (dist_eq_norm _ _).symm.trans_lt (eventually_top.1 hn x)
    change dist (φ (A.map g x)) (φ (A.map (f n) x)) < ε
    rw [map_smul, map_sub, sub_zero, norm_smul, norm_inv, Complex.norm_two] at h₁
    rw [dist_comm, dist_eq_norm]
    linarith
  · intro h f g hf ξ η ε hε
    let φ : (A.alg J).Elements →ₗ[ℂ] ℂ :=
      { toFun := fun x => ⟪ξ, x.1 η⟫_ℂ
        map_add' := fun x y => inner_add_right ξ (x.1 η) (y.1 η)
        map_smul' := fun c x => inner_smul_right ξ (x.1 η) c }
    have hφ : ∀ x : (A.alg J).Elements, ‖x.1‖ ≤ 1 →
        Tendsto φ (comap toWOT (𝓝 (toWOT x)) ⊓ 𝓟 {y | ‖y.1‖ ≤ 1}) (𝓝 (φ x)) := fun x _ =>
      (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
        (tendsto_comap (f := toWOT) (x := 𝓝 (toWOT x))) η ξ).mono_left inf_le_left
    have key := ((h φ hφ).tendsto g).comp (tendstoSmooth_iff_tendsto.1 hf)
    rw [UniformFun.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff] at key
    filter_upwards [key ε hε] with n hn x hx
    exact ((dist_eq_norm _ _).symm.trans (dist_comm _ _)).trans_le (hn ⟨x, hx⟩).le

end Checks.NetContinuity
