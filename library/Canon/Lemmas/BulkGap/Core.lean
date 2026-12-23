/-
The local elements are a core of the generator of the dynamics.
-/
import Canon.Lemmas.BulkGap.Dynamics

/-!
# The local elements as a core

The commutators of local elements with the Hamiltonian determine the generator of the dynamics: its
graph is the closure of the pairs `(a, i [H, a])` with local `a`.  For short times the orbit of a
local element is a power series of local elements, so the dynamics preserves this closure, and the
time averages of an orbit lead from the closure to the whole graph.

* `ComparisonTheorems.BulkGap.localGraph`: the graph of `[H, ·]` on local elements.
* `ComparisonTheorems.BulkGap.mem_closure_localGraph`: the graph of the generator is in its closure.
-/

open Filter Topology Quantum.Lattice MeasureTheory
open scoped Nat

namespace ComparisonTheorems.BulkGap

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {Φ : ∀ X : Finset V, VolumeOp d X} {N : ℕ}
  {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The pairs of a local element and the limit of its commutators with the Hamiltonians. -/
def localGraph (hι : IsQuasiLocalAlgebra d ι) (Φ : ∀ X : Finset V, VolumeOp d X) :
    Submodule ℂ (A × A) where
  carrier := {p | (∃ X, p.1 ∈ localRange ι X) ∧
    Tendsto (fun Λ => commutatorMap (ι Λ (volumeHamiltonian Φ Λ)) p.1) atTop (𝓝 p.2)}
  zero_mem' := ⟨⟨∅, zero_mem _⟩, by simp⟩
  add_mem' := by
    rintro p q ⟨⟨X, hX⟩, hp⟩ ⟨⟨Y, hY⟩, hq⟩
    refine ⟨⟨X ∪ Y, add_mem (hι.monotone_localRange Finset.subset_union_left hX)
      (hι.monotone_localRange Finset.subset_union_right hY)⟩, ?_⟩
    simpa only [Prod.fst_add, Prod.snd_add, map_add] using hp.add hq
  smul_mem' := by
    rintro z p ⟨⟨X, hX⟩, hp⟩
    refine ⟨⟨X, SMulMemClass.smul_mem z hX⟩, ?_⟩
    simpa only [Prod.smul_fst, Prod.smul_snd, map_smul] using hp.const_smul z

variable {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ)
include hτ

/-- The dynamics starts at the identity. -/
theorem dynamics_zero (a : A) : τ 0 a = a :=
  EquivLike.injective (τ 0) (by rw [← hτ.apply_add, add_zero])

/-- The derivative of an orbit at any time. -/
theorem hasDerivAt_dynamics {a b : A} (h : HasDerivAt (fun t => τ t a) b 0) (s : ℝ) :
    HasDerivAt (fun t => τ t a) (τ s b) s := by
  have h1 : HasDerivAt (fun t => τ (t - s) a) b s := by
    simpa using (show HasDerivAt (fun t => τ t a) b (s - s) by rwa [sub_self]).comp_sub_const s s
  have h2 := ((τ s : A →+ A).toRealLinearMap
    (StarAlgEquiv.isometry (τ s)).continuous).hasFDerivAt.comp_hasDerivAt s h1
  refine h2.congr_of_eventuallyEq (.of_forall fun t => ?_)
  show τ t a = τ s (τ (t - s) a)
  rw [← hτ.apply_add, add_sub_cancel]

variable (hΦ : IsShortRange Φ N) {M : ℝ} (hM : ∀ X, ‖Φ X‖ ≤ M)
include hΦ hM

/-- The dynamics preserves the closure of the local graph. -/
theorem prodMk_mem_closure_localGraph (t : ℝ) {p : A × A}
    (hp : p ∈ (localGraph hτ.isQuasiLocalAlgebra Φ).topologicalClosure) :
    (τ t p.1, τ t p.2) ∈ (localGraph hτ.isQuasiLocalAlgebra Φ).topologicalClosure := by
  set 𝒢 := localGraph hτ.isQuasiLocalAlgebra Φ
  obtain ⟨r, hr, h⟩ := exists_forall_hasSum hτ hΦ hM
  have hlocal : ∀ t : ℝ, |t| < r → ∀ p ∈ 𝒢, (τ t p.1, τ t p.2) ∈ 𝒢.topologicalClosure := by
    rintro t ht ⟨a, b⟩ ⟨⟨X, ha⟩, hb⟩
    obtain ⟨c, h0, hc⟩ := exists_iterates hτ.isQuasiLocalAlgebra hΦ ha
    have h1 : c 1 = b := tendsto_nhds_unique
      (tendsto_const_nhds.congr' ((hc 0).2.mono fun Λ hΛ => by rw [← hΛ, h0])) hb
    obtain ⟨Y, hY⟩ := (hc 1).1
    refine mem_closure_of_tendsto ((h t ht X a ha c h0 fun n => (hc n).2).prodMk
      (h t ht Y b (h1 ▸ hY) (fun n => c (n + 1)) h1 fun n => (hc (n + 1)).2))
      (.of_forall fun s => sum_mem fun n _ => 𝒢.smul_mem ((n ! : ℂ)⁻¹ * (Complex.I * t) ^ n)
        (x := (c n, c (n + 1))) ⟨(hc n).1, tendsto_const_nhds.congr' ?_⟩)
    exact (hc n).2.mono fun Λ hΛ => hΛ.symm
  refine forall_of_short (p := fun t => ∀ p ∈ 𝒢.topologicalClosure,
    (τ t p.1, τ t p.2) ∈ 𝒢.topologicalClosure) hr (fun t ht => ?_) (fun s t hs ht p hp => ?_) t p hp
  · have hcont := (StarAlgEquiv.isometry (τ t)).continuous
    exact closure_minimal (t := {p : A × A | (τ t p.1, τ t p.2) ∈ 𝒢.topologicalClosure})
      (hlocal t ht) (𝒢.isClosed_topologicalClosure.preimage (by fun_prop))
  · simpa only [hτ.apply_add] using hs _ (ht p hp)

/-- The time averages of the orbit of a local element are in the closure of the local graph. -/
theorem integral_mem_closure_localGraph {X : Finset V} {x : A} (hx : x ∈ localRange ι X) (ε : ℝ) :
    (∫ s in (0 : ℝ)..ε, τ s x, -Complex.I • (τ ε x - x)) ∈
      (localGraph hτ.isQuasiLocalAlgebra Φ).topologicalClosure := by
  set 𝒢 := (localGraph hτ.isQuasiLocalAlgebra Φ).topologicalClosure
  have hcomplete : CompleteSpace 𝒢 := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨Y, c, -, hc⟩ := exists_commutator_eq hτ.isQuasiLocalAlgebra hΦ hx
  have hlim := tendsto_const_nhds.congr' (hc.mono fun Λ hΛ => hΛ.symm)
  have hp : (x, c) ∈ 𝒢 := Submodule.le_topologicalClosure _ ⟨⟨X, hx⟩, hlim⟩
  let f : ℝ → 𝒢 := fun s => ⟨(τ s x, τ s c), prodMk_mem_closure_localGraph hτ hΦ hM s hp⟩
  have hf : Continuous f := ((hτ.continuous x).prodMk (hτ.continuous c)).subtype_mk _
  have h1 := ((ContinuousLinearMap.fst ℂ A A).comp 𝒢.subtypeL).intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := volume) 0 ε)
  have h2 := ((ContinuousLinearMap.snd ℂ A A).comp 𝒢.subtypeL).intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := volume) 0 ε)
  have h3 : ∫ s in (0 : ℝ)..ε, τ s c = -Complex.I • (τ ε x - x) := by
    obtain ⟨y, rfl : ι X y = x⟩ := hx
    have hd := (analyticOnNhd_dynamics hτ hΦ hM hlim).2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -Complex.I • τ s (ι X y))
      (fun s _ => ((hasDerivAt_dynamics hτ hd s).const_smul (-Complex.I)).congr_deriv ?_)
      ((hτ.continuous c).intervalIntegrable 0 ε), ← smul_sub, dynamics_zero hτ]
    rw [← map_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have h4 : (∫ s in (0 : ℝ)..ε, τ s x, ∫ s in (0 : ℝ)..ε, τ s c) =
      ((∫ s in (0 : ℝ)..ε, f s : 𝒢) : A × A) := Prod.ext h1 h2
  rw [← h3, h4]
  exact Subtype.prop _

/-- **The local elements are a core.**  A pair `(a, b)` with `i b` the derivative of the orbit of
`a` is a limit of pairs of local elements and the limits of their commutators with the
Hamiltonians. -/
theorem mem_closure_localGraph {a b : A} (h : HasDerivAt (fun t => τ t a) (Complex.I • b) 0) :
    (a, b) ∈ closure {p : A × A | ∃ (X : Finset V) (x : VolumeOp d X) (c : A),
      Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X x -
        ι X x * ι Λ (volumeHamiltonian Φ Λ)) atTop (𝓝 c) ∧ (ι X x, c) = p} := by
  refine closure_mono (s := localGraph hτ.isQuasiLocalAlgebra Φ) ?_ ?_
  · rintro ⟨_, c⟩ ⟨⟨X, x, rfl⟩, hc⟩
    exact ⟨X, x, c, hc, rfl⟩
  set 𝒢 := (localGraph hτ.isQuasiLocalAlgebra Φ).topologicalClosure
  have hclosed : IsClosed (𝒢 : Set (A × A)) := Submodule.isClosed_topologicalClosure _
  let G : ℝ → A × A := fun ε => (∫ s in (0 : ℝ)..ε, τ s a, -Complex.I • (τ ε a - a))
  have hG : ∀ ε, G ε ∈ 𝒢 := fun ε => by
    let J : A →+ A :=
      { toFun := fun x => ∫ s in (0 : ℝ)..ε, τ s x
        map_zero' := by simp
        map_add' := fun x y => by
          simp only [map_add]
          exact intervalIntegral.integral_add ((hτ.continuous x).intervalIntegrable 0 ε)
            ((hτ.continuous y).intervalIntegrable 0 ε) }
    have hJ : Continuous J := AddMonoidHomClass.continuous_of_bound J |ε - 0| fun x =>
      (intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
        (StarAlgEquiv.norm_map (τ s) x).le).trans_eq (mul_comm _ _)
    have hε := (StarAlgEquiv.isometry (τ ε)).continuous
    refine closure_minimal (t := {x | (J x, -Complex.I • (τ ε x - x)) ∈ 𝒢}) (fun x hx => ?_)
      (hclosed.preimage (by fun_prop)) (hτ.isQuasiLocalAlgebra.dense_localRange a)
    obtain ⟨X, hx⟩ := Set.mem_iUnion.1 hx
    exact integral_mem_closure_localGraph hτ hΦ hM hx ε
  have hd : HasDerivAt G (a, b) 0 := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      ((hτ.continuous a).intervalIntegrable (μ := volume) 0 0)
      ((hτ.continuous a).stronglyMeasurableAtFilter _ _) (hτ.continuous a).continuousAt
    refine (h1.prodMk ((h.sub_const a).const_smul (-Complex.I))).congr_deriv ?_
    rw [dynamics_zero hτ, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  refine hclosed.mem_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.1 hd) (.of_forall fun t => ?_)
  rw [← Complex.coe_smul]
  exact 𝒢.smul_mem _ (𝒢.sub_mem (hG _) (hG 0))

end ComparisonTheorems.BulkGap
