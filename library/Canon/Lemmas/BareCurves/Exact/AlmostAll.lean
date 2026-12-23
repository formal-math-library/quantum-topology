/-
Lemmas only: almost all thresholds of the coefficients are good.
-/
import Canon.Lemmas.BareCurves.Exact.Simple
import Canon.Lemmas.BareCurves.Position.Defects
import Canon.Lemmas.BareCurves.Position.Diffeomorph
import Canon.Lemmas.BareCurves.Position.MovingNodes
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# Almost all thresholds are good

The coefficients of the curves of a chart are to be given by a Lipschitz function `f`, up to a
constant `τ`.  For almost all `τ` the solutions are in general position.

## Main results

* `BareCurves.SolutionChart.ae_defects_eq_empty`: there is one kind of defects less.
* `BareCurves.SolutionChart.ae_nodes_eq_empty`: the curves are clean and regular, if there is no
  other parameter.
* `BareCurves.SolutionChart.ae_isMovingNode`: the nodes come apart, if there is one.
-/

open Filter Function Manifold MeasureTheory Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- What holds almost everywhere holds for almost all values of a linear map onto the space. -/
private theorem ae_comp_of_surjective {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P]
    [BorelSpace P] {ν : Measure P} [ν.IsAddHaarMeasure] {L : V →ₗ[ℝ] P} (hL : Surjective L)
    {p : P → Prop} (h : ∀ᵐ c ∂ν, p c) : ∀ᵐ τ ∂μ, p (L τ) := by
  obtain ⟨s, hs, hsm, hs0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ((ae_comp_linearMap_mem_iff L μ ν hL hsm.compl).2 (measure_eq_zero_iff_ae_notMem.1
    hs0)).mono fun τ hτ => ?_
  by_contra hp
  exact hτ (hs hp)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {N n : ℕ} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {R : Fin N → EndoField E X} {a : Labels σ J (range i) n (Fin N → ℝ)} {k : ℕ}
  (α : SolutionChart i R J₀ a k) {s : ℝ} {f : (Fin α.d → ℝ) → Fin N → ℝ}

/-- Almost all thresholds are as good as almost all right-hand sides of the equations. -/
private theorem ae_threshold {q : (Fin α.d → ℝ) → Prop} (h : ∀ᵐ c : Fin α.m → ℝ, ∀ z ∈ ball 0 s,
    (α.coeff z - f z) ∘ α.β = c → q z) : ∀ᵐ τ : Fin N → ℝ, ∀ z ∈ ball 0 s,
      (∀ j ∈ range α.β, α.coeff z j = f z j - τ j) → q z := by
  let L : (Fin N → ℝ) →ₗ[ℝ] Fin α.m → ℝ := -LinearMap.funLeft ℝ ℝ α.β
  have hL : Surjective L := fun c =>
    ⟨extend α.β (-c) 0, funext fun j => by simp [L, α.β.injective.extend_apply]⟩
  filter_upwards [ae_comp_of_surjective hL h] with τ hτ z hz h
  exact hτ z hz (funext fun j => by simp [L, h])

/-- The same with one more equation. -/
private theorem ae_threshold_prod {j₀ : Fin N} (hj₀ : j₀ ∉ range α.β) {q : (Fin α.d → ℝ) → Prop}
    (h : ∀ᵐ c : (Fin α.m → ℝ) × ℝ ∂Measure.addHaar, ∀ z ∈ ball 0 s,
      ((α.coeff z - f z) ∘ α.β, f z j₀) = c → q z) : ∀ᵐ τ : Fin N → ℝ, ∀ z ∈ ball 0 s,
        (∀ j ∈ range α.β, α.coeff z j = f z j - τ j) → f z j₀ = τ j₀ → q z := by
  let L : (Fin N → ℝ) →ₗ[ℝ] (Fin α.m → ℝ) × ℝ := (-LinearMap.funLeft ℝ ℝ α.β).prod (.proj j₀)
  have hL : Surjective L := fun c => ⟨extend α.β (-c.1) fun _ => c.2, Prod.ext
    (funext fun j => by simp [L, α.β.injective.extend_apply])
      (by simp [L, extend_apply' _ _ _ hj₀])⟩
  filter_upwards [ae_comp_of_surjective hL h] with τ hτ z hz h h'
  exact hτ z hz (Prod.ext (funext fun j => by simp [L, h]) h')

private theorem nonempty_nodes_iff (z : Fin α.d → ℝ) :
    (nodes i fun p => (α.v z).toFun (α.θ z p)).Nonempty ↔ (nodes i (α.v z).toFun).Nonempty := by
  rw [show (nodes i fun p => (α.v z).toFun (α.θ z p)) = _ from nodes_comp (α.θ z)]
  exact (α.θ z).surjective.nonempty_preimage

variable (hs : s ≤ α.r) (hf : LocallyLipschitzOn (ball 0 s) f)

include hs hf

/-- Linear functions of the coefficients and of `f` are Lipschitz. -/
private theorem locallyLipschitzOn_apply {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Φ : (Fin N → ℝ) × (Fin N → ℝ) →L[ℝ] P) {g : (Fin α.d → ℝ) → P}
    (hg : ∀ z, g z = Φ (α.coeff z, f z)) : LocallyLipschitzOn (ball 0 s) g := fun z hz => by
  have h1 : ContDiffOn ℝ ∞ α.coeff (ball 0 α.r) :=
    contDiffOn_const.add ((extendBy α.β).contDiff.comp_contDiffOn α.isChart.contDiffOn.snd)
  obtain ⟨K, t, ht, hK⟩ := hf hz
  obtain ⟨K', t', ht', hK'⟩ := ((h1.contDiffAt (isOpen_ball.mem_nhds
    (ball_subset_ball hs hz))).of_le (by simp)).exists_lipschitzOnWith
  rw [funext hg]
  exact ⟨_, t ∩ t', inter_mem ht (mem_nhdsWithin_of_mem_nhds ht'),
    Φ.lipschitz.comp_lipschitzOnWith ((hK'.mono inter_subset_right).prodMk
      (hK.mono inter_subset_left))⟩

private theorem locallyLipschitzOn_comp :
    LocallyLipschitzOn (ball 0 s) fun z => (α.coeff z - f z) ∘ α.β :=
  let L : (Fin N → ℝ) →L[ℝ] Fin α.m → ℝ := .pi fun j => .proj (α.β j)
  locallyLipschitzOn_apply α hs hf (L.comp (.fst ℝ _ _) - L.comp (.snd ℝ _ _)) fun _ => rfl

private theorem locallyLipschitzOn_prod (j₀ : Fin N) :
    LocallyLipschitzOn (ball 0 s) fun z => ((α.coeff z - f z) ∘ α.β, f z j₀) :=
  let L : (Fin N → ℝ) →L[ℝ] Fin α.m → ℝ := .pi fun j => .proj (α.β j)
  let L' : (Fin N → ℝ) →L[ℝ] ℝ := .proj j₀
  locallyLipschitzOn_apply α hs hf ((L.comp (.fst ℝ _ _) - L.comp (.snd ℝ _ _)).prod
    (L'.comp (.snd ℝ _ _))) fun _ => rfl

/-- **One kind of defects less**, for almost all thresholds. -/
theorem SolutionChart.ae_defects_eq_empty [T2Space X] (hT : finrank ℝ T ≤ 1) (hk : k < 6) :
    ∀ᵐ τ : Fin N → ℝ, ∀ z ∈ ball 0 s, (∀ j ∈ range α.β, α.coeff z j = f z j - τ j) →
      defects (E := E) i (α.v z).toFun k = ∅ := by
  refine ae_threshold α (((α.isMapFamily.mono isOpen_ball (ball_subset_ball hs)).ae_defects_eq_empty
    volume (locallyLipschitzOn_comp α hs hf) (k := k) ?_ (fun z hz => α.defects_eq_empty z
      (ball_subset_ball hs hz)) fun z hz Q hQ => α.hasVelocities z (ball_subset_ball hs hz) Q
        (by rwa [tests, if_pos hk])).mono fun c hc z hz hzc =>
          (defects_comp_eq_empty_iff (α.θ z)).1 (hc z hz hzc))
  rw [finrank_fin_fun, finrank_fin_fun, α.eq_finrank]
  omega

omit hs hf in
private theorem forall_defects_eq_empty (hk : k = 6) {z : Fin α.d → ℝ} (hz : z ∈ ball 0 α.r)
    (j : ℕ) : defects (E := E) i (fun p => (α.v z).toFun (α.θ z p)) j = ∅ := by
  obtain hj | hj := lt_or_ge j 6
  · exact α.defects_eq_empty z hz j (hk ▸ hj)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rfl

omit hs hf in
private theorem hasVelocities_nodes (hk : k = 6) {z : Fin α.d → ℝ} (hz : z ∈ ball 0 α.r) :
    HasVelocities (E := E) i (fun z p => (α.v z).toFun (α.θ z p)) z
      (nodes i fun p => (α.v z).toFun (α.θ z p)) :=
  α.hasVelocities z hz _ (by simp [tests, hk])

omit hf in
/-- Curves without nodes, for almost all right-hand sides of enough equations. -/
private theorem ae_nodes {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]
    {y : (Fin α.d → ℝ) → P} (hy : LocallyLipschitzOn (ball 0 s) y)
    (hd : finrank ℝ (Fin α.d → ℝ) ≤ finrank ℝ P) (hk : k = 6) :
    ∀ᵐ c ∂μ, ∀ z ∈ ball 0 s, y z = c → nodes i (α.v z).toFun = ∅ := by
  have hU := ball_subset_ball (x := (0 : Fin α.d → ℝ)) hs
  refine ((α.isMapFamily.mono isOpen_ball hU).ae_nodes_eq_empty μ hy hd (fun z hz =>
    forall_defects_eq_empty α hk (hU hz)) fun z hz => hasVelocities_nodes α hk (hU hz)).mono
      fun c hc z hz hzc => ?_
  rw [← not_nonempty_iff_eq_empty, ← nonempty_nodes_iff α z, hc z hz hzc]
  exact not_nonempty_empty

/-- **Clean curves** at which the coefficients determine the parameter, for almost all thresholds,
if there is no other parameter. -/
theorem SolutionChart.ae_nodes_eq_empty (hT : finrank ℝ T = 0) (hk : k = 6) :
    ∀ᵐ τ : Fin N → ℝ, ∀ z ∈ ball 0 s, (∀ j ∈ range α.β, α.coeff z j = f z j - τ j) →
      nodes i (α.v z).toFun = ∅ ∧ (∀ j ∉ range α.β, f z j ≠ τ j) ∧
        ∃ B : (Fin α.d → ℝ) ≃L[ℝ] (Fin α.m → ℝ), HasFDerivAt (fun z => (α.coeff z - f z) ∘ α.β)
          (B : (Fin α.d → ℝ) →L[ℝ] Fin α.m → ℝ) z := by
  have hd : finrank ℝ (Fin α.d → ℝ) = finrank ℝ (Fin α.m → ℝ) := by
    rw [finrank_fin_fun, finrank_fin_fun, α.eq_finrank, hT, zero_add]
  have h1 := ae_nodes α hs volume (locallyLipschitzOn_comp α hs hf) hd.le hk
  have h2 := ae_forall_exists_hasFDerivAt volume isOpen_ball (locallyLipschitzOn_comp α hs hf) hd
  have h3 (j : Fin N) (hj : j ∉ range α.β) := ae_threshold_prod α hj (q := fun _ => False)
    ((ae_forall_apply_ne Measure.addHaar (locallyLipschitzOn_prod α hs hf j) (Q := Unit)
      (T := ball 0 s ×ˢ univ) (fun x hx => hx.1) fun x hx =>
        ⟨⟨0, 0, 0, 0, univ, univ, isOpen_univ, contDiffOn_const, fun _ _ _ _ =>
          ⟨0, Subsingleton.elim _ _⟩, fun _ _ => ⟨trivial, rfl⟩⟩, univ_mem, by
            rw [finrank_prod, ← hd]
            simp⟩).mono fun c hc z hz hzc => hc (z, ()) ⟨hz, trivial⟩ hzc)
  filter_upwards [ae_threshold α h1, ae_threshold α h2, ae_all_iff.2 fun j =>
    Filter.eventually_all.2 (h3 j)] with τ h1 h2 h3 z hz h
  exact ⟨h1 z hz h, fun j hj => h3 j hj z hz h, h2 z hz h⟩

/-- **Nodes that come apart**, for almost all thresholds, if there is one parameter more. -/
theorem SolutionChart.ae_isMovingNode [FiniteDimensional ℝ E] [T2Space X] [IsManifold (𝓡 3) ∞ M]
    (hT : finrank ℝ T = 1) (hk : k = 6) :
    ∀ᵐ τ : Fin N → ℝ, ∀ z ∈ ball 0 s, (∀ j ∈ range α.β, α.coeff z j = f z j - τ j) →
      (nodes i (α.v z).toFun).Nonempty → (∀ j ∉ range α.β, f z j ≠ τ j) ∧
        ∃ B : (Fin α.d → ℝ) →L[ℝ] (Fin α.m → ℝ), Surjective B ∧
          HasFDerivWithinAt (fun z => (α.coeff z - f z) ∘ α.β) B
            {z | (nodes i (α.v z).toFun).Nonempty} z ∧
          ∀ b ≠ 0, B b = 0 → IsMovingNode i (fun p => (α.v z).toFun (α.θ z p))
            (familyVelocity E (fun z p => (α.v z).toFun (α.θ z p)) z b) := by
  have hU := ball_subset_ball (x := (0 : Fin α.d → ℝ)) hs
  have hd : finrank ℝ (Fin α.d → ℝ) = finrank ℝ (Fin α.m → ℝ) + 1 := by
    rw [finrank_fin_fun, finrank_fin_fun, α.eq_finrank, hT, add_comm]
  have h1 := (α.isMapFamily.mono isOpen_ball hU).ae_exists_hasFDerivWithinAt volume
    (locallyLipschitzOn_comp α hs hf) hd (fun z hz => forall_defects_eq_empty α hk (hU hz))
      fun z hz => hasVelocities_nodes α hk (hU hz)
  have h2 (j : Fin N) (hj : j ∉ range α.β) := ae_threshold_prod α hj
    (ae_nodes α hs Measure.addHaar (locallyLipschitzOn_prod α hs hf j) (by
      rw [finrank_prod, hd, finrank_self]) hk)
  simp only [nonempty_nodes_iff] at h1
  filter_upwards [ae_threshold α h1, ae_all_iff.2 fun j => Filter.eventually_all.2 (h2 j)] with
    τ h1 h2 z hz h h3
  exact ⟨fun j hj h4 => h3.ne_empty (h2 j hj z hz h h4), h1 z hz h h3⟩

end BareCurves
