import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Members
import Canon.Lemmas.Manifold.ClosedCriticalValues

/-!
# Preimages of families of submanifolds

The preimage of a family of submanifolds given by equations under a family of maps transverse to
its members is such a family, and its tangent spaces are the preimages of the tangent spaces.

## Main results

* `FurtherTheorems.TopologicalCobordism.IsCutOut.preimage`
* `FurtherTheorems.TopologicalCobordism.IsCutOut.span_tangentConeAt_preimage`
-/

open Set Filter Function Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.TopologicalCobordism

variable {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V']
  [InnerProductSpace ℝ V'] {P : Type*} [TopologicalSpace P] {k : ℕ} {S : Set (V × P)}
  {g : V' × P → V}

/-- The derivatives along the fibres are continuous. -/
theorem continuousOn_fibreDeriv {O : Set (V' × P)} (h : IsSmoothAlongFibres g O) :
    ContinuousOn (fibreDeriv g) O :=
  ((continuousMultilinearCurryFin1 ℝ V' V).continuous.comp_continuousOn (h.2 1)).congr
    fun q _ ↦ ContinuousLinearMap.ext fun v ↦ by simp [fibreDeriv, iteratedFDeriv_one_apply]

/-- The maps `g` are transverse to the members of `S`. -/
def IsTransverse (g : V' × P → V) (S : Set (V × P)) : Prop :=
  ∀ q, (g q, q.2) ∈ S → ∀ u, ∃ v, u - fibreDeriv g q v ∈
    Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} (g q))

variable [FiniteDimensional ℝ V] (hS : IsCutOut k S) (hg : IsSmoothAlongFibres g univ)
  (ht : IsTransverse g S)

include hS hg ht

/-- Near a point of the preimage there are equations of the preimage composed of equations. -/
theorem IsCutOut.exists_preimage_equation {q : V' × P} (hq : (g q, q.2) ∈ S) :
    ∃ (f : V × P → EuclideanSpace ℝ (Fin k)) (O : Set (V × P)) (O' : Set (V' × P)), IsOpen O ∧
      (g q, q.2) ∈ O ∧ IsSmoothAlongFibres f O ∧ (∀ q ∈ O, Surjective (fibreDeriv f q)) ∧
      (∀ q ∈ O, (q ∈ S ↔ f q = 0)) ∧ IsOpen O' ∧ q ∈ O' ∧
      (∀ q ∈ O', (g q, q.2) ∈ O ∧ fibreDeriv (fun q ↦ f (g q, q.2)) q =
        (fibreDeriv f (g q, q.2)).comp (fibreDeriv g q)) ∧
      IsSmoothAlongFibres (fun q ↦ f (g q, q.2)) O' ∧
      ∀ q ∈ O', Surjective (fibreDeriv (fun q ↦ f (g q, q.2)) q) := by
  obtain ⟨f, O, hO, hqO, hf, hs, hfS⟩ := hS _ hq
  have hc : Continuous fun q : V' × P ↦ (g q, q.2) :=
    (continuousOn_univ.1 (continuousOn_of_isSmoothAlongFibres hg)).prodMk continuous_snd
  let O₁ : Set (V' × P) := (fun q ↦ (g q, q.2)) ⁻¹' O
  have hO₁ : IsOpen O₁ := hO.preimage hc
  have hf₁ : IsSmoothAlongFibres (fun q ↦ f (g q, q.2)) O₁ :=
    isSmoothAlongFibres_comp hf (isSmoothAlongFibres_mono hg (subset_univ _)) fun _ h ↦ h
  have hd : ∀ q ∈ O₁, fibreDeriv (fun q ↦ f (g q, q.2)) q =
      (fibreDeriv f (g q, q.2)).comp (fibreDeriv g q) := fun q hq ↦
    (HasFDerivAt.comp (g := fun e ↦ f (e, q.2)) q.1
      ((hf.1 _ hq).differentiableAt (by simp)).hasFDerivAt
      ((hg.1 q trivial).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hsq : Surjective (fibreDeriv (fun q ↦ f (g q, q.2)) q) := fun y ↦ by
    obtain ⟨u, rfl⟩ := hs _ hqO y
    obtain ⟨v, hv⟩ := ht q hq u
    rw [span_tangentConeAt_slice hO hf hs hfS hqO hq] at hv
    refine ⟨v, ?_⟩
    rw [hd q hqO]
    exact (sub_eq_zero.1 ((map_sub _ _ _).symm.trans hv)).symm
  obtain ⟨O₂, hO₂, hO₂o, hqO₂⟩ := _root_.eventually_nhds_iff.1
    (((continuousOn_fibreDeriv hf₁).continuousAt (hO₁.mem_nhds hqO)).eventually
      (ClosedCriticalValues.eventually_surjective hsq))
  exact ⟨f, O, O₁ ∩ O₂, hO, hqO, hf, hs, hfS, hO₁.inter hO₂o, ⟨hqO, hqO₂⟩,
    fun q hq ↦ ⟨hq.1, hd q hq.1⟩, isSmoothAlongFibres_mono hf₁ inter_subset_left,
    fun q hq ↦ hO₂ q hq.2⟩

/-- **Transverse preimages** of families given by equations are given by equations. -/
theorem IsCutOut.preimage : IsCutOut k {q | (g q, q.2) ∈ S} := fun q hq ↦ by
  obtain ⟨f, O, O', -, -, -, -, hfS, hO', hq', hd, hf, hs⟩ :=
    hS.exists_preimage_equation hg ht hq
  exact ⟨_, O', hO', hq', hf, hs, fun q hq ↦ hfS _ (hd q hq).1⟩

/-- The tangent spaces of the preimage are the preimages of the tangent spaces. -/
theorem IsCutOut.span_tangentConeAt_preimage [FiniteDimensional ℝ V'] {q : V' × P}
    (hq : (g q, q.2) ∈ S) :
    Submodule.span ℝ (tangentConeAt ℝ {e | (g (e, q.2), q.2) ∈ S} q.1) =
      (Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} (g q))).comap
        (fibreDeriv g q).toLinearMap := by
  obtain ⟨f, O, O', hO, hqO, hf, hs, hfS, hO', hq', hd, hf', hs'⟩ :=
    hS.exists_preimage_equation hg ht hq
  rw [span_tangentConeAt_slice hO hf hs hfS hqO hq]
  refine (span_tangentConeAt_slice (S := {q | (g q, q.2) ∈ S}) hO' hf' hs'
    (fun q hq ↦ hfS _ (hd q hq).1) hq' hq).trans ?_
  rw [(hd q hq').2]
  rfl

end FurtherTheorems.TopologicalCobordism
