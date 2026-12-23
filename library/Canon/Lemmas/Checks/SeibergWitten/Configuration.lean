/-
The configurations of a spin-c structure are those of the frame model.
-/
import Canon.Lemmas.Checks.SeibergWitten.SpincConnection
import Canon.Lemmas.Manifold.FrameHodge.Operator

/-!
# The configurations of a spin-c structure

Let `S` be the spinor bundle of a spin-c structure on a closed three-manifold with an orthonormal
frame.  The configurations are the pairs of a section of `S` and a spin-c connection.  By the gauge
fields of the connections the smooth ones are elements of `SeibergWitten.Configuration`, and they
are dense there: this space is the completion of Sobolev class `L²_1`.

## Main definitions and results

* `Checks.SeibergWitten.configuration h hs ha`: the configuration of the frame model.
* `Checks.SeibergWitten.configuration_injective`: it determines the section and the gauge field.
* `Checks.SeibergWitten.denseRange_configuration`: the smooth configurations are dense.
-/

open Bundle Set Quaternion Manifold SeibergWitten MeasureTheory Manifold.FrameHodge
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)] [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x}
  {u : (x : M) → TangentSpace I x} {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x}

/-- A smooth function is determined by its element of `L²_1`. -/
theorem smoothJet_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (he : IsLocalFrameOn I E ∞ e univ) {f f' : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    (hf' : ContMDiff I 𝓘(ℝ, V) ∞ f') (heq : smoothJet he hf = smoothJet he hf') : f = f' := by
  have := isOpenPosMeasure_frameVolume he
  refine (hf.continuous.ae_eq_iff_eq (frameVolume e) hf'.continuous).1 ?_
  filter_upwards [coeFn_smoothJet he hf, coeFn_smoothJet he hf'] with x hx hx'
  rw [heq, hx'] at hx
  exact (congrArg Prod.fst hx).symm

/-- The configuration of the frame model that belongs to the section `s` and the gauge field `a`. -/
def configuration (h : IsFrameModel F he c u Φ) {s : (x : M) → S x} (hs : CMDiff ∞ (T% s))
    {a : M → Fin 3 → ℝ} (ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a) : Configuration he :=
  smoothJet he ((h.contMDiff_symm hs).prodMk_space ha)

/-- Different sections and gauge fields give different configurations. -/
theorem configuration_injective (h : IsFrameModel F he c u Φ) {s s' : (x : M) → S x}
    (hs : CMDiff ∞ (T% s)) (hs' : CMDiff ∞ (T% s')) {a a' : M → Fin 3 → ℝ}
    (ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (ha' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a')
    (heq : configuration h hs ha = configuration h hs' ha') : s = s' ∧ a = a' := by
  have h1 := smoothJet_injective he _ _ heq
  exact ⟨funext fun x => (Φ x).symm.injective (congrArg Prod.fst (congrFun h1 x)),
    funext fun x => congrArg Prod.snd (congrFun h1 x)⟩

/-- **The configurations are limits of smooth sections and gauge fields.** -/
theorem denseRange_configuration (h : IsFrameModel F he c u Φ) :
    DenseRange fun p : {s : (x : M) → S x // CMDiff ∞ (T% s)} ×
      {a : M → Fin 3 → ℝ // ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a} => configuration h p.1.2 p.2.2 := by
  intro C
  obtain ⟨w, hw, hlim⟩ := exists_seq_smoothJet_tendsto he C
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
  have h1 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (w n x).1 :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp (hw n)
  have h2 : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => (w n x).2 :=
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp (hw n)
  refine ⟨(⟨fun x => Φ x (w n x).1, (h.contMDiff_iff _).2 h1⟩, ⟨_, h2⟩), ?_⟩
  simp [configuration]

end Checks.SeibergWitten
