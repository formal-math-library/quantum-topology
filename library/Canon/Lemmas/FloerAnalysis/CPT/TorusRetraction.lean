/-
Retractions onto embedded tori and short paths in a manifold with two tori.
-/
import Canon.Lemmas.FloerAnalysis.CPT.TwoTargetPaths
import Canon.Lemmas.Manifold.SmoothRetraction
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Tietze

/-!
# Short paths in a manifold with two tori

An embedded torus in a finite-dimensional space is a retract of a neighbourhood, by the Tietze
extension theorem.  A compact manifold is a retract of a neighbourhood in a Euclidean space.
Hence in a compact manifold with two embedded tori there are short paths between nearby points
that respect both tori.
-/

open Set Topology Filter unitInterval
open scoped Manifold ContDiff

namespace FloerAnalysis.CPT

/-- An embedded torus in a finite-dimensional space has a continuous map of the space that fixes
it and sends a neighbourhood of it into it. -/
theorem exists_retraction_torus {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : C(ι → Circle, V)) (hf : Function.Injective f) :
    ∃ (ρ : C(V, V)) (U : Set V), IsOpen U ∧ range f ⊆ U ∧ MapsTo ρ U (range f) ∧
      ∀ v ∈ range f, ρ v = v := by
  have hemb : IsClosedEmbedding f := f.continuous.isClosedEmbedding hf
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension'
    hemb (⟨fun z k => ((z k : Circle) : ℂ), by fun_prop⟩ : C(ι → Circle, ι → ℂ))
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : Set V, U₀ = {v | ∀ k, F v k ≠ 0} := ⟨_, rfl⟩
  have hU₀open : IsOpen U₀ := by
    rw [hU₀, ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_ne.preimage (by fun_prop)
  have hFf : ∀ z k, F (f z) k = (z k : ℂ) := fun z k => congrFun (congrFun hF z) k
  have hsub : range f ⊆ U₀ := by
    rintro _ ⟨z, rfl⟩
    rw [hU₀]
    intro k
    simp [hFf]
  obtain ⟨W, hWopen, hfW, hWU⟩ := normal_exists_closure_subset hemb.isClosed_range hU₀open hsub
  have hne : ∀ (v : closure W) k, F v k ≠ 0 := fun v k => by
    have h := hWU v.2
    rw [hU₀] at h
    exact h k
  let nrm : C(closure W, ι → Circle) :=
    ⟨fun v k => ⟨F v k / (‖F v k‖ : ℂ), by simp [Submonoid.unitSphere, hne v k]⟩, by
      refine continuous_pi fun k => Continuous.subtype_mk (Continuous.div ?_ ?_ fun v => ?_) _
      · fun_prop
      · fun_prop
      · simpa using hne v k⟩
  obtain ⟨ρ, hρ⟩ := (f.comp nrm).exists_restrict_eq isClosed_closure
  refine ⟨ρ, W, hWopen, hfW, fun v hv => ?_, ?_⟩
  · exact ⟨nrm ⟨v, subset_closure hv⟩, (DFunLike.congr_fun hρ ⟨v, subset_closure hv⟩).symm⟩
  · rintro _ ⟨z, rfl⟩
    have h := DFunLike.congr_fun hρ ⟨f z, subset_closure (hfW ⟨z, rfl⟩)⟩
    refine h.trans (congrArg f (funext fun k => ?_))
    apply Subtype.ext
    change F (f z) k / (‖F (f z) k‖ : ℂ) = (z k : ℂ)
    rw [hFf, show ‖(z k : ℂ)‖ = 1 from Circle.norm_coe _]
    simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [CompactSpace X] [T2Space X] [Nonempty X]

/-- A compact manifold is a retract of an open subset of a Euclidean space, whatever its
finite-dimensional model. -/
theorem exists_retraction_manifold {n : ℕ} (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ (N : ℕ) (e : X → EuclideanSpace ℝ (Fin N)) (U : Set (EuclideanSpace ℝ (Fin N)))
      (r : EuclideanSpace ℝ (Fin N) → X), Continuous e ∧ IsOpen U ∧ ContinuousOn r U ∧
        (∀ x, e x ∈ U) ∧ ∀ x, r (e x) = x := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) E :=
    L.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X :=
    ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) E X
  have : IsManifold (𝓡 n) ∞ X := by
    refine isManifold_of_contDiffOn (𝓡 n) ∞ X ?_
    rintro _ _ ⟨φ, hφ, c, hc, rfl⟩ ⟨ψ, hψ, c', hc', rfl⟩
    rw [OpenPartialHomeomorph.singletonChartedSpace_mem_atlas_eq _ _ c hc,
      OpenPartialHomeomorph.singletonChartedSpace_mem_atlas_eq _ _ c' hc']
    have h : ContDiffOn ℝ ∞ (φ.symm ≫ₕ ψ) (φ.symm ≫ₕ ψ).source := by
      have hc := ((contDiffGroupoid ∞ 𝓘(ℝ, E)).compatible hφ hψ).1
      simpa [contDiffPregroupoid] using hc
    refine ((L.contDiff.comp_contDiffOn (h.comp L.symm.contDiff.contDiffOn fun v hv => ?_)).congr
      fun v _ => ?_)
    · simpa using hv.1
    · simp
  obtain ⟨N, e, U, r, he, hU, hr, hmem, hinv⟩ := Manifold.exists_smooth_retraction (n := n) (M := X)
  exact ⟨N, e, U, r, he.continuous, hU, hr.continuousOn, hmem, hinv⟩

/-- **Short paths in a manifold with two tori.**  In a compact manifold with two embedded tori,
nearby points `p`, `q` are joined by paths `τ ↦ h (s, τ, p, q)`, continuous in all the variables,
constant for `p = q`, and lying in the second torus for `s = 0`, in the first for `s = 1`, when
both ends do. -/
theorem exists_twoTargetPaths_tori [FiniteDimensional ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (fa : C(ι → Circle, X)) (ha : Function.Injective fa)
    (fb : C(κ → Circle, X)) (hb : Function.Injective fb) :
    ∃ (N : Set (X × X)) (h : I × I × X × X → X),
      IsOpen N ∧ (∀ x, (x, x) ∈ N) ∧ ContinuousOn h {a | a.2.2 ∈ N} ∧
      (∀ s p q, (p, q) ∈ N → h (s, 0, p, q) = p ∧ h (s, 1, p, q) = q) ∧
      (∀ s τ x, h (s, τ, x, x) = x) ∧
      (∀ τ p q, (p, q) ∈ N → p ∈ range fb → q ∈ range fb → h (0, τ, p, q) ∈ range fb) ∧
      ∀ τ p q, (p, q) ∈ N → p ∈ range fa → q ∈ range fa → h (1, τ, p, q) ∈ range fa := by
  obtain ⟨n, ⟨L⟩⟩ : ∃ n, Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ⟨Module.finrank ℝ E, ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩⟩
  obtain ⟨N, e, U, r, he, hU, hr, hmem, hinv⟩ := exists_retraction_manifold (X := X) L
  have hinj : Function.Injective e := Function.LeftInverse.injective hinv
  obtain ⟨ρa, Ua, hUa, haU, hρa, hfa⟩ :=
    exists_retraction_torus ((⟨e, he⟩ : C(X, _)).comp fa) (hinj.comp ha)
  obtain ⟨ρb, Ub, hUb, hbU, hρb, hfb⟩ :=
    exists_retraction_torus ((⟨e, he⟩ : C(X, _)).comp fb) (hinj.comp hb)
  refine exists_twoTargetPaths he hU hr hmem hinv (isCompact_range fa.continuous).isClosed
    (isCompact_range fb.continuous).isClosed ρa ρb hUa hUb ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact haU ⟨z, rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact hbU ⟨z, rfl⟩
  · intro v hv
    rw [← range_comp]
    exact hρa hv
  · intro v hv
    rw [← range_comp]
    exact hρb hv
  · rintro _ ⟨z, rfl⟩
    exact hfa _ ⟨z, rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact hfb _ ⟨z, rfl⟩

end FloerAnalysis.CPT
