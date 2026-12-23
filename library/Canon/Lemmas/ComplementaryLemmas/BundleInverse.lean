/-
Inverses of differentiable maps of vector bundles.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Inverses of differentiable maps of vector bundles

A differentiable map from a vector bundle of finite rank to a fixed space that is an isomorphism on
every fibre trivialises the bundle: the sections that it makes constant are differentiable. So two
such maps differ by linear isomorphisms that depend differentiably on the point.

* `mdifferentiable_symm`: these sections are differentiable.
* `mdifferentiable_comp_symm`: so are the matrix entries of the comparison of two such maps.
-/

open Bundle Filter
open scoped Manifold Topology ContDiff

noncomputable section

namespace ComplementaryLemmas.BundleInverse

variable {𝕜 EB HB B F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 F]

/-- Linear maps that depend differentiably on a point vector by vector do so as linear maps. -/
theorem mdifferentiableAt_of_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {A : B → F →L[𝕜] W} {b₀ : B} (h : ∀ y, MDifferentiableAt IB 𝓘(𝕜, W) (fun b => A b y) b₀) :
    MDifferentiableAt IB 𝓘(𝕜, F →L[𝕜] W) A b₀ := by
  let v := Module.finBasis 𝕜 F
  let c i : W →L[𝕜] F →L[𝕜] W :=
    ContinuousLinearMap.smulRightL 𝕜 F W (LinearMap.toContinuousLinearMap (v.coord i))
  have h1 : A = ∑ i, fun b => c i (A b (v i)) := by
    refine funext fun b => ContinuousLinearMap.coe_injective (v.ext fun j => ?_)
    simp [c, Finsupp.single_apply]
  rw [h1]
  exact MDifferentiableAt.sum fun i _ =>
    (c i).differentiableAt.mdifferentiableAt.comp b₀ (h (v i))

variable {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- **The sections that a trivialising map makes constant are differentiable.** -/
theorem mdifferentiable_symm {T : ∀ b, E b ≃ₗ[𝕜] W}
    (hT : MDifferentiable (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, W) fun v : TotalSpace F E => T v.proj v.snd)
    (w : W) : MDifferentiable IB (IB.prod 𝓘(𝕜, F))
      fun b => (⟨b, (T b).symm w⟩ : TotalSpace F E) := by
  intro b₀
  rw [mdifferentiableAt_section]
  set e := trivializationAt F E b₀
  have hb₀ : b₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
  -- the map in the trivialization
  let A b : F →L[𝕜] W := LinearMap.toContinuousLinearMap ((T b).toLinearMap ∘ₗ e.symmₗ 𝕜 b)
  have hA : MDifferentiableAt IB 𝓘(𝕜, F →L[𝕜] W) A b₀ := by
    refine mdifferentiableAt_of_apply fun y => ?_
    have h1 : MDifferentiableAt IB (IB.prod 𝓘(𝕜, F))
        (fun b => (⟨b, e.symmₗ 𝕜 b y⟩ : TotalSpace F E)) b₀ := by
      rw [mdifferentiableAt_section]
      refine (mdifferentiableAt_const (c := y)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_baseSet.mem_nhds hb₀] with b hb
      rw [e.symmₗ_apply hb]
      exact congrArg Prod.snd (e.apply_mk_symm hb y)
    exact MDifferentiableAt.comp b₀ (hT _) h1
  let Aₑ b (hb : b ∈ e.baseSet) : F ≃L[𝕜] W :=
    ((e.linearEquivAt 𝕜 b hb).symm.trans (T b)).toContinuousLinearEquiv
  have hAₑ b (hb : b ∈ e.baseSet) : A b = Aₑ b hb :=
    ContinuousLinearMap.ext fun y => congrArg (T b) (e.symmₗ_apply hb y)
  have := FiniteDimensional.complete 𝕜 F
  have h2 : MDifferentiableAt IB 𝓘(𝕜, W →L[𝕜] F) (fun b => (A b).inverse) b₀ := by
    refine MDifferentiableAt.comp b₀ (g := ContinuousLinearMap.inverse) ?_ hA
    rw [hAₑ b₀ hb₀]
    exact ((contDiffAt_map_inverse (n := 1) (Aₑ b₀ hb₀)).differentiableAt
      one_ne_zero).mdifferentiableAt
  refine (h2.clm_apply (mdifferentiableAt_const (c := w))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hb₀] with b hb
  rw [hAₑ b hb, ContinuousLinearMap.inverse_equiv]
  rfl

variable {EB' HB' B' F' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB'] [TopologicalSpace HB']
  {IB' : ModelWithCorners 𝕜 EB' HB'} [TopologicalSpace B'] [ChartedSpace HB' B']
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F'] {E' : B' → Type*}
  [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommGroup (E' b)] [∀ b, Module 𝕜 (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']

/-- **Two trivialisations of a vector bundle differ by maps that depend differentiably on the
point**: here the trivialisations have values in a fibre of a second bundle. -/
theorem mdifferentiable_comp_symm {b' : B'} {T₀ T : ∀ b, E b ≃ₗ[𝕜] E' b'}
    (h₀ : MDifferentiable (IB.prod 𝓘(𝕜, F)) (IB'.prod 𝓘(𝕜, F'))
      fun v : TotalSpace F E => (⟨b', T₀ v.proj v.snd⟩ : TotalSpace F' E'))
    (h : MDifferentiable (IB.prod 𝓘(𝕜, F)) (IB'.prod 𝓘(𝕜, F'))
      fun v : TotalSpace F E => (⟨b', T v.proj v.snd⟩ : TotalSpace F' E'))
    (l : E' b' →ₗ[𝕜] 𝕜) (w : E' b') :
    MDifferentiable IB 𝓘(𝕜) fun b => l (T b ((T₀ b).symm w)) := by
  let ψ : E' b' ≃ₗ[𝕜] F' := (trivializationAt F' E' b').linearEquivAt 𝕜 b'
    (FiberBundle.mem_baseSet_trivializationAt' b')
  have key {S : ∀ b, E b ≃ₗ[𝕜] E' b'} (hS : MDifferentiable (IB.prod 𝓘(𝕜, F)) (IB'.prod 𝓘(𝕜, F'))
      fun v : TotalSpace F E => (⟨b', S v.proj v.snd⟩ : TotalSpace F' E')) :
      MDifferentiable (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F') fun v : TotalSpace F E => ψ (S v.proj v.snd) :=
    fun v => ((mdifferentiableAt_totalSpace _ _).1 (hS v)).2
  have h1 := (key h).comp (mdifferentiable_symm (T := fun b => (T₀ b).trans ψ) (key h₀) (ψ w))
  let l' : F' →L[𝕜] 𝕜 := LinearMap.toContinuousLinearMap (l ∘ₗ ψ.symm.toLinearMap)
  have h2 : (l' ∘ (fun v : TotalSpace F E => ψ (T v.proj v.snd)) ∘
      fun b => ⟨b, ((T₀ b).trans ψ).symm (ψ w)⟩) = fun b => l (T b ((T₀ b).symm w)) := by
    refine funext fun b => ?_
    change l (ψ.symm (ψ (T b ((T₀ b).symm (ψ.symm (ψ w)))))) = _
    rw [ψ.symm_apply_apply, ψ.symm_apply_apply]
  rw [← h2]
  exact l'.differentiable.mdifferentiable.comp h1

end ComplementaryLemmas.BundleInverse
