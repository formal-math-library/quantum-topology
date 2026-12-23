/-
Comparison of the indices of two operators intertwined by dense injective maps.
-/
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Operators intertwined by dense injections

Let `D` and `D'` be Fredholm operators, `Φ` and `Ψ` injective bounded maps of their sources and
targets with `D' Φ = Ψ D`, and `Ψ` of dense range.  If every solution of `D' f = Ψ η`, for `η` in
a dense subspace, comes from the smaller source, the two kernels and the two cokernels agree, so
the indices are equal.

## Main result

* `FredholmComparison.index_eq_of_denseIntertwine`
-/

open Module Set
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FredholmComparison

variable {𝕜 E F E' F' : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F]
  [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E']
  [AddCommGroup F'] [Module 𝕜 F'] [TopologicalSpace F'] [IsTopologicalAddGroup F']
  [ContinuousSMul 𝕜 F']

/-- **Comparison by dense injections.**  Fredholm operators intertwined by injective maps, dense
on the targets, have equal indices if the solutions for a dense set of right sides come from the
smaller source. -/
theorem index_eq_of_denseIntertwine {D : E →L[𝕜] F} {D' : E' →L[𝕜] F'} (hD : IsFredholm D)
    (hD' : IsFredholm D') (Φ : E →L[𝕜] E') (Ψ : F →L[𝕜] F') (hΦ : Function.Injective Φ)
    (hΨ : Function.Injective Ψ) (hcomm : D'.comp Φ = Ψ.comp D) (hdense : DenseRange Ψ)
    (S : Submodule 𝕜 F) (hS : Dense (S : Set F))
    (hlift : ∀ η ∈ S, ∀ f, D' f = Ψ η → f ∈ range Φ) :
    D'.toLinearMap.index = D.toLinearMap.index := by
  have hc : ∀ c, D' (Φ c) = Ψ (D c) := fun c => congrArg (fun T : E →L[𝕜] F' => T c) hcomm
  have : FiniteDimensional 𝕜 D.toLinearMap.ker := hD.finite_ker
  have : FiniteDimensional 𝕜 (F ⧸ D.range) := hD.finite_coker
  have : FiniteDimensional 𝕜 (F' ⧸ D'.range) := hD'.finite_coker
  -- kernels
  let ek : D.toLinearMap.ker →ₗ[𝕜] D'.toLinearMap.ker :=
    (Φ.toLinearMap.comp D.toLinearMap.ker.subtype).codRestrict _ fun c => by
      rw [LinearMap.mem_ker]
      show D' (Φ c) = 0
      rw [hc, show D c = 0 from c.2, map_zero]
  have hek : Function.Bijective ek := by
    refine ⟨fun a b h => Subtype.ext (hΦ (congrArg Subtype.val h)), fun f => ?_⟩
    obtain ⟨c, hc'⟩ := hlift 0 (zero_mem S) f (by rw [map_zero]; exact f.2)
    refine ⟨⟨c, ?_⟩, Subtype.ext hc'⟩
    rw [LinearMap.mem_ker]
    refine hΨ ?_
    show Ψ (D c) = Ψ 0
    rw [← hc, hc', map_zero]
    exact f.2
  -- the dense subspace meets every class of the first cokernel
  have hsup : S ⊔ D.range = ⊤ := by
    have hcl : IsClosed ((S ⊔ D.range : Submodule 𝕜 F) : Set F) :=
      Submodule.isClosed_mono_of_finiteDimensional_quotient hD.isClosed_range le_sup_right
    exact SetLike.coe_injective ((hcl.closure_eq.symm.trans
      ((hS.mono (show (S : Set F) ⊆ (S ⊔ D.range : Submodule 𝕜 F) from
        le_sup_left (b := D.range))).closure_eq)).trans Submodule.top_coe.symm)
  -- cokernels
  let eq : (F ⧸ D.range) →ₗ[𝕜] F' ⧸ D'.range := Submodule.mapQ _ _ Ψ.toLinearMap fun y hy => by
    obtain ⟨c, rfl⟩ := hy
    exact ⟨Φ c, hc c⟩
  have heq : Function.Bijective eq := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun z => ?_⟩
    · obtain ⟨η, rfl⟩ := Submodule.mkQ_surjective _ z
      obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top (x := η))
      rw [map_add, show D.range.mkQ r = 0 from (Submodule.Quotient.mk_eq_zero _).2 hr, add_zero]
        at hz ⊢
      obtain ⟨f, hf⟩ := (Submodule.Quotient.mk_eq_zero _).1 hz
      obtain ⟨c, rfl⟩ := hlift s hs f hf
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨c, hΨ ((hc c).symm.trans hf)⟩
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
      have hcl : IsClosed ((Ψ.range ⊔ D'.range : Submodule 𝕜 F') : Set F') :=
        Submodule.isClosed_mono_of_finiteDimensional_quotient hD'.isClosed_range le_sup_right
      have hy : y ∈ Ψ.range ⊔ D'.range := hcl.closure_subset_iff.2
        (show range Ψ ⊆ ((Ψ.range ⊔ D'.range : Submodule 𝕜 F') : Set F') from
          fun _ hu => Submodule.mem_sup_left hu) (hdense y)
      obtain ⟨_, ⟨η, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 hy
      refine ⟨D.range.mkQ η, ?_⟩
      rw [map_add, show D'.range.mkQ r = 0 from (Submodule.Quotient.mk_eq_zero _).2 hr, add_zero]
      rfl
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    (LinearEquiv.ofBijective ek hek).finrank_eq, (LinearEquiv.ofBijective eq heq).finrank_eq]

end FredholmComparison
