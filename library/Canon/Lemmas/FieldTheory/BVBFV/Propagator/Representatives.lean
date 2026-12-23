/-
Representatives of the residual fields which vanish near their part of the boundary.
-/
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.Manifold.LocalCohomology.NormalRepresentative
import Canon.Lemmas.Manifold.LocalCohomology.RelativeDuality

/-!
# Representatives vanishing near the boundary

On a polarised manifold the classes relative to a union of boundary components have
representatives, linear in the class, which vanish in a neighbourhood of those components.

## Main results

* `BVBFV.PolarisedManifold.exists_representatives`: the representatives.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.PolarisedManifold

/-- A surjection from a submodule has a linear section with values in it. -/
theorem exists_section_mem {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (Z : Submodule K V)
    (h : ∀ w, ∃ v ∈ Z, f v = w) :
    ∃ g : W →ₗ[K] V, (∀ w, f (g w) = w) ∧ ∀ w, g w ∈ Z := by
  obtain ⟨g, hg⟩ := (f ∘ₗ Z.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun w => (h w).elim fun v hv => ⟨⟨v, hv.1⟩, hv.2⟩)
  exact ⟨Z.subtype ∘ₗ g, fun w => LinearMap.congr_fun hg w, fun w => (g w).2⟩

variable {n : ℕ} (P : PolarisedManifold n)

/-- A closed relative form is cohomologous to one which vanishes near the boundary part. -/
theorem exists_cohomologous_vanishing {s : Set P.N} (hs : IsClopen s) (p : ℕ)
    (θ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s p)) :
    ∃ θ' : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s p),
      θ.1.1 - θ'.1.1 ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s p ∧
        ∀ z ∈ P.incl '' s, ∀ᶠ y in 𝓝 z, θ'.1.1 y = 0 := by
  obtain ⟨hR, hR', hd, hb⟩ :=
    isClosed_image_and_boundary_eq P.incl_spec.2.1 P.incl_spec.1 s hs
  have hRb : P.incl '' s ⊆ (𝓡∂ (n + 1)).boundary P.M := hb ▸ subset_union_left
  have hRo := eventually_mem_of_boundary_eq_union hR' hd hb
  have hθ := mem_cocyclesOn_of_mem_ker P.smooth_incl P.incl_spec.2.2 P.incl_spec.2.1 s θ
  cases p with
  | zero =>
    refine ⟨θ, ?_, eventually_eq_zero_of_closed_zero hR hRb hRo hθ⟩
    rw [sub_self]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨ν, hνs, hνR, hν⟩ := exists_extDeriv_eventually_eq hR hRb hRo hθ
    have hν' : ν ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q :=
      (mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 s).2
        fun x _ => ⟨hνs.contDiffWithinAt x, hνR x⟩
    have hmem : Manifold.extDeriv (𝓡∂ (n + 1)) ν ∈
        relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s (q + 1) := by
      refine (mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 s).2
        fun x _ => ⟨hνs.extDeriv.contDiffWithinAt x, ?_⟩
      exact isStableUnderExtDeriv_tangentialZero hRb hRo q univ isOpen_univ ν
        (fun y _ => ⟨hνs.contDiffWithinAt y, hνR y⟩) x (mem_univ x)
    refine ⟨θ - ⟨⟨_, hmem⟩, LinearMap.mem_ker.2 (extDeriv_extDeriv hνs)⟩,
      ⟨⟨ν, hν'⟩, ?_⟩, fun z hz => ?_⟩
    · exact (sub_sub_cancel θ.1.1 (Manifold.extDeriv (𝓡∂ (n + 1)) ν)).symm
    · filter_upwards [hν z hz] with y hy
      show θ.1.1 y - Manifold.extDeriv (𝓡∂ (n + 1)) ν y = 0
      rw [hy, sub_self]

/-- Every class relative to a union of boundary components has a representative which vanishes
near these components. -/
theorem exists_vanishing_representative {s : Set P.N} (hs : IsClopen s) (p : ℕ)
    (x : P.dirichletCohomology ⟨s, hs.isOpen⟩ p) :
    ∃ θ' : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s p),
      P.dirichletClass ⟨s, hs.isOpen⟩ p θ' = x ∧
        ∀ z ∈ P.incl '' s, ∀ᶠ y in 𝓝 z, θ'.1.1 y = 0 := by
  obtain ⟨θ, hθ⟩ : ∃ θ, P.dirichletClass ⟨s, hs.isOpen⟩ p θ = x :=
    Submodule.mkQ_surjective _ x
  obtain ⟨θ', he, h0⟩ := exists_cohomologous_vanishing P hs p θ
  refine ⟨θ', Eq.trans ?_ hθ, h0⟩
  exact ((Submodule.Quotient.eq _ (x := θ) (y := θ')).2 he).symm

/-- Every class relative to a union of boundary components has a representative, chosen linearly,
which vanishes near these components. -/
theorem exists_representatives {s : Set P.N} (hs : IsClopen s) (p : ℕ) :
    ∃ rep : P.dirichletCohomology ⟨s, hs.isOpen⟩ p →ₗ[ℝ]
        LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s p),
      (∀ x, P.dirichletClass ⟨s, hs.isOpen⟩ p (rep x) = x) ∧
        ∀ x, ∀ z ∈ P.incl '' s, ∀ᶠ y in 𝓝 z, (rep x).1.1 y = 0 := by
  let Z : Submodule ℝ (LinearMap.ker
      (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s p)) :=
    { carrier := {θ | ∀ z ∈ P.incl '' s, ∀ᶠ y in 𝓝 z, θ.1.1 y = 0}
      add_mem' := fun {a b} ha hb z hz => by
        filter_upwards [ha z hz, hb z hz] with y h h'
        show a.1.1 y + b.1.1 y = 0
        rw [h, h', add_zero]
      zero_mem' := fun z _ => Eventually.of_forall fun y => rfl
      smul_mem' := fun c a ha z hz => by
        filter_upwards [ha z hz] with y h
        show c • a.1.1 y = 0
        rw [h, smul_zero] }
  obtain ⟨g, hg, hgZ⟩ := exists_section_mem
    (P.dirichletClass ⟨s, hs.isOpen⟩ p) Z fun x => by
      obtain ⟨θ', h1, h0⟩ := exists_vanishing_representative P hs p x
      exact ⟨θ', h0, h1⟩
  exact ⟨g, hg, hgZ⟩

end BVBFV.PolarisedManifold
