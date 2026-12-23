/-
The Hodge filtration of the forms on a closed Kähler manifold that change by signs under a group.
-/
import Canon.Lemmas.DeligneWeight.KaehlerForms.Families
import Canon.Lemmas.DeligneWeight.Purity.HodgeNear

/-!
# Forms that change by signs on a closed Kähler manifold

Let a finite group act on a closed Kähler manifold by holomorphic maps.  On the complex of the forms
that change by given signs the exterior derivative is strict for the Hodge filtration, and the Hodge
filtration of the cohomology and its conjugate are opposed.
-/

open Manifold TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

open FurtherNotions.WeightFiltration

universe u v

variable {d : ℕ} {G : Type v} {N : Type u} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) N] [IsManifold (𝓡 (2 * d)) ∞ N] [Group G]
  [MulAction G N] [IsHolomorphicAction d G N] {χ : G →* ℤˣ} {a b p : ℤ}
  {α : openForms (𝓡 (2 * d)) (⊤ : Opens N)}

omit [Group G] [MulAction G N] [IsHolomorphicAction d G N] in
/-- The forms that belong everywhere to a step of the Hodge filtration. -/
theorem mem_hodgeNear_univ_iff :
    α ∈ hodgeNear Set.univ (fun _ => a) ↔ α ∈ openForms.hodge (complexStructure d) N a :=
  ⟨fun h k x => (h k x trivial).self_of_nhds, fun h k _ _ => Filter.Eventually.of_forall (h k)⟩

/-- The pull-back of the conjugate of a form. -/
theorem smulForm_conj (g : G) : smulForm d g (openForms.conj ⊤ α) =
    openForms.conj ⊤ (smulForm d g α) := rfl

section Average

variable [Fintype G]

/-- The projection onto the forms that change by signs commutes with the conjugation. -/
theorem signAverage_conj (α : openForms (𝓡 (2 * d)) (⊤ : Opens N)) :
    signAverage d χ (openForms.conj ⊤ α) = openForms.conj ⊤ (signAverage d χ α) := by
  simp only [signAverage_apply, smulForm_conj, LinearMap.map_smulₛₗ, map_sum, map_inv₀, map_natCast,
    map_intCast]

theorem signAverage_sub_conj {β γ : openForms (𝓡 (2 * d)) (⊤ : Opens N)} (h : α ∈ signForms d χ) :
    signAverage d χ (γ - openForms.conj ⊤ (α - β)) =
      signAverage d χ γ - openForms.conj ⊤ (α - signAverage d χ β) := by
  rw [(signAverage d χ).map_sub, signAverage_conj, (signAverage d χ).map_sub, signAverage_of_mem h]

variable [T2Space N] [CompactSpace N] {g : Bundle.ContMDiffRiemannianMetric (𝓡 (2 * d)) ∞
  (EuclideanSpace ℝ (Fin (2 * d))) (fun x : N => TangentSpace (𝓡 (2 * d)) x)}
  (h : IsKahler (complexStructure d) g)

include h

/-- **The exterior derivative is strict** for the Hodge filtration of the forms that change by
signs. -/
theorem exists_deriv_eq_of_mem_signForms (hα : α ∈ signForms d χ)
    (hαp : α ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ p)
    (hα' : openForms.deriv ⊤ α ∈ hodgeNear Set.univ fun _ => a) :
    ∃ β ∈ signForms d χ, β ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ p ∧
      β ∈ hodgeNear Set.univ (fun _ => a) ∧ openForms.deriv ⊤ β = openForms.deriv ⊤ α := by
  obtain ⟨β, hβ, hβa, hαβ⟩ := openForms.exists_deriv_eq h hαp (mem_hodgeNear_univ_iff.1 hα')
  exact ⟨signAverage d χ β, signAverage_mem β, signAverage_mem_ofDegree hβ,
    signAverage_mem_hodgeNear (fun _ _ _ => trivial) (mem_hodgeNear_univ_iff.2 hβa), by
      rw [deriv_signAverage, hαβ, signAverage_of_mem (deriv_mem_signForms hα)]⟩

/-- Each class of forms that change by signs is the sum of one in `F a` and of one whose conjugate
belongs to `F b`, for `a + b = p + 1`. -/
theorem exists_sub_conj_of_mem_signForms (hab : a + b = p + 1) (hα : α ∈ signForms d χ)
    (hαp : α ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ p) (hα' : openForms.deriv ⊤ α = 0) :
    ∃ β ∈ signForms d χ, ∃ γ ∈ signForms d χ, β ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ p ∧
      γ ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ p ∧ β ∈ hodgeNear Set.univ (fun _ => a) ∧
      γ ∈ hodgeNear Set.univ (fun _ => b) ∧ openForms.deriv ⊤ β = 0 ∧ openForms.deriv ⊤ γ = 0 ∧
      ∃ δ ∈ signForms d χ, δ ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ (p - 1) ∧
        openForms.deriv ⊤ δ = γ - openForms.conj ⊤ (α - β) := by
  obtain ⟨β, hβ, γ, hγ, hβa, hγb, hβ', hγ', δ, hδ, h1⟩ :=
    openForms.exists_deriv_eq_sub_conj h hab hαp hα'
  have h2 := (deriv_signAverage δ).trans ((congrArg (signAverage d χ) h1).trans
    (signAverage_sub_conj hα))
  have h3 := (deriv_signAverage β).trans ((congrArg (signAverage d χ) hβ').trans (map_zero _))
  have h4 := (deriv_signAverage γ).trans ((congrArg (signAverage d χ) hγ').trans (map_zero _))
  exact ⟨signAverage d χ β, signAverage_mem β, signAverage d χ γ, signAverage_mem γ,
    signAverage_mem_ofDegree hβ, signAverage_mem_ofDegree hγ,
    signAverage_mem_hodgeNear (fun _ _ _ => trivial) (mem_hodgeNear_univ_iff.2 hβa),
    signAverage_mem_hodgeNear (fun _ _ _ => trivial) (mem_hodgeNear_univ_iff.2 hγb), h3, h4,
    signAverage d χ δ, signAverage_mem δ, signAverage_mem_ofDegree hδ, h2⟩

/-- A class of forms that change by signs that belongs to `F a` and whose conjugate belongs to `F b`
is zero, for `a + b = p + 1`. -/
theorem exists_deriv_eq_of_conj_of_mem_signForms (hab : a + b = p + 1)
    {γ : openForms (𝓡 (2 * d)) (⊤ : Opens N)} (hα : α ∈ signForms d χ)
    (hαp : α ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ p) (hα' : openForms.deriv ⊤ α = 0)
    (hγp : γ ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ p) (hαa : α ∈ hodgeNear Set.univ fun _ => a)
    (hγb : γ ∈ hodgeNear Set.univ fun _ => b)
    (hαγ : ∃ δ ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ (p - 1),
      openForms.deriv ⊤ δ = γ - openForms.conj ⊤ α) :
    ∃ δ ∈ signForms d χ, δ ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ (p - 1) ∧
      openForms.deriv ⊤ δ = α := by
  obtain ⟨δ, hδ, h1⟩ := openForms.exists_deriv_eq_of_conj h hab hαp hα' hγp
    (mem_hodgeNear_univ_iff.1 hαa) (mem_hodgeNear_univ_iff.1 hγb) hαγ
  exact ⟨signAverage d χ δ, signAverage_mem δ, signAverage_mem_ofDegree hδ, by
    rw [deriv_signAverage, h1, signAverage_of_mem hα]⟩

end Average

end FurtherNotions.DeligneWeight
