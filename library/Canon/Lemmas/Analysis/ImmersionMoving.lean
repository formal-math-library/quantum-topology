/-
Injective immersions of compact sets that move with the parameter of a family.
-/
import Canon.Lemmas.Analysis.ImmersionOpen

/-!
# Injectivity on moving compact sets

Two companions of the openness of the injective immersions of a compact set, for sets that
depend on the parameter.

* `ImmersionOpen.eventually_forall_mem_of_eq`: if the equation `K x₀ y = g x₀` has only the
  solution `y₀` in a compact set, then for the parameters `x` near `x₀` all solutions of
  `K x y = g x` in the compact set are near `y₀`.
* `ImmersionOpen.eventually_injOn_iUnion_image`: let a set be the union of finitely many images
  `G i x '' S i` of compact sets under maps that depend continuously on a parameter `x`. If a
  member of a continuously differentiable family is an injective immersion on the set at the
  parameter `x₀`, then the members near it are injective on the sets at the parameters near
  `x₀`.
-/

open Set Filter Topology Function

namespace ImmersionOpen

section Solutions

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [T2Space Z]

/-- **Solutions stay near a unique solution.** If `y₀` is the only point `y` of the compact set
`S` with `K x₀ y = g x₀`, then for the parameters `x` near `x₀` every point `y` of `S` with
`K x y = g x` lies in a given neighbourhood of `y₀`. -/
theorem eventually_forall_mem_of_eq {K : X → Y → Z} {g : X → Z} {S : Set Y} (hS : IsCompact S)
    {x₀ : X} {y₀ : Y} {U : Set Y} (hU : U ∈ 𝓝 y₀)
    (hK : ∀ y ∈ S, ContinuousAt (uncurry K) (x₀, y)) (hg : ContinuousAt g x₀)
    (h : ∀ y ∈ S, K x₀ y = g x₀ → y = y₀) :
    ∀ᶠ x in 𝓝 x₀, ∀ y ∈ S, K x y = g x → y ∈ U := by
  refine hS.eventually_forall_of_forall_eventually fun y hy => ?_
  by_cases hy' : K x₀ y = g x₀
  · obtain rfl := h y hy hy'
    have h₁ : ∀ᶠ z : X × Y in 𝓝 (x₀, y), z.2 ∈ U := continuousAt_snd.eventually hU
    exact h₁.mono fun z hz _ => hz
  · have h₁ : ContinuousAt (fun z : X × Y => (K z.1 z.2, g z.1)) (x₀, y) :=
      ContinuousAt.prodMk (hK y hy)
        (ContinuousAt.comp (g := g) (f := fun z : X × Y => z.1) (x := (x₀, y)) hg
          continuousAt_fst)
    exact (h₁.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hy')).mono
      fun z hz hz' => absurd hz' hz

end Solutions

section Moving

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- **Injective immersions of moving compact sets.** Let `K p : E → F` be a family of maps, the
parameter `p = π x` depending continuously on a point `x` of a space, and let `G i x : Z → E`
be finitely many maps depending continuously on `x`, with compact sets `S i`. If the family is
continuously differentiable near the points of the sets `G i x₀ '' S i`, and `K (π x₀)` is
injective on their union with an injective derivative at each of its points, then `K (π x)` is
injective on the union of the sets `G i x '' S i` for all `x` near `x₀`. -/
theorem eventually_injOn_iUnion_image [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]
    {K : P → E → F} {π : X → P} {G : ι → X → Z → E} {S : ι → Set Z} {x₀ : X}
    (hS : ∀ i, IsCompact (S i)) (hπ : ContinuousAt π x₀)
    (hG : ∀ i, ∀ z ∈ S i, ContinuousAt (uncurry (G i)) (x₀, z))
    (hK : ∀ i, ∀ z ∈ S i, ContDiffAt ℝ 1 (uncurry K) (π x₀, G i x₀ z))
    (hd : ∀ i, ∀ z ∈ S i, Injective (fderiv ℝ (K (π x₀)) (G i x₀ z)))
    (hinj : InjOn (K (π x₀)) (⋃ i, G i x₀ '' S i)) :
    ∀ᶠ x in 𝓝 x₀, InjOn (K (π x)) (⋃ i, G i x '' S i) := by
  have key : ∀ i j, ∀ᶠ x in 𝓝 x₀, ∀ w ∈ S i ×ˢ S j,
      K (π x) (G i x w.1) = K (π x) (G j x w.2) → G i x w.1 = G j x w.2 := by
    intro i j
    refine ((hS i).prod (hS j)).eventually_forall_of_forall_eventually ?_
    rintro ⟨z, z'⟩ ⟨hz, hz'⟩
    have hp : ContinuousAt (fun y : X × Z × Z => π y.1) (x₀, z, z') :=
      ContinuousAt.comp (g := π) (f := fun y : X × Z × Z => y.1) (x := (x₀, z, z')) hπ
        continuousAt_fst
    have hc₁ : ContinuousAt (fun y : X × Z × Z => G i y.1 y.2.1) (x₀, z, z') :=
      ContinuousAt.comp (g := uncurry (G i)) (f := fun y : X × Z × Z => (y.1, y.2.1))
        (x := (x₀, z, z')) (hG i z hz) (by fun_prop)
    have hc₂ : ContinuousAt (fun y : X × Z × Z => G j y.1 y.2.2) (x₀, z, z') :=
      ContinuousAt.comp (g := uncurry (G j)) (f := fun y : X × Z × Z => (y.1, y.2.2))
        (x := (x₀, z, z')) (hG j z' hz') (by fun_prop)
    by_cases hqq : K (π x₀) (G i x₀ z) = K (π x₀) (G j x₀ z')
    · have heq : G i x₀ z = G j x₀ z' :=
        hinj (mem_iUnion.2 ⟨i, mem_image_of_mem _ hz⟩) (mem_iUnion.2 ⟨j, mem_image_of_mem _ hz'⟩)
          hqq
      have ht : Tendsto (fun y : X × Z × Z => (π y.1, G i y.1 y.2.1, G j y.1 y.2.2))
          (𝓝 (x₀, z, z')) (𝓝 (π x₀, G i x₀ z, G i x₀ z)) := by
        have h := hp.prodMk (hc₁.prodMk hc₂)
        simp only [ContinuousAt, ← heq] at h
        exact h
      exact ht.eventually (eventually_eq_of_injective_fderiv (hK i z hz) (hd i z hz))
    · have h₁ : ContinuousAt (fun y : X × Z × Z => K (π y.1) (G i y.1 y.2.1)) (x₀, z, z') :=
        ContinuousAt.comp (g := uncurry K) (f := fun y : X × Z × Z => (π y.1, G i y.1 y.2.1))
          (x := (x₀, z, z')) (hK i z hz).continuousAt (hp.prodMk hc₁)
      have h₂ : ContinuousAt (fun y : X × Z × Z => K (π y.1) (G j y.1 y.2.2)) (x₀, z, z') :=
        ContinuousAt.comp (g := uncurry K) (f := fun y : X × Z × Z => (π y.1, G j y.1 y.2.2))
          (x := (x₀, z, z')) (hK j z' hz').continuousAt (hp.prodMk hc₂)
      exact ((h₁.prodMk h₂).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hqq)).mono
        fun y hy hy' => absurd hy' hy
  have hall : ∀ᶠ x in 𝓝 x₀, ∀ i j, ∀ w ∈ S i ×ˢ S j,
      K (π x) (G i x w.1) = K (π x) (G j x w.2) → G i x w.1 = G j x w.2 :=
    eventually_all.2 fun i => eventually_all.2 fun j => key i j
  filter_upwards [hall] with x hx
  intro a ha b hb hab
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 ha
  obtain ⟨j, z', hz', rfl⟩ := mem_iUnion.1 hb
  exact hx i j (z, z') ⟨hz, hz'⟩ hab

end Moving

end ImmersionOpen
