/-
Unions and images of embedded one-manifolds.
-/
import Canon.FloerAnalysis.SpinCFour

/-!
# Unions and images of embedded one-manifolds

## Main results

* `FloerAnalysis.IsEmbeddedOneManifold.isCompact`: one-manifolds are compact.
* `FloerAnalysis.IsEmbeddedOneManifold.union`: the union of two disjoint one-manifolds.
* `FloerAnalysis.IsEmbeddedOneManifold.image`: the image of a one-manifold under a diffeomorphism.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] {A C : Set X}

/-- One-manifolds are compact. -/
theorem IsEmbeddedOneManifold.isCompact (hA : IsEmbeddedOneManifold A) : IsCompact A := by
  obtain ⟨m, n, a, c, -, -, -, -, h, rfl⟩ := hA
  exact isCompact_range h.continuous

/-- The union of two disjoint one-manifolds is a one-manifold. -/
theorem IsEmbeddedOneManifold.union [T2Space X] (hA : IsEmbeddedOneManifold A)
    (hC : IsEmbeddedOneManifold C) (h : Disjoint A C) : IsEmbeddedOneManifold (A ∪ C) := by
  obtain ⟨m, n, a, c, h₁, h₂, h₃, h₄, h₅, rfl⟩ := hA
  obtain ⟨m', n', a', c', h₁', h₂', h₃', h₄', h₅', rfl⟩ := hC
  let e : Fin m × Icc (0 : ℝ) 1 ⊕ Fin n × Circle →
      Fin (m + m') × Icc (0 : ℝ) 1 ⊕ Fin (n + n') × Circle :=
    Sum.map (Prod.map (Fin.castAdd m') id) (Prod.map (Fin.castAdd n') id)
  let e' : Fin m' × Icc (0 : ℝ) 1 ⊕ Fin n' × Circle →
      Fin (m + m') × Icc (0 : ℝ) 1 ⊕ Fin (n + n') × Circle :=
    Sum.map (Prod.map (Fin.natAdd m) id) (Prod.map (Fin.natAdd n) id)
  let f := Sum.elim (fun p : Fin (m + m') × Icc (0 : ℝ) 1 => Fin.append a a' p.1 p.2)
    fun p : Fin (n + n') × Circle => Fin.append c c' p.1 p.2
  have he (x) : f (e x) = Sum.elim (fun p : Fin m × Icc (0 : ℝ) 1 => a p.1 p.2)
      (fun p : Fin n × Circle => c p.1 p.2) x := by
    rcases x with ⟨i, s⟩ | ⟨i, s⟩ <;> simp [e, f]
  have he' (x) : f (e' x) = Sum.elim (fun p : Fin m' × Icc (0 : ℝ) 1 => a' p.1 p.2)
      (fun p : Fin n' × Circle => c' p.1 p.2) x := by
    rcases x with ⟨i, s⟩ | ⟨i, s⟩ <;> simp [e', f]
  have hs (x) : x ∈ range e ∨ x ∈ range e' := by
    rcases x with ⟨i, s⟩ | ⟨i, s⟩ <;> induction i using Fin.addCases with
    | left i => exact .inl ⟨by first | exact .inl ⟨i, s⟩ | exact .inr ⟨i, s⟩, rfl⟩
    | right i => exact .inr ⟨by first | exact .inl ⟨i, s⟩ | exact .inr ⟨i, s⟩, rfl⟩
  have g₁ (i) : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (Fin.append a a' i) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) (Fin.append a a' i) (Icc 0 1) s) := by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h₁ i
    | right i => rw [Fin.append_right]; exact h₁' i
  have g₂ (i) : ContMDiff (𝓡 1) (𝓡∂ 4) ∞ (Fin.append c c' i) ∧
      ∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡∂ 4) (Fin.append c c' i) z) := by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h₂ i
    | right i => rw [Fin.append_right]; exact h₂' i
  have hf : Continuous f := Continuous.sumElim
    (continuous_prod_of_discrete_left.2 fun i =>
      (g₁ i).1.continuousOn.comp_continuous continuous_subtype_val fun s => s.2)
    (continuous_prod_of_discrete_left.2 fun i => (g₂ i).1.continuous)
  have hdis (x y) : f (e x) ≠ f (e' y) := fun hxy =>
    disjoint_left.1 h ⟨x, (he x).symm⟩ ⟨y, ((he' y).symm.trans hxy.symm)⟩
  have hinj : Function.Injective f := fun x y hxy => by
    rcases hs x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases hs y with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [he, he] at hxy
      rw [h₅.injective hxy]
    · exact absurd hxy (hdis x y)
    · exact absurd hxy.symm (hdis y x)
    · rw [he', he'] at hxy
      rw [h₅'.injective hxy]
  refine ⟨m + m', n + n', Fin.append a a', Fin.append c c', g₁, g₂, fun i => ?_, fun i => ?_,
    (hf.isClosedEmbedding hinj).isEmbedding, ?_⟩
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h₃ i
    | right i => rw [Fin.append_right]; exact h₃' i
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h₄ i
    | right i => rw [Fin.append_right]; exact h₄' i
  · refine subset_antisymm (union_subset ?_ ?_) ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨e x, he x⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨e' x, he' x⟩
    · rintro _ ⟨x, rfl⟩
      rcases hs x with ⟨x, rfl⟩ | ⟨x, rfl⟩
      exacts [.inl ⟨x, (he x).symm⟩, .inr ⟨x, (he' x).symm⟩]

/-- The image of a one-manifold under a diffeomorphism is a one-manifold. -/
theorem IsEmbeddedOneManifold.image (hA : IsEmbeddedOneManifold A) (φ : X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X) :
    IsEmbeddedOneManifold (φ '' A) := by
  obtain ⟨m, n, a, c, h₁, h₂, h₃, h₄, h₅, rfl⟩ := hA
  have hφ (x : X) : Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) φ x) :=
    (φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  have hi (x : X) : (𝓡∂ 4).IsInteriorPoint x → (𝓡∂ 4).IsInteriorPoint (φ x) :=
    ((φ.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).1
  refine ⟨m, n, fun i => φ ∘ a i, fun i => φ ∘ c i, fun i => ⟨φ.contMDiff.comp_contMDiffOn (h₁ i).1,
    fun s hs => ?_⟩, fun i => ⟨φ.contMDiff.comp (h₂ i).1, fun z => ?_⟩,
    fun i s hs => hi _ (h₃ i s hs), fun i z => hi _ (h₄ i z), ?_, ?_⟩
  · have hd := mfderiv_comp_mfderivWithin (f := a i) s (φ.mdifferentiable (by simp) _)
      ((h₁ i).1.mdifferentiableOn (by simp) s hs)
      ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn s hs)
    rw [hd]
    exact (hφ _).comp ((h₁ i).2 s hs)
  · have hd := mfderiv_comp (f := c i) z (φ.mdifferentiable (by simp) _)
      ((h₂ i).1.mdifferentiable (by simp) z)
    rw [hd]
    exact (hφ _).comp ((h₂ i).2 z)
  · convert φ.toHomeomorph.isEmbedding.comp h₅ using 1
    exact funext fun x => by rcases x with x | x <;> rfl
  · rw [← range_comp]
    congr 1
    exact funext fun x => by rcases x with x | x <;> rfl

end FloerAnalysis
