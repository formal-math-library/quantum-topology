/-
A closed 3-manifold cut along the empty surface.
-/
import Canon.AlgebraicTopology.TQFT.ThreeDim.Homological
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Cuts along the empty surface

## Main results

* `ComplementaryLemmas.Homological.toClass_eq_of_isCutOf`: any two cuts of a closed `3`-manifold along the
  empty surface are the same morphism.
-/

open Set Function ClosedOrientedManifold Module
open scoped Manifold ContDiff

universe u

namespace ComplementaryLemmas.Homological

variable {Y : ClosedOrientedManifold.{u} 2} {M : ClosedOrientedManifold.{u} 3}
  {f f' : C(M, UnitAddCircle)} {W W' : Cobordism Y Y}

/-- A cut along the empty surface is a diffeomorphism onto the closed manifold. -/
theorem exists_diffeomorph_of_isCutOf [IsEmpty Y] (h : W.IsCutOf M f) :
    ∃ φ : Diffeomorph ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) W.W M ∞,
      ∀ x (b : Basis (Fin (2 + 1)) ℝ (TangentSpace ((𝓡 2).prod (𝓡∂ 1)) x))
        (b' : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (φ x))),
        (∀ i, b' i = mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) φ x (b i)) →
          (b.orientation = W.orientation.toFun x ↔ b'.orientation = M.orientation.toFun (φ x)) := by
  obtain ⟨-, q, -, -, hq, hs, -, hi, -, hd, ho, -⟩ := h
  rw [range_eq_empty, compl_empty, injOn_univ] at hi
  have hL (L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (h : Injective L) : Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) (by simp)).1 h
  have hl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) ∞ q := fun x => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_
      (.of_forall fun y => hq y) ⟨hd x, ?_⟩
    · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      intro hx
      have : x ∈ ((𝓡 2).prod (𝓡∂ 1)).boundary W.W := hx
      rw [← W.range_union, range_eq_empty, range_eq_empty, union_empty] at this
      exact this
    · exact hL (mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) q x) (hd x)
  exact ⟨hl.diffeomorphOfBijective ⟨hi, hs⟩, ho⟩

/-- Any two cuts of a closed `3`-manifold along the empty surface are the same morphism. -/
theorem toClass_eq_of_isCutOf [IsEmpty Y] (h : W.IsCutOf M f) (h' : W'.IsCutOf M f') :
    W.toClass = W'.toClass := by
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_isCutOf h
  obtain ⟨ψ, hψ⟩ := exists_diffeomorph_of_isCutOf h'
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine Quot.sound ⟨φ.trans ψ.symm, fun x b b' hb => ?_, funext isEmptyElim, funext isEmptyElim⟩
  have h1 := mfderiv_comp x (ψ.symm.mdifferentiable hn _) (φ.mdifferentiable hn x)
  have h2 := mfderiv_comp (φ x) (ψ.mdifferentiable hn _) (ψ.symm.mdifferentiable hn (φ x))
  rw [show ψ ∘ ψ.symm = id from funext ψ.apply_symm_apply, mfderiv_id] at h2
  let c := b.map (φ.mfderivToContinuousLinearEquiv hn x).toLinearEquiv
  have key := hψ (ψ.symm (φ x)) b' c fun i =>
    (congrArg (fun L => L (mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) φ x (b i))) h2).trans
      (congrArg (mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) ψ (ψ.symm (φ x)))
        ((hb i).trans (congrArg (fun L => L (b i)) h1)).symm)
  rw [ψ.apply_symm_apply] at key
  exact (hφ x b c fun i => rfl).trans key.symm

end ComplementaryLemmas.Homological
