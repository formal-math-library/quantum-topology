/-
A closed framed manifold is a vertex of the framed bordisms in more than one way.
-/
import Canon.Lemmas.Bordism.Higher.ClosedVertices

/-!
# Distinct vertices of one closed framed manifold

An embedding in further coordinates can be put at two heights in a coordinate that is added, so
a nonempty closed framed manifold is two different vertices of the level `(1, …, 1)` of the
framed bordisms.

## Main results

* `BraidedDualizability.exists_ne_isClosedFramedManifold`
-/

open Bundle Set Function CategoryTheory Opposite Simplicial
open scoped Manifold ContDiff

noncomputable section

namespace BraidedDualizability

open HigherBord

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}

/-- A nonempty closed framed manifold is two different vertices of each level `(1, …, 1)`. -/
theorem exists_ne_isClosedFramedManifold [Nonempty M] {K : Fin n → SimplexCategory}
    (hK : ∀ i, K i = ⦋1⦌)
    (hF : Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1, F q.1 q.2⟩ : TangentBundle (𝓡∂ n) M)) :
    ∃ p p' : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌,
      p ≠ p' ∧ PBordFrGamma.IsClosedFramedManifold p M F ∧
        PBordFrGamma.IsClosedFramedManifold p' M F := by
  obtain rfl : K = fun _ => ⦋1⦌ := funext hK
  obtain ⟨q, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ n) (M := M)
  let L := EuclideanSpace.equiv (Fin q) ℝ
  let B : ℝ → M → (Fin (q + 1) → ℝ) := fun t x => Fin.cases t (L (e x))
  let T : (Fin (q + 1) → ℝ) →L[ℝ] (Fin q → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  have hB : ∀ t, ContMDiff (𝓡∂ n) 𝓘(ℝ, Fin (q + 1) → ℝ) ∞ (B t) := fun t =>
    contMDiff_pi_space.2 (Fin.cases (by simp only [B, Fin.cases_zero]; exact contMDiff_const)
      fun i => by
        simp only [B, Fin.cases_succ]
        exact contMDiff_pi_space.1 (L.toContinuousLinearMap.contMDiff.comp he) i)
  have hTB : ∀ t, (T ∘ B t : M → (Fin q → ℝ)) = L ∘ e := fun t => by
    funext x i
    simp [T, B]
  have hd : ∀ t x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, Fin (q + 1) → ℝ) (B t) x) := fun t x => by
    have h := mfderiv_comp x (T.contMDiffAt (n := ∞) |>.mdifferentiableAt (by simp))
      ((hB t).mdifferentiableAt (by simp))
    rw [hTB, mfderiv_comp x L.differentiableAt.mdifferentiableAt
      (he.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, L.fderiv] at h
    refine Injective.of_comp (f := mfderiv 𝓘(ℝ, Fin (q + 1) → ℝ) 𝓘(ℝ, Fin q → ℝ) T (B t x)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← h]
    exact L.injective.comp (hde x)
  have hi : ∀ t, Injective (B t) := fun t x y h =>
    (L.injective.comp hemb.injective) ((congrFun (hTB t) x).symm.trans
      ((congrArg T h).trans (congrFun (hTB t) y)))
  obtain ⟨p, -, hG, hp⟩ := exists_vertex_lastBlock hF (R := 0) (hB 0) (hi 0) (hd 0)
  obtain ⟨p', -, hG', hp'⟩ := exists_vertex_lastBlock hF (R := 0) (hB 1) (hi 1) (hd 1)
  refine ⟨p, p', fun h => ?_, hp, hp'⟩
  subst h
  let x : M := Classical.arbitrary M
  have hs := congrArg (GraphInf.support (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))) (hG.symm.trans hG')
  rw [support_familyGraph, support_familyGraph] at hs
  obtain ⟨⟨s, y⟩, hy⟩ := hs.subset ⟨(((0 : Fin 0 → ℝ)), x), rfl⟩
  have h0 := congrFun (extendZero_injective _
    (congrArg (fun z : TotalInf n 0 => (z.1 : ℕ → ℝ)) hy)) (Fin.natAdd 0 0)
  have hc : ∀ w : Fin (q + 1) → ℝ,
      (lastBlockProd 0 (q + 1) n w).1 (Fin.natAdd 0 0) = w 0 := fun w => by
    simp only [lastBlockProd, lastBlock, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply, Fin.addCases_right, ContinuousLinearMap.proj_apply]
  exact one_ne_zero ((hc _).symm.trans (h0.trans (hc _)))

end BraidedDualizability
