/-
The first Chern cocycle modulo two and the sign of the changes of frames, off the punctures.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Characteristic.SpinorFrames
import Canon.Lemmas.Manifold.SpincFour.Existence.SmallTuples

/-!
# The first Chern class modulo two by the changes of frames

On an oriented Riemannian 4-manifold the lifts of the changes of frames to pairs of unit quaternions
compose up to a sign.  Near every point at which an almost complex pair has its structure there is a
complex frame whose changes have determinants with square roots that compose up to the same sign.
So off a neighbourhood of the punctures a cocycle of the first Chern class is modulo two the sign,
up to a coboundary, on small simplices.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_preimage_ball_subset`: the Lebesgue number of a cover.
* `ComparisonTheorems.QuadraticLinking.exists_coboundary_off_punctures`: the formula.
-/

open Bundle Set Metric CategoryTheory Simplicial Opposite AlgebraicTopology CechDeRham FloerAnalysis
open Manifold.SpincStructureFour SingularSimplex
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

/-- An open cover of a compact manifold has a Lebesgue number, in the ambient distance. -/
theorem exists_preimage_ball_subset {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [CompactSpace M] (R : Retract n M) {W : M → Set M}
    (hW : ∀ x, IsOpen (W x) ∧ x ∈ W x) :
    ∃ δ, 0 < δ ∧ ∀ p, ∃ z, R.emb ⁻¹' ball (R.emb p) δ ⊆ W z := by
  let := (R.smooth_emb.continuous.isClosedEmbedding R.injective).isEmbedding.comapMetricSpace
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric isCompact_univ (fun z => (hW z).1)
    fun x _ => mem_iUnion.2 ⟨x, (hW x).2⟩
  exact ⟨δ, hδ, fun p => h p (mem_univ p)⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ 4) X}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [CompactSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M}

/-- **The first Chern cocycle modulo two, off the punctures**, is on small simplices the sum of a
coboundary and of the sign of the lifts of the changes of frames. -/
theorem exists_coboundary_off_punctures {S : AlmostComplexPair oX} {φ : X ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ M}
    (hφ : oX.Preserves o φ) (R : CechDeRham.Retract 4 M) {W : M → Set M} {sgn : M → M → M → ZMod 2}
    (hW : ∀ p, IsOpen (W p) ∧ p ∈ W p)
    (hcoc : ∀ z a b c d, a ∈ W z → b ∈ W z → c ∈ W z → d ∈ W z →
      sgn b c d - sgn a c d + sgn a b d - sgn a b c = 0)
    (hlift : ∀ (ι : Type) (pt : ι → M) (O : ι → Set M), (∀ i, IsOpen (O i)) →
      (∀ i, ∃ z, pt i ∈ W z ∧ O i ⊆ W z) →
        ∃ L : Existence.FrameLifts g o ι, L.baseSet = O ∧
          ∀ i j k, (O i ∩ O j ∩ O k).Nonempty → L.sign i j k = sgn (pt i) (pt j) (pt k))
    {c : relativeCocycles ℤ X ℤ (∅ : Set X) 2} (hc : S.IsChernClass (Submodule.Quotient.mk c))
    {V : Set M} (hV : IsOpen V) (hP : ∀ p ∈ S.punctures, φ p ∈ V) :
    ∃ δ, 0 < δ ∧ ∃ E : singularCochain M (ZMod 2) 1, ∀ σ, R.IsSmallSimplex δ σ →
      (∀ t, toMap σ t ∉ V) →
        ((c.1 (singularSimplexMap 2 (φ.symm.toHomeomorph : C(M, X)) σ) : ℤ) : ZMod 2) =
          singularCoboundary ℤ M (ZMod 2) 1 E σ +
            toSingular (fun v => sgn (v 0) (v 1) (v 2)) σ := by
  classical
  obtain ⟨η, hη⟩ := exists_isChernPrimitive S hc c rfl
  obtain ⟨h, hh⟩ := hη.exists_isParity
  obtain ⟨δ₁, hδ₁, hball⟩ := exists_preimage_ball_subset R hW
  -- frames near the points that are no punctures
  let κ := {x : X // x ∉ S.punctures}
  let O : κ → Set M := fun i => R.emb ⁻¹' ball (R.emb (φ i.1)) (δ₁ / 2)
  have hO : ∀ i, IsOpen (O i) := fun i => isOpen_ball.preimage R.smooth_emb.continuous
  obtain ⟨L, hLO, hLs⟩ := hlift κ (fun i => φ i.1) O hO fun i =>
    (hball (φ i.1)).imp fun z hz => ⟨hz (mem_ball_self hδ₁),
      fun y hy => hz (ball_subset_ball (by linarith) hy)⟩
  obtain ⟨F, hF, hFs⟩ := exists_rootedFrames hφ L (c := fun i => i.1) fun i =>
    ⟨i.2, by rw [hLO]; exact mem_ball_self (half_pos hδ₁)⟩
  -- one of them near every point of the complement
  obtain ⟨δ₂, hδ₂, hcov⟩ := exists_preimage_ball_subset R
    (W := fun x => if h : φ.symm x ∈ S.punctures then V else φ.symm ⁻¹' F.dom ⟨φ.symm x, h⟩)
    fun x => by
      split_ifs with hx
      · exact ⟨hV, by simpa using hP _ hx⟩
      · exact ⟨(hF _).1.preimage φ.symm.continuous, (hF ⟨φ.symm x, hx⟩).2.1⟩
  have key : ∀ v, v ∉ V → ∃ i : κ, ∀ y, dist (R.emb y) (R.emb v) < δ₂ → φ.symm y ∈ F.dom i := by
    intro v hv
    obtain ⟨z, hz⟩ := hcov v
    split_ifs at hz with hx
    · exact absurd (hz (mem_ball_self hδ₂)) hv
    · exact ⟨_, fun y hy => hz hy⟩
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨1, one_pos, 0, fun σ _ hσV => isEmptyElim (key _ (hσV (stdSimplex.vertex 0))).choose⟩
  choose! a ha using key
  let G : M → M → ZMod 2 := fun v w => sgn v w (φ (a w).1) + sgn v (φ (a v).1) (φ (a w).1)
  let ψ : C(M, X) := φ.symm.toHomeomorph
  refine ⟨min δ₂ (δ₁ / 2), lt_min hδ₂ (half_pos hδ₁), fun τ =>
    F.edgeParity η h (a (toMap τ (stdSimplex.vertex 0))) (a (toMap τ (stdSimplex.vertex 1)))
      (singularSimplexMap 1 ψ τ) +
      G (toMap τ (stdSimplex.vertex 0)) (toMap τ (stdSimplex.vertex 1)), fun σ hσ hσV => ?_⟩
  let p : Fin 3 → M := fun k => toMap σ (stdSimplex.vertex k)
  have hd : ∀ k t, ψ (toMap σ t) ∈ F.dom (a (p k)) := fun k t =>
    ha (p k) (hσV _) _ ((hσ _ _).trans_le (min_le_left _ _))
  have hOp : ∀ k l, p l ∈ O (a (p k)) := fun k l => by
    have h := (hF (a (p k))).2.2 (hd k (stdSimplex.vertex l))
    rw [hLO] at h
    simpa [ψ] using h
  have h1 := F.intCast_eq hη hh (a (p 0)) (a (p 1)) (a (p 2)) (singularSimplexMap 2 ψ σ)
    fun t => ⟨⟨hd 0 t, hd 1 t⟩, hd 2 t⟩
  rw [hFs, hLs _ _ _ ⟨p 0, ⟨hOp 0 0, hOp 1 0⟩, hOp 2 0⟩] at h1
  simp only [δ_singularSimplexMap] at h1
  obtain ⟨z, hz⟩ := hball (p 0)
  have hp : ∀ k, p k ∈ W z := fun k => hz (mem_ball.2 ((hσ _ _).trans_le
    ((min_le_right _ _).trans (by linarith))))
  have hq : ∀ k, φ (a (p k)).1 ∈ W z := fun k => hz (mem_ball'.2
    ((mem_ball.1 (hOp k 0)).trans (by linarith)))
  have r1 := hcoc z (p 0) (p 1) (p 2) (φ (a (p 2)).1) (hp 0) (hp 1) (hp 2) (hq 2)
  have r2 := hcoc z (p 0) (p 1) (φ (a (p 1)).1) (φ (a (p 2)).1) (hp 0) (hp 1) (hq 1) (hq 2)
  have r3 := hcoc z (p 0) (φ (a (p 0)).1) (φ (a (p 1)).1) (φ (a (p 2)).1) (hp 0) (hq 0) (hq 1)
    (hq 2)
  have hv : ∀ (i : Fin 3) (j : Fin 2), toMap ((TopCat.toSSet.obj (TopCat.of M)).δ i σ)
      (stdSimplex.vertex j) = p (i.succAbove j) := fun i j => by
    rw [toMap_δ_apply, stdSimplex.map_vertex]
  have h2 : (2 : ZMod 2) = 0 := rfl
  have s : (0 : Fin 3).succAbove (0 : Fin 2) = 1 ∧ (0 : Fin 3).succAbove (1 : Fin 2) = 2 ∧
    (1 : Fin 3).succAbove (0 : Fin 2) = 0 ∧ (1 : Fin 3).succAbove (1 : Fin 2) = 2 ∧
    (2 : Fin 3).succAbove (0 : Fin 2) = 0 ∧ (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
  rw [h1, singularCoboundary_apply_eq_sum, Fin.sum_univ_three]
  simp only [hv, s, G, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, even_two, Even.neg_pow, one_pow]
  change _ = _ + sgn (p 0) (p 1) (p 2)
  linear_combination (norm := (ring_nf; simp only [h2, mul_zero, add_zero, sub_zero])) r1 + r2 + r3

end ComparisonTheorems.QuadraticLinking

end
