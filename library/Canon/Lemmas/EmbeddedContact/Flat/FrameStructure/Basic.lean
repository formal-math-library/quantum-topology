/-
First lemmas: the almost complex structure of a frame.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Nearby.Basic
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame

/-!
# The almost complex structure of a frame: first lemmas

## Main results

* `EmbeddedContact.Flat.isInvariantStructure_leftMul_of_dotProduct`: left multiplication by a unit
  field is an invariant almost complex structure.
-/

open Complex Manifold Manifold3 SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix RealInnerProductSpace

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}

/-- The structure of a frame is smooth in charts. -/
theorem contDiffOn_chartStructure_leftMul
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (x₀ : M) :
    ContDiffOn ℝ ∞ (chartStructure (leftMul he v) x₀) (extChartAt (𝓡 3) x₀).target := by
  let φ := extChartAt (𝓡 3) x₀
  let B (x : M) : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := he.toBasisAt (mem_univ x)
  let L (z : EuclideanSpace ℝ (Fin 3)) := tangentCoordChange (𝓡 3) (φ.symm z) x₀ (φ.symm z)
  let L' (z : EuclideanSpace ℝ (Fin 3)) := tangentCoordChange (𝓡 3) x₀ (φ.symm z) (φ.symm z)
  let E (k) := chartVectorField (e k) x₀
  have hE k : ContDiffOn ℝ ∞ (E k) φ.target :=
    contDiffOn_chartVectorField (fun x => (he.contMDiffOn k).contMDiffAt Filter.univ_mem) x₀
  have hLE k z (hz : z ∈ φ.target) : L z (B (φ.symm z) k) = E k z :=
    (congrArg (L z) (he.toBasisAt_coe (mem_univ (φ.symm z)) k)).trans
      (tangentCoordChange_apply_eq_chartVectorField (e k) x₀ hz)
  let P (z : EuclideanSpace ℝ (Fin 3)) : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ∑ k, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).smulRight (E k z)
  have hP : ContDiffOn ℝ ∞ P φ.target := ContDiffOn.sum fun k _ =>
    ((ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) (EuclideanSpace ℝ (Fin 3))
      (ContinuousLinearMap.proj k)).contDiff.comp_contDiffOn (hE k))
  have hL (z) (hz : z ∈ φ.target) (c : Fin 3 → ℝ) :
      P z c = L z ((B (φ.symm z)).equivFun.symm c) := by
    rw [Module.Basis.equivFun_symm_apply, map_sum, sum_apply]
    exact Finset.sum_congr rfl fun k _ => ((map_smul _ _ _).trans (congrArg _ (hLE k z hz))).symm
  have hs (z) (hz : z ∈ φ.target) : φ.symm z ∈ φ.source := φ.map_target hz
  have h1 (z) (hz : z ∈ φ.target) (w : EuclideanSpace ℝ (Fin 3)) : L z (L' z w) = w :=
    (tangentCoordChange_comp ⟨⟨hs z hz, mem_extChartAt_source _⟩, hs z hz⟩).trans
      (tangentCoordChange_self (hs z hz))
  have hinv (z) (hz : z ∈ φ.target) : (P z).IsInvertible := by
    have h2 : Function.Surjective (P z) := fun w => ⟨(B (φ.symm z)).equivFun (L' z w), by
      rw [hL z hz, LinearEquiv.symm_apply_apply, h1 z hz]⟩
    have h3 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (P z).toLinearMap) (by simp)).2 h2
    exact ⟨(LinearEquiv.ofBijective (P z).toLinearMap ⟨h3, h2⟩).toContinuousLinearEquiv, rfl⟩
  have hQ : ContDiffOn ℝ ∞ (fun z => (P z).inverse) φ.target := fun z hz =>
    (hinv z hz).contDiffAt_map_inverse.comp_contDiffWithinAt z (hP z hz)
  have hv' : ContDiffOn ℝ ∞ (fun z => v (φ.symm z)) φ.target :=
    contMDiffOn_iff_contDiffOn.1 (hv.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  refine contDiffOn_clm_apply.2 fun w => ?_
  have hc : ContDiffOn ℝ ∞ (fun z => (P z).inverse w.2) φ.target := hQ.clm_apply contDiffOn_const
  have hd : ContDiffOn ℝ ∞ (fun z => v (φ.symm z) ⬝ᵥ (P z).inverse w.2) φ.target := by
    refine ContDiffOn.sum fun k _ => ?_
    exact (contDiffOn_pi.1 hv' k).mul (contDiffOn_pi.1 hc k)
  have hx : ContDiffOn ℝ ∞ (fun z => v (φ.symm z) ⨯₃ (P z).inverse w.2) φ.target := by
    simp_rw [cross_apply]
    refine contDiffOn_pi.2 fun k => ?_
    have h5 (i j : Fin 3) := (contDiffOn_pi.1 hv' i).mul (contDiffOn_pi.1 hc j)
    fin_cases k
    exacts [(h5 1 2).sub (h5 2 1), (h5 2 0).sub (h5 0 2), (h5 0 1).sub (h5 1 0)]
  have hw : ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin 3) => w.1) φ.target := contDiffOn_const
  refine (hd.neg.prodMk (hP.clm_apply ((hw.smul hv').add hx))).congr fun z hz => ?_
  have h4 : (B (φ.symm z)).equivFun (L' z w.2) = (P z).inverse w.2 :=
    ((hinv z hz).inverse_apply_eq.2 (by rw [hL z hz, LinearEquiv.symm_apply_apply, h1 z hz])).symm
  rw [← h4]
  exact Prod.ext rfl (hL z hz _).symm

/-- **Left multiplication by a unit field** is an invariant almost complex structure. -/
theorem isInvariantStructure_leftMul_of_dotProduct (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv1 : ∀ x, v x ⬝ᵥ v x = 1) : IsInvariantStructure (leftMul he v) where
  contDiffOn := contDiffOn_chartStructure_leftMul he hv
  apply_apply x w := by
    let B : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := he.toBasisAt (mem_univ x)
    have h1 (w : ℝ × EuclideanSpace ℝ (Fin 3)) : leftMul he v x w =
      (-(v x ⬝ᵥ B.equivFun w.2), B.equivFun.symm (w.1 • v x + v x ⨯₃ B.equivFun w.2)) := rfl
    have h2 (c : Fin 3 → ℝ) : v x ⨯₃ (v x ⨯₃ c) = (v x ⬝ᵥ c) • v x - c := by
      rw [cross_cross_eq_smul_sub_smul', hv1, one_smul]
    rw [h1, h1]
    refine Prod.ext ?_ ((B.equivFun.symm_apply_eq).2 ?_)
    · simp only [LinearEquiv.apply_symm_apply, dotProduct_add, dotProduct_smul, hv1,
        dot_self_cross, smul_eq_mul, mul_one, add_zero, Prod.fst_neg]
    · simp only [LinearEquiv.apply_symm_apply, map_add, map_smul, cross_self, h2, smul_zero,
        zero_add, neg_smul, Prod.snd_neg, map_neg]
      abel

end EmbeddedContact.Flat
