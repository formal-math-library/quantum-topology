/-
Every bordism of signed points is a bordism of directed lines.
-/
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Uncollared
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Bordism.GlueSmooth
import Canon.Lemmas.Manifold.DiscreteProd

/-!
# Half lines at the end points

A bordism of directed lines carries collars, which identify a neighbourhood of each end with a piece
of the manifold around the object.

## Main results

* `ComplementaryLemmas.LineBordism.exists_halfLines`: disjoint half lines start at the end points.
-/

open Set Function Topology Manifold Module Bordism Checks
open scoped ContDiff HnManifold Bundle

noncomputable section

namespace ComplementaryLemmas.LineBordism

/-- A bordism of points has disjoint half lines which start at the end points. -/
theorem exists_halfLines {M N : BordismB.ClosedOrientedManifold 0} (V : UncollaredBordism M N) :
    ∃ ℓ : M.carrier ⊕ N.carrier → EuclideanHalfSpace 1 → V.carrier,
      Injective (fun q : (M.carrier ⊕ N.carrier) × EuclideanHalfSpace 1 ↦ ℓ q.1 q.2) ∧
      ∀ z, IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ (ℓ z) ∧
        ℓ z (halfLineMk 0) = Sum.elim V.inEnd V.outEnd z := by
  have : DiscreteTopology (M.carrier ⊕ N.carrier) :=
    discreteTopology_of_chartedSpace_euclidean_zero _
  obtain ⟨c, hc, hci, hc0, -⟩ :=
    V.isOrientedCobordism.2.exists_collar_reverses V.isOrientedCobordism.1
  refine ⟨fun z t ↦ c (t, z), hci.comp Prod.swap_injective, fun z ↦ ⟨fun t ↦ ?_, hc0 z⟩⟩
  exact ((isLocalDiffeomorphAt_mk_discrete z t).comp _ _
    ((Diffeomorph.prodComm _ _ _ _ _).isLocalDiffeomorph _)).comp _ _ (hc _)

variable {G : Type} [Group G] [TopologicalSpace G] [Subsingleton G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ}

/-- A half line which starts at the boundary goes inward. -/
theorem exists_mfderiv_halfLine {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] {ℓ : EuclideanHalfSpace 1 → M}
    (hℓ : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ ℓ) (t : EuclideanHalfSpace 1) :
    ∃ u : ℝ, u ≠ 0 ∧ (t = halfLineMk 0 → (𝓡∂ 1).IsBoundaryPoint (ℓ t) → 0 < u) ∧
      ∀ v : EuclideanSpace ℝ (Fin 1),
        mfderiv (𝓡∂ 1) (𝓡∂ 1) ℓ t (EuclideanSpace.single (0 : Fin 1) (v 0 / u)) = v := by
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv (𝓡∂ 1) (𝓡∂ 1) ℓ t
  have hD : Injective D := ((hℓ t).mfderivToContinuousLinearEquiv (by simp)).injective
  have hu : D (EuclideanSpace.single 0 1) 0 ≠ 0 := fun h ↦ by
    have h1 : D (EuclideanSpace.single 0 1) = 0 := PiLp.ext fun i ↦ by
      rw [Subsingleton.elim i 0]
      exact h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hD (h1.trans (map_zero D).symm))
    simp at h2
  refine ⟨_, hu, fun ht hb ↦ lt_of_le_of_ne ?_ hu.symm, fun v ↦ PiLp.ext fun i ↦ ?_⟩
  · refine mfderiv_apply_zero_nonneg (m := 0) ((hℓ t).mdifferentiableAt (by simp)) hb ?_
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ t.1 0 + (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
    have := t.2
    simp
    linarith
  · have h : (EuclideanSpace.single (0 : Fin 1) (v 0 / D (EuclideanSpace.single 0 1) 0)) =
        (v 0 / D (EuclideanSpace.single 0 1) 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext i
      simp
    rw [Subsingleton.elim i 0]
    refine (congrArg (fun w ↦ D w 0) h).trans ?_
    rw [map_smul]
    exact div_mul_cancel₀ _ hu

variable {W : HnManifold.{0} (𝓡∂ 1) ρ} {Y : HnObject.{0} ρ}

section Ends

variable {ι κ : Type} [Finite ι] [Finite κ] {Y₀ : ι → HnObject.{0} ρ} {Y₁ : κ → HnObject.{0} ρ}
  [CompactSpace W.carrier] [T2Space W.carrier]

/-- The sign of an end point tells on which side of the boundary the chosen vector is. -/
theorem sign_eq_one_iff_of_isOrientedCobordism {i : (points Y₀).carrier → W.carrier}
    {j : (points Y₁).carrier → W.carrier} (h :
      letI : ChartedSpace (EuclideanHalfSpace (0 + 1)) W.carrier := W.chartedSpace
      haveI : IsManifold (𝓡∂ (0 + 1)) ∞ W.carrier := W.isManifold
      IsOrientedCobordism (points Y₀).orientation (points Y₁).orientation (orientation W)
        (Sum.elim i j)) :
    (∀ y, sign (Y₀ y.1) y.2 = 1 ↔ 0 < WithLp.ofLp (direction W (i y)) 0) ∧
      ∀ y, sign (Y₁ y.1) y.2 = 1 ↔ WithLp.ofLp (direction W (j y)) 0 < 0 := by
  obtain ⟨-, -, -, hr, -, h', ho⟩ := h
  let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (0 + 1))))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.unitsSMul fun _ ↦ -1).reindex
      (finCongr finrank_euclideanSpace_fin.symm)
  have hc : ∀ i, c i 0 < 0 := fun i ↦ by
    simp only [c, Basis.reindex_apply, Basis.unitsSMul_apply]
    rw [Subsingleton.elim (α := Fin 1) ((finCongr finrank_euclideanSpace_fin.symm).symm i) 0]
    simp [Units.smul_def]
  have hi : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
    rw [finrank_euclideanSpace_fin]
    infer_instance
  have key := fun z ↦ (ho z (finBasis ℝ (EuclideanSpace ℝ (Fin 0))) c
    ((isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hr.le (mem_range_self z), hc _⟩)
    fun i ↦ isEmptyElim i).trans (orientation_eq_iff (W := W) c (hc (Fin.cast h' 0)))
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · have h1 := (orientation_eq_neg_signedPoints_iff (S := (points Y₀).carrier)
      (fun y ↦ sign (Y₀ y.1) y.2) y (finBasis ℝ (EuclideanSpace ℝ (Fin 0)))).symm.trans
        (key (.inl y))
    rw [← not_iff_not, not_lt]
    exact h1.trans ⟨le_of_lt, fun h ↦ h.lt_of_ne (direction_apply_ne_zero _)⟩
  · exact (orientation_eq_signedPoints_iff (S := (points Y₁).carrier)
      (fun y ↦ sign (Y₁ y.1) y.2) y (finBasis ℝ (EuclideanSpace ℝ (Fin 0)))).symm.trans
        (key (.inr y))

end Ends

end ComplementaryLemmas.LineBordism
