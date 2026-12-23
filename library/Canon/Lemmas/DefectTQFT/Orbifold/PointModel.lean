import Canon.Bordism.PositivePoint
import Canon.EulerStructure.Canonical
import Canon.Lemmas.Triangulation.SignedChain
import Canon.Manifold.FundamentalCycle
import Canon.Triangulation.Simplex

/-!
# The positive point as a triangulated space

One vertex triangulates the positive point, and of the two signs of the vertex the positive one
alone gives a fundamental cycle.

## Main definitions

* `DefectTQFT.PointModel.pointTriangulation`: this triangulation.
-/

noncomputable section

namespace DefectTQFT.PointModel

open scoped Manifold ContDiff
open AbstractSimplicialComplex AlgebraicTopology Simplicial Opposite CategoryTheory Module

/-- The positive point as a space with one point. -/
local instance uniquePointCarrier : Unique BordismB.point.carrier :=
  show Unique (EuclideanSpace ℝ (Fin 0)) from
    { default := 0, uniq := fun x => Subsingleton.elim x 0 }

/-- The realisation of the complex with one vertex has one point. -/
theorem realization_subsingleton (y : (⊤ : AbstractSimplicialComplex (Fin 1)).stdRealization) :
    (y : Fin 1 → ℝ) = fun _ => 1 := by
  obtain ⟨s, -, hy⟩ := Set.mem_iUnion₂.1 y.2
  funext i
  have h := hy.1.2
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  rw [show i = default from Subsingleton.elim _ _, h]

/-- The triangulation of the positive point by one vertex. -/
def pointTriangulation : TriangulationB BordismB.point.carrier :=
  TriangulationB.ofHomeomorph (⊤ : AbstractSimplicialComplex (Fin 1))
    { toFun := fun _ => default
      invFun := fun _ => ⟨fun _ => 1, Set.mem_iUnion₂.2 ⟨{0}, Finset.singleton_nonempty _,
        ⟨⟨fun _ => zero_le_one, by simp⟩,
          fun i hi => absurd (Subsingleton.elim i 0) (by simpa using hi)⟩⟩⟩
      left_inv := fun y => Subtype.ext (realization_subsingleton y).symm
      right_inv := fun x => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

/-- The vertices of the triangulation of the point. -/
local instance uniquePointVertex : Unique (Fin pointTriangulation.numVertices) :=
  inferInstanceAs (Unique (Fin 1))

/-- The triangulation of the point is of class `C¹`. -/
theorem isOfClass_pointTriangulation : pointTriangulation.IsOfClass (𝓡 0) 1 := by
  refine ⟨le_rfl, fun s _ => ⟨fun _ => default, fun y _ => Subsingleton.elim _ _,
    contMDiffOn_const, fun y _ L _ v _ hsum _ => ?_⟩⟩
  funext i
  rw [Unique.eq_default i]
  simpa [Fintype.sum_unique] using hsum

/-- Its simplices of dimension zero: the vertex. -/
local instance uniquePointSimplex : Unique (pointTriangulation.Simplex 0) where
  default := ⟨{default}, Finset.singleton_nonempty _, rfl⟩
  uniq s := Subtype.ext (Finset.eq_of_subset_of_card_le
    (fun i _ => Finset.mem_singleton.2 (Subsingleton.elim i default))
    (by rw [s.2.2]; exact le_rfl))

/-- The sign of the positive point is positive. -/
theorem isFundamentalCycle_point :
    Manifold.IsFundamentalCycle BordismB.point.orientation
      (pointTriangulation.signedChain fun _ : pointTriangulation.Simplex 0 => 1) := by
  classical
  refine ⟨finrank_euclideanSpace_fin, ?_, fun x _ => ?_⟩
  · simp [singularChainBoundary]
  · let e := (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)
    refine ⟨fun _ => 0, e, ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩,
      (default : pointTriangulation.Simplex 0).toSSet, 0, 0, 1,
      fun i => (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)) i).elim0,
      Or.inl ⟨?_, rfl⟩, fun _ => zero_lt_one,
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
      fun t => ⟨?_, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩, zero_mem _, ?_⟩
    · exact Basis.orientation_reindex _ _
    · rw [Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) (∑ k, _) (extChartAt (𝓡 0) x x)]
      exact mem_extChartAt_target x
    · simp [TriangulationB.signedChain]

/-- The negative sign on the vertex of the positive point is no fundamental cycle. -/
theorem not_isFundamentalCycle_point_neg :
    ¬ Manifold.IsFundamentalCycle BordismB.point.orientation
      (pointTriangulation.signedChain fun _ : pointTriangulation.Simplex 0 => -1) := by
  classical
  rintro ⟨-, -, h⟩
  obtain ⟨a, b, t₀, τ, w, u, c, -, hc, -, -, -, hu, hw⟩ :=
    h default (BoundarylessManifold.isInteriorPoint)
  have hc1 : c = 1 := by
    rcases hc with ⟨-, hc⟩ | ⟨hb, -⟩
    · exact hc
    · exfalso
      have hb' : b.orientation = BordismB.point.orientation.toFun default := by
        have : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) :=
          ⟨fun i => (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)) i).elim0⟩
        exact (Basis.orientation_isEmpty b).trans
          (((Basis.orientation_reindex _ _).symm.trans (Basis.orientation_isEmpty
            ((EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
              (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)))).symm)
      exact Module.Ray.ne_neg_self _ (hb'.symm.trans hb)
  subst hc1
  have hu0 : u = 0 := by
    obtain ⟨u', rfl⟩ := hu
    have : u' = 0 := Finsupp.ext fun σ => by
      exfalso
      exact ((TopCat.toSSetObjEquiv _ _ σ) ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩).2
        (Subsingleton.elim _ _)
    rw [this, map_zero]
  have hb : singularChainBoundary BordismB.point.carrier 1 w = 0 := by
    have h10 : ⇑((TopCat.toSSet.obj (TopCat.of BordismB.point.carrier)).δ (n := 0) 1) =
        ⇑((TopCat.toSSet.obj (TopCat.of BordismB.point.carrier)).δ (n := 0) 0) := by
      funext σ
      apply (TopCat.toSSetObjEquiv _ _).injective
      ext t
      exact Subsingleton.elim _ _
    simp [singularChainBoundary, Fin.sum_univ_two, h10]
  rw [hu0, hb, sub_zero] at hw
  have := congrArg (fun z => z τ) hw
  have hτ : τ = (default : pointTriangulation.Simplex 0).toSSet := by
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext t
    exact Subsingleton.elim _ _
  simp [TriangulationB.signedChain, hτ] at this

end DefectTQFT.PointModel

end
