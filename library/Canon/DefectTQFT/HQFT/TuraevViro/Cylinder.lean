import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.FurtherTheory.TuraevViro.GradedVectorSpaces
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# The cylinder over an X-surface as a bordism

The cylinder over an X-surface is that of the bordism category, with the same orientation.  So a
triangulation of it that extends one of the surface at both ends is one of this bordism.

* `DefectTQFT.XCylinder.orientation_cylinder`: the orientations agree.
* `DefectTQFT.XCylinder.bordismTriangulation`: the triangulation as one of the bordism.
-/

open HQFT Module Set
open Manifold Manifold.ProdOverHalfSpace
open scoped Manifold

universe v'

noncomputable section

namespace DefectTQFT.XCylinder

/-- The standard orientation of `ℝ^(m + 1)` is that of `ℝ × ℝ^m`. -/
theorem orientation_modelEquiv (m : ℕ)
    (h : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) =
      finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m))) :
    _root_.Orientation.reindex ℝ _ (finCongr h) (_root_.Orientation.map _
      (modelEquiv m).symm.toLinearEquiv ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)).symm)).orientation) =
      _root_.Orientation.prod Orientation.line ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)).symm)).orientation := by
  rw [Orientation.line, _root_.Orientation.prod_basis_orientation, ← Basis.orientation_map,
    ← Basis.orientation_reindex]
  congr 1
  refine Basis.eq_of_apply_eq fun i => ?_
  have h1 := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)
  obtain ⟨i | i, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin m))).surjective i
  all_goals
    have hi := i.2
    simp only [_root_.Orientation.finSumFinrankEquiv, Equiv.trans_apply, finCongr_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Basis.reindex_apply, finCongr_symm,
      Basis.map_apply, Equiv.symm_trans_apply]
    simp
    refine (ContinuousLinearEquiv.symm_apply_eq _).2 (PiLp.ext fun j => ?_)
    refine Fin.cases ?_ (fun l => ?_) j <;>
      simp [modelEquiv, Fin.ext_iff, Pi.single_apply, Nat.add_comm 1]
  all_goals omega

/-- The same with signs: the last level of a segment has the opposite chart. -/
theorem orientation_modelEquiv_sign (m : ℕ)
    (h : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) =
      finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m))) (s : ℤˣ) (c : Prop)
    [Decidable c] :
    _root_.Orientation.reindex ℝ _ (finCongr h) (_root_.Orientation.map _
      (modelEquiv m).symm.toLinearEquiv (if (if c then s else -s) = 1 then
        ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)).symm)).orientation
      else -((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)).symm)).orientation)) =
      _root_.Orientation.prod (if c then Orientation.line else -Orientation.line)
        (if s = 1 then ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)).symm)).orientation
        else -((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)).symm)).orientation) := by
  have key := orientation_modelEquiv m h
  by_cases hc : c <;> rcases Int.units_eq_one_or s with rfl | rfl <;>
    simp only [hc, if_true, if_false, neg_neg, show ¬ (-1 : ℤˣ) = 1 by decide,
      _root_.Orientation.map_neg, _root_.Orientation.reindex_neg,
      _root_.Orientation.prod_neg_left, _root_.Orientation.prod_neg_right, key]
  exact (neg_neg (_root_.Orientation.prod Orientation.line _)).symm

variable {X : Type v'} [TopologicalSpace X] {x : X} (M : XManifold.{0} X x 2)

/-- An X-surface without its map to `X` and its base points. -/
def surface : BordismB.ClosedOrientedManifold 2 where
  carrier := M.M
  orientation := M.orientation.toOrientation

/-- The cylinder over an X-surface has the orientation of the cylinder of the bordism category. -/
theorem orientation_cylinder : (BordismB.cylinder (surface M)).orientation =
    M.cylinderCobordism.orientation.toOrientation := by
  refine (Manifold.Orientation.eq_comap_of_preserves
    ((Manifold.ModelChange.diffeomorph _ _ _ _ _ _).symm.contMDiff.of_le (by simp)) _
    fun p => ⟨(modelEquiv 2).symm.toLinearEquiv, fun v => ?_, ?_⟩).symm
  · exact (congrArg (fun A => A v) (hasMFDerivAt_toProd p).mfderiv).symm
  · exact orientation_modelEquiv_sign 2 _ (M.orientation.sign (toProd p).2) _

/-- The end of a half-line. -/
theorem eq_halfLineMk {t : EuclideanHalfSpace 1} (ht : t.1 0 = 0) : t = halfLineMk 0 := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  obtain rfl := Subsingleton.elim i 0
  simp [ht, halfLineMk]

variable {M}

/-- The triangulation `T` of the surface with the signs of its triangles. -/
def ordered {T : TriangulationB M.M} (hT : T.IsOfClass (𝓡 2) 1) :
    OrderedTriangulation (surface M) where
  toTriangulation := T
  isOfClass := hT
  sign := (hT.exists_signedChain_isFundamentalCycle (surface M).orientation
    finrank_euclideanSpace_fin).choose
  isFundamentalCycle := (hT.exists_signedChain_isFundamentalCycle (surface M).orientation
    finrank_euclideanSpace_fin).choose_spec

/-- A triangulation of the cylinder over an X-surface that extends the triangulation `T` of both
ends, in the order of its vertices, as one of the cylinder of the bordism category. -/
def bordismTriangulation {T : TriangulationB M.M} (hT : T.IsOfClass (𝓡 2) 1)
    {U : TriangulationB M.cylinderCobordism.W} (hU : U.IsOfClass (𝓡∂ (2 + 1)) 1)
    {sign : U.Simplex 3 → ℤˣ}
    (hs : IsFundamentalCycle M.cylinderCobordism.orientation.toOrientation (U.signedChain sign))
    {ι₀ ι₁ : Fin T.numVertices → Fin U.numVertices} (h₀ : StrictMono ι₀) (h₁ : StrictMono ι₁)
    (m₀ : ∀ s ∈ T.faces, s.image ι₀ ∈ U.faces) (m₁ : ∀ s ∈ T.faces, s.image ι₁ ∈ U.faces)
    (a₀ : ∀ (y : T.complex.stdRealization) (y' : U.complex.stdRealization),
      (∀ a, (y' : Fin U.numVertices → ℝ) (ι₀ a) = (y : Fin T.numVertices → ℝ) a) →
        U.toHomeomorph y' = M.cylinderCobordism.incl₀ (T.toHomeomorph y))
    (a₁ : ∀ (y : T.complex.stdRealization) (y' : U.complex.stdRealization),
      (∀ a, (y' : Fin U.numVertices → ℝ) (ι₁ a) = (y : Fin T.numVertices → ℝ) a) →
        U.toHomeomorph y' = M.cylinderCobordism.incl₁ (T.toHomeomorph y)) :
    BordismTriangulation (BordismB.cylinder (surface M)) (ordered hT) (ordered hT) where
  toTriangulation := U
  isOfClass := hU
  sign := sign
  isFundamentalCycle := orientation_cylinder M ▸ hs
  inVertex := ι₀
  outVertex := ι₁
  strictMono_inVertex := h₀
  strictMono_outVertex := h₁
  inVertex_mem := m₀
  outVertex_mem := m₁
  inVertex_apply y y' t ht h := by
    obtain rfl := eq_halfLineMk ht
    exact (a₀ y y' h).trans (BordismB.inEnd_cylinder_apply (surface M) _).symm
  outVertex_apply y y' t ht h := by
    obtain rfl := eq_halfLineMk ht
    exact (a₁ y y' h).trans (BordismB.outEnd_cylinder_apply (surface M) _).symm

end DefectTQFT.XCylinder

end
