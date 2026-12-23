/-
Structures on flat space for a group over the orthogonal group.
-/
import Canon.Geometry.Manifold.Bordism.HnStructure
import Canon.Lemmas.Bordism.FlatFrames

/-!
# Structures on flat space

On the Euclidean space `ℝⁿ` a frame is given by its base point and by the orthogonal matrix
whose columns are its vectors, so that the bundle of orthonormal frames is the product of the
space with `O(n)`.  For a group `G` with a continuous homomorphism `ρ : G → O(n)` and an
orthogonal matrix `S`, the trivial `G`-bundle over `ℝⁿ` with the isomorphism which sends the
frame of matrix `M` at `x` to the class of `((x, 1), S * M)` is a structure for `ρ` on `ℝⁿ`.
These flat structures serve as examples for the constructions on such structures.

## Main definitions

* `FlatFrame.frameHomeomorph n`: the homeomorphism from the frames of `ℝⁿ` to `ℝⁿ × O(n)`.
* `FlatFrame.flatStructure ρ S`: the flat structure for `ρ` on `ℝⁿ` which the matrix `S` gives.
-/

open Bundle MulOpposite Manifold

noncomputable section

namespace FlatFrame

attribute [local instance] FlatFrame.isContinuousRiemannianBundle

variable {n : ℕ}

/-- On flat space the action of an orthogonal matrix on a frame multiplies the matrix of the
frame on the right. -/
theorem toMatrix_smul
    (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    toMatrix (b.smul A).frame = toMatrix b.frame * A := by
  refine Subtype.ext (Matrix.ext fun k j ↦ ?_)
  refine (toMatrix_ofRepr_trans_symm b.frame _ k j).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show Matrix.orthogonalGroup.toLinearIsometryEquiv n A (EuclideanSpace.single j 1) i =
      (A : Matrix (Fin n) (Fin n) ℝ) i j from toEuclideanCLM_single_apply _ i j]

variable (n) in
/-- The homeomorphism from the bundle of orthonormal frames of flat space to the product of the
space with the orthogonal group: a frame goes to its base point and to its matrix. -/
def frameHomeomorph :
    OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ≃ₜ
      EuclideanSpace ℝ (Fin n) × Matrix.orthogonalGroup (Fin n) ℝ where
  toFun b := (b.proj, toMatrix b.frame)
  invFun p := ⟨p.1, ofMatrix p.1 p.2⟩
  left_inv b := congrArg (OrthonormalFrameBundle.mk b.proj) (ofMatrix_toMatrix b.frame)
  right_inv p := Prod.ext rfl (toMatrix_ofMatrix p.1 p.2)
  continuous_toFun := by
    have h : Continuous fun b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) ↦ (b.proj, fun i ↦ (⟨b.proj, b.frame i⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) :=
      continuous_induced_dom
    exact (continuous_fst.comp h).prodMk
      ((continuous_matrix_of_tangent.comp (continuous_snd.comp h)).subtype_mk _)
  continuous_invFun := continuous_induced_rng.2 continuous_frames

variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- The flat structure on `ℝⁿ` for a group `G` with a continuous homomorphism `ρ : G → O(n)`,
which an orthogonal matrix `S` gives: its bundle is the trivial `G`-bundle over `ℝⁿ`, and its
isomorphism sends the frame of matrix `M` at `x` to the class of `((x, 1), S * M)`. -/
def flatStructure (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    (S : Matrix.orthogonalGroup (Fin n) ℝ) :
    HnStructure.{0} 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ρ where
  bundle := PrincipalBundle.trivial (EuclideanSpace ℝ (Fin n)) G
  θ := (frameHomeomorph n).trans
    (((Homeomorph.refl (EuclideanSpace ℝ (Fin n))).prodCongr (Homeomorph.mulLeft S)).trans
      (PrincipalBundle.trivialExtendGroupHomeomorph ρ).symm)
  proj_θ _ := rfl
  θ_smul b A := by
    change (PrincipalBundle.trivialExtendGroupHomeomorph ρ).symm
      ((b.smul A).proj, S * toMatrix (b.smul A).frame) = _
    rw [toMatrix_smul, ← mul_assoc]
    rfl

/-- The flat structure sends the frame of matrix `M` at `x` to the class of `((x, 1), S * M)`. -/
theorem flatStructure_θ_apply (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    (S : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    (flatStructure ρ S).θ b =
      PrincipalBundle.extendGroup.mk (P := PrincipalBundle.trivial (EuclideanSpace ℝ (Fin n)) G) ρ
        ((b.proj, 1), S * toMatrix b.frame) :=
  rfl

/-- In the coordinates `ℝⁿ × O(n)` of the extension of the trivial bundle, the flat structure
sends a frame to its base point and to `S` times its matrix. -/
theorem trivialExtendGroupHomeomorph_flatStructure_θ
    (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (S : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    PrincipalBundle.trivialExtendGroupHomeomorph ρ ((flatStructure ρ S).θ b) =
      (b.proj, S * toMatrix b.frame) :=
  (PrincipalBundle.trivialExtendGroupHomeomorph ρ).apply_symm_apply _

/-- For the special orthogonal group, the frames of a flat structure, that is the frames which
its isomorphism sends to the class of a pair `(p, 1)`, are the frames whose matrix `M` has
`det (S * M) = 1`. -/
theorem flatStructure_θ_mem_range_iff (S : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    (flatStructure (specialOrthogonalInclusion n) S).θ b ∈
        Set.range (fun p ↦ PrincipalBundle.extendGroup.mk
          (P := PrincipalBundle.trivial (EuclideanSpace ℝ (Fin n))
            (Matrix.specialOrthogonalGroup (Fin n) ℝ))
          (specialOrthogonalInclusion n) (p, 1)) ↔
      ((S * toMatrix b.frame : Matrix.orthogonalGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  rw [← mem_range_specialOrthogonalInclusion]
  constructor
  · rintro ⟨⟨y, g⟩, hp⟩
    have h := congrArg
      (PrincipalBundle.trivialExtendGroupHomeomorph (specialOrthogonalInclusion n)) hp
    rw [trivialExtendGroupHomeomorph_flatStructure_θ,
      PrincipalBundle.trivialExtendGroupHomeomorph_mk, mul_one] at h
    exact ⟨g, congrArg Prod.snd h⟩
  · rintro ⟨g, hg⟩
    refine ⟨(b.proj, g), ?_⟩
    apply (PrincipalBundle.trivialExtendGroupHomeomorph (specialOrthogonalInclusion n)).injective
    rw [trivialExtendGroupHomeomorph_flatStructure_θ,
      PrincipalBundle.trivialExtendGroupHomeomorph_mk, mul_one, hg]

end FlatFrame
