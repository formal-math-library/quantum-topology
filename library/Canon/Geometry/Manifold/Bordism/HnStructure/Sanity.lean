import Canon.Geometry.Manifold.Bordism.HnStructure
import Canon.Lemmas.Bordism.FlatConnection
import Canon.Lemmas.Bordism.FlatDifferential
import Canon.Lemmas.Bordism.FlatFrames
import Canon.Lemmas.Riemannian.LeviCivitaUnique
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Tests: orthonormal frames, structures for a group over the orthogonal group

The tests follow the definitions of the module.

* The isometry of an orthogonal matrix is multiplication of the column of coordinates by the
  matrix.
* Frames: the vectors of a frame are orthonormal; the orthogonal group acts on the right, the
  `j`-th vector of `b · A` being the combination of the vectors of `b` with the `j`-th column
  of `A` as coefficients; the action is free, fixes the base point, and on flat space it is
  simply transitive on the frames at a point and turns the bundle of frames into the product
  of the space with the orthogonal group.  The standard frame `(e₁, e₂)` of the flat plane at
  `(1, 2)` is moved by a matrix to the frame of the columns of the matrix.
* Structures: the inverse of the isomorphism of a structure is again compatible with the
  projections and the actions, so the isomorphism matches the frames at a point with the fibre
  of the extended bundle over that point.
* The example of the source: the flat plane with the special orthogonal group.  The bundle is
  the product of the plane with the group, a frame `b` at `x` goes to the class of
  `((x, 1), M(b))`, and the frames that come from the bundle of the group are those of
  determinant one.  With a reflection inserted the same plane gets the other orientation, which
  is a different manifold with structure although the Riemannian manifold is the same.
* Maps that fail: a homeomorphism over the identity that does not commute with the actions,
  and one that commutes with the actions and moves the base points.
* The derivative of a homomorphism to the orthogonal group: it is skew-symmetric, it is zero for
  the trivial homomorphism and for the circle it sends the velocity of `Circle.exp` to the quarter
  turn.
* The frames of a structure: the frame of `p` is the one that goes to the class of `(p, 1)`, it
  lies over the base point of `p` and the frame of `p · g` is that of `p` moved by `ρ g`.
* Differential structures: the condition holds for every covariant derivative without torsion
  compatible with the metric; the image of the connection under the derivative of `ρ` is
  determined, and so is the connection when this derivative is injective; along a section the
  covariant derivatives of the vectors of the frame have the pulled back form as coefficients.
* The flat example: every flat structure carries the connection of its trivialisation; for the
  circle over the plane it is the only one.  For the trivial homomorphism every connection fits
  the constant framing, the zero form fits none, and a framing that turns with the point carries
  no differential structure.
-/

namespace HnStructureSanity

open Bundle MulOpposite Manifold
open scoped ContDiff

noncomputable section

universe u

attribute [local instance] FlatFrame.isContinuousRiemannianBundle

variable {n : ℕ}

/-- The isometry of an orthogonal matrix sends the `j`-th vector of the standard basis to the
`j`-th column of the matrix. -/
theorem toLinearIsometryEquiv_single_apply (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (i j : Fin n) :
    Matrix.orthogonalGroup.toLinearIsometryEquiv n A (EuclideanSpace.single j 1) i =
      (A : Matrix (Fin n) (Fin n) ℝ) i j :=
  FlatFrame.toEuclideanCLM_single_apply _ i j

/-- The isometry of an orthogonal matrix multiplies the column of coordinates of a vector by the
matrix. -/
theorem toLinearIsometryEquiv_apply (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Matrix.orthogonalGroup.toLinearIsometryEquiv n A v i =
      ∑ j, (A : Matrix (Fin n) (Fin n) ℝ) i j * v j := by
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (WithLp.toLp 2 (WithLp.ofLp v)) i = _
  rw [Matrix.toEuclideanCLM_toLp]
  rfl

/-- The isometry of the quarter turn sends the first vector of the standard basis of the plane
to the second. -/
theorem toLinearIsometryEquiv_quarterTurn :
    Matrix.orthogonalGroup.toLinearIsometryEquiv 2 FlatFrame.quarterTurn
      (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 := by
  refine (WithLp.ofLp_injective 2) (funext fun i ↦ ?_)
  change Matrix.orthogonalGroup.toLinearIsometryEquiv 2 FlatFrame.quarterTurn
    (EuclideanSpace.single 0 1) i = _
  rw [toLinearIsometryEquiv_single_apply, FlatFrame.coe_quarterTurn]
  fin_cases i <;> simp

section Frames

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]

/-- The vectors of a frame have length one. -/
theorem norm_frame (b : OrthonormalFrameBundle I X) (j : Fin n) : ‖b.frame j‖ = 1 :=
  b.frame.orthonormal.1 j

/-- Two different vectors of a frame are orthogonal. -/
theorem inner_frame_of_ne (b : OrthonormalFrameBundle I X) {i j : Fin n} (h : i ≠ j) :
    inner ℝ (b.frame i) (b.frame j) = 0 :=
  b.frame.orthonormal.2 h

/-- The action of the orthogonal group does not move the base point of a frame. -/
theorem smul_proj (b : OrthonormalFrameBundle I X) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (b.smul A).proj = b.proj := rfl

/-- The `j`-th vector of the frame `b · A` is the combination of the vectors of `b` whose
coefficients are the `j`-th column of `A`. -/
theorem smul_frame_apply (b : OrthonormalFrameBundle I X)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (j : Fin n) :
    (b.smul A).frame j = ∑ i, (A : Matrix (Fin n) (Fin n) ℝ) i j • b.frame i := by
  change (OrthonormalBasis.ofRepr
    (b.frame.repr.trans (Matrix.orthogonalGroup.toLinearIsometryEquiv n A).symm)) j = _
  rw [← OrthonormalBasis.repr_symm_single]
  refine (b.frame.sum_repr_symm
    (Matrix.orthogonalGroup.toLinearIsometryEquiv n A (EuclideanSpace.single j 1))).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [toLinearIsometryEquiv_single_apply]

/-- The identity matrix acts trivially on frames. -/
theorem smul_one (b : OrthonormalFrameBundle I X) : b.smul 1 = b := by
  obtain ⟨x, f⟩ := b
  refine congrArg (OrthonormalFrameBundle.mk x) (OrthonormalBasis.repr_injective ?_)
  change f.repr.trans (Matrix.orthogonalGroup.toLinearIsometryEquiv n 1).symm = f.repr
  rw [map_one]
  exact LinearIsometryEquiv.ext fun _ ↦ rfl

/-- The orthogonal group acts on frames on the right: acting by `A` and then by `B` is acting by
the product `A * B`. -/
theorem smul_smul (b : OrthonormalFrameBundle I X) (A B : Matrix.orthogonalGroup (Fin n) ℝ) :
    (b.smul A).smul B = b.smul (A * B) := by
  obtain ⟨x, f⟩ := b
  refine congrArg (OrthonormalFrameBundle.mk x) (OrthonormalBasis.repr_injective ?_)
  change (f.repr.trans (Matrix.orthogonalGroup.toLinearIsometryEquiv n A).symm).trans
      (Matrix.orthogonalGroup.toLinearIsometryEquiv n B).symm =
    f.repr.trans (Matrix.orthogonalGroup.toLinearIsometryEquiv n (A * B)).symm
  rw [map_mul]
  exact LinearIsometryEquiv.ext fun _ ↦ rfl

/-- The action on frames is free: only the identity matrix fixes a frame. -/
theorem smul_eq_self_iff (b : OrthonormalFrameBundle I X)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) : b.smul A = b ↔ A = 1 := by
  refine ⟨fun h ↦ Subtype.ext (Matrix.ext fun i j ↦ ?_), fun h ↦ by rw [h, smul_one]⟩
  have hj := congrArg (fun c : OrthonormalFrameBundle I X ↦
    (⟨c.proj, c.frame j⟩ : TangentBundle I X)) h
  have hj' : (b.smul A).frame j = b.frame j := by
    have h2 := (Bundle.TotalSpace.mk.injEq _ _ _ _).mp hj
    exact eq_of_heq h2.2
  rw [smul_frame_apply] at hj'
  have hi := congrArg (fun v ↦ inner ℝ (b.frame i) v) hj'
  simp only [inner_sum, inner_smul_right] at hi
  have ho := orthonormal_iff_ite.1 b.frame.orthonormal
  simp only [ho] at hi
  change (A : Matrix (Fin n) (Fin n) ℝ) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
  rw [Matrix.one_apply, ← hi]
  simp

/-- The base point of a frame together with its vectors depends continuously on the frame. -/
theorem continuous_proj_frames [IsManifold I 1 X]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)] :
    Continuous fun b : OrthonormalFrameBundle I X ↦
      (b.proj, fun j ↦ (⟨b.proj, b.frame j⟩ : TangentBundle I X)) :=
  continuous_induced_dom

/-- The projection of the bundle of frames to the manifold is continuous. -/
theorem continuous_proj [IsManifold I 1 X]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)] :
    Continuous (OrthonormalFrameBundle.proj : OrthonormalFrameBundle I X → X) :=
  continuous_fst.comp continuous_proj_frames

/-- The `j`-th vector of a frame depends continuously on the frame. -/
theorem continuous_frame [IsManifold I 1 X]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
    (j : Fin n) :
    Continuous fun b : OrthonormalFrameBundle I X ↦ (⟨b.proj, b.frame j⟩ : TangentBundle I X) :=
  (continuous_apply j).comp (continuous_snd.comp continuous_proj_frames)

end Frames

section FlatFrames

/-- On flat space the action of an orthogonal matrix multiplies the matrix of a frame, whose
columns are the vectors of the frame, on the right. -/
theorem toMatrix_smul
    (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    FlatFrame.toMatrix (b.smul A).frame = FlatFrame.toMatrix b.frame * A := by
  refine Subtype.ext (Matrix.ext fun k j ↦ ?_)
  refine (FlatFrame.toMatrix_ofRepr_trans_symm b.frame _ k j).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ by rw [toLinearIsometryEquiv_single_apply]

variable (n) in
/-- The bundle of orthonormal frames of flat space is the product of the space with the
orthogonal group: a frame corresponds to its base point and the matrix whose columns are its
vectors. -/
def flatHomeomorph :
    OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ≃ₜ
      EuclideanSpace ℝ (Fin n) × Matrix.orthogonalGroup (Fin n) ℝ where
  toFun b := (b.proj, FlatFrame.toMatrix b.frame)
  invFun p := ⟨p.1, FlatFrame.ofMatrix p.1 p.2⟩
  left_inv b := congrArg (OrthonormalFrameBundle.mk b.proj) (FlatFrame.ofMatrix_toMatrix b.frame)
  right_inv p := Prod.ext rfl (FlatFrame.toMatrix_ofMatrix p.1 p.2)
  continuous_toFun := by
    have h : Continuous fun b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) ↦ (b.proj, fun i ↦ (⟨b.proj, b.frame i⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) :=
      continuous_induced_dom
    exact (continuous_fst.comp h).prodMk (Continuous.subtype_mk
      (FlatFrame.continuous_matrix_of_tangent.comp (continuous_snd.comp h)) _)
  continuous_invFun := continuous_induced_rng.2 FlatFrame.continuous_frames

/-- In the coordinates of flat space the action of the orthogonal group is multiplication on
the right of the second coordinate. -/
theorem flatHomeomorph_smul
    (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    flatHomeomorph n (b.smul A) = ((flatHomeomorph n b).1, (flatHomeomorph n b).2 * A) :=
  Prod.ext rfl (toMatrix_smul b A)

/-- The bundle of frames of flat space is a trivial principal bundle for the orthogonal group:
it is homeomorphic to the product of the space with the group, compatibly with the projections
and with the actions on the right. -/
theorem exists_homeomorph_prod :
    ∃ e : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ≃ₜ
        EuclideanSpace ℝ (Fin n) × Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ b, (e b).1 = b.proj) ∧ ∀ b A, e (b.smul A) = ((e b).1, (e b).2 * A) :=
  ⟨flatHomeomorph n, fun _ ↦ rfl, flatHomeomorph_smul⟩

/-- On flat space the orthogonal group acts simply transitively on the frames at a point. -/
theorem existsUnique_smul_eq
    (b b' : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (h : b.proj = b'.proj) : ∃! A : Matrix.orthogonalGroup (Fin n) ℝ, b.smul A = b' := by
  refine ⟨(FlatFrame.toMatrix b.frame)⁻¹ * FlatFrame.toMatrix b'.frame, ?_, ?_⟩
  · apply (flatHomeomorph n).injective
    rw [flatHomeomorph_smul]
    exact Prod.ext h (mul_inv_cancel_left _ _)
  · rintro A rfl
    rw [toMatrix_smul, inv_mul_cancel_left]

/-- The standard frame `(e₁, e₂)` of the flat plane at the point `(1, 2)`. -/
def standardFrame :
    OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  ⟨!₂[1, 2], FlatFrame.ofMatrix _ 1⟩

/-- The standard frame lies over the point `(1, 2)`. -/
theorem standardFrame_proj : standardFrame.proj = !₂[1, 2] := rfl

/-- The `j`-th vector of the standard frame is the `j`-th vector of the standard basis: its
`i`-th coordinate is one for `i = j` and zero otherwise. -/
theorem standardFrame_frame_apply (i j : Fin 2) :
    WithLp.ofLp (standardFrame.frame j) i = if i = j then 1 else 0 :=
  (FlatFrame.ofMatrix_apply _ 1 i j).trans (Matrix.one_apply (i := i) (j := j))

/-- Acting on the standard frame at `(1, 2)` by an orthogonal matrix gives the frame at `(1, 2)`
whose `j`-th vector is the `j`-th column of the matrix. -/
theorem standardFrame_smul_frame_apply (A : Matrix.orthogonalGroup (Fin 2) ℝ) (i j : Fin 2) :
    (standardFrame.smul A).proj = !₂[1, 2] ∧
      WithLp.ofLp ((standardFrame.smul A).frame j) i = (A : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  refine ⟨rfl, ?_⟩
  have h := toMatrix_smul standardFrame A
  have h1 : FlatFrame.toMatrix standardFrame.frame = 1 := FlatFrame.toMatrix_ofMatrix _ 1
  rw [h1, one_mul] at h
  exact congrFun (congrFun (congrArg Subtype.val h) i) j

/-- The quarter turn, the matrix with columns `(0, 1)` and `(-1, 0)`, sends the standard frame
`(e₁, e₂)` at `(1, 2)` to the frame `(e₂, -e₁)`. -/
theorem standardFrame_smul_quarterTurn (A : Matrix.orthogonalGroup (Fin 2) ℝ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0]) :
    WithLp.ofLp ((standardFrame.smul A).frame 0) = ![0, 1] ∧
      WithLp.ofLp ((standardFrame.smul A).frame 1) = ![-1, 0] := by
  constructor <;> funext i <;> rw [(standardFrame_smul_frame_apply A i _).2, hA] <;>
    fin_cases i <;> rfl

/-- Twice a vector of a frame is not a vector of a frame over the same point: frames consist of
unit vectors. -/
theorem frame_ne_two_smul
    (b b' : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (i j : Fin n) :
    (show EuclideanSpace ℝ (Fin n) from b'.frame i) ≠
      (2 : ℝ) • (show EuclideanSpace ℝ (Fin n) from b.frame j) := by
  intro h
  have h1 : ‖(show EuclideanSpace ℝ (Fin n) from b'.frame i)‖ = 1 := by
    rw [← norm_tangentSpace_vectorSpace]
    exact norm_frame b' i
  have h2 : ‖(show EuclideanSpace ℝ (Fin n) from b.frame j)‖ = 1 := by
    rw [← norm_tangentSpace_vectorSpace]
    exact norm_frame b j
  rw [h, norm_smul, h2] at h1
  norm_num at h1

end FlatFrames

section Structures

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)] [IsManifold I 1 X]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
  {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}

/-- The inverse of the isomorphism of a structure sends a point of the extended bundle to a
frame at the point below it. -/
theorem proj_θ_symm (ξ : HnStructure I X ρ) (z : ξ.bundle.extendGroup ρ) :
    (ξ.θ.symm z).proj = PrincipalBundle.extendGroup.proj z := by
  rw [← ξ.proj_θ, Homeomorph.apply_symm_apply]

/-- The inverse of the isomorphism of a structure commutes with the actions of the orthogonal
group. -/
theorem θ_symm_smul (ξ : HnStructure I X ρ) (z : ξ.bundle.extendGroup ρ)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    ξ.θ.symm (z.smul A) = (ξ.θ.symm z).smul A := by
  apply ξ.θ.injective
  rw [ξ.θ_smul, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- The isomorphism of a structure matches the frames at a point with the fibre of the extended
bundle over that point. -/
theorem bijOn_θ (ξ : HnStructure I X ρ) (x : X) :
    Set.BijOn ξ.θ {b | b.proj = x} {z | PrincipalBundle.extendGroup.proj z = x} :=
  ⟨fun b hb ↦ (ξ.proj_θ b).trans hb, ξ.θ.injective.injOn,
    fun z hz ↦ ⟨ξ.θ.symm z, (proj_θ_symm ξ z).trans hz, ξ.θ.apply_symm_apply z⟩⟩

/-- A homeomorphism from the bundle of frames to the bundle obtained from `P` by extending the
group is the isomorphism of a structure with bundle `P`. -/
def IsStructureMap (P : PrincipalBundle.{u} G X)
    (e : OrthonormalFrameBundle I X ≃ₜ P.extendGroup ρ) : Prop :=
  ∃ ξ : HnStructure.{u} I X ρ, ξ.bundle = P ∧ HEq ξ.θ e

/-- The structures with bundle `P` are exactly the homeomorphisms from the bundle of frames to
the extended bundle that lie over the identity of the manifold and commute with the actions of
the orthogonal group: the isomorphisms of principal bundles over the manifold. -/
theorem isStructureMap_iff (P : PrincipalBundle.{u} G X)
    (e : OrthonormalFrameBundle I X ≃ₜ P.extendGroup ρ) :
    IsStructureMap P e ↔ (∀ b, PrincipalBundle.extendGroup.proj (e b) = b.proj) ∧
      ∀ (b : OrthonormalFrameBundle I X) (A : Matrix.orthogonalGroup (Fin n) ℝ),
        e (b.smul A) = (e b).smul A := by
  constructor
  · rintro ⟨ξ, h, he⟩
    subst h
    cases he
    exact ⟨ξ.proj_θ, ξ.θ_smul⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨P, e, h1, h2⟩, rfl, HEq.rfl⟩

end Structures

section Plane

attribute [local instance] HnManifold.topologicalSpace HnManifold.chartedSpace
  HnManifold.isManifold HnManifold.riemannianBundle HnManifold.isContMDiffRiemannianBundle
  HnManifold.isContinuousRiemannianBundle

variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- A structure on flat space for a group `G` with a continuous homomorphism `ρ` to the
orthogonal group, depending on an orthogonal matrix `S`: the bundle is the trivial bundle over
the Euclidean space, and the frame `b` at `x` goes to the class of `((x, 1), S * M(b))` with
`M(b)` the matrix of `b`. -/
def flatOf (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (S : Matrix.orthogonalGroup (Fin n) ℝ) :
    HnStructure.{0} 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ρ where
  bundle := PrincipalBundle.trivial (EuclideanSpace ℝ (Fin n)) G
  θ := (flatHomeomorph n).trans
    (((Homeomorph.refl (EuclideanSpace ℝ (Fin n))).prodCongr (Homeomorph.mulLeft S)).trans
      (PrincipalBundle.trivialExtendGroupHomeomorph ρ).symm)
  proj_θ _ := rfl
  θ_smul b A := by
    change (PrincipalBundle.trivialExtendGroupHomeomorph ρ).symm
      ((flatHomeomorph n (b.smul A)).1, S * (flatHomeomorph n (b.smul A)).2) = _
    rw [flatHomeomorph_smul, ← mul_assoc]
    rfl

/-- A flat structure sends a frame at `x` to the class of `((x, 1), S * M)`, with `M` the matrix
of the frame. -/
theorem flatOf_θ_apply (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    (S : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    (flatOf ρ S).θ b =
      PrincipalBundle.extendGroup.mk (P := PrincipalBundle.trivial (EuclideanSpace ℝ (Fin n)) G) ρ
        ((b.proj, 1), S * FlatFrame.toMatrix b.frame) := rfl

/-- In the coordinates of the extended trivial bundle, a flat structure sends a frame to its
base point and `S` times its matrix. -/
theorem trivialExtendGroupHomeomorph_flatOf_θ (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    (S : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    PrincipalBundle.trivialExtendGroupHomeomorph ρ ((flatOf ρ S).θ b) =
      (b.proj, S * FlatFrame.toMatrix b.frame) :=
  (PrincipalBundle.trivialExtendGroupHomeomorph ρ).apply_symm_apply _

/-- Flat space with one of its flat structures for a group `G` over the orthogonal group. -/
def flatManifold (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    (S : Matrix.orthogonalGroup (Fin n) ℝ) :
    HnManifold.{0} 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ρ where
  carrier := EuclideanSpace ℝ (Fin n)
  hnStructure := flatOf ρ S

/-- For the special orthogonal group and a flat structure, the frames that come from the bundle
of the group, the classes of the pairs `(p, 1)`, are the frames `b` for which `S * M(b)` has
determinant one. -/
theorem flatOf_θ_mem_range_iff (S : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    (flatOf (FlatFrame.specialOrthogonalInclusion n) S).θ b ∈
        Set.range (fun p ↦ PrincipalBundle.extendGroup.mk
          (P := PrincipalBundle.trivial (EuclideanSpace ℝ (Fin n))
            (Matrix.specialOrthogonalGroup (Fin n) ℝ))
          (FlatFrame.specialOrthogonalInclusion n) (p, 1)) ↔
      ((S * FlatFrame.toMatrix b.frame : Matrix.orthogonalGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  rw [← FlatFrame.mem_range_specialOrthogonalInclusion]
  constructor
  · rintro ⟨⟨y, g⟩, hp⟩
    have h := congrArg
      (PrincipalBundle.trivialExtendGroupHomeomorph (FlatFrame.specialOrthogonalInclusion n)) hp
    rw [trivialExtendGroupHomeomorph_flatOf_θ,
      PrincipalBundle.trivialExtendGroupHomeomorph_mk, mul_one] at h
    exact ⟨g, congrArg Prod.snd h⟩
  · rintro ⟨g, hg⟩
    refine ⟨(b.proj, g), ?_⟩
    apply (PrincipalBundle.trivialExtendGroupHomeomorph
      (FlatFrame.specialOrthogonalInclusion n)).injective
    rw [trivialExtendGroupHomeomorph_flatOf_θ,
      PrincipalBundle.trivialExtendGroupHomeomorph_mk, mul_one, hg]

/-- The oriented flat plane as a manifold with structure for the special orthogonal group, the
example of the source. -/
def orientedPlane : HnManifold.{0} 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (FlatFrame.specialOrthogonalInclusion 2) :=
  flatManifold (FlatFrame.specialOrthogonalInclusion 2) 1

/-- The flat plane with the other orientation: the matrix of a frame is multiplied by a
reflection. -/
def reversedPlane : HnManifold.{0} 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (FlatFrame.specialOrthogonalInclusion 2) :=
  flatManifold (FlatFrame.specialOrthogonalInclusion 2) FlatFrame.axisReflection

/-- The underlying space of the oriented plane is the Euclidean plane. -/
theorem orientedPlane_carrier : orientedPlane.carrier = EuclideanSpace ℝ (Fin 2) := rfl

/-- The bundle of the oriented plane is the product of the plane with the special orthogonal
group. -/
theorem orientedPlane_bundle :
    orientedPlane.hnStructure.bundle = PrincipalBundle.trivial (EuclideanSpace ℝ (Fin 2))
      (Matrix.specialOrthogonalGroup (Fin 2) ℝ) := rfl

/-- In the oriented plane a frame `b` at `x` goes to the class of `((x, 1), M(b))`, where `M(b)`
is the matrix with the vectors of `b` as columns. -/
theorem orientedPlane_θ
    (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :
    orientedPlane.hnStructure.θ b =
      PrincipalBundle.extendGroup.mk (P := PrincipalBundle.trivial (EuclideanSpace ℝ (Fin 2))
        (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) (FlatFrame.specialOrthogonalInclusion 2)
        ((b.proj, 1), FlatFrame.toMatrix b.frame) :=
  (flatOf_θ_apply (FlatFrame.specialOrthogonalInclusion 2) 1 b).trans (by rw [one_mul])

/-- In the oriented plane the frames that come from the bundle of the special orthogonal group
are the frames whose matrix has determinant one. -/
theorem orientedPlane_θ_mem_range_iff
    (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :
    orientedPlane.hnStructure.θ b ∈
        Set.range (fun p ↦ PrincipalBundle.extendGroup.mk
          (P := PrincipalBundle.trivial (EuclideanSpace ℝ (Fin 2))
            (Matrix.specialOrthogonalGroup (Fin 2) ℝ))
          (FlatFrame.specialOrthogonalInclusion 2) (p, 1)) ↔
      (FlatFrame.toMatrix b.frame : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  refine (flatOf_θ_mem_range_iff 1 b).trans ?_
  rw [one_mul]

/-- In the plane with the other orientation the frames that come from the bundle of the special
orthogonal group are the frames whose matrix has determinant minus one. -/
theorem reversedPlane_θ_mem_range_iff
    (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :
    reversedPlane.hnStructure.θ b ∈
        Set.range (fun p ↦ PrincipalBundle.extendGroup.mk
          (P := PrincipalBundle.trivial (EuclideanSpace ℝ (Fin 2))
            (Matrix.specialOrthogonalGroup (Fin 2) ℝ))
          (FlatFrame.specialOrthogonalInclusion 2) (p, 1)) ↔
      (FlatFrame.toMatrix b.frame : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  refine (flatOf_θ_mem_range_iff FlatFrame.axisReflection b).trans ?_
  change ((FlatFrame.axisReflection : Matrix (Fin 2) (Fin 2) ℝ) *
    (FlatFrame.toMatrix b.frame : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 ↔ _
  rw [Matrix.det_mul, FlatFrame.det_axisReflection]
  constructor <;> intro h <;> linarith

/-- The two structures of the plane are different, although the underlying Riemannian manifold
is the same: the standard frame at the origin comes from the bundle of the group for the first
and not for the second. -/
theorem orientedPlane_ne_reversedPlane : orientedPlane ≠ reversedPlane := by
  intro h
  have hξ : flatOf (FlatFrame.specialOrthogonalInclusion 2) 1 =
      flatOf (FlatFrame.specialOrthogonalInclusion 2) FlatFrame.axisReflection := by
    unfold orientedPlane reversedPlane flatManifold at h
    injection h
  have h1 := (flatOf_θ_mem_range_iff (n := 2) 1 ⟨0, FlatFrame.ofMatrix 0 1⟩).2 (by
    rw [FlatFrame.toMatrix_ofMatrix, one_mul]
    exact Matrix.det_one)
  have h2 := (congrArg (fun ξ : HnStructure.{0} 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) (FlatFrame.specialOrthogonalInclusion 2) ↦
    ξ.θ ⟨0, FlatFrame.ofMatrix 0 1⟩ ∈ Set.range (fun p : ξ.bundle.E ↦
      PrincipalBundle.extendGroup.mk (FlatFrame.specialOrthogonalInclusion 2) (p, 1))) hξ).mp h1
  have h3 := (flatOf_θ_mem_range_iff (n := 2) FlatFrame.axisReflection
    ⟨0, FlatFrame.ofMatrix 0 1⟩).1 h2
  rw [FlatFrame.toMatrix_ofMatrix, mul_one, FlatFrame.det_axisReflection] at h3
  norm_num at h3

/-- A Riemannian manifold underlies a manifold with structure exactly when it carries a
structure. -/
theorem exists_hnManifold_iff {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {X : Type u} [t : TopologicalSpace X]
    [c : ChartedSpace H X] [IsManifold I ∞ X] [r : RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
    {G : Type*} [Group G] [TopologicalSpace G] (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    (∃ M : HnManifold.{u} I ρ, M.carrier = X ∧ HEq M.topologicalSpace t ∧
      HEq M.chartedSpace c ∧ HEq M.riemannianBundle r) ↔ Nonempty (HnStructure.{u} I X ρ) := by
  constructor
  · rintro ⟨⟨X', ξ⟩, h, h1, h2, h3⟩
    cases h
    cases h1
    cases h2
    cases h3
    exact ⟨ξ⟩
  · rintro ⟨ξ⟩
    exact ⟨⟨X, ξ⟩, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- A manifold with structure is more than its Riemannian manifold: two of them can share the
space, the topology, the charts and the metric and still differ. -/
theorem exists_ne_of_same_riemannian :
    ∃ M N : HnManifold.{0} 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (FlatFrame.specialOrthogonalInclusion 2),
      M.carrier = N.carrier ∧ HEq M.topologicalSpace N.topologicalSpace ∧
        HEq M.chartedSpace N.chartedSpace ∧ HEq M.riemannianBundle N.riemannianBundle ∧ M ≠ N :=
  ⟨orientedPlane, reversedPlane, rfl, HEq.rfl, HEq.rfl, HEq.rfl, orientedPlane_ne_reversedPlane⟩

/-- A map that fails the definition: a homeomorphism over the identity, from the frames of the
plane to the extended trivial bundle, that is not the isomorphism of a structure, because it
does not commute with the actions.  The matrix of a frame is multiplied on the right by a
reflection. -/
theorem exists_homeomorph_not_equivariant :
    ∃ e : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ≃ₜ
        (PrincipalBundle.trivial (EuclideanSpace ℝ (Fin 2))
          (Matrix.specialOrthogonalGroup (Fin 2) ℝ)).extendGroup
            (FlatFrame.specialOrthogonalInclusion 2),
      (∀ b, PrincipalBundle.extendGroup.proj (e b) = b.proj) ∧ ¬ IsStructureMap _ e := by
  let t := PrincipalBundle.trivialExtendGroupHomeomorph (B := EuclideanSpace ℝ (Fin 2))
    (FlatFrame.specialOrthogonalInclusion 2)
  let φ : EuclideanSpace ℝ (Fin 2) × Matrix.orthogonalGroup (Fin 2) ℝ ≃ₜ
      EuclideanSpace ℝ (Fin 2) × Matrix.orthogonalGroup (Fin 2) ℝ :=
    (Homeomorph.refl _).prodCongr (Homeomorph.mulRight FlatFrame.axisReflection)
  let e := (flatHomeomorph 2).trans (φ.trans t.symm)
  have he : ∀ b, t (e b) = φ (flatHomeomorph 2 b) :=
    fun b ↦ t.apply_symm_apply _
  refine ⟨e, fun b ↦ ?_, fun h ↦ ?_⟩
  · rw [← PrincipalBundle.trivialExtendGroupHomeomorph_fst]
    exact congrArg Prod.fst (he b)
  · replace h := ((isStructureMap_iff _ e).1 h).2
    have h1 := congrArg t (h ⟨0, FlatFrame.ofMatrix 0 1⟩ FlatFrame.quarterTurn)
    rw [PrincipalBundle.trivialExtendGroupHomeomorph_smul, he, he,
      flatHomeomorph_smul] at h1
    have h2 : FlatFrame.toMatrix (FlatFrame.ofMatrix (0 : EuclideanSpace ℝ (Fin 2)) 1) *
        FlatFrame.quarterTurn * FlatFrame.axisReflection =
        FlatFrame.toMatrix (FlatFrame.ofMatrix (0 : EuclideanSpace ℝ (Fin 2)) 1) *
          FlatFrame.axisReflection * FlatFrame.quarterTurn := congrArg Prod.snd h1
    rw [FlatFrame.toMatrix_ofMatrix, one_mul, one_mul] at h2
    exact FlatFrame.quarterTurn_mul_axisReflection_ne h2

/-- A map that fails the definition: a homeomorphism from the frames of the plane to the
extended trivial bundle that commutes with the actions and is not the isomorphism of a
structure, because it is not over the identity.  The base point of a frame is translated. -/
theorem exists_homeomorph_not_over_identity :
    ∃ e : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ≃ₜ
        (PrincipalBundle.trivial (EuclideanSpace ℝ (Fin 2))
          (Matrix.specialOrthogonalGroup (Fin 2) ℝ)).extendGroup
            (FlatFrame.specialOrthogonalInclusion 2),
      (∀ (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
          (A : Matrix.orthogonalGroup (Fin 2) ℝ), e (b.smul A) = (e b).smul A) ∧
        ¬ IsStructureMap _ e := by
  let t := PrincipalBundle.trivialExtendGroupHomeomorph (B := EuclideanSpace ℝ (Fin 2))
    (FlatFrame.specialOrthogonalInclusion 2)
  let φ : EuclideanSpace ℝ (Fin 2) × Matrix.orthogonalGroup (Fin 2) ℝ ≃ₜ
      EuclideanSpace ℝ (Fin 2) × Matrix.orthogonalGroup (Fin 2) ℝ :=
    (Homeomorph.addRight (EuclideanSpace.single 0 1)).prodCongr (Homeomorph.refl _)
  let e := (flatHomeomorph 2).trans (φ.trans t.symm)
  have he : ∀ b, t (e b) = φ (flatHomeomorph 2 b) :=
    fun b ↦ t.apply_symm_apply _
  refine ⟨e, fun b A ↦ ?_, fun h ↦ ?_⟩
  · apply t.injective
    rw [PrincipalBundle.trivialExtendGroupHomeomorph_smul, he, he,
      flatHomeomorph_smul]
    rfl
  · have h1 := ((isStructureMap_iff _ e).1 h).1 ⟨0, FlatFrame.ofMatrix 0 1⟩
    rw [← PrincipalBundle.trivialExtendGroupHomeomorph_fst, he] at h1
    have h2 : (0 : EuclideanSpace ℝ (Fin 2)) + EuclideanSpace.single 0 1 = 0 := h1
    rw [zero_add] at h2
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h2
    simp at h3

end Plane

section Derivative

variable {G : Type*} [Group G] [TopologicalSpace G] {E_G : Type*} [NormedAddCommGroup E_G]
  [NormedSpace ℝ E_G] {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  [ChartedSpace H_G G] (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)

/-- The derivative of a homomorphism at the identity sends zero to zero. -/
theorem derivHom_zero : Matrix.orthogonalGroup.derivHom I_G ρ 0 = 0 :=
  Matrix.ext fun j i ↦ map_zero (mfderiv I_G 𝓘(ℝ, ℝ)
    (fun g : G ↦ (ρ g : Matrix (Fin n) (Fin n) ℝ) j i) 1)

/-- The derivative of a homomorphism at the identity is homogeneous. -/
theorem derivHom_smul (c : ℝ) (ξ : GroupLieAlgebra I_G G) :
    Matrix.orthogonalGroup.derivHom I_G ρ (c • ξ) =
      c • Matrix.orthogonalGroup.derivHom I_G ρ ξ :=
  Matrix.ext fun j i ↦ map_smul (mfderiv I_G 𝓘(ℝ, ℝ)
    (fun g : G ↦ (ρ g : Matrix (Fin n) (Fin n) ℝ) j i) 1) c ξ

/-- The trivial homomorphism has derivative zero. -/
theorem derivHom_one (ξ : GroupLieAlgebra I_G G) :
    Matrix.orthogonalGroup.derivHom I_G (1 : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) ξ = 0 := by
  refine Matrix.ext fun j i ↦ ?_
  change @id ℝ (mfderiv I_G 𝓘(ℝ, ℝ) (fun _ : G ↦ (1 : Matrix (Fin n) (Fin n) ℝ) j i) 1 ξ) = 0
  rw [mfderiv_const]
  rfl

/-- The derivative of a smooth homomorphism to the orthogonal group has skew-symmetric values. -/
theorem derivHom_apply_add_swap
    (hρ : ∀ j i, ContMDiff I_G 𝓘(ℝ, ℝ) ∞ fun g : G ↦ (ρ g : Matrix (Fin n) (Fin n) ℝ) j i)
    (ξ : GroupLieAlgebra I_G G) (i j : Fin n) :
    Matrix.orthogonalGroup.derivHom I_G ρ ξ i j +
      Matrix.orthogonalGroup.derivHom I_G ρ ξ j i = 0 := by
  classical
  have hd : ∀ a b, MDifferentiableAt I_G 𝓘(ℝ, ℝ)
      (fun g : G ↦ (ρ g : Matrix (Fin n) (Fin n) ℝ) a b) 1 :=
    fun a b ↦ (hρ a b).mdifferentiableAt (by simp)
  have h := HasMFDerivAt.sum (t := Finset.univ) (f := fun k g ↦
    (ρ g : Matrix (Fin n) (Fin n) ℝ) k j * (ρ g : Matrix (Fin n) (Fin n) ℝ) k i) (z := (1 : G))
    fun k _ ↦ (hd k j).hasMFDerivAt.mul (hd k i).hasMFDerivAt
  have hc : (∑ k, fun g : G ↦
      (ρ g : Matrix (Fin n) (Fin n) ℝ) k j * (ρ g : Matrix (Fin n) (Fin n) ℝ) k i) =
      fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) j i := by
    funext g
    rw [Finset.sum_apply]
    exact congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (ρ g).2) j) i
  rw [hc] at h
  have h0 := DFunLike.congr_fun (h.mfderiv.symm.trans mfderiv_const) ξ
  have h0' := (sum_apply (F := E_G →L[ℝ] ℝ) Finset.univ _ ξ).symm.trans h0
  change ∑ k, ((ρ 1 : Matrix (Fin n) (Fin n) ℝ) k j *
      Matrix.orthogonalGroup.derivHom I_G ρ ξ k i +
    (ρ 1 : Matrix (Fin n) (Fin n) ℝ) k i * Matrix.orthogonalGroup.derivHom I_G ρ ξ k j) =
      (0 : ℝ) at h0'
  simp only [map_one, OneMemClass.coe_one, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h0'
  linarith

end Derivative

section Frame

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)] [IsManifold I 1 X]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
  {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}
  (S : HnStructure.{u} I X ρ)

/-- The isomorphism sends the frame of a point to the class of the point and the identity. -/
theorem θ_frame (p : S.bundle.E) :
    S.θ (S.frame p) = PrincipalBundle.extendGroup.mk ρ (p, 1) :=
  S.θ.apply_symm_apply _

/-- The frame of a point lies over the base point of the point. -/
theorem frame_proj (p : S.bundle.E) : (S.frame p).proj = S.bundle.proj p :=
  proj_θ_symm S _

/-- The frames are equivariant: the frame of `p · g` is the frame of `p` moved by `ρ g`. -/
theorem frame_smul (p : S.bundle.E) (g : G) : S.frame (op g • p) = (S.frame p).smul (ρ g) := by
  refine (congrArg S.θ.symm ?_).trans (θ_symm_smul S _ _)
  refine Quot.sound ⟨g, Prod.ext ?_ ?_⟩
  · change p = op g⁻¹ • op g • p
    rw [_root_.smul_smul, ← op_mul, mul_inv_cancel, op_one, _root_.one_smul]
  · change (1 : Matrix.orthogonalGroup (Fin n) ℝ) * ρ g = ρ g * 1
    rw [one_mul, mul_one]

end Frame

section Differential

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)] [IsManifold I ∞ X]
  [IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
  {G : Type*} [Group G] [TopologicalSpace G] {E_G : Type*} [NormedAddCommGroup E_G]
  [NormedSpace ℝ E_G] {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  [ChartedSpace H_G G] [LieGroup I_G ∞ G] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}
  {hρ : ∀ j i, ContMDiff I_G 𝓘(ℝ, ℝ) ∞ fun g : G ↦ (ρ g : Matrix (Fin n) (Fin n) ℝ) j i}
  {S : HnStructure.{u} I X ρ} [ChartedSpace H' S.bundle.E] [IsManifold I' ∞ S.bundle.E]
  [IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
  {hP : S.bundle.IsSmooth I I_G I'}

/-- The condition does not depend on a choice of covariant derivative: it holds for every one
without torsion that is compatible with the metric. -/
theorem map_leviCivita_of (D : DifferentialHnStructure I_G I' hρ S hP)
    (cov : CovariantDerivative I (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x))
    (ht : cov.torsion = 0)
    (hm : cov.IsMetricCompatible)
    (i : Fin n) (p : S.bundle.E) (v : TangentSpace I' p) (Y : (x : X) → TangentSpace I x)
    (hY : MDiffAt (T% Y) (S.frame p).proj) :
    mfderiv I' 𝓘(ℝ, ℝ) (fun q ↦ inner ℝ ((S.frame q).frame i) (Y (S.frame q).proj)) p v =
      inner ℝ ((S.frame p).frame i)
          (cov Y (S.frame p).proj (mfderiv I' I (fun q ↦ (S.frame q).proj) p v)) +
        ∑ j, Matrix.orthogonalGroup.derivHom I_G ρ (D.connectionForm p v) j i *
          inner ℝ ((S.frame p).frame j) (Y (S.frame p).proj) := by
  obtain ⟨cov', ht', hm', h⟩ := D.map_leviCivita
  rw [CovariantDerivative.apply_eq_of_torsion_eq_zero_of_isMetricCompatible cov cov' ht hm ht'
    hm' hY]
  exact h i p v Y hY

/-- Where the connection vanishes on a vector, the frame is parallel along it. -/
theorem frame_parallel_of_eq_zero (D : DifferentialHnStructure I_G I' hρ S hP)
    (cov : CovariantDerivative I (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x))
    (ht : cov.torsion = 0)
    (hm : cov.IsMetricCompatible)
    (i : Fin n) (p : S.bundle.E) (v : TangentSpace I' p) (hv : D.connectionForm p v = 0)
    (Y : (x : X) → TangentSpace I x) (hY : MDiffAt (T% Y) (S.frame p).proj) :
    mfderiv I' 𝓘(ℝ, ℝ) (fun q ↦ inner ℝ ((S.frame q).frame i) (Y (S.frame q).proj)) p v =
      inner ℝ ((S.frame p).frame i)
          (cov Y (S.frame p).proj (mfderiv I' I (fun q ↦ (S.frame q).proj) p v)) := by
  rw [map_leviCivita_of D cov ht hm i p v Y hY, hv, derivHom_zero]
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

omit [IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)] in
/-- The connection induced on the frames is determined by the metric. -/
theorem derivHom_connectionForm_eq (D D' : DifferentialHnStructure I_G I' hρ S hP)
    (p : S.bundle.E) (v : TangentSpace I' p) :
    Matrix.orthogonalGroup.derivHom I_G ρ (D.connectionForm p v) =
      Matrix.orthogonalGroup.derivHom I_G ρ (D'.connectionForm p v) := by
  classical
  refine Matrix.ext fun j i ↦ ?_
  have : IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin n))
      (fun x : X ↦ TangentSpace I x) := .of_le (n := ∞) (by simp)
  obtain ⟨cov, ht, hm, h⟩ := D.map_leviCivita
  let Y := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) ((S.frame p).frame j)
  have hY : MDiffAt (T% Y) (S.frame p).proj := FiberBundle.mdifferentiableAt_extend ..
  have h1 := h i p v Y hY
  have h2 := map_leviCivita_of D' cov ht hm i p v Y hY
  have hYp : Y (S.frame p).proj = (S.frame p).frame j := FiberBundle.extend_apply_self (EuclideanSpace ℝ (Fin n)) _
  simp only [hYp, orthonormal_iff_ite.1 (S.frame p).frame.orthonormal, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1 h2
  exact add_left_cancel (h1.symm.trans h2)

omit [IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)] in
/-- When the derivative of `ρ` is injective a structure has at most one connection. -/
theorem connectionForm_eq_of_injective
    (hinj : Function.Injective (Matrix.orthogonalGroup.derivHom I_G ρ))
    (D D' : DifferentialHnStructure I_G I' hρ S hP) : D.connectionForm = D'.connectionForm :=
  funext fun p ↦ ContinuousLinearMap.ext fun v ↦ hinj (derivHom_connectionForm_eq D D' p v)

/-- Along a smooth section `s` the covariant derivative of the `i`-th vector of the frame is the
combination of the vectors of the frame with the coefficients given by the pullback by `s` of
the induced connection. -/
theorem leviCivita_frame_section (D : DifferentialHnStructure I_G I' hρ S hP)
    (cov : CovariantDerivative I (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x))
    (ht : cov.torsion = 0)
    (hm : cov.IsMetricCompatible)
    (s : X → S.bundle.E) (hs : ContMDiff I I' ∞ s) (hsec : ∀ y, S.bundle.proj (s y) = y)
    (e : Fin n → (y : X) → TangentSpace I y)
    (he : ∀ i y, (⟨y, e i y⟩ : TangentBundle I X) =
      ⟨(S.frame (s y)).proj, (S.frame (s y)).frame i⟩)
    (i : Fin n) (x : X) (w : TangentSpace I x) :
    cov (e i) x w = ∑ j, Matrix.orthogonalGroup.derivHom I_G ρ
      (D.connectionForm (s x) (mfderiv I I' s x w)) j i • e j x := by
  classical
  set v := mfderiv I I' s x w with hv
  have hpx : (S.frame (s x)).proj = x := (frame_proj S _).trans (hsec x)
  have heC : ∀ k, ContMDiff I I.tangent ∞ fun y ↦ (⟨y, e k y⟩ : TangentBundle I X) := fun k ↦
    ((D.contMDiff_frame k).comp hs).congr fun y ↦ he k y
  have heF : ∀ k l y, inner ℝ ((S.frame (s y)).frame k) (e l (S.frame (s y)).proj) =
      if k = l then 1 else 0 := by
    intro k l y
    have key : ∀ b : OrthonormalFrameBundle I X, b.proj = y →
        (⟨y, e l y⟩ : TangentBundle I X) = ⟨b.proj, b.frame l⟩ →
          inner ℝ (b.frame k) (e l b.proj) = if k = l then 1 else 0 := by
      rintro ⟨z, f⟩ rfl h
      rw [eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2]
      exact orthonormal_iff_ite.1 f.orthonormal k l
    exact key _ ((frame_proj S _).trans (hsec y)) (he l y)
  have hcomp : ∀ k, inner ℝ ((S.frame (s x)).frame k)
      (cov (e i) (S.frame (s x)).proj (mfderiv I' I (fun q ↦ (S.frame q).proj) (s x) v)) =
      Matrix.orthogonalGroup.derivHom I_G ρ (D.connectionForm (s x) v) k i := by
    intro k
    have hYd : MDiffAt (T% (e i)) (S.frame (s x)).proj := (heC i).mdifferentiableAt (by simp)
    have h := map_leviCivita_of D cov ht hm k (s x) v (e i) hYd
    have hproj : ContMDiff I' I ∞ fun q ↦ (S.frame q).proj := by
      simp only [frame_proj]
      exact hP.contMDiff_proj
    have hf : MDifferentiableAt I' 𝓘(ℝ, ℝ)
        (fun q ↦ inner ℝ ((S.frame q).frame k) (e i (S.frame q).proj)) (s x) :=
      MDifferentiableAt.inner_bundle (IB := I) (b := fun q ↦ (S.frame q).proj)
        ((D.contMDiff_frame k).mdifferentiableAt (by simp))
        (((heC i).comp hproj).mdifferentiableAt (by simp))
    have hzero : mfderiv I' 𝓘(ℝ, ℝ)
        (fun q ↦ inner ℝ ((S.frame q).frame k) (e i (S.frame q).proj)) (s x) v = 0 := by
      rw [hv, ← mfderiv_comp_apply (I' := I') x hf (hs.mdifferentiableAt (by simp))]
      have hc : ((fun q ↦ inner ℝ ((S.frame q).frame k) (e i (S.frame q).proj)) ∘ s) =
          fun _ ↦ if k = i then (1 : ℝ) else 0 := funext fun y ↦ heF k i y
      rw [hc, mfderiv_const]
      rfl
    rw [hzero] at h
    simp only [heF, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h
    have h' : (0 : ℝ) = inner ℝ ((S.frame (s x)).frame k)
          (cov (e i) (S.frame (s x)).proj (mfderiv I' I (fun q ↦ (S.frame q).proj) (s x) v)) +
        Matrix.orthogonalGroup.derivHom I_G ρ (D.connectionForm (s x) v) i k := h
    exact (eq_neg_of_add_eq_zero_left h'.symm).trans
      (eq_neg_of_add_eq_zero_left
        (derivHom_apply_add_swap ρ hρ (D.connectionForm (s x) v) k i)).symm
  have hw : mfderiv I' I (fun q ↦ (S.frame q).proj) (s x) v = w := by
    have hproj : ContMDiff I' I ∞ fun q ↦ (S.frame q).proj := by
      simp only [frame_proj]
      exact hP.contMDiff_proj
    rw [hv, ← mfderiv_comp_apply (I' := I') x (hproj.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))]
    have hc : ((fun q ↦ (S.frame q).proj) ∘ s) = id :=
      funext fun y ↦ (frame_proj S _).trans (hsec y)
    rw [hc, mfderiv_id]
    rfl
  rw [hw] at hcomp
  have key : ∀ (b : OrthonormalFrameBundle I X), b.proj = x →
      (∀ k, (⟨x, e k x⟩ : TangentBundle I X) = ⟨b.proj, b.frame k⟩) →
      (∀ k, inner ℝ (b.frame k) (cov (e i) b.proj w) =
        Matrix.orthogonalGroup.derivHom I_G ρ (D.connectionForm (s x) v) k i) →
      cov (e i) x w = ∑ j, Matrix.orthogonalGroup.derivHom I_G ρ (D.connectionForm (s x) v) j i •
        e j x := by
    rintro ⟨y, f⟩ rfl hb hk
    rw [← f.sum_repr' (cov (e i) y w)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hk k, eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp (hb k)).2]
  exact key (S.frame (s x)) hpx (fun k ↦ he k x) hcomp

end Differential

section FlatSpace

variable {G : Type} [Group G] [TopologicalSpace G] {E_G : Type*} [NormedAddCommGroup E_G]
  [NormedSpace ℝ E_G] {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G)
  [ChartedSpace H_G G] [LieGroup I_G ∞ G] [ContinuousMul G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}

/-- The charts of the product on the bundle of a flat structure. -/
instance flatCharts (S : Matrix.orthogonalGroup (Fin n) ℝ) :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) H_G) (flatOf ρ S).bundle.E :=
  inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) H_G)
    (EuclideanSpace ℝ (Fin n) × G))

/-- The bundle of a flat structure is a smooth manifold. -/
instance flatManifoldStructure (S : Matrix.orthogonalGroup (Fin n) ℝ) :
    IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod I_G) ∞ (flatOf ρ S).bundle.E :=
  inferInstanceAs (IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod I_G) ∞
    (EuclideanSpace ℝ (Fin n) × G))

attribute [local instance] PrincipalBundle.trivialChartedSpace

/-- The bundle of a flat structure is smooth. -/
theorem flat_isSmooth (S : Matrix.orthogonalGroup (Fin n) ℝ) :
    (flatOf ρ S).bundle.IsSmooth 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I_G
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod I_G) :=
  haveI := PrincipalBundle.isManifold_trivial 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I_G
    (EuclideanSpace ℝ (Fin n)) G
  PrincipalBundle.isSmooth_trivial 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I_G (EuclideanSpace ℝ (Fin n)) G

/-- The connection of the product trivialisation of a flat structure. -/
def flatForm (S : Matrix.orthogonalGroup (Fin n) ℝ) (p : (flatOf ρ S).bundle.E) :
    TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod I_G) p →L[ℝ] GroupLieAlgebra I_G G :=
  PrincipalBundle.trivializationForm I_G (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod I_G) Prod.snd p

/-- The frame which a flat structure attaches to `(x, g)`: the matrix `S⁻¹ * ρ g` at `x`. -/
theorem flat_frame (S : Matrix.orthogonalGroup (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n) × G) :
    (flatOf ρ S).frame q = ⟨q.1, FlatFrame.ofMatrix q.1 (S⁻¹ * (ρ q.2 * 1))⟩ := rfl

/-- Every flat structure of a smooth homomorphism carries a differential structure, the
connection of its trivialisation: translation of frames is the parallel transport. -/
def flatDifferential
    (hρ : ∀ j i, ContMDiff I_G 𝓘(ℝ, ℝ) ∞ fun g : G ↦ (ρ g : Matrix (Fin n) (Fin n) ℝ) j i)
    (S : Matrix.orthogonalGroup (Fin n) ℝ) :
    DifferentialHnStructure I_G (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod I_G) hρ (flatOf ρ S)
      (flat_isSmooth I_G S) where
  connectionForm := flatForm I_G S
  isConnection := PrincipalBundle.isConnection_trivializationForm (flat_isSmooth I_G S)
    (contMDiff_snd (M := EuclideanSpace ℝ (Fin n)) (N := G)) fun _ _ ↦ rfl
  contMDiff_frame i := by
    change ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod I_G)
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent ∞ fun q : EuclideanSpace ℝ (Fin n) × G ↦
        (⟨q.1, FlatFrame.ofMatrix q.1 (S⁻¹ * (ρ q.2 * 1)) i⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    refine FlatFrame.contMDiff_frame (f := Prod.fst) contMDiff_fst (fun k l ↦ ?_) i
    simp only [mul_one, Submonoid.coe_mul, Matrix.mul_apply]
    exact contMDiff_finsetSum fun a _ ↦
      (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (S⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ).1 k a)).smul
        ((hρ a l).comp contMDiff_snd)
  map_leviCivita := by
    refine ⟨FlatFrame.leviCivita _, FlatFrame.torsion_leviCivita,
      FlatFrame.isMetricCompatible_leviCivita, fun i (p : EuclideanSpace ℝ (Fin n) × G)
        (v : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod I_G) p) Y hY ↦ ?_⟩
    set A := S⁻¹ * ρ p.2 with hA
    let F : EuclideanSpace ℝ (Fin n) × G → G := fun q ↦ p.2⁻¹ * q.2
    have hF : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod I_G) I_G ∞ F :=
      contMDiff_const.mul contMDiff_snd
    have hAq : ∀ q : EuclideanSpace ℝ (Fin n) × G, S⁻¹ * (ρ q.2 * 1) = A * ρ (F q) := fun q ↦ by
      rw [hA, mul_one, mul_assoc, ← map_mul, mul_inv_cancel_left]
    have h := FlatFrame.mfderiv_inner_frame (h := fun q ↦ ρ (F q)) (p := p) A
      mdifferentiableAt_fst (fun j k ↦ ((hρ j k).comp hF).mdifferentiableAt (by simp))
      (by simp [F]) (Y := Y) hY i v
    have hfun : (fun q : EuclideanSpace ℝ (Fin n) × G ↦
        inner ℝ (FlatFrame.ofMatrix q.1 (S⁻¹ * (ρ q.2 * 1)) i) (Y q.1)) =
        fun q ↦ inner ℝ (FlatFrame.ofMatrix q.1 (A * ρ (F q)) i) (Y q.1) :=
      funext fun q ↦ by rw [hAq]
    have hd : ∀ j, @id ℝ (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod I_G) 𝓘(ℝ, ℝ)
        (fun q ↦ (ρ (F q) : Matrix (Fin n) (Fin n) ℝ) j i) p v) =
        Matrix.orthogonalGroup.derivHom I_G ρ (flatForm I_G (ρ := ρ) S p v) j i := fun j ↦
      (mfderiv_comp_apply_of_eq
        (g := fun g : G ↦ (ρ g : Matrix (Fin n) (Fin n) ℝ) j i) (f := F) p
        ((hρ j i).mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))
        (inv_mul_cancel p.2) v)
    rw [show (flatOf ρ S).frame = fun q : EuclideanSpace ℝ (Fin n) × G ↦
        (⟨q.1, FlatFrame.ofMatrix q.1 (S⁻¹ * (ρ q.2 * 1))⟩ : OrthonormalFrameBundle
          𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) from funext (flat_frame S)]
    change mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod I_G) 𝓘(ℝ, ℝ) (fun q ↦
        inner ℝ (FlatFrame.ofMatrix q.1 (S⁻¹ * (ρ q.2 * 1)) i) (Y q.1)) p v =
      inner ℝ (FlatFrame.ofMatrix p.1 (S⁻¹ * (ρ p.2 * 1)) i)
        (FlatFrame.leviCivita _ Y p.1 (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod I_G)
          𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Prod.fst p v)) +
      ∑ j, Matrix.orthogonalGroup.derivHom I_G ρ (flatForm I_G (ρ := ρ) S p v) j i *
        inner ℝ (FlatFrame.ofMatrix p.1 (S⁻¹ * (ρ p.2 * 1)) j) (Y p.1)
    rw [hfun, mul_one (ρ p.2), ← hA]
    simp only [← hd]
    exact h

end FlatSpace

section PlaneDifferential

/-- The velocity of `Circle.exp` at `0`, a vector of the Lie algebra of the circle. -/
def circleVelocity : GroupLieAlgebra (𝓡 1) Circle :=
  @id (EuclideanSpace ℝ (Fin 1)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ))

/-- The derivative of the rotations sends the velocity of `Circle.exp` to the quarter turn. -/
theorem derivHom_circleVelocity :
    Matrix.orthogonalGroup.derivHom (𝓡 1) FlatFrame.circleRotation circleVelocity =
      !![0, -1; 1, 0] :=
  (Matrix.ext fun j i ↦ FlatFrame.mfderiv_circleRotation_exp j i).trans FlatFrame.coe_quarterTurn

/-- The derivative of the rotations of the plane is injective. -/
theorem derivHom_circleRotation_injective :
    Function.Injective (Matrix.orthogonalGroup.derivHom (𝓡 1) FlatFrame.circleRotation) := by
  have h0 : circleVelocity ≠ 0 := by
    intro h
    have h1 := congrFun (congrFun derivHom_circleVelocity 1) 0
    rw [h, derivHom_zero] at h1
    simp at h1
  have hd : Module.finrank ℝ (GroupLieAlgebra (𝓡 1) Circle) = 1 :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)
  intro a b hab
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hd h0 a
  obtain ⟨d, rfl⟩ := exists_smul_eq_of_finrank_eq_one hd h0 b
  rw [derivHom_smul, derivHom_smul, derivHom_circleVelocity] at hab
  have h2 := congrFun (congrFun hab 1) 0
  simp at h2
  rw [h2]

/-- The example of the source: the flat plane with the circle as special orthogonal group and
the connection of the product. -/
def planeDifferential :=
  flatDifferential (𝓡 1) (ρ := FlatFrame.circleRotation) FlatFrame.contMDiff_circleRotation 1

/-- The flat plane with the circle carries a differential structure. -/
theorem nonempty_plane_differential :
    Nonempty (DifferentialHnStructure (𝓡 1) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1))
      FlatFrame.contMDiff_circleRotation (flatOf FlatFrame.circleRotation 1)
      (flat_isSmooth (𝓡 1) 1)) :=
  ⟨planeDifferential⟩

/-- It carries only one: the connection is the form of the trivialisation. -/
theorem plane_connectionForm_eq
    (D : DifferentialHnStructure (𝓡 1) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 1))
      FlatFrame.contMDiff_circleRotation (flatOf FlatFrame.circleRotation 1)
      (flat_isSmooth (𝓡 1) 1)) :
    D.connectionForm = flatForm (𝓡 1) 1 :=
  connectionForm_eq_of_injective derivHom_circleRotation_injective D planeDifferential

end PlaneDifferential

section Framings

/-- The entries of the trivial homomorphism are smooth. -/
theorem contMDiff_one_apply (j i : Fin 2) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun g : ℝˣ ↦
    (((1 : ℝˣ →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ) g : Matrix.orthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) j i :=
  contMDiff_const (c := (1 : Matrix (Fin 2) (Fin 2) ℝ) j i)

/-- For the trivial homomorphism every connection on the bundle is a differential structure of
the constant framing: the connection is free. -/
theorem exists_differential_of_isConnection
    (Θ : ∀ p : (flatOf (1 : ℝˣ →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ) 1).bundle.E,
      TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) p →L[ℝ]
        GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)
    (hΘ : (flatOf (1 : ℝˣ →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ) 1).bundle.IsConnection 𝓘(ℝ, ℝ)
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) (flat_isSmooth 𝓘(ℝ, ℝ) 1) Θ) :
    ∃ D : DifferentialHnStructure 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      contMDiff_one_apply (flatOf (1 : ℝˣ →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ) 1)
      (flat_isSmooth 𝓘(ℝ, ℝ) 1), D.connectionForm = Θ := by
  let D₀ := flatDifferential 𝓘(ℝ, ℝ) (ρ := (1 : ℝˣ →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ))
    contMDiff_one_apply 1
  obtain ⟨cov, ht, hm, h⟩ := D₀.map_leviCivita
  refine ⟨⟨Θ, hΘ, D₀.contMDiff_frame, cov, ht, hm, fun i p v Y hY ↦ ?_⟩, rfl⟩
  rw [h i p v Y hY]
  simp only [derivHom_one]
  rfl

/-- A family of linear maps that is not a connection is not admitted: the form of a
differential structure is never zero. -/
theorem connectionForm_ne_zero
    (D : DifferentialHnStructure 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      contMDiff_one_apply (flatOf (1 : ℝˣ →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ) 1)
      (flat_isSmooth 𝓘(ℝ, ℝ) 1)) :
    ∃ p v, D.connectionForm p v ≠ 0 := by
  let p : (flatOf (1 : ℝˣ →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ) 1).bundle.E :=
    ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝˣ)
  refine ⟨p, mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
    (fun a : ℝˣ ↦ op a • p) 1 (1 : ℝ), fun h ↦ ?_⟩
  exact (one_ne_zero : (1 : ℝ) ≠ 0) ((D.isConnection.vertical p (1 : ℝ)).symm.trans h)

/-- The rotation of the plane by the angle `a`. -/
def rotation (a : ℝ) : Matrix.orthogonalGroup (Fin 2) ℝ :=
  FlatFrame.circleRotation (Circle.exp a)

/-- The rotation by an angle is continuous in the angle. -/
theorem continuous_rotation : Continuous rotation :=
  FlatFrame.circleRotation.continuous.comp Circle.exp.continuous

/-- Rotating and rotating back is the identity. -/
theorem rotation_mul_neg (a : ℝ) : rotation a * rotation (-a) = 1 := by
  rw [rotation, rotation, ← map_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, map_one]

/-- Multiplying the matrix over a point of the plane by the rotation back by its first
coordinate. -/
def turn : EuclideanSpace ℝ (Fin 2) × Matrix.orthogonalGroup (Fin 2) ℝ ≃ₜ
    EuclideanSpace ℝ (Fin 2) × Matrix.orthogonalGroup (Fin 2) ℝ where
  toFun q := (q.1, rotation (-(q.1 0)) * q.2)
  invFun q := (q.1, rotation (q.1 0) * q.2)
  left_inv q := Prod.ext rfl (by
    change rotation (q.1 0) * (rotation (-(q.1 0)) * q.2) = q.2
    rw [← mul_assoc, rotation_mul_neg, one_mul])
  right_inv q := Prod.ext rfl (by
    change rotation (-(q.1 0)) * (rotation (q.1 0) * q.2) = q.2
    have h := rotation_mul_neg (-(q.1 0))
    rw [neg_neg] at h
    rw [← mul_assoc, h, one_mul])
  continuous_toFun := continuous_fst.prodMk ((continuous_rotation.comp
    (((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)).neg)).mul
      continuous_snd)
  continuous_invFun := continuous_fst.prodMk ((continuous_rotation.comp
    ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst))).mul
      continuous_snd)

/-- A framing of the plane that turns with the first coordinate, as a structure for the trivial
homomorphism. -/
def turningFraming : HnStructure.{0} 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
    (1 : ℝˣ →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ) where
  bundle := PrincipalBundle.trivial (EuclideanSpace ℝ (Fin 2)) ℝˣ
  θ := (flatHomeomorph 2).trans (turn.trans
    (PrincipalBundle.trivialExtendGroupHomeomorph 1).symm)
  proj_θ _ := rfl
  θ_smul b A := by
    change (PrincipalBundle.trivialExtendGroupHomeomorph 1).symm
      (turn (flatHomeomorph 2 (b.smul A))) = _
    rw [flatHomeomorph_smul]
    change (PrincipalBundle.trivialExtendGroupHomeomorph 1).symm
      ((flatHomeomorph 2 b).1, rotation (-((flatHomeomorph 2 b).1 0)) *
        ((flatHomeomorph 2 b).2 * A)) = _
    rw [← mul_assoc]
    rfl

/-- The charts of the product on the bundle of the turning framing. -/
instance turningCharts : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ)
    turningFraming.bundle.E :=
  inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ)
    (EuclideanSpace ℝ (Fin 2) × ℝˣ))

/-- The bundle of the turning framing is a smooth manifold. -/
instance turningManifold : IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) ∞
    turningFraming.bundle.E :=
  inferInstanceAs (IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) ∞
    (EuclideanSpace ℝ (Fin 2) × ℝˣ))

/-- The frame of the turning framing at `x` is the rotation by the first coordinate of `x`. -/
theorem turning_frame (q : EuclideanSpace ℝ (Fin 2) × ℝˣ) :
    turningFraming.frame q = ⟨q.1, FlatFrame.ofMatrix q.1 (rotation (q.1 0) * (1 * 1))⟩ := rfl

/-- A framing that turns along the plane is not parallel, so it carries no differential
structure. -/
theorem isEmpty_turning_differential
    (hP : turningFraming.bundle.IsSmooth 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ)
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))) :
    IsEmpty (DifferentialHnStructure 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      contMDiff_one_apply turningFraming hP) := by
  refine ⟨fun D ↦ ?_⟩
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let Y : (x : EuclideanSpace ℝ (Fin 2)) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x := fun _ ↦ e
  let p : EuclideanSpace ℝ (Fin 2) × ℝˣ := (0, 1)
  let v : EuclideanSpace ℝ (Fin 2) × ℝ := (EuclideanSpace.single 0 1, 0)
  have hY : MDiffAt (T% Y) (turningFraming.frame p).proj :=
    (FlatFrame.contMDiff_tangent_mk contMDiff_id (contMDiff_const (c := e))).mdifferentiableAt
      (by simp)
  have h := map_leviCivita_of D (FlatFrame.leviCivita _) FlatFrame.torsion_leviCivita
    FlatFrame.isMetricCompatible_leviCivita 0 p v Y hY
  have hr : ∀ t : ℝ, (rotation t : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = Real.sin t := fun t ↦ by
    simp [rotation, FlatFrame.coe_circleRotation, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hfun : (fun q : EuclideanSpace ℝ (Fin 2) × ℝˣ ↦
      inner ℝ (FlatFrame.ofMatrix q.1 (rotation (q.1 0) * (1 * 1)) 0) (Y q.1)) =
      fun q ↦ (Real.sin ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) q.1 := by
    funext q
    rw [mul_one, mul_one]
    change inner ℝ (show EuclideanSpace ℝ (Fin 2) from
      FlatFrame.ofMatrix q.1 (rotation (q.1 0)) 0) e = _
    rw [FlatFrame.ofMatrix_eq]
    simp [e, EuclideanSpace.inner_single_right, hr]
  have hderiv : HasFDerivAt (Real.sin ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
      (Real.cos (p.1 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p.1 :=
    (Real.hasDerivAt_sin (p.1 0)).comp_hasFDerivAt p.1
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) (0 : Fin 2)).hasFDerivAt
  have hL := (hderiv.hasMFDerivAt.comp p (hasMFDerivAt_fst
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝˣ) p)).mfderiv
  rw [show turningFraming.frame = fun q : EuclideanSpace ℝ (Fin 2) × ℝˣ ↦
      (⟨q.1, FlatFrame.ofMatrix q.1 (rotation (q.1 0) * (1 * 1))⟩ : OrthonormalFrameBundle
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) from funext turning_frame] at h
  change mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝˣ ↦
        inner ℝ (FlatFrame.ofMatrix q.1 (rotation (q.1 0) * (1 * 1)) 0) (Y q.1)) p v = _ at h
  rw [hfun] at h
  have h1 := (DFunLike.congr_fun hL v).symm.trans h
  simp only [derivHom_one, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h1
  have h2 : Real.cos ((0 : EuclideanSpace ℝ (Fin 2)) 0) *
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 0 := by
    refine h1.trans ?_
    change inner ℝ _ (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ e) _ _) = (0 : ℝ)
    rw [fderiv_const_apply]
    exact inner_zero_right _
  simp at h2

end Framings

end

end HnStructureSanity
