import Canon.Topology.FiberBundle.Associated
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Frames of flat space and the trivial bundle with a larger group

Two ingredients of the flat model of a manifold with a structure group, kept free of the
definitions that use them.

* `PrincipalBundle.trivialExtendGroupHomeomorph`: extending the group of the trivial principal
  bundle `B × G` along a homomorphism `ρ : G → K` gives the trivial bundle `B × K`; the class of
  `((b, g), k)` corresponds to `(b, ρ g * k)`, compatibly with the projections and with the right
  actions of `K`.
* `FlatFrame.toMatrix` and `FlatFrame.ofMatrix`: an orthonormal frame of a tangent space of the
  Euclidean space `ℝⁿ` with its flat metric is the same thing as an orthogonal matrix, whose
  columns are the vectors of the frame.  Changing the frame by a linear isometry of the model
  space multiplies the matrix on the right (`FlatFrame.toMatrix_ofRepr_trans_symm`), and both
  passages are continuous (`FlatFrame.continuous_frames`,
  `FlatFrame.continuous_matrix_of_tangent`).

The file ends with the inclusion of the special orthogonal group and with two orthogonal
matrices of size two that do not commute, a quarter turn and a reflection.
-/

open Bundle MulOpposite Topology Set Manifold

universe u v

noncomputable section

namespace PrincipalBundle

variable {B G : Type u} [TopologicalSpace B] [Group G] [TopologicalSpace G] [ContinuousMul G]
  {K : Type v} [Group K] [TopologicalSpace K] [ContinuousMul K]

/-- The bundle obtained from the trivial `G`-bundle over `B` by extending the group along
`ρ : G → K` is the trivial `K`-bundle: the class of `((b, g), k)` goes to `(b, ρ g * k)`. -/
def trivialExtendGroupHomeomorph (ρ : G →ₜ* K) : (trivial B G).extendGroup ρ ≃ₜ B × K where
  toFun := Quot.lift (fun x : (trivial B G).E × K ↦ ((x.1.1, ρ x.1.2 * x.2) : B × K)) (by
    rintro ⟨⟨b, g⟩, k⟩ _ ⟨h, rfl⟩
    refine Prod.ext rfl ?_
    change ρ g * k = ρ (g * h⁻¹) * (ρ h * k)
    rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left])
  invFun x := extendGroup.mk ρ (((x.1, 1) : (trivial B G).E), x.2)
  left_inv := by
    rintro ⟨⟨⟨b, g⟩, k⟩⟩
    refine (Quot.sound ⟨g, ?_⟩).symm
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change (1 : G) = g * g⁻¹
    rw [mul_inv_cancel]
  right_inv := by
    rintro ⟨b, k⟩
    refine Prod.ext rfl ?_
    change ρ 1 * k = k
    rw [map_one, one_mul]
  continuous_toFun := continuous_quot_lift _
    ((continuous_fst.comp continuous_fst).prodMk
      ((ρ.continuous.comp (continuous_snd.comp continuous_fst)).mul continuous_snd))
  continuous_invFun := continuous_quot_mk.comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)

/-- The value of the trivialisation of the extended bundle on a class. -/
theorem trivialExtendGroupHomeomorph_mk (ρ : G →ₜ* K) (b : B) (g : G) (k : K) :
    trivialExtendGroupHomeomorph ρ (extendGroup.mk ρ (((b, g) : (trivial B G).E), k)) =
      (b, ρ g * k) := rfl

/-- The inverse of the trivialisation of the extended bundle. -/
theorem trivialExtendGroupHomeomorph_symm_apply (ρ : G →ₜ* K) (b : B) (k : K) :
    (trivialExtendGroupHomeomorph ρ).symm (b, k) =
      extendGroup.mk ρ (((b, 1) : (trivial B G).E), k) := rfl

/-- The trivialisation of the extended bundle commutes with the projections. -/
theorem trivialExtendGroupHomeomorph_fst (ρ : G →ₜ* K) (z : (trivial B G).extendGroup ρ) :
    (trivialExtendGroupHomeomorph ρ z).1 = extendGroup.proj z := by
  induction z using Quot.ind with
  | mk x => rfl

/-- The trivialisation of the extended bundle commutes with the right actions of `K`. -/
theorem trivialExtendGroupHomeomorph_smul (ρ : G →ₜ* K) (z : (trivial B G).extendGroup ρ)
    (a : K) :
    trivialExtendGroupHomeomorph ρ (z.smul a) =
      ((trivialExtendGroupHomeomorph ρ z).1, (trivialExtendGroupHomeomorph ρ z).2 * a) := by
  induction z using Quot.ind with
  | mk x => exact Prod.ext rfl (mul_assoc _ _ _).symm

/-- The projection of the point of the extended bundle with given coordinates. -/
theorem proj_trivialExtendGroupHomeomorph_symm (ρ : G →ₜ* K) (x : B × K) :
    extendGroup.proj ((trivialExtendGroupHomeomorph ρ).symm x) = x.1 := rfl

/-- In coordinates the right action of `K` on the extended bundle is multiplication on the
right of the second coordinate. -/
theorem trivialExtendGroupHomeomorph_symm_smul (ρ : G →ₜ* K) (x : B × K) (a : K) :
    ((trivialExtendGroupHomeomorph ρ).symm x).smul a =
      (trivialExtendGroupHomeomorph ρ).symm (x.1, x.2 * a) := rfl

end PrincipalBundle

namespace FlatFrame

/-- The flat metric of a vector space with an inner product varies continuously with the
point. -/
theorem isContinuousRiemannianBundle (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] :
    IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
  ⟨⟨(riemannianMetricVectorSpace F).inner, (riemannianMetricVectorSpace F).contMDiff.continuous,
    fun _ _ _ ↦ rfl⟩⟩

variable {n : ℕ}

/-- The inner product of two tangent vectors of flat space is the sum of the products of their
coordinates. -/
theorem inner_tangent {x : EuclideanSpace ℝ (Fin n)}
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    inner ℝ v w = ∑ i, WithLp.ofLp v i * WithLp.ofLp w i := by
  change inner ℝ (show EuclideanSpace ℝ (Fin n) from v) (show EuclideanSpace ℝ (Fin n) from w) = _
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The matrix of an orthonormal frame of a tangent space of flat space: its columns are the
vectors of the frame. -/
def toMatrix {x : EuclideanSpace ℝ (Fin n)}
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.of fun i j ↦ WithLp.ofLp (b j) i, by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext j k
    have h := (orthonormal_iff_ite.1 b.orthonormal) j k
    rw [inner_tangent] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    rfl⟩

/-- The entries of the matrix of a frame are the coordinates of its vectors. -/
theorem toMatrix_apply {x : EuclideanSpace ℝ (Fin n)}
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
    (i j : Fin n) :
    (toMatrix b : Matrix (Fin n) (Fin n) ℝ) i j = WithLp.ofLp (b j) i := rfl

/-- The frame of the tangent space at a point of flat space whose vectors are the columns of an
orthogonal matrix. -/
def ofMatrix (x : EuclideanSpace ℝ (Fin n)) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
  have h : Orthonormal ℝ (fun j ↦ (show TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x from
      WithLp.toLp 2 fun i ↦ (A : Matrix (Fin n) (Fin n) ℝ) i j)) := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [inner_tangent]
    have hA := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 A.2) j) k
    rw [Matrix.mul_apply, Matrix.one_apply] at hA
    exact hA
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  OrthonormalBasis.mk h (by
    refine (h.linearIndependent.span_eq_top_of_card_eq_finrank' ?_).ge
    exact finrank_euclideanSpace.symm)

/-- The vectors of the frame of a matrix are its columns. -/
theorem ofMatrix_apply (x : EuclideanSpace ℝ (Fin n)) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (i j : Fin n) :
    WithLp.ofLp (ofMatrix x A j) i = (A : Matrix (Fin n) (Fin n) ℝ) i j := by
  rw [ofMatrix, OrthonormalBasis.coe_mk]

/-- The matrix of the frame of a matrix is that matrix. -/
theorem toMatrix_ofMatrix (x : EuclideanSpace ℝ (Fin n)) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    toMatrix (ofMatrix x A) = A :=
  Subtype.ext (Matrix.ext fun i j ↦ ofMatrix_apply x A i j)

/-- The frame of the matrix of a frame is that frame. -/
theorem ofMatrix_toMatrix {x : EuclideanSpace ℝ (Fin n)}
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)) :
    ofMatrix x (toMatrix b) = b := by
  refine DFunLike.ext _ _ fun j ↦ ?_
  refine (WithLp.ofLp_injective 2) (funext fun i ↦ ?_)
  exact ofMatrix_apply x (toMatrix b) i j

/-- Changing a frame by a linear isometry of the model space multiplies its matrix on the right
by the matrix of the isometry. -/
theorem toMatrix_ofRepr_trans_symm {x : EuclideanSpace ℝ (Fin n)}
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (k j : Fin n) :
    (toMatrix (OrthonormalBasis.ofRepr (b.repr.trans L.symm)) : Matrix (Fin n) (Fin n) ℝ) k j =
      ∑ i, (toMatrix b : Matrix (Fin n) (Fin n) ℝ) k i * L (EuclideanSpace.single j 1) i := by
  rw [toMatrix_apply]
  have h : (OrthonormalBasis.ofRepr (b.repr.trans L.symm)) j =
      ∑ i, L (EuclideanSpace.single j 1) i • b i := by
    rw [← OrthonormalBasis.repr_symm_single]
    exact (b.sum_repr_symm (L (EuclideanSpace.single j 1))).symm
  rw [h]
  change (∑ i, L (EuclideanSpace.single j 1) i • (show EuclideanSpace ℝ (Fin n) from b i)) k = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The linear map of a matrix sends the `j`-th vector of the standard basis to the `j`-th
column. -/
theorem toEuclideanCLM_single_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A (EuclideanSpace.single j 1) i = A i j := by
  have h : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A (EuclideanSpace.single j 1) =
      WithLp.toLp 2 (A.mulVec (Pi.single j 1)) := Matrix.toEuclideanCLM_toLp A (Pi.single j 1)
  rw [h, Matrix.mulVec_single_one]
  rfl

/-- A family of tangent vectors of flat space, given by a base point and a vector, depends
continuously on a parameter when both components do. -/
theorem continuous_tangent_mk {Y : Type*} [TopologicalSpace Y]
    {f g : Y → EuclideanSpace ℝ (Fin n)} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y ↦
      (⟨f y, g y⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hf.prodMk hg)

/-- The vector part of a tangent vector of flat space depends continuously on it. -/
theorem continuous_tangent_snd :
    Continuous fun v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ↦
      (show EuclideanSpace ℝ (Fin n) from v.2) :=
  continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))).continuous

/-- The frame of a matrix at a point depends continuously on the point and the matrix. -/
theorem continuous_frames :
    Continuous fun p : EuclideanSpace ℝ (Fin n) × Matrix.orthogonalGroup (Fin n) ℝ ↦
      ((p.1, fun j ↦ ⟨p.1, ofMatrix p.1 p.2 j⟩) : EuclideanSpace ℝ (Fin n) ×
        (Fin n → TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) := by
  refine continuous_fst.prodMk (continuous_pi fun j ↦ continuous_tangent_mk continuous_fst ?_)
  have h : (fun p : EuclideanSpace ℝ (Fin n) × Matrix.orthogonalGroup (Fin n) ℝ ↦
      (show EuclideanSpace ℝ (Fin n) from ofMatrix p.1 p.2 j)) =
      fun p ↦ WithLp.toLp 2 fun i ↦ (p.2 : Matrix (Fin n) (Fin n) ℝ) i j :=
    funext fun p ↦ (WithLp.ofLp_injective 2) (funext fun i ↦ ofMatrix_apply p.1 p.2 i j)
  rw [h]
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (continuous_subtype_val.comp continuous_snd).matrix_elem i j)

/-- The matrix whose columns are the vector parts of a family of tangent vectors of flat space
depends continuously on the family. -/
theorem continuous_matrix_of_tangent :
    Continuous fun v : Fin n →
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ↦
      (Matrix.of fun i j ↦ WithLp.ofLp (v j).2 i : Matrix (Fin n) (Fin n) ℝ) :=
  continuous_matrix fun i j ↦ (continuous_apply i).comp
    ((PiLp.continuous_ofLp 2 _).comp (continuous_tangent_snd.comp (continuous_apply j)))

variable (n) in
/-- The inclusion of the special orthogonal group into the orthogonal group, a continuous
homomorphism. -/
def specialOrthogonalInclusion :
    Matrix.specialOrthogonalGroup (Fin n) ℝ →ₜ* Matrix.orthogonalGroup (Fin n) ℝ where
  toFun A := ⟨A, (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

/-- The inclusion of the special orthogonal group does not change the matrix. -/
theorem coe_specialOrthogonalInclusion (A : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    (specialOrthogonalInclusion n A : Matrix (Fin n) (Fin n) ℝ) = A := rfl

/-- An orthogonal matrix lies in the special orthogonal group exactly when its determinant is
one. -/
theorem mem_range_specialOrthogonalInclusion (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    A ∈ Set.range (specialOrthogonalInclusion n) ↔
      (A : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  constructor
  · rintro ⟨B, rfl⟩
    exact (Matrix.mem_specialOrthogonalGroup_iff.1 B.2).2
  · intro h
    exact ⟨⟨A, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨A.2, h⟩⟩, rfl⟩

/-- The quarter turn of the plane, an orthogonal matrix of determinant one. -/
def quarterTurn : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![0, -1; 1, 0], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The reflection of the plane in the first axis, an orthogonal matrix of determinant minus
one. -/
def axisReflection : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![1, 0; 0, -1], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The entries of the quarter turn. -/
theorem coe_quarterTurn : (quarterTurn : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := rfl

/-- The entries of the reflection in the first axis. -/
theorem coe_axisReflection : (axisReflection : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, -1] :=
  rfl

/-- The quarter turn has determinant one. -/
theorem det_quarterTurn : (quarterTurn : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  rw [coe_quarterTurn, Matrix.det_fin_two_of]
  norm_num

/-- The reflection in the first axis has determinant minus one. -/
theorem det_axisReflection : (axisReflection : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  rw [coe_axisReflection, Matrix.det_fin_two_of]
  norm_num

/-- The quarter turn and the reflection in the first axis do not commute. -/
theorem quarterTurn_mul_axisReflection_ne :
    quarterTurn * axisReflection ≠ axisReflection * quarterTurn := by
  intro h
  have h' := congrFun (congrFun (congrArg Subtype.val h) 0) 1
  simp [coe_quarterTurn, coe_axisReflection, Matrix.mul_apply, Fin.sum_univ_two] at h'
  norm_num at h'

/-- The quarter turn is not its own inverse. -/
theorem quarterTurn_inv_ne : quarterTurn⁻¹ ≠ quarterTurn := by
  intro h
  have h2 : quarterTurn * quarterTurn = 1 := by
    nth_rewrite 1 [← h]
    exact inv_mul_cancel _
  have h' := congrFun (congrFun (congrArg Subtype.val h2) 0) 0
  simp [coe_quarterTurn, Matrix.mul_apply, Fin.sum_univ_two] at h'
  norm_num at h'

end FlatFrame
