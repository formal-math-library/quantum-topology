import Canon.Lemmas.Bordism.FlatFrames
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The flat connection of a vector space

Ingredients of the flat model of a structure group with a connection, kept free of the
definitions that use them.

* `FlatFrame.leviCivita`: the covariant derivative of a vector space that sends a vector field
  to its derivative.  It has no torsion (`FlatFrame.torsion_leviCivita`) and it is compatible
  with the flat metric (`FlatFrame.isMetricCompatible_leviCivita`).
* `FlatFrame.circleRotation`: the circle as the special orthogonal group of the plane.
* `PrincipalBundle.trivialTrivialization`: the identity trivialisation of a trivial principal
  bundle.
-/

open Bundle MulOpposite Topology Set Manifold
open scoped ContDiff

universe u

noncomputable section

namespace FlatFrame

section Connection

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A vector field on a vector space that is differentiable at a point as a section of the
tangent bundle is differentiable there as a map. -/
theorem differentiableAt_of_mdifferentiableAt {V : Π x : F, TangentSpace 𝓘(ℝ, F) x} {x : F}
    (h : MDiffAt (T% V) x) : DifferentiableAt ℝ (fun y ↦ V y : F → F) x := by
  have h1 : MDifferentiableAt 𝓘(ℝ, F).tangent 𝓘(ℝ, F)
      (fun p : TangentBundle 𝓘(ℝ, F) F ↦ p.2) (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, F) F) :=
    ((contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F) (n := 1)).mdifferentiable
      one_ne_zero).mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) ((fun p : TangentBundle 𝓘(ℝ, F) F ↦ p.2) ∘
      fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, F) F)) x := h1.comp x h
  exact mdifferentiableAt_iff_differentiableAt.1 h2

variable (F) in
/-- The flat connection of a vector space: the covariant derivative of a vector field is its
derivative. -/
def leviCivita : CovariantDerivative 𝓘(ℝ, F) F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) where
  toFun V x := fderiv ℝ (fun y ↦ V y : F → F) x
  isCovariantDerivativeOnUniv :=
    { add := fun {σ σ' x} hσ hσ' _ ↦ by
        change fderiv ℝ (fun y ↦ (σ y : F) + σ' y) x =
          fderiv ℝ (fun y ↦ σ y : F → F) x + fderiv ℝ (fun y ↦ σ' y : F → F) x
        exact fderiv_fun_add (differentiableAt_of_mdifferentiableAt hσ)
          (differentiableAt_of_mdifferentiableAt hσ')
      leibniz := fun {σ g x} hσ hg _ ↦ by
        have hg' : mvfderiv 𝓘(ℝ, F) g x = fderiv ℝ g x := by
          ext v
          change (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) g x) v = _
          rw [mfderiv_eq_fderiv]
          rfl
        have h := fderiv_fun_smul (mdifferentiableAt_iff_differentiableAt.1 hg)
          (differentiableAt_of_mdifferentiableAt hσ)
        rw [hg']
        exact h }

/-- The value of the flat connection. -/
theorem leviCivita_apply (V : Π x : F, TangentSpace 𝓘(ℝ, F) x) (x : F) :
    leviCivita F V x = fderiv ℝ (fun y ↦ V y : F → F) x := rfl

/-- On a vector space the bracket of two vector fields is the difference of their derivatives
along each other. -/
theorem mlieBracket_eq (V W : Π x : F, TangentSpace 𝓘(ℝ, F) x) (x : F) :
    VectorField.mlieBracket 𝓘(ℝ, F) V W x =
      fderiv ℝ (fun y ↦ W y : F → F) x (V x) - fderiv ℝ (fun y ↦ V y : F → F) x (W x) := by
  have h := congrFun
    (VectorField.mlieBracketWithin_eq_lieBracketWithin (V := V) (W := W) (s := univ)) x
  rw [VectorField.mlieBracketWithin_univ] at h
  exact h.trans (congrFun VectorField.lieBracketWithin_univ x)

/-- The flat connection of a vector space has no torsion. -/
theorem torsion_leviCivita [FiniteDimensional ℝ F] [CompleteSpace F] :
    (leviCivita F).torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y x _ _
  exact (mlieBracket_eq X Y x).symm

end Connection

section Metric

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The flat connection of a vector space with an inner product is compatible with the flat
metric. -/
theorem isMetricCompatible_leviCivita :
    CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ, F)) (F := F)
      (V := fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) (by exact leviCivita F) := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  have h := fderiv_inner_apply ℝ (differentiableAt_of_mdifferentiableAt hσ)
    (differentiableAt_of_mdifferentiableAt hτ) (X x)
  have hd : mvfderiv 𝓘(ℝ, F) (fun y ↦ inner ℝ (σ y : F) (τ y : F)) x (X x) =
      fderiv ℝ (fun t ↦ inner ℝ (σ t : F) (τ t : F)) x (X x) := by
    change (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) _ x) (X x) = _
    rw [mfderiv_eq_fderiv]
    rfl
  exact (hd.trans h).trans (add_comm _ _)

end Metric

variable {n : ℕ}

/-- The vectors of the frame of a matrix do not depend on the point of flat space. -/
theorem ofMatrix_eq (x : EuclideanSpace ℝ (Fin n)) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (j : Fin n) :
    (show EuclideanSpace ℝ (Fin n) from ofMatrix x A j) =
      WithLp.toLp 2 fun i ↦ (A : Matrix (Fin n) (Fin n) ℝ) i j :=
  (WithLp.ofLp_injective 2) (funext fun i ↦ ofMatrix_apply x A i j)

/-- The rotation of the plane by a complex number `z` of modulus one, as an orthogonal matrix:
its columns are `(re z, im z)` and `(-im z, re z)`. -/
def circleRotation : Circle →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ where
  toFun z := ⟨!![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re], by
    rw [Matrix.mem_orthogonalGroup_iff]
    have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply]
      exact z.normSq_coe
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith⟩
  map_one' := by
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Complex.mul_re, Complex.mul_im] <;> ring
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    have hre : Continuous fun z : Circle ↦ (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have him : Continuous fun z : Circle ↦ (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    fin_cases i <;> fin_cases j
    · exact hre
    · exact him.neg
    · exact him
    · exact hre

/-- The matrix of the rotation by `z`. -/
theorem coe_circleRotation (z : Circle) :
    (circleRotation z : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] := rfl

/-- Different points of the circle give different rotations. -/
theorem circleRotation_injective : Function.Injective circleRotation := by
  intro z w h
  have h' := congrArg (fun A : Matrix.orthogonalGroup (Fin 2) ℝ ↦
    (A : Matrix (Fin 2) (Fin 2) ℝ)) h
  simp only [coe_circleRotation] at h'
  have h0 := congrFun (congrFun h' 0) 0
  have h1 := congrFun (congrFun h' 1) 0
  simp at h0 h1
  exact Circle.ext (Complex.ext h0 h1)

/-- The rotations by the points of the circle are exactly the orthogonal matrices of size two
and determinant one: the circle is the special orthogonal group of the plane. -/
theorem mem_range_circleRotation (A : Matrix.orthogonalGroup (Fin 2) ℝ) :
    A ∈ Set.range circleRotation ↔ (A : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [coe_circleRotation, Matrix.det_fin_two_of]
    have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply]
      exact z.normSq_coe
    linarith
  · intro hdet
    have hA := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).1 A.2
    have h00 := congrFun (congrFun hA 0) 0
    have h01 := congrFun (congrFun hA 0) 1
    have h11 := congrFun (congrFun hA 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] at h00 h01 h11
    rw [Matrix.det_fin_two] at hdet
    have hsq : ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 - (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ^ 2 +
        ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 = 0 := by
      linear_combination h00 + h11 - 2 * hdet
    have hd : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
      nlinarith [sq_nonneg ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 -
        (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1), sq_nonneg ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
        (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0)]
    have hb : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -(A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
      nlinarith [sq_nonneg ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 -
        (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1), sq_nonneg ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
        (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0)]
    have hz : (⟨(A : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0⟩ : ℂ) ∈
        Submonoid.unitSphere ℂ := by
      refine mem_sphere_zero_iff_norm.2 ?_
      rw [← Real.sqrt_one, Complex.norm_def, Complex.normSq_mk]
      exact congrArg Real.sqrt h00
    refine ⟨⟨_, hz⟩, Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
    fin_cases i <;> fin_cases j
    · rfl
    · exact hb.symm
    · rfl
    · exact hd.symm

end FlatFrame

namespace PrincipalBundle

variable (B G : Type u) [TopologicalSpace B] [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- The trivialisation of the trivial principal bundle `B × G` over the whole base: the
identity. -/
def trivialTrivialization : Trivialization G (trivial B G).proj where
  toOpenPartialHomeomorph := (Homeomorph.refl (B × G)).toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := by simp
  proj_toFun := fun _ _ ↦ rfl

/-- The trivialisation of the trivial bundle is the identity. -/
theorem trivialTrivialization_apply (p : (trivial B G).E) : trivialTrivialization B G p = p :=
  rfl

/-- The inverse of the trivialisation of the trivial bundle is the identity. -/
theorem trivialTrivialization_symm_apply (x : B × G) :
    (trivialTrivialization B G).toOpenPartialHomeomorph.symm x = x := rfl

/-- The trivialisation of the trivial bundle is defined over the whole base. -/
theorem trivialTrivialization_baseSet : (trivialTrivialization B G).baseSet = univ := rfl

end PrincipalBundle
