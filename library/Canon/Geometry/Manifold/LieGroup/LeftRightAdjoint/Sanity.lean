import Canon.Geometry.Manifold.LieGroup.LeftRightAdjoint
import Canon.Lemmas.AlgebraicGroup.GeneralLinearDualPoint
import Canon.Lemmas.Manifold.UnitsTranslation
import Mathlib.Algebra.Category.CommHopfAlgCat
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Yoneda
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.Topology.Instances.ZMod

/-!
# Tests for the left-invariant, right-invariant and adjoint vector fields

* At the identity the first two fields of `x` are `x` and the adjoint field is zero. Left
  translations preserve the first and right translations the second, and this property determines
  each from `x`; the third is their difference, second minus first. In a commutative group the
  first two coincide and the third is zero.
* In `GL n` over dual numbers the fields of a matrix `X` at `g` are `g + ε g X`, `g + ε X g` and
  `g + ε (X g - g X)`. In the units of a normed algebra, for instance `GL n ℂ` as a complex Lie
  group, they are `g X`, `X g` and `X g - g X`: the two settings agree on `GL n ℂ`.
* Affine algebraic groups are an instance: a commutative Hopf algebra `A` gives the functor
  `R ↦ Hom(A, R)`, whose Lie algebra consists of the derivations of `A` at the counit. The group
  functors corepresented by finitely generated algebras are exactly these functors for finitely
  generated `A`, which gives back the affine algebraic groups. The Lie algebra of `GL n` consists
  of all matrices, and `GL n` is such a functor. A constant functor with two points is allowed too,
  and is no algebraic group.
* The infinite product of groups of order two is a compact group that is no real Lie group.
* In the unit quaternions the fields of `i` have at `j` the values `-k`, `k` and `2 k`, and in
  `GL 2` the right-invariant field of an elementary matrix is not left-invariant.
-/

namespace LieGroup

open scoped Manifold Quaternion

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*} [TopologicalSpace H] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {G : Type*}
  [TopologicalSpace G] [ChartedSpace H G] [Group G]

omit [Group G] in
/-- The derivative of a map at a point, applied to a vector of the model space, only depends on
the point. -/
theorem mfderiv_apply_congr_point {f : G → G} {y y' : G} (e : y = y') (w : E) :
    (mfderiv I I f y w : E) = mfderiv I I f y' w := by
  subst e
  rfl

/-- The right-invariant vector field of `x` has the value `x` at the identity. -/
theorem leftRightAdjointVectorFields.right_one (x : GroupLieAlgebra I G) :
    leftRightAdjointVectorFields.right x (1 : G) = x := by
  have h1 : HasMFDerivAt I I (fun a : G => a * 1) (1 : G)
      (ContinuousLinearMap.id 𝕜 (TangentSpace I (1 : G))) :=
    (hasMFDerivAt_id (1 : G)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun a => mul_one a)
  rw [leftRightAdjointVectorFields.right, h1.mfderiv]
  rfl

/-- The right-invariant vector field is additive in the element of the Lie algebra. -/
theorem leftRightAdjointVectorFields.right_add (x y : GroupLieAlgebra I G) (g : G) :
    leftRightAdjointVectorFields.right (x + y) g =
      leftRightAdjointVectorFields.right x g + leftRightAdjointVectorFields.right y g :=
  map_add _ x y

/-- The right-invariant vector field is homogeneous in the element of the Lie algebra. -/
theorem leftRightAdjointVectorFields.right_smul (c : 𝕜) (x : GroupLieAlgebra I G) (g : G) :
    leftRightAdjointVectorFields.right (c • x) g = c • leftRightAdjointVectorFields.right x g :=
  map_smul _ c x

/-- The right translations carry the right-invariant vector field of `x` to itself. -/
theorem leftRightAdjointVectorFields.mfderiv_mul_right_right [ContMDiffMul I 1 G]
    (x : GroupLieAlgebra I G) (g h : G) :
    mfderiv I I (fun a : G => a * h) g (leftRightAdjointVectorFields.right x g) =
      leftRightAdjointVectorFields.right x (g * h) := by
  have hd : ∀ k b : G, MDifferentiableAt I I (fun a : G => a * k) b := fun k b =>
    (contMDiff_mul_right (I := I) (n := 1) (a := k)).contMDiffAt.mdifferentiableAt one_ne_zero
  have hc : (fun a : G => a * (g * h)) = (fun a : G => a * h) ∘ fun a : G => a * g :=
    funext fun a => (mul_assoc a g h).symm
  simp only [leftRightAdjointVectorFields.right]
  rw [hc, mfderiv_comp_of_eq (hd h g) (hd g 1) (one_mul g)]
  exact (mfderiv_apply_congr_point (I := I) (one_mul g)
    (mfderiv I I (fun a : G => a * g) 1 x)).symm

/-- A vector field carried to itself by the right translations is the right-invariant vector
field of its value at the identity: the right-invariant vector field is determined by `x`. -/
theorem leftRightAdjointVectorFields.eq_right_of_mfderiv_mul_right (V : ∀ g : G, TangentSpace I g)
    (hV : ∀ g h : G, mfderiv I I (fun a : G => a * h) g (V g) = V (g * h)) :
    V = leftRightAdjointVectorFields.right (V 1) := by
  funext g
  have key : ∀ k : G, k = g → (V k : E) = V g := by
    rintro k rfl
    rfl
  exact ((key (1 * g) (one_mul g)).symm.trans (hV 1 g).symm : (V g : E) = _)

/-- In a commutative group the right-invariant and the left-invariant vector field of `x`
coincide. -/
theorem leftRightAdjointVectorFields.right_eq_mulInvariantVectorField_of_comm {G : Type*}
    [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] (x : GroupLieAlgebra I G) (g : G) :
    leftRightAdjointVectorFields.right x g = mulInvariantVectorField x g :=
  congrArg (fun f : G → G => (mfderiv I I f 1 x : E))
    (funext fun a => mul_comm a g : (fun a : G => a * g) = fun a : G => g * a)

/-- In a commutative group the adjoint vector field vanishes. -/
theorem leftRightAdjointVectorFields.adjoint_eq_zero_of_comm {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [CommGroup G] (x : GroupLieAlgebra I G) (g : G) :
    leftRightAdjointVectorFields.adjoint x g = 0 :=
  sub_eq_zero.mpr (leftRightAdjointVectorFields.right_eq_mulInvariantVectorField_of_comm x g)

/-- The adjoint vector field vanishes at the identity. -/
theorem leftRightAdjointVectorFields.adjoint_one (x : GroupLieAlgebra I G) :
    leftRightAdjointVectorFields.adjoint x (1 : G) = 0 :=
  sub_eq_zero.mpr (congrArg (fun f : G → G => (mfderiv I I f 1 x : E))
    (funext fun a => (mul_one a).trans (one_mul a).symm :
      (fun a : G => a * 1) = fun a : G => 1 * a))

/-- The adjoint vector field is additive in the element of the Lie algebra. -/
theorem leftRightAdjointVectorFields.adjoint_add (x y : GroupLieAlgebra I G) (g : G) :
    leftRightAdjointVectorFields.adjoint (x + y) g =
      leftRightAdjointVectorFields.adjoint x g + leftRightAdjointVectorFields.adjoint y g := by
  rw [leftRightAdjointVectorFields.adjoint, leftRightAdjointVectorFields.adjoint,
    leftRightAdjointVectorFields.adjoint, leftRightAdjointVectorFields.right_add,
    mulInvariantVectorField_add, Pi.add_apply, add_sub_add_comm]

/-- The adjoint vector field is homogeneous in the element of the Lie algebra. -/
theorem leftRightAdjointVectorFields.adjoint_smul (c : 𝕜) (x : GroupLieAlgebra I G) (g : G) :
    leftRightAdjointVectorFields.adjoint (c • x) g =
      c • leftRightAdjointVectorFields.adjoint x g := by
  rw [leftRightAdjointVectorFields.adjoint, leftRightAdjointVectorFields.adjoint,
    leftRightAdjointVectorFields.right_smul,
    mulInvariantVectorField_smul, Pi.smul_apply, smul_sub]

end General

section Units

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {R : Type*} [NormedRing R] [CompleteSpace R]
  [NormedAlgebra 𝕜 R]

/-- In the group of units of a complete normed algebra the right-invariant vector field of `x`
is `g ↦ x * g`. -/
theorem leftRightAdjointVectorFields.right_units (x : R) (g : Rˣ) :
    (leftRightAdjointVectorFields.right (I := 𝓘(𝕜, R)) (G := Rˣ) x g : R) = x * (g : R) :=
  Units.mfderiv_mul_right_apply g 1 x

/-- In the group of units of a complete normed algebra the adjoint vector field of `x` is
`g ↦ x * g - g * x`. -/
theorem leftRightAdjointVectorFields.adjoint_units (x : R) (g : Rˣ) :
    (leftRightAdjointVectorFields.adjoint (I := 𝓘(𝕜, R)) (G := Rˣ) x g : R) =
      x * (g : R) - (g : R) * x :=
  congrArg₂ (fun a b : R => a - b) (Units.mfderiv_mul_right_apply g 1 x)
    (Units.mfderiv_mul_left_apply g 1 x)

/-- In the group of units of a complete normed algebra the adjoint vector field of `x` is the
derivative at the identity, in the direction `x`, of the conjugation `a ↦ a * g * a⁻¹` of `g`:
it is the vector field of the adjoint action of the group on itself. -/
theorem leftRightAdjointVectorFields.adjoint_units_eq_mfderiv_conj (x : R) (g : Rˣ) :
    (leftRightAdjointVectorFields.adjoint (I := 𝓘(𝕜, R)) (G := Rˣ) x g : R) =
      mfderiv 𝓘(𝕜, R) 𝓘(𝕜, R) (fun a : Rˣ => a * g * a⁻¹) 1 x :=
  (leftRightAdjointVectorFields.adjoint_units x g).trans (Units.mfderiv_conj_one_apply g x).symm

/-- In the group of units of a complete normed algebra the adjoint vector field of `x` vanishes
at `g` exactly when `x` commutes with `g`. -/
theorem leftRightAdjointVectorFields.adjoint_units_eq_zero_iff (x : R) (g : Rˣ) :
    (leftRightAdjointVectorFields.adjoint (I := 𝓘(𝕜, R)) (G := Rˣ) x g : R) = 0 ↔
      Commute x (g : R) := by
  have h := leftRightAdjointVectorFields.adjoint_units (𝕜 := 𝕜) x g
  constructor
  · intro h0
    exact sub_eq_zero.mp (h.symm.trans h0)
  · intro hc
    exact h.trans (sub_eq_zero.mpr hc.eq)

end Units

section Quaternion

/-- In the unit quaternions the right-invariant vector field of `i` has the value `i * j = k`
at `j`. -/
theorem leftRightAdjointVectorFields.right_quaternion :
    leftRightAdjointVectorFields.right (I := 𝓘(ℝ, ℍ[ℝ])) (G := (ℍ[ℝ])ˣ)
      ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0]) Quaternion.unitJ =
      (Quaternion.equivTuple ℝ).symm ![0, 0, 0, 1] :=
  (leftRightAdjointVectorFields.right_units _ _).trans Quaternion.i_mul_unitJ

/-- In the unit quaternions the right-invariant and the left-invariant vector field of `i`
differ at `j`: the second has the value `j * i = -k`. -/
theorem leftRightAdjointVectorFields.right_quaternion_ne_mulInvariantVectorField :
    leftRightAdjointVectorFields.right (I := 𝓘(ℝ, ℍ[ℝ])) (G := (ℍ[ℝ])ˣ)
      ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0]) Quaternion.unitJ ≠
    mulInvariantVectorField (I := 𝓘(ℝ, ℍ[ℝ])) (G := (ℍ[ℝ])ˣ)
      ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0]) Quaternion.unitJ := by
  intro h
  refine Quaternion.equivTuple_symm_ne_of_imK (a := ![0, 0, 0, 1]) (b := ![0, 0, 0, -1]) ?_
    ((leftRightAdjointVectorFields.right_quaternion.symm.trans h).trans
      ((Units.mulInvariantVectorField_apply _ _).trans Quaternion.unitJ_mul_i))
  simp only [Matrix.cons_val]
  norm_num

/-- In the unit quaternions the right-invariant vector field of `i` is not carried to itself by
the left translation by `j`: its value `i` at the identity is carried to `j * i = -k`, and its
value at `j` is `k`. -/
theorem leftRightAdjointVectorFields.mfderiv_mul_left_right_quaternion_ne :
    mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (fun a : (ℍ[ℝ])ˣ => Quaternion.unitJ * a) 1
        (leftRightAdjointVectorFields.right (I := 𝓘(ℝ, ℍ[ℝ])) (G := (ℍ[ℝ])ˣ)
          ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0]) 1) ≠
      leftRightAdjointVectorFields.right (I := 𝓘(ℝ, ℍ[ℝ])) (G := (ℍ[ℝ])ˣ)
        ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0]) Quaternion.unitJ := by
  intro h
  have e1 : ((Quaternion.unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) * (Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0] =
      (Quaternion.equivTuple ℝ).symm ![0, 0, 0, 1] :=
    ((congrArg (fun v : ℍ[ℝ] => ((Quaternion.unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) * v)
      (leftRightAdjointVectorFields.right_one (I := 𝓘(ℝ, ℍ[ℝ])) (G := (ℍ[ℝ])ˣ)
        ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0]))).symm.trans
      (Units.mfderiv_mul_left_apply _ _ _).symm).trans
      (h.trans leftRightAdjointVectorFields.right_quaternion)
  refine Quaternion.equivTuple_symm_ne_of_imK (a := ![0, 0, 0, -1]) (b := ![0, 0, 0, 1]) ?_
    (Quaternion.unitJ_mul_i.symm.trans e1)
  simp only [Matrix.cons_val]
  norm_num

/-- In the unit quaternions the adjoint vector field of `i` has the value `i * j - j * i = 2k`
at `j`. -/
theorem leftRightAdjointVectorFields.adjoint_quaternion :
    leftRightAdjointVectorFields.adjoint (I := 𝓘(ℝ, ℍ[ℝ])) (G := (ℍ[ℝ])ˣ)
      ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0]) Quaternion.unitJ =
      (Quaternion.equivTuple ℝ).symm ![0, 0, 0, 2] :=
  (leftRightAdjointVectorFields.adjoint_units _ _).trans Quaternion.i_mul_unitJ_sub

/-- In the unit quaternions the adjoint vector field of `i` does not vanish at `j`. -/
theorem leftRightAdjointVectorFields.adjoint_quaternion_ne_zero :
    leftRightAdjointVectorFields.adjoint (I := 𝓘(ℝ, ℍ[ℝ])) (G := (ℍ[ℝ])ˣ)
      ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0]) Quaternion.unitJ ≠ 0 := by
  intro h
  refine Quaternion.equivTuple_symm_ne_zero_of_imK (a := ![0, 0, 0, 2]) ?_
    (leftRightAdjointVectorFields.adjoint_quaternion.symm.trans h)
  simp only [Matrix.cons_val]
  norm_num

end Quaternion

end LieGroup

namespace AlgebraicOrLieGroup

open CategoryTheory TrivSqZeroExt
open scoped Manifold Quaternion

universe u

section Lie

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type u} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type u} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {G : Type u}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]

/-- The fields of a Lie group: translations of `x`, and the difference right minus left. -/
theorem leftRightAdjointVectorFields_lie (x : GroupLieAlgebra I G) (g : G) :
    (leftRightAdjointVectorFields (.lie 𝕜 I G) x).1.down g =
        mfderiv I I (fun a : G => g * a) 1 x ∧
      (leftRightAdjointVectorFields (.lie 𝕜 I G) x).2.1.down g =
        mfderiv I I (fun a : G => a * g) 1 x ∧
      (leftRightAdjointVectorFields (.lie 𝕜 I G) x).2.2.down g =
        (leftRightAdjointVectorFields (.lie 𝕜 I G) x).2.1.down g -
          (leftRightAdjointVectorFields (.lie 𝕜 I G) x).1.down g :=
  ⟨rfl, rfl, rfl⟩

/-- In a Lie group the right translations carry the second field to itself, and it is the only
such vector field with the value `x` at the identity. -/
theorem leftRightAdjointVectorFields_lie_snd (x : GroupLieAlgebra I G)
    (V : ∀ g : G, TangentSpace I g) :
    ((∀ g h : G, mfderiv I I (fun a : G => a * h) g (V g) = V (g * h)) ∧ V 1 = x) ↔
      V = (leftRightAdjointVectorFields (.lie 𝕜 I G) x).2.1.down := by
  constructor
  · rintro ⟨hV, rfl⟩
    exact LieGroup.leftRightAdjointVectorFields.eq_right_of_mfderiv_mul_right V hV
  · rintro rfl
    exact ⟨LieGroup.leftRightAdjointVectorFields.mfderiv_mul_right_right x,
      LieGroup.leftRightAdjointVectorFields.right_one x⟩

end Lie

/-- In the units of a complete normed algebra the fields are `g * x`, `x * g` and
`x * g - g * x`. -/
theorem leftRightAdjointVectorFields_lie_units {𝕜 R : Type u} [NontriviallyNormedField 𝕜]
    [NormedRing R] [CompleteSpace R] [NormedAlgebra 𝕜 R] (x : R) (g : Rˣ) :
    ((leftRightAdjointVectorFields (.lie 𝕜 𝓘(𝕜, R) Rˣ) x).1.down g : R) = (g : R) * x ∧
      ((leftRightAdjointVectorFields (.lie 𝕜 𝓘(𝕜, R) Rˣ) x).2.1.down g : R) = x * (g : R) ∧
      ((leftRightAdjointVectorFields (.lie 𝕜 𝓘(𝕜, R) Rˣ) x).2.2.down g : R) =
        x * (g : R) - (g : R) * x :=
  ⟨Units.mfderiv_mul_left_apply g 1 x, Units.mfderiv_mul_right_apply g 1 x,
    LieGroup.leftRightAdjointVectorFields.adjoint_units x g⟩

/-- In the unit quaternions the fields of `i` have at `j` the values `-k`, `k` and `2 k`. -/
theorem leftRightAdjointVectorFields_lie_quaternion :
    (leftRightAdjointVectorFields (.lie ℝ 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ)
        ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0])).1.down Quaternion.unitJ =
        (Quaternion.equivTuple ℝ).symm ![0, 0, 0, -1] ∧
      (leftRightAdjointVectorFields (.lie ℝ 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ)
        ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0])).2.1.down Quaternion.unitJ =
        (Quaternion.equivTuple ℝ).symm ![0, 0, 0, 1] ∧
      (leftRightAdjointVectorFields (.lie ℝ 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ)
        ((Quaternion.equivTuple ℝ).symm ![0, 1, 0, 0])).2.2.down Quaternion.unitJ =
        (Quaternion.equivTuple ℝ).symm ![0, 0, 0, 2] :=
  ⟨(Units.mfderiv_mul_left_apply _ _ _).trans Quaternion.unitJ_mul_i,
    LieGroup.leftRightAdjointVectorFields.right_quaternion,
    LieGroup.leftRightAdjointVectorFields.adjoint_quaternion⟩

/-- In every Lie group allowed here the multiplication is continuous: the atlas and the group
structure fit together. -/
theorem continuous_mul_lie :
    ∀ A : AlgebraicOrLieGroup.{0},
      AlgebraicOrLieGroup.rec (motive := fun _ => Prop) (fun _ _ _ => True)
        (fun _ _ _ _ _ _ _ I G _ _ _ (_ : LieGroup I 1 G) =>
          Continuous fun p : G × G => p.1 * p.2) A
  | @AlgebraicOrLieGroup.algebraic _ _ _ => trivial
  | @AlgebraicOrLieGroup.lie _ _ _ _ _ _ _ I G _ _ _ h => by
    have : ContMDiffMul I 1 G := h.toContMDiffMul
    exact (contMDiff_mul I 1).continuous

section Algebraic

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
  (x : lieAlgebra (.algebraic k G))

/-- Over `k` itself the tangent point at the identity is `x`. -/
theorem atIdentity_base : atIdentity G x (CommAlgCat.of k k) = x.1 := by
  have h : dualNumberMap (CommAlgCat.ofHom (Algebra.ofId k (CommAlgCat.of k k))) =
      𝟙 (dualNumber (CommAlgCat.of k k)) := by
    ext <;> simp [dualNumberMap]
  rw [atIdentity, h, G.map_id]
  rfl

/-- At the identity the first two fields are `x` and the third is the zero tangent vector. -/
theorem leftRightAdjointVectorFields_algebraic_one :
    (leftRightAdjointVectorFields (.algebraic k G) x).1.1 (CommAlgCat.of k k) 1 = x.1 ∧
      (leftRightAdjointVectorFields (.algebraic k G) x).2.1.1 (CommAlgCat.of k k) 1 = x.1 ∧
      (leftRightAdjointVectorFields (.algebraic k G) x).2.2.1 (CommAlgCat.of k k) 1 = 1 := by
  simp [leftRightAdjointVectorFields, atIdentity_base]

/-- Left translations preserve the first field and right translations the second. -/
theorem leftRightAdjointVectorFields_algebraic_invariant (R : CommAlgCat.{u} k) (g h : G.obj R) :
    (leftRightAdjointVectorFields (.algebraic k G) x).1.1 R (h * g) =
        G.map (dualNumberInl R) h * (leftRightAdjointVectorFields (.algebraic k G) x).1.1 R g ∧
      (leftRightAdjointVectorFields (.algebraic k G) x).2.1.1 R (g * h) =
        (leftRightAdjointVectorFields (.algebraic k G) x).2.1.1 R g *
          G.map (dualNumberInl R) h := by
  simp [leftRightAdjointVectorFields, mul_assoc]

/-- A vector field that left translations preserve is the first field of its value at the identity,
and one that right translations preserve is the second. -/
theorem eq_leftRightAdjointVectorFields_algebraic (V : VectorField (.algebraic k G))
    (hx : V.1 (CommAlgCat.of k k) 1 = x.1) :
    ((∀ R g h, V.1 R (h * g) = G.map (dualNumberInl R) h * V.1 R g) →
        V = (leftRightAdjointVectorFields (.algebraic k G) x).1) ∧
      ((∀ R g h, V.1 R (g * h) = V.1 R g * G.map (dualNumberInl R) h) →
        V = (leftRightAdjointVectorFields (.algebraic k G) x).2.1) := by
  have h1 : ∀ R, V.1 R 1 = atIdentity G x R := fun R => by
    have h := V.2.2 _ _ (CommAlgCat.ofHom (Algebra.ofId k R) : CommAlgCat.of k k ⟶ R) 1
    rw [hx, map_one] at h
    exact h.symm
  refine ⟨fun hV => Subtype.ext (funext fun R => funext fun g => ?_),
    fun hV => Subtype.ext (funext fun R => funext fun g => ?_)⟩
  · show V.1 R g = G.map (dualNumberInl R) g * atIdentity G x R
    rw [← h1, ← hV, mul_one]
  · show V.1 R g = atIdentity G x R * G.map (dualNumberInl R) g
    rw [← h1, ← hV, one_mul]

/-- The third field is the second minus the first in the tangent space at `g`: with
`v - w = v * w⁻¹ * g`. -/
theorem leftRightAdjointVectorFields_algebraic_sub (R : CommAlgCat.{u} k) (g : G.obj R) :
    (leftRightAdjointVectorFields (.algebraic k G) x).2.2.1 R g =
      (leftRightAdjointVectorFields (.algebraic k G) x).2.1.1 R g *
        ((leftRightAdjointVectorFields (.algebraic k G) x).1.1 R g)⁻¹ *
          G.map (dualNumberInl R) g := by
  simp [leftRightAdjointVectorFields, mul_assoc]

/-- In a commutative group the first two fields coincide and the third is zero. -/
theorem leftRightAdjointVectorFields_algebraic_of_comm
    (hG : ∀ (R : CommAlgCat.{u} k) (a b : G.obj R), a * b = b * a) (R : CommAlgCat.{u} k)
    (g : G.obj R) :
    (leftRightAdjointVectorFields (.algebraic k G) x).2.1.1 R g =
        (leftRightAdjointVectorFields (.algebraic k G) x).1.1 R g ∧
      (leftRightAdjointVectorFields (.algebraic k G) x).2.2.1 R g = G.map (dualNumberInl R) g := by
  refine ⟨hG _ _ _, ?_⟩
  show atIdentity G x R * G.map (dualNumberInl R) g * (atIdentity G x R)⁻¹ = _
  rw [hG _ (atIdentity G x R), mul_inv_cancel_right]

end Algebraic

section Hopf

open WithConv

variable (k A : Type u) [CommRing k] [CommRing A] [HopfAlgebra k A]

/-- The algebra maps from a commutative Hopf algebra to a commutative algebra form a group under
convolution, the inverse being composition with the antipode. -/
noncomputable abbrev hopfPointsGroup (R : Type u) [CommRing R] [Algebra k R] :
    Group (WithConv (A →ₐ[k] R)) where
  inv f := toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom k A))
  inv_mul_cancel f := by
    have h := AlgHom.comp_convMul_distrib f.ofConv (toConv (HopfAlgebra.antipodeAlgHom k A))
      (toConv (AlgHom.id k A))
    rw [AlgHom.antipode_id_cancel, AlgHom.comp_id] at h
    refine WithConv.ofConv_injective (h.symm.trans ?_)
    ext c
    simp

attribute [local instance] hopfPointsGroup

/-- The functor of points of the affine group with the commutative Hopf algebra `A`. -/
noncomputable def hopfPoints : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (WithConv (A →ₐ[k] R))
  map f := GrpCat.ofHom (MonoidHom.mk' (fun g => toConv (f.hom.comp g.ofConv)) fun g g' =>
    congrArg toConv (AlgHom.comp_convMul_distrib f.hom g g'))
  map_id R := by ext g; rfl
  map_comp f g := by ext a; rfl

/-- The affine group of a commutative Hopf algebra `A` is allowed, and the elements of its Lie
algebra are the derivations of `A` at the counit. -/
theorem lieAlgebra_hopfPoints (x : lieAlgebra (.algebraic k (hopfPoints k A))) (a b : A) :
    (x.1.ofConv a).fst = Coalgebra.counit a ∧
      (x.1.ofConv (a * b)).snd = Coalgebra.counit a * (x.1.ofConv b).snd +
        (x.1.ofConv a).snd * Coalgebra.counit b := by
  have hx : (hopfPoints k A).map (dualNumberFst (CommAlgCat.of k k)) x.1 =
      (1 : WithConv (A →ₐ[k] k)) := MonoidHom.mem_ker.1 x.2
  have h : ∀ c, (x.1.ofConv c).fst = Coalgebra.counit c := fun c => by
    have hc := congrArg (fun y : WithConv (A →ₐ[k] k) => y.ofConv c) hx
    exact hc.trans (AlgHom.convOne_apply c)
  refine ⟨h a, ?_⟩
  let y : A →ₐ[k] DualNumber k := x.1.ofConv
  show (y (a * b)).snd = Coalgebra.counit a * (y b).snd + (y a).snd * Coalgebra.counit b
  have h' : ∀ c, (y c).fst = Coalgebra.counit c := h
  rw [map_mul, DualNumber.snd_mul, h' a, h' b]

end Hopf

section GeneralLinear

open GeneralLinearDual

variable {k : Type u} [CommRing k] {n : Type} [Fintype n] [DecidableEq n]

/-- The element of the Lie algebra of `GL n` given by a matrix `X`: the point `1 + ε X`. -/
noncomputable def generalLinearElement (X : Matrix n n k) :
    lieAlgebra (.algebraic k (points k n)) :=
  ⟨tangent X, map_fst_tangent X⟩

/-- The Lie algebra of `GL n` consists of all matrices: each of its elements is `1 + ε X` for
exactly one matrix `X`. -/
theorem existsUnique_eq_generalLinearElement (x : lieAlgebra (.algebraic k (points k n))) :
    ∃! X : Matrix n n k, x = generalLinearElement X := by
  have hx : ((points k n).map (dualNumberFst (CommAlgCat.of k k)) x.1 : GL n k) = 1 :=
    MonoidHom.mem_ker.1 x.2
  have h : ∀ i j, (x.1.val i j : DualNumber k).fst = (1 : Matrix n n k) i j := fun i j =>
    congrArg (fun g : GL n k => (g : Matrix n n k) i j) hx
  refine ⟨Matrix.of fun i j => (x.1.val i j : DualNumber k).snd,
    Subtype.ext (Units.ext (Matrix.ext fun i j => TrivSqZeroExt.ext ?_ ?_)), ?_⟩
  · exact (h i j).trans (fst_tangentMatrix _ i j).symm
  · exact (snd_tangentMatrix (Matrix.of fun i j => (x.1.val i j : DualNumber k).snd) i j).symm
  · rintro X rfl
    exact Matrix.ext fun i j => (snd_tangentMatrix X i j).symm

/-- The entries of `1 + ε X` over an algebra `R`. -/
theorem atIdentity_generalLinear (X : Matrix n n k) (R : CommAlgCat.{u} k) (i j : n) :
    ((atIdentity (points k n) (generalLinearElement X) R).val i j : DualNumber R) =
      inl ((1 : Matrix n n R) i j) + inr (algebraMap k R (X i j)) := by
  show (dualNumberMap (CommAlgCat.ofHom (Algebra.ofId k R))).hom (tangentMatrix X i j) = _
  by_cases h : i = j <;>
    ext <;> simp [dualNumberMap, DualNumber.lift_apply_apply, tangentMatrix, Matrix.one_apply, h,
      algebraMap_eq_inl', Algebra.smul_def]

/-- In `GL n` the tangent vectors at `g` of the three fields of `X` are `g X`, `X g` and
`X g - g X`. -/
theorem leftRightAdjointVectorFields_generalLinear (X : Matrix n n k) (R : CommAlgCat.{u} k)
    (g : GL n R) (i j : n) :
    (((leftRightAdjointVectorFields (.algebraic k (points k n)) (generalLinearElement X)).1.1
        R g).val i j : DualNumber R).snd = ((g : Matrix n n R) * X.map (algebraMap k R)) i j ∧
      (((leftRightAdjointVectorFields (.algebraic k (points k n)) (generalLinearElement X)).2.1.1
        R g).val i j : DualNumber R).snd = (X.map (algebraMap k R) * (g : Matrix n n R)) i j ∧
      (((leftRightAdjointVectorFields (.algebraic k (points k n)) (generalLinearElement X)).2.2.1
        R g).val i j : DualNumber R).snd =
          (X.map (algebraMap k R) * (g : Matrix n n R) -
            (g : Matrix n n R) * X.map (algebraMap k R)) i j := by
  have hg : ∀ i j, ((((points k n).map (dualNumberInl R)) g).val i j : DualNumber R) =
      inl ((g : Matrix n n R) i j) := fun i j => rfl
  have hx := atIdentity_generalLinear X R
  have hinv : ∀ i j,
      (((atIdentity (points k n) (generalLinearElement X) R)⁻¹).val i j : DualNumber R) =
        inl ((1 : Matrix n n R) i j) + inr (algebraMap k R ((-X) i j)) :=
    atIdentity_generalLinear (-X) R
  refine ⟨?_, ?_, ?_⟩
  · show TrivSqZeroExt.snd (((((points k n).map (dualNumberInl R)) g).val *
      (atIdentity (points k n) (generalLinearElement X) R).val) i j) = _
    simp [Matrix.mul_apply, hg, hx, snd_sum, Matrix.one_apply, Algebra.smul_def, algebraMap_eq_inl,
      mul_comm]
  · show TrivSqZeroExt.snd (((atIdentity (points k n) (generalLinearElement X) R).val *
      (((points k n).map (dualNumberInl R)) g).val) i j) = _
    simp [Matrix.mul_apply, hg, hx, snd_sum, Matrix.one_apply, Algebra.smul_def, algebraMap_eq_inl,
      mul_comm]
  · show TrivSqZeroExt.snd (((atIdentity (points k n) (generalLinearElement X) R).val *
      (((points k n).map (dualNumberInl R)) g).val *
        ((atIdentity (points k n) (generalLinearElement X) R)⁻¹).val) i j) = _
    simp [Matrix.mul_apply, hg, hx, hinv, snd_sum, fst_sum, Matrix.one_apply, Algebra.smul_def,
      algebraMap_eq_inl, mul_comm, Finset.sum_add_distrib, sub_eq_add_neg]

open scoped Matrix.Norms.L2Operator in
/-- **The two settings agree on `GL m ℂ`.** The tangent vectors of the fields of the algebraic
group at a complex point are the values of the fields of the complex Lie group. -/
theorem leftRightAdjointVectorFields_generalLinear_complex (m : ℕ)
    (X : Matrix (Fin m) (Fin m) ℂ) (g : GL (Fin m) ℂ) (i j : Fin m) :
    (((leftRightAdjointVectorFields (.algebraic ℂ (points ℂ (Fin m))) (generalLinearElement X)).1.1
        (CommAlgCat.of ℂ ℂ) g).val i j : DualNumber ℂ).snd =
        ((leftRightAdjointVectorFields (.lie ℂ 𝓘(ℂ, Matrix (Fin m) (Fin m) ℂ) (GL (Fin m) ℂ))
          X).1.down g : Matrix (Fin m) (Fin m) ℂ) i j ∧
      (((leftRightAdjointVectorFields (.algebraic ℂ (points ℂ (Fin m)))
        (generalLinearElement X)).2.1.1 (CommAlgCat.of ℂ ℂ) g).val i j : DualNumber ℂ).snd =
        ((leftRightAdjointVectorFields (.lie ℂ 𝓘(ℂ, Matrix (Fin m) (Fin m) ℂ) (GL (Fin m) ℂ))
          X).2.1.down g : Matrix (Fin m) (Fin m) ℂ) i j ∧
      (((leftRightAdjointVectorFields (.algebraic ℂ (points ℂ (Fin m)))
        (generalLinearElement X)).2.2.1 (CommAlgCat.of ℂ ℂ) g).val i j : DualNumber ℂ).snd =
        ((leftRightAdjointVectorFields (.lie ℂ 𝓘(ℂ, Matrix (Fin m) (Fin m) ℂ) (GL (Fin m) ℂ))
          X).2.2.down g : Matrix (Fin m) (Fin m) ℂ) i j := by
  obtain ⟨a1, a2, a3⟩ :=
    leftRightAdjointVectorFields_generalLinear X (CommAlgCat.of ℂ ℂ) g i j
  obtain ⟨b1, b2, b3⟩ := leftRightAdjointVectorFields_lie_units (𝕜 := ℂ) X g
  have hX : X.map (algebraMap ℂ ℂ) = X := Matrix.ext fun _ _ => rfl
  rw [hX] at a1 a2 a3
  exact ⟨a1.trans (congrFun (congrFun b1 i) j).symm, a2.trans (congrFun (congrFun b2 i) j).symm,
    a3.trans (congrFun (congrFun b3 i) j).symm⟩

/-- For the elementary matrix `E₀₁` of `GL 2` at the point `g = 1 + E₁₀` the tangent vectors of
the three fields have `(0, 0)` entries `0`, `1` and `1`. -/
theorem leftRightAdjointVectorFields_generalLinear_elementary :
    ∀ (x : lieAlgebra (.algebraic ℚ (points ℚ (Fin 2)))) (g : GL (Fin 2) ℚ),
      x.1 = tangent !![0, 1; 0, 0] → (g : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; 1, 1] →
      (((leftRightAdjointVectorFields (.algebraic ℚ (points ℚ (Fin 2))) x).1.1
          (CommAlgCat.of ℚ ℚ) g).val 0 0 : DualNumber ℚ).snd = 0 ∧
        (((leftRightAdjointVectorFields (.algebraic ℚ (points ℚ (Fin 2))) x).2.1.1
          (CommAlgCat.of ℚ ℚ) g).val 0 0 : DualNumber ℚ).snd = 1 ∧
        (((leftRightAdjointVectorFields (.algebraic ℚ (points ℚ (Fin 2))) x).2.2.1
          (CommAlgCat.of ℚ ℚ) g).val 0 0 : DualNumber ℚ).snd = 1 := by
  intro x g hx hg
  obtain rfl : x = generalLinearElement !![0, 1; 0, 0] := Subtype.ext hx
  obtain ⟨a1, a2, a3⟩ := leftRightAdjointVectorFields_generalLinear
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) (CommAlgCat.of ℚ ℚ) g 0 0
  rw [a1, a2, a3, hg]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The right-invariant field of the elementary matrix `E₀₁` of `GL 2` is not preserved by left
translations. -/
theorem exists_not_invariant_leftRightAdjointVectorFields_snd :
    ¬ ∀ (h g : GL (Fin 2) ℚ),
      (leftRightAdjointVectorFields (.algebraic ℚ (points ℚ (Fin 2)))
          (generalLinearElement !![0, 1; 0, 0])).2.1.1 (CommAlgCat.of ℚ ℚ) (h * g) =
        (points ℚ (Fin 2)).map (dualNumberInl (CommAlgCat.of ℚ ℚ)) h *
          (leftRightAdjointVectorFields (.algebraic ℚ (points ℚ (Fin 2)))
            (generalLinearElement !![0, 1; 0, 0])).2.1.1 (CommAlgCat.of ℚ ℚ) g := by
  intro H
  let g : GL (Fin 2) ℚ := ⟨!![1, 0; 1, 1], !![1, 0; -1, 1],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  obtain ⟨h1, h2, -⟩ := leftRightAdjointVectorFields_generalLinear_elementary
    (generalLinearElement !![0, 1; 0, 0]) g rfl rfl
  have one_right := (leftRightAdjointVectorFields_algebraic_one (points ℚ (Fin 2))
    (generalLinearElement !![0, 1; 0, 0]))
  have hl := (leftRightAdjointVectorFields_algebraic_invariant (points ℚ (Fin 2))
    (generalLinearElement !![0, 1; 0, 0]) (CommAlgCat.of ℚ ℚ) 1 g).1
  have hr := H g 1
  erw [mul_one, one_right.2.1] at hr
  erw [mul_one, one_right.1] at hl
  rw [hr, ← hl, h1] at h2
  exact zero_ne_one h2

end GeneralLinear

section Representable

open GeneralLinearDual WithConv
open scoped MonObj

variable (k : Type u) [CommRing k] (n : Type) [Fintype n] [DecidableEq n]

variable {k} in
/-- The morphisms to a group object in the opposite of the category of algebras are the points of
its Hopf algebra. -/
noncomputable def homEquivHopfPoints (A : (CommAlgCat.{u} k)ᵒᵖ) [GrpObj A] (R : CommAlgCat.{u} k) :
    (Opposite.op R ⟶ A) ≃* (hopfPoints k A.unop).obj R where
  toFun f := toConv f.unop.hom
  invFun f := (CommAlgCat.ofHom f.ofConv).op
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' f g := by
    refine ofConv_injective ?_
    show (CartesianMonoidalCategory.lift f g ≫ MonObj.mul).unop.hom = _
    rw [unop_comp, CommAlgCat.hom_comp, CommAlgCat.lift_unop_hom,
      ← Algebra.TensorProduct.lmul'_comp_map]
    rfl

variable {k} in
/-- A group functor corepresented by a finitely generated algebra is the functor of points of a
finitely generated Hopf algebra. -/
theorem exists_iso_hopfPoints (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (A : (CommAlgCat.{u} k)ᵒᵖ)
    (hA : Algebra.FiniteType k A.unop) (e : (G ⋙ forget GrpCat.{u}).CorepresentableBy A.unop) :
    ∃ B : CommHopfAlgCat.{u} k, Algebra.FiniteType k B ∧ Nonempty (G ≅ hopfPoints k B) := by
  let F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ GrpCat.{u} := unopUnop _ ⋙ G
  let α : (F ⋙ forget GrpCat.{u}).RepresentableBy A :=
    { homEquiv := (opEquiv _ _).trans e.homEquiv
      homEquiv_comp := fun _ _ => e.homEquiv_comp _ _ }
  let := GrpObj.ofRepresentableBy _ F α
  let i := yonedaGrpObjIsoOfRepresentableBy _ F α
  exact ⟨.of k A.unop, hA, ⟨NatIso.ofComponents
    (fun R => (i.app (.op (.op R))).symm ≪≫ (homEquivHopfPoints A R).toGrpIso)
    fun {R R'} f => by
      refine GrpCat.hom_ext (MonoidHom.ext fun x => ?_)
      exact congrArg (fun y : A.unop ⟶ R' => toConv y.hom) (e.homEquiv_symm_comp x f).symm⟩⟩

variable {k} in
/-- **The affine algebraic groups come back**: the group functors corepresented by finitely
generated algebras are exactly the functors of points of finitely generated commutative Hopf
algebras. -/
theorem exists_corepresentableBy_iff (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) :
    (∃ A : CommAlgCat.{u} k, Algebra.FiniteType k A ∧
        Nonempty ((G ⋙ forget GrpCat.{u}).CorepresentableBy A)) ↔
      ∃ B : CommHopfAlgCat.{u} k, Algebra.FiniteType k B ∧ Nonempty (G ≅ hopfPoints k B) := by
  constructor
  · rintro ⟨A, hA, ⟨e⟩⟩
    exact exists_iso_hopfPoints G (.op A) hA e
  · rintro ⟨B, hB, ⟨i⟩⟩
    refine ⟨CommAlgCat.of k B, hB, ⟨Functor.CorepresentableBy.ofIso ?_
      (Functor.isoWhiskerRight i (forget GrpCat)).symm⟩⟩
    exact { homEquiv := ⟨fun f => toConv f.hom, fun f => CommAlgCat.ofHom f.ofConv, fun _ => rfl,
              fun _ => rfl⟩
            homEquiv_comp := fun _ _ => rfl }

/-- The functor of points of `GL n` is the functor of a finitely generated algebra, the polynomials
in the entries with the determinant inverted. -/
theorem exists_finiteType_corepresentableBy_points :
    ∃ A : CommAlgCat.{u} k, Algebra.FiniteType k A ∧
      Nonempty ((points k n ⋙ forget GrpCat.{u}).CorepresentableBy A) := by
  classical
  let P := MvPolynomial (n × n) k
  let d : P := (Matrix.mvPolynomialX n n k).det
  let A := Localization.Away d
  have hft : Algebra.FiniteType k A :=
    Algebra.FiniteType.trans (S := P) inferInstance
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers d) A)
  have hdet : IsUnit ((Matrix.mvPolynomialX n n k).map (algebraMap P A)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit d
  have hext : ∀ {R : Type u} [CommRing R] [Algebra k R] {f g : A →ₐ[k] R},
      (∀ p, f (algebraMap P A (MvPolynomial.X p)) = g (algebraMap P A (MvPolynomial.X p))) →
      f = g := fun {R} _ _ {f g} h => AlgHom.coe_ringHom_injective <|
    IsLocalization.ringHom_ext (Submonoid.powers d) <| congrArg
      (fun φ : P →ₐ[k] R => φ.toRingHom) (MvPolynomial.algHom_ext
        (f := f.comp (IsScalarTower.toAlgHom k P A)) (g := g.comp (IsScalarTower.toAlgHom k P A)) h)
  refine ⟨CommAlgCat.of k A, hft, ⟨{
    homEquiv := fun {R} => {
      toFun := fun f => Matrix.GeneralLinearGroup.map f.hom.toRingHom
        (Matrix.GeneralLinearGroup.mk'' _ hdet)
      invFun := fun (g : GL n R) => CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom d
        (f := MvPolynomial.aeval fun p : n × n => g.val p.1 p.2) (by
          rw [AlgHom.map_det, AlgHom.mapMatrix_apply]
          convert (Matrix.GeneralLinearGroup.det g).isUnit using 1
          rw [Matrix.GeneralLinearGroup.val_det_apply]
          congr 1
          ext i j
          simp [Matrix.mvPolynomialX]
          exact MvPolynomial.aeval_X (R := k) (fun p : n × n => g.val p.1 p.2) (i, j)))
      left_inv := fun f => CommAlgCat.hom_ext (hext fun p => by
        simp [Matrix.mvPolynomialX, A, P])
      right_inv := fun (g : GL n R) => Units.ext (Matrix.ext fun i j => by
        simp [Matrix.mvPolynomialX, A, P]) }
    homEquiv_comp := fun g f => rfl }⟩⟩

/-- The setting is wider: the constant functor with value a group of two elements is allowed
and is not the functor of points of any algebra, so it is no algebraic group. -/
theorem not_corepresentableBy_const [Nontrivial k] (A : CommAlgCat.{u} k) :
    IsEmpty (((Functor.const (CommAlgCat.{u} k)).obj
      (GrpCat.of (ULift.{u} (Multiplicative (ZMod 2)))) ⋙
        forget GrpCat.{u}).CorepresentableBy A) := by
  refine ⟨fun e => ?_⟩
  let K := CommAlgCat.of k k
  let K2 := CommAlgCat.of k (k × k)
  let a : A ⟶ K := e.homEquiv.symm (ULift.up (Multiplicative.ofAdd 0))
  let b : A ⟶ K := e.homEquiv.symm (ULift.up (Multiplicative.ofAdd 1))
  let f : A ⟶ K2 := CommAlgCat.ofHom (a.hom.prod b.hom)
  have ha : f ≫ CommAlgCat.ofHom (AlgHom.fst k k k) = a := by ext; rfl
  have hb : f ≫ CommAlgCat.ofHom (AlgHom.snd k k k) = b := by ext; rfl
  have h1 := e.homEquiv_comp (CommAlgCat.ofHom (AlgHom.fst k k k) : K2 ⟶ K) f
  have h2 := e.homEquiv_comp (CommAlgCat.ofHom (AlgHom.snd k k k) : K2 ⟶ K) f
  rw [ha] at h1; rw [hb] at h2
  simp only [a, b, Equiv.apply_symm_apply] at h1 h2
  exact absurd (congrArg (fun z => Multiplicative.toAdd z.down) (h1.trans h2.symm))
    (zero_ne_one (α := ZMod 2))

end Representable

/-- **A group with no place in the second branch**: the infinite product of groups of order two, a
compact group, has no charts in a real normed space. -/
theorem not_lieGroup_pi (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ¬ ∃ _ : ChartedSpace E (ℕ → Multiplicative (ZMod 2)),
      LieGroup 𝓘(ℝ, E) 1 (ℕ → Multiplicative (ZMod 2)) := by
  rintro ⟨_, -⟩
  have := ChartedSpace.locallyConnectedSpace E (ℕ → Multiplicative (ZMod 2))
  have : DiscreteTopology (ℕ → Multiplicative (ZMod 2)) :=
    discreteTopology_iff_isOpen_singleton.2 fun x => by
      rw [← connectedComponent_eq_singleton x]
      exact isOpen_connectedComponent
  have : Finite (ℕ → Multiplicative (ZMod 2)) := finite_of_compact_of_discrete
  exact not_finite (ℕ → Multiplicative (ZMod 2))

end AlgebraicOrLieGroup
