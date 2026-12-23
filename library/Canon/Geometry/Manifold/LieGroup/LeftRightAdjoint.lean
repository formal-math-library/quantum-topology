import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# The left-invariant, right-invariant and adjoint vector fields of a Lie algebra element

Let `G` be an algebraic group or a Lie group with Lie algebra `𝔤`. An element `x` of `𝔤` gives
three vector fields on `G`: the left-invariant field `x^l`, the right-invariant field `x^r` and
their difference `x^ad = x^r - x^l`, the field of the action of `G` on itself by conjugation.

An algebraic group over a ring `k` is treated through its functor of points. Its tangent points
over an algebra `R` are the points over `R[ε]`, a vector field assigns to every point a tangent
point above it, naturally in `R`, and the difference of two tangent points `v`, `w` above `g` is
`v * w⁻¹ * g`.

## Main definitions

* `AlgebraicOrLieGroup`: a group functor on algebras or a Lie group, with `lieAlgebra` and
  `VectorField` in either setting.
* `AlgebraicOrLieGroup.leftRightAdjointVectorFields`: the triple `(x^l, x^r, x^ad)`.
* `LieGroup.leftRightAdjointVectorFields.right`, `LieGroup.leftRightAdjointVectorFields.adjoint`:
  the fields `x^r` and `x^ad` of a Lie group; `x^l` is Mathlib's `mulInvariantVectorField`.
-/

open CategoryTheory

universe u

namespace LieGroup

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*} [TopologicalSpace H] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {G : Type*}
  [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The right-invariant vector field `x^r` on the Lie group `G` determined by the element `x` of
its Lie algebra, the tangent space of `G` at the identity: its value at a point `g` is the image
of `x` under the derivative at the identity of the right translation `a ↦ a * g`. -/
noncomputable def leftRightAdjointVectorFields.right (x : GroupLieAlgebra I G) (g : G) :
    TangentSpace I g :=
  mfderiv I I (fun a : G => a * g) (1 : G) x

/-- The adjoint vector field `x^ad = x^r - x^l` on the Lie group `G` attached to the element `x`
of its Lie algebra: the difference of the right-invariant vector field and the left-invariant
vector field `mulInvariantVectorField` determined by `x`. -/
noncomputable def leftRightAdjointVectorFields.adjoint (x : GroupLieAlgebra I G) (g : G) :
    TangentSpace I g :=
  leftRightAdjointVectorFields.right x g - mulInvariantVectorField x g

end LieGroup

/-- A group on which vector fields make sense: either a group-valued functor on the commutative
algebras over a commutative ring `k`, such as the functor of points of an algebraic group but not
required to be representable, or a Lie group of class C¹ over a nontrivially normed field. -/
inductive AlgebraicOrLieGroup : Type (u + 1)
  /-- A group-valued functor on commutative `k`-algebras, such as an algebraic group. -/
  | algebraic (k : Type u) [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
  /-- A Lie group with model `I`. -/
  | lie (𝕜 : Type u) [NontriviallyNormedField 𝕜] {E : Type u} [NormedAddCommGroup E]
      [NormedSpace 𝕜 E] {H : Type u} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
      (G : Type u) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]

namespace AlgebraicOrLieGroup

variable {k : Type u} [CommRing k]

/-- The dual numbers `R[ε]` of a `k`-algebra `R`. -/
abbrev dualNumber (R : CommAlgCat.{u} k) : CommAlgCat.{u} k :=
  CommAlgCat.of k (DualNumber R)

/-- The projection `R[ε] → R`. -/
abbrev dualNumberFst (R : CommAlgCat.{u} k) : dualNumber R ⟶ R :=
  CommAlgCat.ofHom (TrivSqZeroExt.fstHom k R R)

/-- The inclusion `R → R[ε]`, the zero tangent vector. -/
abbrev dualNumberInl (R : CommAlgCat.{u} k) : R ⟶ dualNumber R :=
  CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k R R)

/-- The map `R[ε] → S[ε]` induced by a map of algebras `R → S`. -/
noncomputable def dualNumberMap {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    dualNumber R ⟶ dualNumber S :=
  CommAlgCat.ofHom (DualNumber.lift ⟨((TrivSqZeroExt.inlAlgHom k S S).comp f.hom, DualNumber.eps),
    DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩)

/-- The Lie algebra: the kernel of `G(k[ε]) → G(k)` for an algebraic group, the tangent space at
the identity for a Lie group. -/
def lieAlgebra : AlgebraicOrLieGroup.{u} → Type u
  | @algebraic k _ G => (G.map (dualNumberFst (CommAlgCat.of k k))).hom.ker
  | @lie _ _ _ _ _ _ _ I G _ _ _ _ => GroupLieAlgebra I G

/-- Vector fields: for an algebraic group, a tangent point in `G(R[ε])` above each point of `G(R)`,
natural in the algebra `R`; for a Lie group, a tangent vector at each point. -/
def VectorField : AlgebraicOrLieGroup.{u} → Type (u + 1)
  | @algebraic k _ G =>
    {V : ∀ R : CommAlgCat.{u} k, G.obj R → G.obj (dualNumber R) //
      (∀ R g, G.map (dualNumberFst R) (V R g) = g) ∧
      ∀ (R S : CommAlgCat.{u} k) (f : R ⟶ S) g,
        G.map (dualNumberMap f) (V R g) = V S (G.map f g)}
  | @lie _ _ _ _ _ _ _ I G _ _ _ _ => ULift.{u + 1} ((g : G) → TangentSpace I g)

/-- The element `x` of the Lie algebra of an algebraic group as a tangent point at the identity
over the algebra `R`. -/
noncomputable def atIdentity (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (x : lieAlgebra (.algebraic k G)) (R : CommAlgCat.{u} k) : G.obj (dualNumber R) :=
  G.map (dualNumberMap (CommAlgCat.ofHom (Algebra.ofId k R))) x.1

/-- The element `x` of the Lie algebra maps to the identity under `R[ε] → R`. -/
theorem map_fst_atIdentity (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (x : lieAlgebra (.algebraic k G)) (R : CommAlgCat.{u} k) :
    G.map (dualNumberFst R) (atIdentity G x R) = 1 := by
  have h : dualNumberMap (CommAlgCat.ofHom (Algebra.ofId k R)) ≫ dualNumberFst R =
      dualNumberFst (CommAlgCat.of k k) ≫ CommAlgCat.ofHom (Algebra.ofId k R) := by
    ext; simp [dualNumberMap, DualNumber.lift_apply_apply]
  rw [atIdentity, ← GrpCat.comp_apply, ← G.map_comp, h, G.map_comp, GrpCat.comp_apply,
    MonoidHom.mem_ker.1 x.2, map_one]

/-- The tangent points at the identity given by `x` are natural in the algebra. -/
theorem map_dualNumberMap_atIdentity (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (x : lieAlgebra (.algebraic k G)) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    G.map (dualNumberMap f) (atIdentity G x R) = atIdentity G x S := by
  have h : dualNumberMap (CommAlgCat.ofHom (Algebra.ofId k R)) ≫ dualNumberMap f =
      dualNumberMap (CommAlgCat.ofHom (Algebra.ofId k S)) := by
    ext <;> simp [dualNumberMap, DualNumber.lift_apply_apply]
  rw [atIdentity, atIdentity, ← GrpCat.comp_apply, ← G.map_comp, h]

/-- Moving a point along `R → R[ε]` and back gives the point. -/
theorem map_fst_map_inl (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (R : CommAlgCat.{u} k) (g : G.obj R) :
    G.map (dualNumberFst R) (G.map (dualNumberInl R) g) = g := by
  have h : dualNumberInl R ≫ dualNumberFst R = 𝟙 R := by ext; simp
  rw [← GrpCat.comp_apply, ← G.map_comp, h, G.map_id]
  rfl

/-- The zero tangent vectors are natural in the algebra. -/
theorem map_dualNumberMap_map_inl (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) {R S : CommAlgCat.{u} k}
    (f : R ⟶ S) (g : G.obj R) :
    G.map (dualNumberMap f) (G.map (dualNumberInl R) g) = G.map (dualNumberInl S) (G.map f g) := by
  have h : dualNumberInl R ≫ dualNumberMap f = f ≫ dualNumberInl S := by
    ext <;> simp [dualNumberMap]
  simp only [← GrpCat.comp_apply, ← G.map_comp, h]

/-- The three vector fields `(x^l, x^r, x^ad)` through which an element `x` of the Lie algebra
acts on an algebraic group or a Lie group: the left-invariant field, the right-invariant field
and the adjoint field `x^r - x^l`.

For an algebraic group, writing `g` also for its image in `G(R[ε])`, they are `g ↦ g * x`,
`g ↦ x * g` and `g ↦ x * g * x⁻¹`, the last being the difference, second minus first, of the
other two in the tangent space at `g`. For a Lie group their values at `g` are the images of `x`
under the derivatives at the identity of `a ↦ g * a` and of `a ↦ a * g`, and their difference,
second minus first.

See more: bzbj-integrating-quantum-groups p.51; bzbj-integrating-quantum-groups p.51
Convention: an algebraic group is given by its functor of points, and any group-valued functor on commutative `k`-algebras is allowed; a vector field on it is a natural family of `R[ε]`-points above the `R`-points, with difference `v * w⁻¹ * g` above `g`; a Lie group need only be of class C¹. -/
noncomputable def leftRightAdjointVectorFields :
    ∀ G : AlgebraicOrLieGroup.{u}, lieAlgebra G → VectorField G × VectorField G × VectorField G
  | @algebraic k _ G, x =>
    (⟨fun R g => G.map (dualNumberInl R) g * atIdentity G x R,
      fun R g => by rw [map_mul, map_fst_map_inl, map_fst_atIdentity, mul_one],
      fun R S f g => by rw [map_mul, map_dualNumberMap_map_inl, map_dualNumberMap_atIdentity]⟩,
    ⟨fun R g => atIdentity G x R * G.map (dualNumberInl R) g,
      fun R g => by rw [map_mul, map_fst_map_inl, map_fst_atIdentity, one_mul],
      fun R S f g => by rw [map_mul, map_dualNumberMap_map_inl, map_dualNumberMap_atIdentity]⟩,
    ⟨fun R g => atIdentity G x R * G.map (dualNumberInl R) g * (atIdentity G x R)⁻¹,
      fun R g => by rw [map_mul, map_mul, map_inv, map_fst_map_inl, map_fst_atIdentity, one_mul,
        inv_one, mul_one],
      fun R S f g => by
        rw [map_mul, map_mul, map_inv, map_dualNumberMap_map_inl, map_dualNumberMap_atIdentity]⟩)
  | @lie _ _ _ _ _ _ _ I G _ _ _ _, x =>
    (⟨mulInvariantVectorField (I := I) (G := G) x⟩,
      ⟨LieGroup.leftRightAdjointVectorFields.right (I := I) (G := G) x⟩,
      ⟨LieGroup.leftRightAdjointVectorFields.adjoint (I := I) (G := G) x⟩)

end AlgebraicOrLieGroup
