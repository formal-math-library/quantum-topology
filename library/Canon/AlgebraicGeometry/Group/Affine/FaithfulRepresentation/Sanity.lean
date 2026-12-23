import Canon.AlgebraicGeometry.Group.Affine.FaithfulRepresentation
import Canon.Lemmas.AlgebraicGroup.Borel
import Canon.Lemmas.AlgebraicGroup.ClosedEmbedding
import Canon.Lemmas.AlgebraicGroup.PuncturedMuTwo
import Mathlib.Data.ZMod.Basic

namespace AlgebraicGeometry.AffineGroupScheme.FaithfulRepresentationExample

open CategoryTheory TensorProduct LaurentPolynomial Module.GeneralLinearBasis
  AlgebraicGeometry.AffineGroupScheme.PointsExample

section General

universe u

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable] {V : Type u} [AddCommGroup V] [Module k V]
  [Module.Free k V] [Module.Finite k V]

/-- A representation is faithful exactly when it is a closed embedding of affine group
schemes. -/
theorem isFaithfulRepresentation_iff_isClosedEmbedding (ρ : Representation G V) :
    IsFaithfulRepresentation ρ ↔ IsClosedEmbedding ρ :=
  Iff.rfl

/-- On a free module of finite rank the notion agrees with `Representation.IsFaithful`, which
takes the affineness of `GL_V` as a hypothesis. -/
theorem isFaithfulRepresentation_iff_isFaithful (ρ : Representation G V) :
    IsFaithfulRepresentation ρ ↔ ρ.IsFaithful :=
  Iff.rfl

/-- Faithfulness does not depend on the coordinate rings: for any ring `A` corepresenting `G` and
any ring `B` corepresenting `GL_V`, the representation is faithful exactly when the algebra map
`B → A` classifying the image of the universal point of `G` is surjective. -/
theorem isFaithfulRepresentation_iff_surjective (ρ : Representation G V) {A B : CommAlgCat.{u} k}
    (eG : (G ⋙ forget GrpCat).CorepresentableBy A)
    (eV : (Module.generalLinearGroupFunctor k V ⋙ forget GrpCat).CorepresentableBy B) :
    IsFaithfulRepresentation ρ ↔
      Function.Surjective (eV.homEquiv.symm ((ρ.app A).hom (eG.homEquiv (𝟙 A)))).hom :=
  isClosedEmbedding_iff_surjective ρ eG eV

/-- A faithful representation is injective on the points over every algebra. -/
theorem injective_app_of_isFaithfulRepresentation {ρ : Representation G V}
    (h : IsFaithfulRepresentation ρ) (R : CommAlgCat.{u} k) : Function.Injective (ρ.app R).hom :=
  IsClosedEmbedding.injective_app h R

/-- The image of a faithful representation is a closed subfunctor of `GL_V`: an automorphism
of `S ⊗ V` that lies in the image over a larger algebra `S'` lies in the image over `S`. -/
theorem exists_app_eq_of_isFaithfulRepresentation {ρ : Representation G V}
    (h : IsFaithfulRepresentation ρ) {S S' : CommAlgCat.{u} k} (φ : S ⟶ S')
    (hφ : Function.Injective φ.hom) (g : (Module.generalLinearGroupFunctor k V).obj S)
    (x' : G.obj S')
    (e : (ρ.app S').hom x' = ((Module.generalLinearGroupFunctor k V).map φ).hom g) :
    ∃ x : G.obj S, (ρ.app S).hom x = g :=
  IsClosedEmbedding.exists_app_eq h φ hφ g x' e

/-- The standard representation of `GL_V` on `V` is faithful. -/
theorem isFaithfulRepresentation_id :
    IsFaithfulRepresentation (𝟙 (Module.generalLinearGroupFunctor k V)) :=
  isClosedEmbedding_id _

/-- The restriction of a faithful representation to a closed subgroup is faithful. -/
theorem isFaithfulRepresentation_comp {H : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    [(H ⋙ forget GrpCat).IsCorepresentable] {f : H ⟶ G} (hf : IsClosedEmbedding f)
    {ρ : Representation G V} (hρ : IsFaithfulRepresentation ρ) :
    IsFaithfulRepresentation (f ≫ ρ) :=
  hf.comp hρ

/-- An affine group scheme is linear exactly when it has a faithful representation on a free
module of finite rank. -/
theorem isLinear_iff_exists_isFaithfulRepresentation :
    IsLinear G ↔ ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module k W) (_ : Module.Free k W)
      (_ : Module.Finite k W) (ρ : Representation G W), IsFaithfulRepresentation ρ := by
  constructor
  · rintro ⟨W, i1, i2, i3, i4, i5, ρ, h⟩
    exact ⟨W, i1, i2, i3, i4, ρ, h⟩
  · rintro ⟨W, i1, i2, i3, i4, ρ, h⟩
    exact ⟨W, i1, i2, i3, i4, inferInstance, ρ, h⟩

/-- A group scheme with a faithful representation on the zero module is trivial. -/
theorem subsingleton_of_isFaithfulRepresentation [Subsingleton V] {ρ : Representation G V}
    (h : IsFaithfulRepresentation ρ) (R : CommAlgCat.{u} k) : Subsingleton (G.obj R) := by
  have : Subsingleton (Module.End R (R ⊗[k] V)) :=
    ⟨fun f g => LinearMap.ext fun x => Subsingleton.elim _ _⟩
  have : Subsingleton ((Module.generalLinearGroupFunctor k V).obj R) :=
    ⟨fun f g => Units.ext (Subsingleton.elim _ _)⟩
  exact ⟨fun x y => injective_app_of_isFaithfulRepresentation h R (Subsingleton.elim _ _)⟩

end General

section Examples

/-- The representation `x ↦ (1 x; 0 1)` of the additive group on the plane over a field is
faithful: on coordinate rings it is the surjection `K[x_ij][1 / det] → K[T]` sending the generic
matrix to `(1 T; 0 1)`. -/
theorem isFaithfulRepresentation_rootHom (K : Type) [Field K] :
    IsFaithfulRepresentation (AlgebraicGroup.Borel.rootHom K) := by
  rw [isFaithfulRepresentation_iff_surjective _ (AlgebraicGroup.Ga.corep K)
    (AlgebraicGroup.GL2.corep K), AlgebraicGroup.Borel.homEquiv_symm_rootHom]
  exact AlgebraicGroup.Borel.rootComap_surjective K

/-- The representation of weight `1` of the multiplicative group on `k`, by homotheties, is
faithful over every commutative ring `k`: on coordinate rings it sends the entries `x` and `y`
of the generic `1 × 1` matrix and its inverse to `T` and `T⁻¹`, which generate `k[T, T⁻¹]`. -/
theorem isFaithfulRepresentation_weightHom_one (k : Type) [CommRing k] :
    IsFaithfulRepresentation (weightHom k k 1) := by
  refine (isFaithfulRepresentation_iff_surjective (weightHom k k 1) (unitsGroupCorep k)
    (corep (Module.Basis.singleton (Fin 1) k))).mpr ?_
  have hA : (unitsGroupCorep k).homEquiv (𝟙 (CommAlgCat.of k k[T;T⁻¹])) = laurentUnit k :=
    Units.ext rfl
  have hB : ((weightHom k k 1).app (CommAlgCat.of k k[T;T⁻¹])).hom (laurentUnit k) =
      homothety k k[T;T⁻¹] (laurentUnit k) :=
    congrArg (homothety k k[T;T⁻¹]) (pow_one (laurentUnit k))
  have hC : (corep (Module.Basis.singleton (Fin 1) k)).homEquiv.symm
      (homothety k k[T;T⁻¹] (laurentUnit k)) =
      CommAlgCat.ofHom ((points k 1 k[T;T⁻¹]).symm
        (matEquiv (Module.Basis.singleton (Fin 1) k) k[T;T⁻¹]
          (homothety k k[T;T⁻¹] (laurentUnit k)))) := rfl
  rw [hA, hB, hC, CommAlgCat.hom_ofHom]
  have hT : ∀ c : Bool, (points k 1 k[T;T⁻¹]).symm
      (matEquiv (Module.Basis.singleton (Fin 1) k) k[T;T⁻¹]
        (homothety k k[T;T⁻¹] (laurentUnit k)))
      (Ideal.Quotient.mk _ (MvPolynomial.X (c, 0, 0))) = if c then T (-1) else T 1 := by
    intro c
    cases c
    · exact (points_symm_matEquiv_homothety_false _ _ _ 0 0).trans (by simp [laurentUnit])
    · exact (points_symm_matEquiv_homothety_true _ _ _ 0 0).trans (by simp [laurentUnit])
  intro p
  rw [← AlgHom.mem_range]
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact add_mem hp hq
  | C_mul_T m a =>
    rw [C_eq_algebraMap]
    refine mul_mem (Subalgebra.algebraMap_mem _ a) ?_
    obtain ⟨d, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [← mul_one (d : ℤ), ← T_pow]
      exact pow_mem ((AlgHom.mem_range _).mpr ⟨_, hT false⟩) d
    · rw [← mul_neg_one, ← T_pow]
      exact pow_mem ((AlgHom.mem_range _).mpr ⟨_, hT true⟩) d

/-- The trivial representation of the multiplicative group over `ℚ` is not faithful. -/
theorem not_isFaithfulRepresentation_weightHom_zero :
    ¬ IsFaithfulRepresentation (weightHom ℚ ℚ 0) := fun h => by
  have hinj := injective_app_of_isFaithfulRepresentation h (CommAlgCat.of ℚ ℚ)
  have h2 : (Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) = 1 := hinj (Units.ext (LinearMap.ext fun x => by
    rw [weightHom_app_apply, weightHom_app_apply, pow_zero, pow_zero]))
  exact absurd (congrArg Units.val h2) (by norm_num)

/-- The representation of weight `2` of the multiplicative group over `ℚ`, in which `u` acts as
multiplication by `u ^ 2`, is not faithful: `-1` acts trivially. -/
theorem not_isFaithfulRepresentation_weightHom_two :
    ¬ IsFaithfulRepresentation (weightHom ℚ ℚ 2) := fun h => by
  have hinj := injective_app_of_isFaithfulRepresentation h (CommAlgCat.of ℚ ℚ)
  have h2 : (-1 : ℚˣ) = 1 := hinj (Units.ext (LinearMap.ext fun x => by
    rw [weightHom_app_apply, weightHom_app_apply]
    norm_num))
  exact absurd (congrArg Units.val h2) (by norm_num)

/-- The representation of weight `3` of the multiplicative group over `ℤ` is injective on the
points over `ℤ`, the units `1` and `-1`, and it is not faithful: the unit `2` of `ℤ / 7` acts
trivially. -/
theorem not_isFaithfulRepresentation_weightHom_three_int :
    Function.Injective ((weightHom ℤ ℤ 3).app (CommAlgCat.of ℤ ℤ)).hom ∧
      ¬ IsFaithfulRepresentation (weightHom ℤ ℤ 3) := by
  constructor
  · intro (a : ℤˣ) (b : ℤˣ) h
    have h' : a ^ 3 = b ^ 3 := homothety_injective ℤ h
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;>
      first | rfl | exact absurd h' (by decide)
  · intro h
    have hinj := injective_app_of_isFaithfulRepresentation h (CommAlgCat.of ℤ (ZMod 7))
    have h2 : (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ) = 1 :=
      hinj (Units.ext (LinearMap.ext fun x => by
        rw [weightHom_app_apply, weightHom_app_apply]
        have h8 : (2 : ZMod 7) ^ 3 = 1 := by decide
        simp [h8]))
    exact absurd (congrArg Units.val h2) (by decide)

/-- A representation that is injective on the points over every ring and is not faithful: over
`ℤ`, the group of the solutions `y` of `2y² = y`, acting on `ℤ` through `y ↦ 1 - 4y`. The
automorphism `-1` of `ℤ` is in the image over `ℚ`, for `y = 1 / 2`, and not over `ℤ`, so that
the image is not closed. -/
theorem not_isFaithfulRepresentation_puncturedMuTwo :
    (∀ R : CommAlgCat.{0} ℤ,
      Function.Injective (AlgebraicGroup.PuncturedMuTwo.scalarHom.app R).hom) ∧
    ¬ IsFaithfulRepresentation AlgebraicGroup.PuncturedMuTwo.scalarHom := by
  refine ⟨AlgebraicGroup.PuncturedMuTwo.injective_scalarHom_app, fun h => ?_⟩
  obtain ⟨x, hx⟩ := exists_app_eq_of_isFaithfulRepresentation h
    (CommAlgCat.ofHom (Algebra.ofId ℤ ℚ) : CommAlgCat.of ℤ ℤ ⟶ CommAlgCat.of ℤ ℚ)
    Int.cast_injective (homothety ℤ ℤ (-1)) AlgebraicGroup.PuncturedMuTwo.half
    AlgebraicGroup.PuncturedMuTwo.scalarHom_app_half
  obtain rfl : x = 1 := AlgebraicGroup.PuncturedMuTwo.eq_one_of_int x
  have h1 : (1 : ℤˣ) = -1 := homothety_injective ℤ
    ((map_one (homothety ℤ ℤ)).trans ((map_one _).symm.trans hx))
  exact absurd h1 (by decide)

end Examples

end AlgebraicGeometry.AffineGroupScheme.FaithfulRepresentationExample
