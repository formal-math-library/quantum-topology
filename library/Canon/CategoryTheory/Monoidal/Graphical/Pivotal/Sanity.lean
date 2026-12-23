import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Canon.CategoryTheory.Monoidal.Graphical.Pivotal.Widening.ExampleForgetRep
import Canon.Lemmas.ComplementaryLemmas.PivotalFunctor.MonoidalOpposite
import Canon.Lemmas.GradedLines.Rigid
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Tests for notions of `Canon.CategoryTheory.Monoidal.Graphical.Pivotal`

## Pivotal categories

Finite-dimensional rational vector spaces with `v ↦ (φ ↦ φ v)`, their only pivotal structure;
the category of graded lines, whose pivotal structures are the characters of the group of
degrees, so that it carries several and a family of scalars that is not a character gives none;
the pivot of the unit object, which is the same for all pivotal structures; and the pivotal
structures for right duals, which are those of the monoidal opposite.

## The pairing carried by a monoidal functor

The identity functor, which carries a pairing to itself; the identity functor of the graded
lines with its comparison maps scaled by a unit `c`, which carries the pairing with unit `1` to
the pairing with unit `c⁻²` and counit `c²`; and the functor forgetting the action of the group
of order two on the regular representation.

## Pivotal functors

The identity functor; the functor forgetting the action of the group of order two, which is
pivotal for the canonical pivotal structures and is not when the pivots of the representations
are twisted by the generator; the identity functor of the graded lines, which is pivotal for two
characters exactly when they are equal; braided functors between symmetric categories; and the
pivotal functors for right duals, which are those between the monoidal opposites.

## Spacial pivotal categories

The graded lines with the pivotal structure of a character: spacial pivotal exactly when the
character has square `1`, so for the sign and not for `a ↦ 2 ^ a`.

## Winding labels

The labels of generating objects, of their iterated duals and of the duals of tensor products,
and the two duals undoing each other.

## Winding diagrams

The caps and cups that pair an object variable `x` with its duals.  The right dual `x*` of the
autonomous language has its unit `1 ⟶ x* ⊗ x` and its counit `x ⊗ x* ⟶ 1` in this order only; it is
the object that Mathlib calls the left dual of `x`.

## Strict duals

The inverses in a group, and the dual of a dual.
-/

namespace CategoryTheory.PivotalSanity

open MonoidalCategory BraidedCategory GradedLines PivotalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

universe u w v₁ u₁ v₂ u₂

section PivotalCategory

attribute [local instance] PivotalAgreement.vecLeftRigid

/-- Finite-dimensional rational vector spaces form a pivotal category in which the pivot of `V`
sends `v` to the evaluation at `v`. -/
theorem exists_pivotalCategory_vec :
    ∃ P : PivotalCategory (FGModuleCat.{0} ℚ), ∀ (V : FGModuleCat.{0} ℚ) (v : V)
      (φ : Module.Dual ℚ V),
      (show Module.Dual ℚ (Module.Dual ℚ V) from (P.pivot V).hom.hom.hom v) φ = φ v :=
  ⟨PivotalAgreement.vecPivotal, PivotalAgreement.vecPivotal_pivot_apply⟩

/-- The pivot of the unit object is the same for all pivotal structures on a category. -/
theorem pivot_tensorUnit_eq {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [LeftRigidCategory C] (P Q : PivotalCategory C) : P.pivot (𝟙_ C) = Q.pivot (𝟙_ C) :=
  Iso.ext ((@PivotalAgreement.pivot_tensorUnit_hom_eq_canonical C _ _ _ P).trans
    (@PivotalAgreement.pivot_tensorUnit_hom_eq_canonical C _ _ _ Q).symm)

/-- Finite-dimensional rational vector spaces carry one pivotal structure only: the pivots of
two pivotal structures agree at the unit object, hence, by naturality along the maps `ℚ → V`,
at every `V`. -/
theorem pivot_eq_of_pivotalCategory_vec (P Q : PivotalCategory (FGModuleCat.{0} ℚ))
    (V : FGModuleCat.{0} ℚ) : P.pivot V = Q.pivot V := by
  apply Iso.ext
  apply FGModuleCat.hom_ext
  ext v
  have hP := P.pivot_naturality
    (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V v)) :
      𝟙_ (FGModuleCat.{0} ℚ) ⟶ V)
  have hQ := Q.pivot_naturality
    (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V v)) :
      𝟙_ (FGModuleCat.{0} ℚ) ⟶ V)
  rw [pivot_tensorUnit_eq P Q, ← hQ] at hP
  have h1 := congrArg (fun g => g.hom.hom (1 : ℚ)) hP
  have e : (LinearMap.toSpanSingleton ℚ V v) (1 : ℚ) = v := one_smul ℚ v
  change (P.pivot V).hom.hom.hom ((LinearMap.toSpanSingleton ℚ V v) (1 : ℚ)) =
    (Q.pivot V).hom.hom.hom ((LinearMap.toSpanSingleton ℚ V v) (1 : ℚ)) at h1
  rw [e] at h1
  exact h1

/-- In every pivotal structure on finite-dimensional rational vector spaces the pivot of `V`
sends `v` to the evaluation at `v`. -/
theorem pivot_apply_of_pivotalCategory_vec (P : PivotalCategory (FGModuleCat.{0} ℚ))
    (V : FGModuleCat.{0} ℚ) (v : V) (φ : Module.Dual ℚ V) :
    (show Module.Dual ℚ (Module.Dual ℚ V) from (P.pivot V).hom.hom.hom v) φ = φ v := by
  rw [pivot_eq_of_pivotalCategory_vec P PivotalAgreement.vecPivotal V]
  exact PivotalAgreement.vecPivotal_pivot_apply V v φ

variable {A : Type u} [AddCommGroup A] {k : Type w} [CommRing k] {χ : A →+ A →+ Additive kˣ}

/-- The pivotal structure on graded lines given by a character `ψ` of the group of degrees: the
pivot of the line of degree `a` is the scalar `ψ a`. -/
@[instance_reducible]
def linesPivotal (ψ : A →+ Additive kˣ) : PivotalCategory (Lines χ) where
  pivot X := Lines.isoOfUnit (neg_neg X.deg).symm (ψ X.deg).toMul
  pivot_naturality {X Y} f := by
    apply Lines.hom_ext
    simp only [Lines.scalar_comp, Lines.scalar_isoOfUnit_hom, Lines.scalar_leftAdjointMate]
    by_cases h : X.deg = Y.deg
    · rw [h, mul_comm]
    · rw [Lines.scalar_eq_zero f h, zero_mul, mul_zero]
  pivot_tensor X Y := by
    apply Lines.hom_ext
    simp [Lines.scalar_tensorHom]

/-- The pivot of the pivotal structure of the character `ψ` at a line of degree `a` is the
scalar `ψ a`. -/
theorem scalar_pivot_linesPivotal (ψ : A →+ Additive kˣ) (X : Lines χ) :
    Lines.scalar ((linesPivotal ψ).pivot X).hom = (ψ X.deg).toMul :=
  rfl

/-- In every pivotal structure on graded lines the scalar of the pivot is multiplicative. -/
theorem scalar_pivot_tensor (P : PivotalCategory (Lines χ)) (X Y : Lines χ) :
    Lines.scalar (P.pivot (X ⊗ Y)).hom =
      Lines.scalar (P.pivot X).hom * Lines.scalar (P.pivot Y).hom := by
  have h := congrArg Lines.scalar (P.pivot_tensor X Y)
  simpa [Lines.scalar_tensorHom] using h

/-- Two pivotal structures with the same pivots are equal. -/
theorem pivotalCategory_ext {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [LeftRigidCategory C] (P Q : PivotalCategory C) (h : ∀ X, P.pivot X = Q.pivot X) :
    P = Q := by
  obtain ⟨p, _, _⟩ := P
  obtain ⟨q, _, _⟩ := Q
  have hpq : p = q := funext h
  subst hpq
  rfl

section RightDuals

open MonoidalOpposite SharedLemmasB

attribute [local instance] PivotalOpposite.rightRigid

/-- The left duals of a category are the right duals of its monoidal opposite, and its pivotal
structures are the pivotal structures for right duals, `CategoryTheory.PivotalCategoryB`, of the
monoidal opposite, with the same isomorphisms. -/
theorem exists_equiv_pivotalCategoryB_mop (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    [LeftRigidCategory C] :
    ∃ e : PivotalCategory C ≃ PivotalCategoryB Cᴹᵒᵖ,
      ∀ (P : PivotalCategory C) (X : C), (e P).pivotalIso (mop X) = (P.pivot X).mop := by
  refine ⟨Equiv.ofBijective (fun P => @PivotalOpposite.pivotal C _ _ _ P) ⟨fun P Q h => ?_,
    fun Q => ⟨{ pivot X := (Q.pivotalIso (mop X)).unmop
                pivot_naturality f := congrArg Quiver.Hom.unmop (Q.pivotalIso_naturality f.mop)
                pivot_tensor A B := ?_ }, rfl⟩⟩, fun P X => rfl⟩
  · exact pivotalCategory_ext P Q fun X =>
      congrArg (fun R : PivotalCategoryB Cᴹᵒᵖ => (R.pivotalIso (mop X)).unmop) h
  · have h : (Q.pivotalIso (mop B ⊗ mop A)).hom.unmop ≫
        (doubleDualTensorHom (mop B) (mop A)).unmop =
          (Q.pivotalIso (mop A)).hom.unmop ⊗ₘ (Q.pivotalIso (mop B)).hom.unmop :=
      congrArg Quiver.Hom.unmop (Q.pivotalIso_tensor (mop B) (mop A))
    have h' : (ᘁ(leftDualTensorIso A B).inv) ≫ (ᘁ(leftDualTensorIso A B).hom) = 𝟙 _ := by
      rw [← comp_leftAdjointMate, Iso.hom_inv_id, leftAdjointMate_id]
    change (Q.pivotalIso (mop B ⊗ mop A)).hom.unmop =
      ((Q.pivotalIso (mop A)).hom.unmop ⊗ₘ (Q.pivotalIso (mop B)).hom.unmop) ≫ _
    rw [← h, PivotalOpposite.doubleDualTensorHom_mop]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, h']
    exact (Category.comp_id _).symm

end RightDuals

/-- The pivotal structures on graded lines are those of the characters of the group of degrees,
one for each character. -/
theorem existsUnique_eq_linesPivotal (P : PivotalCategory (Lines χ)) :
    ∃! ψ : A →+ Additive kˣ, P = linesPivotal ψ := by
  have hu (a : A) : Lines.scalar (P.pivot (Lines.of χ a)).hom *
      Lines.scalar (P.pivot (Lines.of χ a)).inv = 1 := by
    rw [← Lines.scalar_comp, Iso.hom_inv_id, Lines.scalar_id]
  have hu' (a : A) : Lines.scalar (P.pivot (Lines.of χ a)).inv *
      Lines.scalar (P.pivot (Lines.of χ a)).hom = 1 := by
    rw [← Lines.scalar_comp, Iso.inv_hom_id, Lines.scalar_id]
  refine ⟨AddMonoidHom.mk' (fun a => Additive.ofMul ⟨_, _, hu a, hu' a⟩) fun a b =>
    congrArg Additive.ofMul (Units.ext (scalar_pivot_tensor P (Lines.of χ a) (Lines.of χ b))),
    pivotalCategory_ext _ _ fun X => Iso.ext (Lines.hom_ext rfl), ?_⟩
  rintro ψ rfl
  ext a
  rfl

/-- The family of scalars `2`, which is no character, is the family of pivots of no pivotal
structure on the rational lines graded by the integers. -/
theorem not_exists_scalar_pivot_eq_two :
    ¬ ∃ P : PivotalCategory (Lines (0 : ℤ →+ ℤ →+ Additive ℚˣ)),
      ∀ X, Lines.scalar (P.pivot X).hom = 2 := by
  rintro ⟨P, hP⟩
  have h := scalar_pivot_tensor P (𝟙_ _) (𝟙_ _)
  rw [hP, hP] at h
  norm_num at h

/-- The rational lines graded by the integers carry two pivotal structures with different
pivots at the line of degree `1`: those of the trivial character and of the sign. -/
theorem exists_pivot_ne :
    ∃ P Q : PivotalCategory (Lines (0 : ℤ →+ ℤ →+ Additive ℚˣ)),
      P.pivot (Lines.of 0 1) ≠ Q.pivot (Lines.of 0 1) := by
  refine ⟨linesPivotal 0, linesPivotal (zmultiplesHom (Additive ℚˣ) (Additive.ofMul ratNegOne)),
    fun h => ?_⟩
  have h1 := congrArg (fun e => Lines.scalar e.hom) h
  simp only [scalar_pivot_linesPivotal] at h1
  norm_num [ratNegOne] at h1

end PivotalCategory

section MapExactPairing

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The identity functor carries a pairing to a pairing with the same unit. -/
theorem mapExactPairing_id_coevaluation (X Y : C) [ExactPairing X Y] :
    @ExactPairing.coevaluation C _ _ X Y ((𝟭 C).mapExactPairing X Y) = η_ X Y := by
  change ε (𝟭 C) ≫ (𝟭 C).map (η_ X Y) ≫ δ (𝟭 C) X Y = _
  simp

/-- The identity functor carries a pairing to a pairing with the same counit. -/
theorem mapExactPairing_id_evaluation (X Y : C) [ExactPairing X Y] :
    @ExactPairing.evaluation C _ _ X Y ((𝟭 C).mapExactPairing X Y) = ε_ X Y := by
  change μ (𝟭 C) Y X ≫ (𝟭 C).map (ε_ X Y) ≫ η (𝟭 C) = _
  simp

variable {A : Type u} [AddCommGroup A] {k : Type w} [CommRing k] {χ : A →+ A →+ Additive kˣ}

/-- The identity functor of the graded lines with the comparison maps `X ⊗ Y ⟶ X ⊗ Y` the
scalar `c` and `𝟙 ⟶ 𝟙` the scalar `c⁻¹`: a monoidal functor that is the identity on objects and
morphisms, and is not the identity monoidal functor unless `c = 1`. -/
@[instance_reducible]
def scaledId (c : kˣ) : (𝟭 (Lines χ)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Lines.isoOfUnit rfl c⁻¹
      μIso := fun _ _ => Lines.isoOfUnit rfl c
      μIso_hom_natural_left := fun _ _ => Lines.hom_ext (by simp [mul_comm])
      μIso_hom_natural_right := fun _ _ => Lines.hom_ext (by simp [mul_comm])
      associativity := fun _ _ _ => Lines.hom_ext (by simp)
      left_unitality := fun _ => Lines.hom_ext (by simp)
      right_unitality := fun _ => Lines.hom_ext (by simp) }

/-- The scaled identity functor carries the pairing of a line with its dual, whose unit is the
scalar `1`, to a pairing whose unit is the scalar `c⁻²`: the comparison maps of the unit object
and of the tensor product both enter. -/
theorem scalar_mapExactPairing_scaledId_coevaluation (c : kˣ) (X : Lines χ) :
    Lines.scalar (@ExactPairing.coevaluation (Lines χ) _ _ _ _
      (@Functor.mapExactPairing _ _ _ _ _ _ (𝟭 (Lines χ)) (scaledId c) (ᘁX) X _)) =
      ((c⁻¹ * c⁻¹ : kˣ) : k) := by
  change ((c⁻¹ : kˣ) : k) * (1 * ((c⁻¹ : kˣ) : k)) = _
  rw [one_mul, Units.val_mul]

/-- The counit of the pairing carried by the scaled identity functor is the scalar `c²`. -/
theorem scalar_mapExactPairing_scaledId_evaluation (c : kˣ) (X : Lines χ) :
    Lines.scalar (@ExactPairing.evaluation (Lines χ) _ _ _ _
      (@Functor.mapExactPairing _ _ _ _ _ _ (𝟭 (Lines χ)) (scaledId c) (ᘁX) X _)) =
      ((c * c : kˣ) : k) := by
  change (c : k) * (1 * (((c⁻¹)⁻¹ : kˣ) : k)) = _
  rw [one_mul, inv_inv, Units.val_mul]

/-- On the rational lines graded by the integers, the identity functor with comparison maps
scaled by `2` carries the pairing of the line of degree `1` with its dual to a pairing with
unit `1/4`. -/
theorem scalar_mapExactPairing_scaledId_two_coevaluation :
    Lines.scalar (@ExactPairing.coevaluation (Lines (0 : ℤ →+ ℤ →+ Additive ℚˣ)) _ _ _ _
      (@Functor.mapExactPairing _ _ _ _ _ _ (𝟭 (Lines (0 : ℤ →+ ℤ →+ Additive ℚˣ)))
        (scaledId ratTwo) (ᘁ(Lines.of 0 1)) (Lines.of 0 1) _)) = 1 / 4 := by
  rw [scalar_mapExactPairing_scaledId_coevaluation, Units.val_mul, Units.val_inv_eq_inv_val,
    ratTwo_val]
  norm_num

/-- The counit of that pairing is `4`. -/
theorem scalar_mapExactPairing_scaledId_two_evaluation :
    Lines.scalar (@ExactPairing.evaluation (Lines (0 : ℤ →+ ℤ →+ Additive ℚˣ)) _ _ _ _
      (@Functor.mapExactPairing _ _ _ _ _ _ (𝟭 (Lines (0 : ℤ →+ ℤ →+ Additive ℚˣ)))
        (scaledId ratTwo) (ᘁ(Lines.of 0 1)) (Lines.of 0 1) _)) = 4 := by
  rw [scalar_mapExactPairing_scaledId_evaluation, Units.val_mul, ratTwo_val]
  norm_num

attribute [local instance] PivotalAgreement.vecLeftRigid ForgetRepPivotal.underlyingMonoidal

/-- The functor forgetting the action of the group of order two carries the pairing of the
regular representation with its dual to a pairing whose unit is the unit of the pairing of the
plane with its dual. -/
theorem mapExactPairing_underlying_regular_coevaluation :
    @ExactPairing.coevaluation (FGModuleCat.{0} ℚ) _ _ _ _
        (ForgetRepPivotal.underlying.mapExactPairing (ᘁForgetRepPivotal.regular)
          ForgetRepPivotal.regular) =
      η_ (ᘁ(ForgetRepPivotal.underlying.obj ForgetRepPivotal.regular))
        (ForgetRepPivotal.underlying.obj ForgetRepPivotal.regular) :=
  ForgetRepPivotal.underlying_mapExactPairing_regular_coevaluation

end MapExactPairing

section IsPivotal

/-- The identity functor of a pivotal category is pivotal. -/
theorem id_isPivotal {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
    [PivotalCategory C] : (𝟭 C).IsPivotal := by
  have h (A : C) : ((𝟭 C).mapLeftDualIso A).hom = 𝟙 (ᘁA) :=
    (PivotalAgreement.mapLeftDualIso_hom_unique (𝟭 C) A (𝟙 (ᘁA)) (by simp)).symm
  have h' (A : C) : ((𝟭 C).mapLeftDualIso A).inv = 𝟙 (ᘁA) := by
    rw [← cancel_epi ((𝟭 C).mapLeftDualIso A).hom, Iso.hom_inv_id, h]
    exact (Category.id_comp _).symm
  intro A
  rw [h, h']
  simp

variable {A : Type u} [AddCommGroup A] {k : Type w} [CommRing k] {χ : A →+ A →+ Additive kˣ}

/-- The identity functor of the graded lines identifies the dual of a line with itself by the
scalar `1`. -/
theorem scalar_mapLeftDualIso_id_hom (X : Lines χ) :
    Lines.scalar ((𝟭 (Lines χ)).mapLeftDualIso X).hom = 1 := by
  simp [Functor.mapLeftDualIso, leftDualIso, leftAdjointMate, mapExactPairing_id_evaluation]

/-- The identity functor of the graded lines identifies a line with its own dual by the scalar
`1`, also backwards. -/
theorem scalar_mapLeftDualIso_id_inv (X : Lines χ) :
    Lines.scalar ((𝟭 (Lines χ)).mapLeftDualIso X).inv = 1 := by
  simp [Functor.mapLeftDualIso, leftDualIso, leftAdjointMate, mapExactPairing_id_coevaluation]

/-- The identity functor of the graded lines is a pivotal functor from the pivotal structure of
a character `ψ₁` to that of a character `ψ₂` exactly when `ψ₁ = ψ₂`. -/
theorem id_isPivotal_linesPivotal_iff (ψ₁ ψ₂ : A →+ Additive kˣ) :
    @Functor.IsPivotal (Lines χ) _ _ (Lines χ) _ _ _ (linesPivotal ψ₁) _ (linesPivotal ψ₂)
      (𝟭 (Lines χ)) _ ↔ ψ₁ = ψ₂ := by
  constructor
  · intro h
    ext a
    have h1 := congrArg Lines.scalar (h (Lines.of χ a))
    simp only [Lines.scalar_comp, Lines.scalar_leftAdjointMate, scalar_mapLeftDualIso_id_hom,
      scalar_mapLeftDualIso_id_inv, mul_one] at h1
    exact h1
  · rintro rfl X
    apply Lines.hom_ext
    simp only [Lines.scalar_comp, Lines.scalar_leftAdjointMate, scalar_mapLeftDualIso_id_hom,
      scalar_mapLeftDualIso_id_inv, mul_one]
    rfl

/-- On the rational lines graded by the integers, the identity functor is pivotal from the
pivotal structure of the trivial character to itself. -/
theorem id_isPivotal_linesPivotal_zero :
    @Functor.IsPivotal (Lines (0 : ℤ →+ ℤ →+ Additive ℚˣ)) _ _
      (Lines (0 : ℤ →+ ℤ →+ Additive ℚˣ)) _ _ _ (linesPivotal 0) _ (linesPivotal 0)
      (𝟭 (Lines (0 : ℤ →+ ℤ →+ Additive ℚˣ))) _ :=
  (id_isPivotal_linesPivotal_iff 0 0).2 rfl

/-- On the rational lines graded by the integers, the identity functor is not pivotal from the
pivotal structure of the trivial character to that of the sign. -/
theorem not_id_isPivotal_linesPivotal_sign :
    ¬ @Functor.IsPivotal (Lines (0 : ℤ →+ ℤ →+ Additive ℚˣ)) _ _
      (Lines (0 : ℤ →+ ℤ →+ Additive ℚˣ)) _ _ _ (linesPivotal 0) _
      (linesPivotal (zmultiplesHom (Additive ℚˣ) (Additive.ofMul ratNegOne)))
      (𝟭 (Lines (0 : ℤ →+ ℤ →+ Additive ℚˣ))) _ := by
  rw [id_isPivotal_linesPivotal_iff]
  intro h
  have h1 := congrArg (fun ψ : ℤ →+ Additive ℚˣ => ((ψ 1).toMul : ℚ)) h
  norm_num [ratNegOne] at h1

attribute [local instance] PivotalAgreement.vecLeftRigid PivotalAgreement.vecPivotal
  ForgetRepPivotal.repPivotal ForgetRepPivotal.underlyingMonoidal

/-- The functor forgetting the action of the group of order two on a finite-dimensional
rational representation is pivotal for the canonical pivotal structures. -/
theorem underlying_isPivotal : ForgetRepPivotal.underlying.IsPivotal :=
  ForgetRepPivotal.underlying_isPivotal

/-- The same functor is not pivotal when the pivot of each representation is twisted by the
action of the generator. -/
theorem not_underlying_isPivotal_twistedPivotal :
    ¬ @Functor.IsPivotal ForgetRepPivotal.RepZ2 _ _ (FGModuleCat.{0} ℚ) _ _ _
      ForgetRepPivotal.twistedPivotal _ _ ForgetRepPivotal.underlying _ :=
  ForgetRepPivotal.underlying_not_isPivotal_twisted

/-- A braided monoidal functor between symmetric categories whose pivots are the braided
evaluations is pivotal. -/
theorem isPivotal_of_braided {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [BraidedCategory C] [LeftRigidCategory C] [PivotalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
    [LeftRigidCategory D] [PivotalCategory D] (F : C ⥤ D) [F.Braided]
    (hC : ∀ A : C, (ᘁA) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA)) (ᘁA) = (β_ (ᘁA) A).hom ≫ ε_ (ᘁA) A)
    (hD : ∀ B : D, (ᘁB) ◁ (pivot B).hom ≫ ε_ (ᘁ(ᘁB)) (ᘁB) = (β_ (ᘁB) B).hom ≫ ε_ (ᘁB) B) :
    F.IsPivotal :=
  ForgetRepPivotal.isPivotal_of_braided F hC hD

section RightDuals

open ComplementaryLemmas.PivotalFunctor SharedLemmasB

attribute [local instance] mopMapMonoidal PivotalOpposite.rightRigid PivotalOpposite.pivotal

/-- A monoidal functor is pivotal exactly when the functor that it gives between the monoidal
opposites is pivotal for right duals, `TensorCat.IsPivotalFunctor`. -/
theorem isPivotal_iff_isPivotalFunctor_mop {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [LeftRigidCategory C] [PivotalCategory C] {D : Type u₂} [Category.{v₂} D]
    [MonoidalCategory D] [LeftRigidCategory D] [PivotalCategory D] (F : C ⥤ D) [F.Monoidal] :
    F.IsPivotal ↔ TensorCat.IsPivotalFunctor (unmopFunctor C ⋙ F ⋙ mopFunctor D) :=
  (isPivotalFunctor_mopMap_iff F).symm

end RightDuals

end IsPivotal

section IsSpacialPivotal

variable {A : Type u} [AddCommGroup A] {k : Type w} [CommRing k] {χ : A →+ A →+ Additive kˣ}

/-- On the graded lines the scalars slide past every object. -/
theorem isSpacial_lines : IsSpacial (Lines χ) :=
  ⟨fun _ _ => Lines.hom_ext (by simp)⟩

/-- The pivotal structure of a character `ψ` on the graded lines is spacial pivotal exactly when
`ψ` has square `1`: the two loops of the identity of the line of degree `a` are `ψ a` and its
inverse. -/
theorem isSpacialPivotal_linesPivotal_iff (ψ : A →+ Additive kˣ) :
    @IsSpacialPivotal (Lines χ) _ _ _ (linesPivotal ψ) ↔ ψ + ψ = 0 := by
  constructor
  · intro h
    ext a
    have h1 := congrArg Lines.scalar (h.spherical (𝟙 (Lines.of χ a)))
    simp only [Lines.scalar_comp, Lines.scalar_whiskerLeft, Lines.scalar_whiskerRight,
      Lines.scalar_coevaluation, Lines.scalar_evaluation, Lines.scalar_id, one_mul, mul_one] at h1
    have h2 : ((ψ a).toMul : k) * ((ψ a).toMul : k) = 1 := by
      have h3 : ((ψ a).toMul : k) * (((ψ a).toMul)⁻¹ : kˣ) = 1 := Units.mul_inv _
      exact (congrArg (((ψ a).toMul : k) * ·) h1).trans h3
    exact h2
  · intro h
    have hψ (a : A) : (((ψ a).toMul)⁻¹ : kˣ) = (ψ a).toMul := by
      have h1 : (ψ a).toMul * (ψ a).toMul = 1 :=
        congrArg Additive.toMul (DFunLike.congr_fun h a)
      exact inv_eq_of_mul_eq_one_left h1
    refine @IsSpacialPivotal.mk _ _ _ _ (linesPivotal ψ) isSpacial_lines fun {X} f =>
      Lines.hom_ext ?_
    simp only [Lines.scalar_comp, Lines.scalar_whiskerLeft, Lines.scalar_whiskerRight,
      Lines.scalar_coevaluation, Lines.scalar_evaluation, one_mul, mul_one]
    change Lines.scalar f * ((ψ X.deg).toMul : k) = (((ψ X.deg).toMul)⁻¹ : kˣ) * Lines.scalar f
    rw [hψ, mul_comm]

/-- On the rational lines graded by the integers the pivotal structure of the sign is spacial
pivotal. -/
theorem isSpacialPivotal_linesPivotal_sign :
    @IsSpacialPivotal (Lines (0 : ℤ →+ ℤ →+ Additive ℚˣ)) _ _ _
      (linesPivotal (zmultiplesHom (Additive ℚˣ) (Additive.ofMul ratNegOne))) := by
  rw [isSpacialPivotal_linesPivotal_iff]
  refine AddMonoidHom.ext fun a => ?_
  have h : ratNegOne ^ a * ratNegOne ^ a = 1 := by
    rw [← mul_zpow]
    simp [ratNegOne]
  exact congrArg Additive.ofMul h

/-- On the rational lines graded by the integers the pivotal structure of the character
`a ↦ 2 ^ a` is not spacial pivotal: the two loops of the line of degree `1` are `2` and `1 / 2`. -/
theorem not_isSpacialPivotal_linesPivotal_two :
    ¬ @IsSpacialPivotal (Lines (0 : ℤ →+ ℤ →+ Additive ℚˣ)) _ _ _
      (linesPivotal (zmultiplesHom (Additive ℚˣ) (Additive.ofMul ratTwo))) := by
  rw [isSpacialPivotal_linesPivotal_iff]
  intro h
  have h1 := congrArg (fun ψ : ℤ →+ Additive ℚˣ => ((ψ 1).toMul : ℚ)) h
  norm_num [ratTwo] at h1

end IsSpacialPivotal

section WindingLabels

open AutonomousObjTerm

/-- A generating object carries the winding label `0`. -/
theorem windingLabels_of (x : ℕ) : (AutonomousObjTerm.of x).windingLabels = [(x, 0)] :=
  rfl

/-- The double right dual of a generating object carries the winding label `2`. -/
theorem windingLabels_rightDual_rightDual (x : ℕ) :
    (AutonomousObjTerm.rightDual (.rightDual (.of x))).windingLabels = [(x, 2)] := by
  simp [AutonomousObjTerm.windingLabels]

/-- The triple left dual of a generating object carries the winding label `-3`. -/
theorem windingLabels_leftDual_leftDual_leftDual (x : ℕ) :
    (AutonomousObjTerm.leftDual (.leftDual (.leftDual (.of x)))).windingLabels = [(x, -3)] := by
  simp [AutonomousObjTerm.windingLabels]

/-- The left dual of a tensor product lists the factors in the opposite order, each lowered
by `1`. -/
theorem windingLabels_leftDual_tensor (x y : ℕ) :
    (AutonomousObjTerm.leftDual (.tensor (.of x) (.of y))).windingLabels =
      [(y, -1), (x, -1)] := by
  simp [AutonomousObjTerm.windingLabels]

/-- The right dual of a tensor product lists the factors in the opposite order, each raised
by `1`. -/
theorem windingLabels_rightDual_tensor (x y : ℕ) :
    (AutonomousObjTerm.rightDual (.tensor (.of x) (.of y))).windingLabels =
      [(y, 1), (x, 1)] := by
  simp [AutonomousObjTerm.windingLabels]

/-- The unit object carries no label. -/
theorem windingLabels_unit : (AutonomousObjTerm.unit : AutonomousObjTerm ℕ).windingLabels = [] :=
  rfl

/-- The right dual of the left dual of a term carries the labels of the term. -/
theorem windingLabels_rightDual_leftDual {X : Type u} (t : AutonomousObjTerm X) :
    (AutonomousObjTerm.rightDual (.leftDual t)).windingLabels = t.windingLabels := by
  simp [AutonomousObjTerm.windingLabels, List.map_reverse, Function.comp_def]

/-- The left dual of the right dual of a term carries the labels of the term. -/
theorem windingLabels_leftDual_rightDual {X : Type u} (t : AutonomousObjTerm X) :
    (AutonomousObjTerm.leftDual (.rightDual t)).windingLabels = t.windingLabels := by
  simp [AutonomousObjTerm.windingLabels, List.map_reverse, Function.comp_def]

end WindingLabels

section WindingDiagrams

open AutonomousObjTerm AutonomousSignature

variable {S : AutonomousSignature.{u}}

/-- The right dual `x*` of an object variable `x` pairs with it by diagrams `1 ⟶ x* ⊗ x` and
`x ⊗ x* ⟶ 1`, and the left dual `*x` by diagrams `1 ⟶ x ⊗ *x` and `*x ⊗ x ⟶ 1`. -/
theorem nonempty_windingDiagram (x : S.Obj) :
    Nonempty (S.WindingDiagram .unit (.tensor (.rightDual (.of x)) (.of x))) ∧
      Nonempty (S.WindingDiagram (.tensor (.of x) (.rightDual (.of x))) .unit) ∧
      Nonempty (S.WindingDiagram .unit (.tensor (.of x) (.leftDual (.of x)))) ∧
      Nonempty (S.WindingDiagram (.tensor (.leftDual (.of x)) (.of x)) .unit) :=
  ⟨⟨.cons .nil ⟨[], .cap x 0, [], rfl, rfl⟩⟩, ⟨.cons .nil ⟨[], .cup x 0, [], rfl, rfl⟩⟩,
    ⟨.cons .nil ⟨[], .cap x (-1), [], rfl, rfl⟩⟩, ⟨.cons .nil ⟨[], .cup x (-1), [], rfl, rfl⟩⟩⟩

/-- The iterated adjoints of the doubling of the integers: `m ↦ 2 m + k` at `2 k` and
`m ↦ ⌊(m - k) / 2⌋` at `2 k + 1`. -/
def doubling (n m : ℤ) : ℤ := if n % 2 = 0 then 2 * m + n / 2 else (m - n / 2) / 2

/-- The composite of the adjoints of the labels of a word. -/
def doublings (l : List (S.Obj × ℤ)) (m : ℤ) : ℤ := l.foldr (fun w => doubling w.2) m

theorem doublings_mono (l : List (S.Obj × ℤ)) : Monotone (doublings l) := by
  induction l with
  | nil => exact monotone_id
  | cons w l ih =>
    intro a b h
    have := ih h
    simp only [doublings, List.foldr_cons, doubling] at this ⊢
    split_ifs <;> omega

/-- Without boxes there is no diagram from `1` to `x ⊗ x*`. -/
theorem isEmpty_windingDiagram [IsEmpty S.Hom] (x : S.Obj) :
    IsEmpty (S.WindingDiagram .unit (.tensor (.of x) (.rightDual (.of x)))) := by
  have key : ∀ {a b : S.LabelledBoundary windingLabels} (_ : Quiver.Path a b) (m : ℤ),
      doublings a.word m ≤ doublings b.word m := by
    intro a b p m
    induction p with
    | nil => rfl
    | cons _ e ih =>
      refine ih.trans ?_
      obtain ⟨l, g, r, h₁, h₂⟩ := e
      rw [h₁, h₂]
      simp only [doublings, List.foldr_append]
      refine doublings_mono l ?_
      generalize List.foldr (fun w => doubling w.2) m r = m
      cases g with
      | box f => exact isEmptyElim f
      | cap y n => simp only [Generator.dom, Generator.cod, List.foldr, doubling]; grind
      | cup y n => simp only [Generator.dom, Generator.cod, List.foldr, doubling]; grind
  refine ⟨fun p => ?_⟩
  have := key p 1
  revert this
  simp [windingLabels, doublings, doubling]

end WindingDiagrams

/-! ### Strict duals -/

/-- In a category with strict duals the dual of the dual of an object is the object itself. -/
theorem strictDuals_dual_dual {C : Type} [Category.{0} C] [MonoidalCategory C] (S : StrictDuals C)
    (X : C) : (S.dual.obj (S.dual.obj X).unop).unop = X :=
  Functor.congr_obj S.dual_dual X

/-- A group, as a category with identities only, has strict duals: the inverses. -/
theorem exists_strictDuals_discrete (M : Type) [Group M] :
    ∃ S : StrictDuals (Discrete M), ∀ x : M, S.dual.obj ⟨x⟩ = Opposite.op ⟨x⁻¹⟩ := by
  refine ⟨⟨fun X Y Z => Discrete.ext (mul_assoc X.as Y.as Z.as), fun X Y Z => Subsingleton.elim _ _,
    fun X => Discrete.ext (one_mul X.as), fun X => Subsingleton.elim _ _,
    fun X => Discrete.ext (mul_one X.as), fun X => Subsingleton.elim _ _,
    Discrete.functor fun x => Opposite.op ⟨x⁻¹⟩, ?_, ?_, ?_⟩, fun x => rfl⟩
  · refine CategoryTheory.Functor.ext (fun X => Discrete.ext (inv_inv X.as)) fun X Y f => ?_
    exact Subsingleton.elim _ _
  · exact congrArg Opposite.op (Discrete.ext inv_one)
  · refine CategoryTheory.Functor.ext (fun X => congrArg Opposite.op
      (Discrete.ext (mul_inv_rev X.1.as X.2.as))) fun X Y f => ?_
    exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

end CategoryTheory.PivotalSanity
