import Canon.CategoryTheory.Monoidal.Rigid.Structure
import Canon.Lemmas.TensorCat.PointedSymmetric
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Tests for rigid structures on monoidal categories

* Without a symmetry, a rigid structure is the same as a choice of right duals in Mathlib's
  sense: its units and counits are exact pairings, and a right rigid category carries one.
  Finite-dimensional vector spaces with their linear duals are an example.
* With a symmetry: finite-dimensional vector spaces with the flip, each space being its own
  dual through a pairing with an orthonormal basis; the discrete monoidal category of a
  commutative group, with inverses as duals; and the category of `ℤ/2`-graded lines with the
  plain flip. The category
  of super lines, with the Koszul sign as its symmetry, carries no rigid structure, although
  every object has a dual: the morphism from the odd line to its double dual is `-1`.
* A discrete monoidal category of a monoid with a non-invertible element carries none.
* Duals are unique up to isomorphism, and in a preadditive monoidal category the unit and the
  counit of a non-zero object do not vanish.
-/

namespace CategoryTheory.MonoidalCategory.RigidStructure

universe v u

open MonoidalCategory

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Comparison with Mathlib's exact pairings and right rigid categories -/

/-- The unit and the counit of `x` form an exact pairing of `x` with its dual, in Mathlib's
sense. -/
@[instance_reducible]
def exactPairing {σ : Option (SymmetricCategory C)} (S : RigidStructure C σ) (x : C) :
    ExactPairing x (S.dual x) where
  coevaluation' := S.unit x
  evaluation' := S.counit x
  coevaluation_evaluation' := by
    have h := S.triangle_right x
    rw [Iso.inv_comp_eq] at h
    rw [← cancel_mono (λ_ (S.dual x)).hom]
    simpa using h
  evaluation_coevaluation' := by
    have h := S.triangle_left x
    rw [Iso.inv_comp_eq] at h
    rw [← cancel_mono (ρ_ x).hom]
    simpa using h

/-- Chosen right duals in Mathlib's sense make a rigid structure on the bare monoidal
category. -/
def ofRightRigid [RightRigidCategory C] : RigidStructure C none where
  dual x := xᘁ
  unit x := η_ x xᘁ
  counit x := ε_ x xᘁ
  triangle_left x := by
    rw [ExactPairing.evaluation_coevaluation_assoc]
    simp
  triangle_right x := by
    rw [ExactPairing.coevaluation_evaluation_assoc]
    simp
  dual_dual _ hs := nomatch hs
  toDualDual_eq _ hs := nomatch hs

/-- A rigid structure on a symmetric monoidal category is one on the underlying monoidal
category. -/
def forget {σ : Option (SymmetricCategory C)} (S : RigidStructure C σ) : RigidStructure C none where
  dual := S.dual
  unit := S.unit
  counit := S.counit
  triangle_left := S.triangle_left
  triangle_right := S.triangle_right
  dual_dual _ hs := nomatch hs
  toDualDual_eq _ hs := nomatch hs

/-- A rigid structure makes the category right rigid in Mathlib's sense. -/
@[instance_reducible]
def rightRigid {σ : Option (SymmetricCategory C)} (S : RigidStructure C σ) :
    RightRigidCategory C where
  rightDual x := { rightDual := S.dual x, exact := S.exactPairing x }

/-- Without a symmetry, a monoidal category has a rigid structure exactly when it can be made
right rigid in Mathlib's sense. -/
theorem nonempty_none_iff :
    Nonempty (RigidStructure C none) ↔ Nonempty (RightRigidCategory C) :=
  ⟨fun ⟨S⟩ => ⟨S.rightRigid⟩, fun ⟨_⟩ => ⟨ofRightRigid⟩⟩

/-- The structure of a right rigid category has Mathlib's right duals as its duals. -/
theorem ofRightRigid_dual [RightRigidCategory C] (x : C) :
    (ofRightRigid : RigidStructure C none).dual x = xᘁ :=
  rfl

/-- The structure of a right rigid category has Mathlib's coevaluations as its units. -/
theorem ofRightRigid_unit [RightRigidCategory C] (x : C) :
    (ofRightRigid : RigidStructure C none).unit x = η_ x xᘁ :=
  rfl

/-- The structure of a right rigid category has Mathlib's evaluations as its counits. -/
theorem ofRightRigid_counit [RightRigidCategory C] (x : C) :
    (ofRightRigid : RigidStructure C none).counit x = ε_ x xᘁ :=
  rfl

/-! ### First properties -/

/-- Duals are unique up to isomorphism: two rigid structures give isomorphic duals. -/
theorem nonempty_dual_iso {σ τ : Option (SymmetricCategory C)} (S : RigidStructure C σ)
    (T : RigidStructure C τ) (x : C) : Nonempty (S.dual x ≅ T.dual x) :=
  ⟨@rightDualIso C _ _ x (S.dual x) (T.dual x) (S.exactPairing x) (T.exactPairing x)⟩

/-- In a preadditive monoidal category the unit of an object with non-zero identity is not
zero. -/
theorem unit_ne_zero [Preadditive C] [MonoidalPreadditive C]
    {σ : Option (SymmetricCategory C)} (S : RigidStructure C σ) (x : C) (hx : 𝟙 x ≠ 0) :
    S.unit x ≠ 0 := by
  intro h
  apply hx
  rw [← S.triangle_left x, h]
  simp

/-- In a preadditive monoidal category the counit of an object with non-zero identity is not
zero. -/
theorem counit_ne_zero [Preadditive C] [MonoidalPreadditive C]
    {σ : Option (SymmetricCategory C)} (S : RigidStructure C σ) (x : C) (hx : 𝟙 x ≠ 0) :
    S.counit x ≠ 0 := by
  intro h
  apply hx
  rw [← S.triangle_left x, h]
  simp

/-! ### Self-dual objects in a symmetric monoidal category -/

/-- In a symmetric monoidal category, exact pairings of every object with itself whose units are
fixed by the symmetry make a rigid structure in which every object is its own dual. -/
def ofSelfDual [S : SymmetricCategory C] (p : ∀ x : C, ExactPairing x x)
    (hp : ∀ x : C, (p x).coevaluation' ≫ (β_ x x).hom = (p x).coevaluation') :
    RigidStructure C (some S) where
  dual x := x
  unit x := (p x).coevaluation'
  counit x := (p x).evaluation'
  triangle_left x := by
    have h := (p x).evaluation_coevaluation'
    rw [reassoc_of% h]
    simp
  triangle_right x := by
    have h := (p x).coevaluation_evaluation'
    rw [reassoc_of% h]
    simp
  dual_dual _ _ _ := rfl
  toDualDual_eq s hs x := by
    cases hs
    have h := (p x).evaluation_coevaluation'
    have hex := BraidedCategory.hexagon_forward x x x
    have hsq : x ◁ (β_ x x).hom ≫ x ◁ (β_ x x).hom = 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, SymmetricCategory.symmetry,
        MonoidalCategory.whiskerLeft_id]
    have E1 : (β_ x x).hom ▷ x = (α_ x x x).hom ≫ (β_ x (x ⊗ x)).hom ≫ (α_ x x x).hom ≫
        x ◁ (β_ x x).hom ≫ (α_ x x x).inv := by
      rw [reassoc_of% hex, reassoc_of% hsq, Iso.hom_inv_id, Category.comp_id]
    show (ρ_ x).inv ≫ x ◁ (p x).coevaluation' ≫ (α_ x x x).inv ≫ (β_ x x).hom ▷ x ≫
      (p x).evaluation' ▷ x ≫ (λ_ x).hom = 𝟙 x
    rw [E1]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← hp x, comp_whiskerRight, Category.assoc, ← reassoc_of% hex, Iso.hom_inv_id_assoc,
      ← BraidedCategory.braiding_naturality_right_assoc, braiding_leftUnitor, reassoc_of% h]
    simp

end General

/-! ### Finite-dimensional vector spaces -/

section Vect

variable (K : Type u) [Field K]

/-- Finite-dimensional vector spaces, as a bare monoidal category, with their linear duals. -/
noncomputable def fgModuleCat : RigidStructure (FGModuleCat.{u} K) none :=
  ofRightRigid

/-- The dual of a finite-dimensional vector space `V` is the space of linear forms on `V`. -/
theorem fgModuleCat_dual (V : FGModuleCat.{u} K) :
    (fgModuleCat K).dual V = FGModuleCat.of K (Module.Dual K V) :=
  rfl

/-- The counit of a finite-dimensional vector space evaluates a linear form on a vector. -/
theorem fgModuleCat_counit_apply (V : FGModuleCat.{u} K) (f : Module.Dual K V) (x : V) :
    ((fgModuleCat K).counit V).hom.hom (f ⊗ₜ x) = f x :=
  rfl

/-- The isomorphism of a finite-dimensional vector space with its dual that sends the vectors of
a chosen basis to the forms of the dual basis. -/
noncomputable def selfDualIso (V : FGModuleCat.{u} K) : V ≅ FGModuleCat.FGModuleCatDual K V :=
  letI := Classical.decEq (Module.Basis.ofVectorSpaceIndex K V)
  (Module.Basis.ofVectorSpace K V).toDualEquiv.toFGModuleCatIso

/-- The pairing of a finite-dimensional vector space with itself for which a chosen basis is
orthonormal. -/
@[instance_reducible]
noncomputable def selfPairing (V : FGModuleCat.{u} K) : ExactPairing V V :=
  exactPairingCongrRight (selfDualIso K V)

/-- The unit of the self-pairing sends `1` to the sum of the `b ⊗ b` over the vectors `b` of the
chosen basis. -/
theorem selfPairing_coevaluation_apply_one (V : FGModuleCat.{u} K) :
    (selfPairing K V).coevaluation'.hom.hom 1 =
      ∑ i, (Module.Basis.ofVectorSpace K V) i ⊗ₜ[K] (Module.Basis.ofVectorSpace K V) i := by
  show (FGModuleCat.FGModuleCatCoevaluation K V ≫ V ◁ (selfDualIso K V).inv).hom.hom 1 = _
  rw [FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  erw [FGModuleCat.FGModuleCatCoevaluation_apply_one, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
  congr 1
  let _ := Classical.decEq (Module.Basis.ofVectorSpaceIndex K V)
  exact (Module.Basis.ofVectorSpace K V).toDualEquiv.symm_apply_eq.mpr
    ((Module.Basis.ofVectorSpace K V).coe_toDual_self i).symm

/-- The unit of the self-pairing is fixed by the flip of the two tensor factors. -/
theorem selfPairing_symm (V : FGModuleCat.{u} K) :
    (selfPairing K V).coevaluation' ≫ (β_ V V).hom = (selfPairing K V).coevaluation' := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext_ring
  rw [FGModuleCat.hom_hom_comp, LinearMap.comp_apply, selfPairing_coevaluation_apply_one, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ModuleCat.MonoidalCategory.braiding_hom_apply _ _

/-- Finite-dimensional vector spaces with the flip as symmetry are rigid in the strict sense:
every space is its own dual, through the pairing that makes a chosen basis orthonormal. -/
noncomputable def fgModuleCatSymmetric :
    RigidStructure (FGModuleCat.{u} K) (some inferInstance) :=
  ofSelfDual (selfPairing K) (selfPairing_symm K)

/-- In this structure every space is its own dual. -/
theorem fgModuleCatSymmetric_dual (V : FGModuleCat.{u} K) :
    (fgModuleCatSymmetric K).dual V = V :=
  rfl

/-- In this structure the unit of `V` sends `1` to the sum of the `b ⊗ b` over the vectors `b` of
the chosen basis of `V`. -/
theorem fgModuleCatSymmetric_unit_apply_one (V : FGModuleCat.{u} K) :
    ((fgModuleCatSymmetric K).unit V).hom.hom 1 =
      ∑ i, (Module.Basis.ofVectorSpace K V) i ⊗ₜ[K] (Module.Basis.ofVectorSpace K V) i :=
  selfPairing_coevaluation_apply_one K V

end Vect

/-! ### Discrete monoidal categories -/

section Discrete

/-- The discrete monoidal category of a commutative monoid is symmetric. -/
@[instance_reducible]
def discreteSymmetric (M : Type u) [CommMonoid M] : SymmetricCategory (Discrete M) where
  braiding x y := Discrete.eqToIso (mul_comm x.as y.as)
  braiding_naturality_right _ _ _ _ := Subsingleton.elim _ _
  braiding_naturality_left _ _ := Subsingleton.elim _ _
  hexagon_forward _ _ _ := Subsingleton.elim _ _
  hexagon_reverse _ _ _ := Subsingleton.elim _ _
  symmetry _ _ := Subsingleton.elim _ _

/-- The discrete symmetric monoidal category of a commutative group is rigid: the dual of an
element is its inverse. -/
def discreteGroup (G : Type u) [CommGroup G] :
    RigidStructure (Discrete G) (some (discreteSymmetric G)) where
  dual x := ⟨x.as⁻¹⟩
  unit x := Discrete.eqToHom (mul_inv_cancel x.as).symm
  counit x := Discrete.eqToHom (inv_mul_cancel x.as)
  triangle_left _ := Subsingleton.elim _ _
  triangle_right _ := Subsingleton.elim _ _
  dual_dual _ _ x := by
    cases x
    simp
  toDualDual_eq _ _ _ := Subsingleton.elim _ _

/-- In the discrete category of a commutative group the dual of an element is its inverse. -/
theorem discreteGroup_dual_as (G : Type u) [CommGroup G] (x : Discrete G) :
    ((discreteGroup G).dual x).as = x.as⁻¹ :=
  rfl

/-- A rigid structure on the discrete monoidal category of a monoid makes every element
invertible. -/
theorem isUnit_of_discrete {M : Type u} [Monoid M] {σ : Option (SymmetricCategory (Discrete M))}
    (S : RigidStructure (Discrete M) σ) (m : M) : IsUnit m := by
  have h1 : (1 : M) = m * (S.dual ⟨m⟩).as := Discrete.eq_of_hom (S.unit ⟨m⟩)
  have h2 : (S.dual ⟨m⟩).as * m = 1 := Discrete.eq_of_hom (S.counit ⟨m⟩)
  exact ⟨⟨m, (S.dual ⟨m⟩).as, h1.symm, h2⟩, rfl⟩

/-- The discrete monoidal category of the natural numbers under addition, written
multiplicatively, is not rigid: `1` has no dual, since no natural number `d` has `1 + d = 0`. -/
theorem not_nonempty_discrete_nat :
    ¬ Nonempty (RigidStructure (Discrete (Multiplicative ℕ)) none) := by
  rintro ⟨S⟩
  obtain ⟨d, hd⟩ := (isUnit_of_discrete S (Multiplicative.ofAdd 1)).exists_right_inv
  have h := congrArg Multiplicative.toAdd hd
  simp only [toAdd_mul, toAdd_ofAdd, toAdd_one] at h
  omega

/-- Nor is it rigid as a symmetric monoidal category. -/
theorem not_nonempty_discrete_nat_symmetric :
    ¬ Nonempty (RigidStructure (Discrete (Multiplicative ℕ))
      (some (discreteSymmetric (Multiplicative ℕ)))) := by
  rintro ⟨S⟩
  obtain ⟨d, hd⟩ := (isUnit_of_discrete S (Multiplicative.ofAdd 1)).exists_right_inv
  have h := congrArg Multiplicative.toAdd hd
  simp only [toAdd_mul, toAdd_ofAdd, toAdd_one] at h
  omega

end Discrete

/-! ### Graded lines and super lines -/

section Pointed

open TensorCat TensorCat.Pointed

/-- The category of `ℤ/2`-graded lines with the plain flip as symmetry is rigid: the dual of a
line is the line of the opposite degree, with units and counits of scalar `1`. -/
def gradedLines :
    RigidStructure (Pointed trivialTwo) (some (symmetricOfSymm trivialTwo_symm)) where
  dual x := ⟨-x.deg⟩
  unit x := ofScalar 1 (add_neg_cancel x.deg).symm
  counit x := ofScalar 1 (neg_add_cancel x.deg)
  triangle_left _ := hom_ext (by simp)
  triangle_right _ := hom_ext (by simp)
  dual_dual _ _ x := by
    cases x
    simp
  toDualDual_eq s hs x := by
    cases hs
    apply hom_ext
    simp only [scalar_comp, scalar_rightUnitor_inv, scalar_whiskerLeft, scalar_associator_inv,
      scalar_whiskerRight, scalar_leftUnitor_hom, scalar_eqToHom, scalar_ofScalar, one_mul,
      mul_one]
    rfl

/-- The category of super lines is right rigid, so as a bare monoidal category it has a rigid
structure. -/
theorem nonempty_superLines_none : Nonempty (RigidStructure (Pointed signTwo) none) :=
  ⟨ofRightRigid⟩

/-- The category of super lines, with the Koszul sign rule as its symmetry, has no rigid
structure: the odd line is the only candidate for its own dual, and then the morphism to the
double dual induced by the symmetry is `-1`, not the identity. -/
theorem not_nonempty_superLines :
    ¬ Nonempty (RigidStructure (Pointed signTwo) (some (symmetricOfSymm signTwo_symm))) := by
  rintro ⟨S⟩
  set x : Pointed signTwo := ⟨1⟩ with hx
  have h1 := congrArg scalar (S.triangle_left x)
  simp only [scalar_comp, scalar_leftUnitor_inv, scalar_whiskerRight, scalar_associator_hom,
    scalar_whiskerLeft, scalar_rightUnitor_hom, scalar_id, one_mul, mul_one] at h1
  have hu : scalar (S.unit x) ≠ 0 := fun h => by simp [h] at h1
  have hd : (S.dual x).deg = 1 := by
    by_contra hne
    apply hu
    apply scalar_eq_zero
    show (0 : ZMod 2) ≠ 1 + (S.dual x).deg
    generalize (S.dual x).deg = d at hne
    revert d
    decide
  have hdx : S.dual x = x := by
    cases h : S.dual x
    rw [h] at hd
    simp only at hd
    rw [hd]
  have hunit : ∀ y : Pointed signTwo, y = x → scalar (S.unit y) = scalar (S.unit x) := by
    rintro y rfl
    rfl
  have h2 := congrArg scalar (S.toDualDual_eq _ rfl x)
  simp only [scalar_comp, scalar_rightUnitor_inv, scalar_whiskerLeft, scalar_associator_inv,
    scalar_whiskerRight, scalar_leftUnitor_hom, scalar_eqToHom, one_mul, mul_one] at h2
  rw [hunit _ hdx] at h2
  have h3 : scalar ((symmetricOfSymm signTwo_symm).braiding x (S.dual x)).hom = -1 := by
    show ((signTwo.toFun x.deg (S.dual x).deg : ℚˣ) : ℚ) = -1
    rw [hd]
    exact signTwo_one_one
  rw [h3] at h2
  linarith

end Pointed

end CategoryTheory.MonoidalCategory.RigidStructure
