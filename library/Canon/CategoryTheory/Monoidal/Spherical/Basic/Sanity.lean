import Canon.CategoryTheory.Monoidal.Spherical.Basic
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.PivotUnit
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RingTheory.Polynomial.Basic
import Canon.Models.KMatVec
import Canon.TensorCat.Pivotal
import Canon.CategoryTheory.Monoidal.Graphical.Pivotal.Widening.BridgePivotalComparison
import Canon.Lemmas.CategoryTheory.SphericalTrace
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Lemmas.Hopf.SweedlerRep

noncomputable section

namespace CategoryTheory.SphericalSanity

open MonoidalCategory PivotalCategory

/-- The objects of `Tw k G χ`. -/
structure Tw (k : Type) [Field k] (G : Type) [Group G] (χ : G →* kˣ) : Type where
  /-- The degree. -/ as : G

variable {k : Type} [Field k] {G : Type} [Group G] {χ : G →* kˣ}

/-- The scalars allowed from degree `g` to degree `h`. -/
def diag (k : Type) [Field k] {G : Type} (g h : G) : Submodule k k where
  carrier := {x | g ≠ h → x = 0}
  add_mem' {a b} ha hb hne := by rw [ha hne, hb hne, add_zero]
  zero_mem' _ := rfl
  smul_mem' c x hx hne := by rw [hx hne, smul_zero]

/-- The category structure. -/
instance : Category (Tw k G χ) where
  Hom X Y := ↥(diag k X.as Y.as)
  id _ := ⟨1, fun h => (h rfl).elim⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hXY : X.as = Y.as
    · rw [g.2 (fun hYZ => h (hXY.trans hYZ)), mul_zero]
    · rw [f.2 hXY, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

/-- The scalar of a morphism. -/
def v {X Y : Tw k G χ} (f : X ⟶ Y) : k := f.1

lemma hom_ext {X Y : Tw k G χ} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

lemma v_eq_zero {X Y : Tw k G χ} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 := f.2 h

/-- The morphism with scalar `x` between objects of equal degree. -/
def ofEq {A B : Tw k G χ} (h : A.as = B.as) (x : k) : A ⟶ B := ⟨x, fun h' => (h' h).elim⟩

/-- The isomorphism with scalar `u` between objects of equal degree. -/
def isoOfEq {A B : Tw k G χ} (h : A.as = B.as) (u : kˣ) : A ≅ B where
  hom := ofEq h u
  inv := ofEq h.symm ↑u⁻¹
  hom_inv_id := Subtype.ext (u.mul_inv)
  inv_hom_id := Subtype.ext (u.inv_mul)

@[simp] lemma v_comp {X Y Z : Tw k G χ} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl
@[simp] lemma v_id (X : Tw k G χ) : v (𝟙 X) = 1 := rfl
@[simp] lemma v_ofEq {A B : Tw k G χ} (h : A.as = B.as) (x : k) : v (ofEq h x) = x := rfl
@[simp] lemma v_isoOfEq_hom {A B : Tw k G χ} (h : A.as = B.as) (u : kˣ) :
    v (isoOfEq h u).hom = u := rfl
@[simp] lemma v_isoOfEq_inv {A B : Tw k G χ} (h : A.as = B.as) (u : kˣ) :
    v (isoOfEq h u).inv = ↑u⁻¹ := rfl
@[simp] lemma v_eqToHom {X Y : Tw k G χ} (h : X = Y) : v (eqToHom h) = 1 := by subst h; rfl

/-- The monoidal structure `g ⊗ h = g h` with identity coherence maps. -/
instance twMonoidalStruct : MonoidalCategoryStruct (Tw k G χ) where
  tensorObj X Y := ⟨X.as * Y.as⟩
  whiskerLeft X _ _ f := ⟨f.1, fun h => f.2 fun e => h (congrArg (X.as * ·) e)⟩
  whiskerRight f Y := ⟨f.1, fun h => f.2 fun e => h (congrArg (· * Y.as) e)⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.1 * g.1, fun h => by
    by_cases e : X₁.as = Y₁.as
    · rw [g.2 (fun e' => h (congrArg₂ (· * ·) e e')), mul_zero]
    · rw [f.2 e, zero_mul]⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := isoOfEq (mul_assoc X.as Y.as Z.as) 1
  leftUnitor X := isoOfEq (one_mul X.as) 1
  rightUnitor X := isoOfEq (mul_one X.as) 1

@[simp] lemma tensor_as (X Y : Tw k G χ) : (X ⊗ Y).as = X.as * Y.as := rfl
@[simp] lemma unit_as : (𝟙_ (Tw k G χ)).as = 1 := rfl
@[simp] lemma v_whiskerLeft (X : Tw k G χ) {Y Z : Tw k G χ} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] lemma v_whiskerRight {X Y : Tw k G χ} (f : X ⟶ Y) (Z : Tw k G χ) : v (f ▷ Z) = v f := rfl
@[simp] lemma v_tensorHom {X₁ Y₁ X₂ Y₂ : Tw k G χ} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] lemma v_associator_hom (X Y Z : Tw k G χ) : v (α_ X Y Z).hom = 1 := rfl
@[simp] lemma v_associator_inv (X Y Z : Tw k G χ) : v (α_ X Y Z).inv = 1 := by simp [v]; rfl
@[simp] lemma v_leftUnitor_hom (X : Tw k G χ) : v (λ_ X).hom = 1 := rfl
@[simp] lemma v_leftUnitor_inv (X : Tw k G χ) : v (λ_ X).inv = 1 := by simp [v]; rfl
@[simp] lemma v_rightUnitor_hom (X : Tw k G χ) : v (ρ_ X).hom = 1 := rfl
@[simp] lemma v_rightUnitor_inv (X : Tw k G χ) : v (ρ_ X).inv = 1 := by simp [v]; rfl

/-- The monoidal category `Tw k G χ`. -/
instance : MonoidalCategory (Tw k G χ) where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp; ring)
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp; ring)
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- `ᘁg = g⁻¹`, with unit and counit `1`. -/
instance : LeftRigidCategory (Tw k G χ) where
  leftDual X :=
    { leftDual := ⟨X.as⁻¹⟩
      exact :=
        { coevaluation' := ofEq (by exact (inv_mul_cancel X.as).symm) 1
          evaluation' := ofEq (by exact mul_inv_cancel X.as) 1
          coevaluation_evaluation' := hom_ext (by simp)
          evaluation_coevaluation' := hom_ext (by simp) } }

@[simp] lemma leftDual_as (X : Tw k G χ) : (ᘁX).as = X.as⁻¹ := rfl
@[simp] lemma v_coevaluation (X : Tw k G χ) : v (η_ (ᘁX) X) = 1 := rfl
@[simp] lemma v_evaluation (X : Tw k G χ) : v (ε_ (ᘁX) X) = 1 := rfl
@[simp] lemma v_coevaluation' (X : Tw k G χ) :
    v (@ExactPairing.coevaluation' _ _ _ (ᘁX) X _) = 1 := rfl
@[simp] lemma v_evaluation' (X : Tw k G χ) : v (@ExactPairing.evaluation' _ _ _ (ᘁX) X _) = 1 :=
  rfl

/-- The pivotal structure `i_g = χ(g)`. -/
instance : PivotalCategory (Tw k G χ) where
  pivot X := isoOfEq (by exact (inv_inv X.as).symm) (χ X.as)
  pivot_naturality {X Y} f := by
    apply hom_ext
    simp only [leftAdjointMate, v_comp, v_isoOfEq_hom, v_whiskerLeft, v_whiskerRight,
      v_leftUnitor_inv, v_rightUnitor_hom, v_associator_hom, v_coevaluation, v_evaluation]
    by_cases h : X.as = Y.as
    · rw [h]; ring
    · rw [v_eq_zero f h]; ring
  pivot_tensor X Y := by
    apply hom_ext
    simp [leftAdjointMate, leftDualTensorIso, leftDualIso, ExactPairing.tensor_coevaluation,
      ExactPairing.tensor_evaluation, monoidalComp]

@[simp] lemma v_pivot_hom (X : Tw k G χ) : v (pivot X).hom = χ X.as := rfl
@[simp] lemma v_pivot_inv (X : Tw k G χ) : v (pivot X).inv = ↑(χ X.as)⁻¹ := rfl

/-- Hom spaces are `k`-modules, composition is bilinear. -/
instance : Preadditive (Tw k G χ) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(diag k X.as Y.as))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

/-- `R`-linear structure for any `k`-algebra `R`. -/
instance (R : Type) [CommSemiring R] [Algebra R k] : Linear R (Tw k G χ) where
  homModule X Y := inferInstanceAs (Module R ↥(diag k X.as Y.as))
  smul_comp _ _ _ r f g := Subtype.ext (smul_mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (mul_smul_comm r f.1 g.1)

instance : MonoidalPreadditive (Tw k G χ) :=
  { whiskerLeft_zero := rfl
    zero_whiskerRight := rfl
    whiskerLeft_add := fun _ _ => rfl
    add_whiskerRight := fun _ _ => rfl }

instance (R : Type) [CommSemiring R] [Algebra R k] : MonoidalLinear R (Tw k G χ) :=
  { whiskerLeft_smul := fun _ _ _ _ _ => rfl
    smul_whiskerRight := fun _ _ _ _ _ => rfl }

@[simp] lemma v_smul (R : Type) [CommSemiring R] [Algebra R k] {X Y : Tw k G χ} (r : R)
    (f : X ⟶ Y) : v (r • f) = r • v f := rfl
@[simp] lemma v_zero {X Y : Tw k G χ} : v (0 : X ⟶ Y) = 0 := rfl

lemma v_leftTrace {X : Tw k G χ} (f : X ⟶ X) : v (leftTrace f) = v f * χ X.as := by
  simp [leftTrace]

lemma v_rightTrace {X : Tw k G χ} (f : X ⟶ X) : v (rightTrace f) = ↑(χ X.as)⁻¹ * v f := by
  simp [rightTrace]

/-- A twist with `χ² = 1` is spherical. -/
theorem isSpherical_tw (hχ : ∀ g, χ g * χ g = 1) : PivotalCategory.IsSpherical (Tw k G χ) :=
  { leftTrace_eq_rightTrace := fun {X} f => by
      apply hom_ext
      rw [v_leftTrace, v_rightTrace, inv_eq_of_mul_eq_one_right (hχ X.as), mul_comm] }

/-- The identity twist on `ℚˣ`. -/
abbrev Q2 := Tw ℚ ℚˣ (MonoidHom.id ℚˣ)

/-- The object of degree `2`. -/
def two : Q2 := ⟨Units.mk0 2 two_ne_zero⟩

/-- In `Q2` the loop through `1_2` closed on the left is `2`, on the right `1/2`. -/
theorem leftTrace_rightTrace_two :
    leftTrace (𝟙 two) = (2 : ℚ) • 𝟙 (𝟙_ Q2) ∧ rightTrace (𝟙 two) = (1 / 2 : ℚ) • 𝟙 (𝟙_ Q2) := by
  constructor <;> apply hom_ext <;> simp [v_leftTrace, v_rightTrace, two]

/-- Agreement: in a spacial pivotal category (Selinger's spherical axiom (4.6)) the left and
right traces of every endomorphism agree. -/
theorem leftTrace_eq_rightTrace_of_isSpacialPivotal {C : Type*} [Category C] [MonoidalCategory C]
    [LeftRigidCategory C] [PivotalCategory C] [IsSpacialPivotal C] {A : C} (f : A ⟶ A) :
    leftTrace f = rightTrace f :=
  IsSpacialPivotal.spherical f

/-- `dim 𝟙 = 1`, on both sides, for every twist. -/
theorem leftDim_rightDim_unit :
    leftDim (𝟙_ (Tw k G χ)) = 𝟙 _ ∧ rightDim (𝟙_ (Tw k G χ)) = 𝟙 _ := by
  constructor <;> apply hom_ext <;> simp [leftDim, rightDim, v_leftTrace, v_rightTrace]

/-- In `Q2`, `dim_L(2) = 2` and `dim_R(2) = 1/2`. -/
theorem leftDim_rightDim_two :
    leftDim two = (2 : ℚ) • 𝟙 (𝟙_ Q2) ∧ rightDim two = (1 / 2 : ℚ) • 𝟙 (𝟙_ Q2) :=
  leftTrace_rightTrace_two

/-- Characterisation: `dim_L(ᘁa) = dim_R(a)`, for every twist. -/
theorem leftDim_leftDual_tw (X : Tw k G χ) : leftDim (ᘁX) = rightDim X := by
  apply hom_ext; simp [leftDim, rightDim, v_leftTrace, v_rightTrace]

/-- `dim_L(a) = χ(a)`. -/
theorem leftDim_tw (X : Tw k G χ) : leftDim X = (χ X.as : k) • 𝟙 (𝟙_ _) := by
  apply hom_ext; simp [leftDim, v_leftTrace]

/-- `dim_q(â) = dim_q(a)` for a twist with `χ² = 1` (e.g. the sign, `dim = ±1`). -/
theorem leftDim_leftDual_tw_of_sq (hχ : ∀ g, χ g * χ g = 1) (X : Tw k G χ) :
    leftDim (ᘁX) = leftDim X := by
  rw [leftDim_tw, leftDim_tw, leftDual_as, map_inv, inv_eq_of_mul_eq_one_right (hχ X.as)]

/-- Non-instance: `Q2` is not spherical, although `tr_L = tr_R` on the unit. -/
theorem not_isSpherical_q2 : ¬ PivotalCategory.IsSpherical Q2 := by
  intro h
  have := congrArg v (h.leftTrace_eq_rightTrace (𝟙 two))
  rw [v_leftTrace, v_rightTrace] at this
  norm_num [two] at this

/-- Agreement: every spacial pivotal category is spherical. -/
theorem isSpherical_of_isSpacialPivotal {C : Type*} [Category C] [MonoidalCategory C]
    [LeftRigidCategory C] [PivotalCategory C] [IsSpacialPivotal C] :
    PivotalCategory.IsSpherical C :=
  ⟨fun f => IsSpacialPivotal.spherical f⟩

/-- The scalar of `c • 𝟙`. -/
lemma v_algebraMap (X : Tw k G χ) (c : k) : v (algebraMap k (End X) c) = c := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (v_smul k c (𝟙 X)).trans (by simp)

/-- Every object of a twist is absolutely simple (`End(g) = k`, no proper subobjects). -/
instance (X : Tw k G χ) : IsAbsolutelySimple k X :=
  { mono_isIso_iff_nonzero := fun {Y} f _ => by
      have hf : f ≠ 0 := fun h => one_ne_zero (α := k) <| by
        have := congrArg v ((cancel_mono f).1 (show 𝟙 Y ≫ f = 0 ≫ f by rw [h]; simp))
        simp at this
      refine ⟨fun _ => hf, fun _ => ?_⟩
      have hv : v f ≠ 0 := fun h => hf (hom_ext (by simpa using h))
      have hYX : Y.as = X.as := by_contra fun h => hv (v_eq_zero f h)
      exact ⟨⟨ofEq hYX.symm (v f)⁻¹, hom_ext (by simp [hv]), hom_ext (by simp [hv])⟩⟩
    surjective_algebraMap := fun f => ⟨v f, hom_ext (v_algebraMap X _)⟩ }

/-- `IsAbsolutelySimple.scalar` is the scalar `v` of the morphism. -/
lemma scalar_tw {X : Tw k G χ} (f : X ⟶ X) : IsAbsolutelySimple.scalar k f = v f := by
  have := congrArg v (Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := k) (X := X) f))
  rwa [v_algebraMap] at this

/-- `|a|² = 1` for every object of every twist, whatever the isomorphism `ᘁᘁa ≅ a`. -/
theorem squaredNorm_tw (X : Tw k G χ) (h : Nonempty ((ᘁ(ᘁX)) ≅ X)) :
    MonoidalCategory.squaredNorm k X h = 1 := by
  have hi : v h.some.hom * v h.some.inv = 1 := by rw [← v_comp, Iso.hom_inv_id, v_id]
  simp only [MonoidalCategory.squaredNorm, scalar_tw, leftAdjointMate, v_comp, v_whiskerRight,
    v_whiskerLeft, v_coevaluation, v_evaluation, v_leftUnitor_inv, v_rightUnitor_hom,
    v_associator_hom, one_mul, mul_one]
  exact hi

/-- `|a|² = dim(a)²` for every object of a twist with `χ² = 1` (ENO Cor. 2.10), the squared
norm taken at the pivotal isomorphism. -/
theorem squaredNorm_eq_scalar_leftDim_sq_tw (hχ : ∀ g, χ g * χ g = 1) (X : Tw k G χ) :
    MonoidalCategory.squaredNorm k X ⟨(pivot X).symm⟩ =
      IsAbsolutelySimple.scalar k (leftDim X) ^ 2 := by
  rw [squaredNorm_tw, scalar_tw, leftDim, v_leftTrace, v_id, one_mul, sq, ← Units.val_mul,
    hχ, Units.val_one]

/-- Non-instance: in the non-spherical `Q2`, `|2|² = 1` but `dim_L(2)² = 4`. -/
theorem squaredNorm_ne_scalar_leftDim_sq_two :
    MonoidalCategory.squaredNorm ℚ two ⟨(pivot two).symm⟩ ≠
      IsAbsolutelySimple.scalar ℚ (leftDim two) ^ 2 := by
  rw [squaredNorm_tw, scalar_tw, leftDim, v_leftTrace, v_id, one_mul]
  norm_num [two]

/-- Hom spaces of `Tw k G χ` are at most one-dimensional. -/
theorem finiteDimensional_hom_tw (X Y : Tw k G χ) : FiniteDimensional k (X ⟶ Y) :=
  inferInstanceAs (FiniteDimensional k ↥(diag k X.as Y.as))

/-- A twist with `χ² = 1` is an additive spherical category over `k`. -/
theorem isAdditiveSpherical_tw (hχ : ∀ g, χ g * χ g = 1) : IsAdditiveSpherical (Tw k G χ) k :=
  { toIsSpherical := isSpherical_tw hχ
    bijective_smul_id := ⟨fun a b h => by simpa using congrArg v h,
      fun f => ⟨v f, hom_ext (by simp)⟩⟩
    finiteDimensional_hom := finiteDimensional_hom_tw }

/-- Non-instance: `Tw ℂ` over `ℝ` is not additive spherical: `End(𝟙) = ℂ` is not the field `ℝ`,
though its hom spaces are finite-dimensional over `ℝ` and it is spherical. -/
theorem not_isAdditiveSpherical_complex :
    ¬ IsAdditiveSpherical (Tw ℂ ℂˣ (1 : ℂˣ →* ℂˣ)) ℝ := by
  intro h
  obtain ⟨c, hc⟩ := h.bijective_smul_id.2 (ofEq rfl Complex.I)
  have : (c • (1 : ℂ)).im = Complex.I.im := congrArg (fun f => (v f).im) hc
  simp at this

/-- `Θ(1_2, 1_2) = tr_L(1_2) = 2` in `Q2` (the right trace would give `1/2`). -/
theorem tracePairing_two :
    tracePairing ℚ two two (𝟙 two) (𝟙 two) = (2 : ℚ) • 𝟙 (𝟙_ Q2) :=
  (show leftTrace (𝟙 two ≫ 𝟙 two) = _ by rw [Category.comp_id]; exact leftTrace_rightTrace_two.1)

/-- Characterisation: on `End(𝟙)`, `Θ(s, t) = s t`. -/
theorem tracePairing_unit (s t : 𝟙_ (Tw k G χ) ⟶ 𝟙_ _) : tracePairing k _ _ s t = s ≫ t := by
  apply hom_ext; simp [tracePairing, v_leftTrace]

/-- A twist with `χ² = 1` is non-degenerate: `Θ(f, g) = χ(a) f g`. -/
theorem isNondegenerateSpherical_tw (hχ : ∀ g, χ g * χ g = 1) :
    IsNondegenerateSpherical (Tw k G χ) k :=
  { toIsAdditiveSpherical := isAdditiveSpherical_tw hχ
    nondegenerate := fun A B => by
      constructor
      · intro f hf
        by_cases h : A.as = B.as
        · have h1 : leftTrace (f ≫ ofEq h.symm 1) = 0 := hf _
          have h2 := congrArg v h1
          rw [v_leftTrace, v_comp, v_ofEq, mul_one, v_zero] at h2
          exact hom_ext ((mul_eq_zero.1 h2).resolve_right (Units.ne_zero _))
        · exact hom_ext (v_eq_zero f h)
      · intro g hg
        by_cases h : B.as = A.as
        · have h1 : leftTrace (ofEq h.symm 1 ≫ g) = 0 := hg _
          have h2 := congrArg v h1
          rw [v_leftTrace, v_comp, v_ofEq, one_mul, v_zero] at h2
          exact hom_ext ((mul_eq_zero.1 h2).resolve_right (Units.ne_zero _))
        · exact hom_ext (v_eq_zero g h) }

/-- The left trace is cyclic, `tr_L(f ≫ g) = tr_L(g ≫ f)`. -/
theorem leftTrace_comp_comm {C : Type*} [Category C] [MonoidalCategory C] [LeftRigidCategory C]
    [PivotalCategory C] {A B : C} (f : A ⟶ B) (g : B ⟶ A) :
    leftTrace (f ≫ g) = leftTrace (g ≫ f) := by
  simp only [leftTrace]
  rw [Category.assoc, pivot_naturality g]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftAdjointMate_comp_evaluation, ← coevaluation_comp_leftAdjointMate_assoc f,
    whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← comp_leftAdjointMate,
    coevaluation_comp_leftAdjointMate_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- Characterisation: left separation of every `Θ_{a,b}` already gives non-degeneracy, since
`Θ_{a,b}(f, g) = Θ_{b,a}(g, f)` by cyclicity of `tr_L`. -/
theorem isNondegenerateSpherical_of_separatingLeft {C : Type*} [Category C] [MonoidalCategory C]
    [LeftRigidCategory C] [PivotalCategory C] (k : Type*) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical C k]
    (h : ∀ A B : C, (tracePairing k A B).SeparatingLeft) : IsNondegenerateSpherical C k :=
  ⟨fun A B => ⟨h A B, fun g hg => h B A g fun f => by
    rw [← hg f]; exact leftTrace_comp_comm g f⟩⟩

/-- Degenerate case (dimension zero): in a non-degenerate spherical category an absolutely simple
object has non-zero dimension, as `Θ(1_a, c • 1_a) = c • dim_L(a)`. It fails without the
`nondegenerate` field (not proved here): the Steinberg module of `SL₂(𝔽_p)` in
characteristic `p` is absolutely simple of dimension `p = 0`. -/
theorem leftDim_ne_zero_of_isNondegenerateSpherical {C : Type*} [Category C] [MonoidalCategory C]
    [LeftRigidCategory C] [PivotalCategory C] (k : Type*) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsNondegenerateSpherical C k] (A : C)
    [IsAbsolutelySimple k A] : leftDim A ≠ 0 := by
  intro h
  apply id_nonzero A
  refine (IsNondegenerateSpherical.nondegenerate (C := C) (k := k) A A).1 (𝟙 A) fun g => ?_
  obtain ⟨c, rfl⟩ := IsAbsolutelySimple.surjective_algebraMap (k := k) g
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul]
  change c • leftTrace (𝟙 A ≫ 𝟙 A) = 0
  rw [Category.comp_id, ← leftDim, h, smul_zero]

/-- The trace pairing does not depend on the scalars: over a field it has the values that it
has over the integers, over which every category with a bi-additive tensor product is linear. -/
theorem tracePairing_int_eq {C : Type*} [Category C] [MonoidalCategory C] [LeftRigidCategory C]
    [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] [MonoidalLinear ℤ C]
    (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C] {A B : C} (f : A ⟶ B) (g : B ⟶ A) :
    tracePairing ℤ A B f g = tracePairing k A B f g ∧
      tracePairing ℤ A B f g = leftTrace (g ≫ f) :=
  ⟨rfl, (leftTrace_comp_comm f g)⟩


section Ribbon

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

/-- Over the left duals `ᘁX = Xᘁ` induced from right duals by the braiding, with the pivot
the canonical ribbon one, `dim_L(X)` is the ribbon loop `RibbonCategory.dim X` (the induced
pairings are braided swaps of the right ones; braiding naturality). -/
theorem leftDim_eq_ribbonDim :
    letI : LeftRigidCategory C := BraidedCategory.leftRigidCategoryOfRightRigidCategory
    ∀ [PivotalCategory C], (∀ X : C, (pivot X).hom = RibbonCategory.canonicalPivotal X) →
      ∀ X : C, leftDim X = RibbonCategory.dim X := by
  let : LeftRigidCategory C := BraidedCategory.leftRigidCategoryOfRightRigidCategory
  intro _ h X
  have key : (η_ X Xᘁ ≫ (β_ Xᘁ X).inv) ≫ Xᘁ ◁ RibbonCategory.canonicalPivotal X ≫
      (β_ Xᘁ (Xᘁ)ᘁ).hom ≫ ε_ Xᘁ (Xᘁ)ᘁ = RibbonCategory.dim X := by
    rw [Category.assoc, ← BraidedCategory.braiding_inv_naturality_left_assoc,
      Iso.inv_hom_id_assoc]
    rfl
  simp only [leftDim, leftTrace, Category.id_comp, h]
  exact key

/-- Test (EGNO Prop. 8.10.14): in a ribbon category, over the left duals `ᘁX = Xᘁ` induced by
the braiding and with the canonical pivotal structure, `dim(X) = ev_X ∘ c_{X,X*} ∘ (θ_X ⊗ 1) ∘
coev_X`. -/
theorem leftDim_eq_twist_braiding :
    letI : LeftRigidCategory C := BraidedCategory.leftRigidCategoryOfRightRigidCategory
    ∀ [PivotalCategory C], (∀ X : C, (pivot X).hom = RibbonCategory.canonicalPivotal X) →
      ∀ X : C, leftDim X =
        η_ X Xᘁ ≫ (BalancedCategory.twist X).hom ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
  let : LeftRigidCategory C := BraidedCategory.leftRigidCategoryOfRightRigidCategory
  intro _ h X
  have zigzag : ∀ f : X ⊗ Xᘁ ⟶ 𝟙_ C, (ρ_ X).inv ▷ Xᘁ ≫ (X ◁ η_ Xᘁ (Xᘁ)ᘁ) ▷ Xᘁ ≫
      (α_ X Xᘁ (Xᘁ)ᘁ).inv ▷ Xᘁ ≫ f ▷ (Xᘁ)ᘁ ▷ Xᘁ ≫ (λ_ (Xᘁ)ᘁ).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ = f := by
    intro f
    calc
      _ = 𝟙 _ ⊗≫ X ◁ η_ Xᘁ (Xᘁ)ᘁ ▷ Xᘁ ⊗≫ (f ▷ ((Xᘁ)ᘁ ⊗ Xᘁ) ≫ 𝟙_ C ◁ ε_ Xᘁ (Xᘁ)ᘁ) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (η_ Xᘁ (Xᘁ)ᘁ ▷ Xᘁ ⊗≫ Xᘁ ◁ ε_ Xᘁ (Xᘁ)ᘁ) ⊗≫ f := by
        rw [← whisker_exchange]; monoidal
      _ = f := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [leftDim_eq_ribbonDim h X]
  simp only [RibbonCategory.dim, RibbonCategory.canonicalPivotal, comp_whiskerRight,
    Category.assoc]
  rw [← zigzag ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ), comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]

end Ribbon

/-- Characterisation: evaluation is functorial, concatenation of diagrams goes to composition. -/
theorem evalPath_comp {C : Type*} [Category C] [MonoidalCategory C] [LeftRigidCategory C]
    [PivotalCategory C] {S : AutonomousSignature} (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    {x y z : S.LabelledBoundary AutonomousObjTerm.pivotalLabels}
    (p : Quiver.Path x y) (q : Quiver.Path y z) :
    AutonomousSignature.evalPath c β (p.comp q) =
      AutonomousSignature.evalPath c β p ≫ AutonomousSignature.evalPath c β q := by
  induction q with
  | nil => simp [AutonomousSignature.evalPath]
  | cons q e ih => simp [AutonomousSignature.evalPath, ih]

lemma v_coevaluation'_wirePairing_zero (a : Tw k G χ) :
    v (wirePairing a 0).coevaluation' = 1 := by
  change (1 : k) * 1 * 1 = 1
  simp only [mul_one]

lemma v_evaluation'_wirePairing_one (a : Tw k G χ) :
    v (wirePairing a 1).evaluation' = χ a.as := by
  change (1 : k) * (1 * ((χ a.as : k) * 1)) = _
  simp only [one_mul, mul_one]

lemma v_wordObjAppendIso {X : Type*} (c : X → Tw k G χ) (l₁ l₂ : List (X × ZMod 2)) :
    v (wordObjAppendIso c l₁ l₂).hom = 1 ∧ v (wordObjAppendIso c l₁ l₂).inv = 1 := by
  induction l₁ with
  | nil => exact ⟨v_leftUnitor_inv _, v_leftUnitor_hom _⟩
  | cons w l₁ ih =>
    exact ⟨show v (_ ◁ _ ≫ _) = 1 by
      rw [v_comp, v_whiskerLeft, ih.1, one_mul]; exact v_associator_inv _ _ _,
      show v (_ ≫ _ ◁ _) = 1 by
      rw [v_comp, v_whiskerLeft, ih.2, mul_one]; exact v_associator_hom _ _ _⟩

section Evaluation

variable {S : AutonomousSignature} (c : S.Obj → Tw k G χ)
  (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)

lemma v_evalLayer {x y : S.LabelledBoundary AutonomousObjTerm.pivotalLabels}
    (ℓ : S.LabelledLayer AutonomousObjTerm.pivotalLabels x y) :
    v (AutonomousSignature.evalLayer c β ℓ) =
      v (AutonomousSignature.evalGenerator c β ℓ.gen) := by
  simp only [AutonomousSignature.evalLayer, v_comp, v_eqToHom, v_whiskerRight, v_whiskerLeft,
    (v_wordObjAppendIso _ _ _).1, (v_wordObjAppendIso _ _ _).2, one_mul, mul_one]

lemma v_evalGenerator_cap (x : S.Obj) (n : ZMod 2) :
    v (AutonomousSignature.evalGenerator c β (.cap x n)) =
      v (wirePairing (c x) n).coevaluation' := by
  change v (wirePairing (c x) n).coevaluation' * 1 = _
  exact mul_one _

lemma v_evalGenerator_cup (x : S.Obj) (n : ZMod 2) :
    v (AutonomousSignature.evalGenerator c β (.cup x n)) =
      v (wirePairing (c x) n).evaluation' := by
  change 1 * v (wirePairing (c x) n).evaluation' = _
  exact one_mul _

/-- The cap of the wire `(x, 0)` (`η : 𝟙 → ᘁa ⊗ a`), opening a circle. -/
def capLayer (x : S.Obj) :
    S.LabelledLayer AutonomousObjTerm.pivotalLabels ⟨[]⟩ ⟨[(x, 1), (x, 0)]⟩ :=
  ⟨[], .cap x 0, [], rfl, rfl⟩

/-- The cup `(x, 1) ⊗ (x, 0) → 𝟙` closing the circle. -/
def cupLayer (x : S.Obj) :
    S.LabelledLayer AutonomousObjTerm.pivotalLabels ⟨[(x, 1), (x, 0)]⟩ ⟨[]⟩ :=
  ⟨[], .cup x 1, [], rfl, rfl⟩

/-- The counterclockwise circle labelled `x` (cap `(x, 0)`, then cup `(x, 1)`). -/
def loop (x : S.Obj) :
    Quiver.Path (⟨[]⟩ : S.LabelledBoundary AutonomousObjTerm.pivotalLabels) ⟨[]⟩ :=
  (Quiver.Path.nil.cons (capLayer x)).cons (cupLayer x)

/-- The counterclockwise circle labelled `x` evaluates to `dim_L(v x)`, for every twist
(the opposite wire orientation gives `dim_R`). -/
theorem evalPath_loop (x : S.Obj) :
    AutonomousSignature.evalPath c β (loop x) = leftDim (c x) := by
  apply hom_ext
  simp only [loop, AutonomousSignature.evalPath, v_comp, v_id, one_mul, v_evalLayer, capLayer,
    cupLayer, v_evalGenerator_cap, v_evalGenerator_cup, v_coevaluation'_wirePairing_zero,
    v_evaluation'_wirePairing_one, leftDim]
  exact ((v_leftTrace (𝟙 (c x))).trans (one_mul _)).symm

end Evaluation

/-- In `Q2` the circle labelled `2` evaluates to `dim_L(2) = 2` (not `dim_R(2) = 1/2`). -/
theorem evalPath_loop_two {S : AutonomousSignature}
    (β : ∀ h : S.Hom, wordObj (fun _ => two) (S.dom h).pivotalLabels ⟶
      wordObj (fun _ => two) (S.cod h).pivotalLabels) (x : S.Obj) :
    AutonomousSignature.evalPath (fun _ => two) β (loop x) = (2 : ℚ) • 𝟙 (𝟙_ Q2) := by
  rw [evalPath_loop]; exact leftDim_rightDim_two.1

/-- Degenerate case: the empty class is a spherical subcategory (the unit is not required). -/
theorem isSphericalSubcategory_bot {C : Type*} [Category C] [MonoidalCategory C]
    [LeftRigidCategory C] [PivotalCategory C] : (⊥ : ObjectProperty C).IsSphericalSubcategory :=
  { isClosedUnderBinaryProducts := ⟨fun _ ⟨h⟩ => False.elim (h.prop_diag_obj ⟨.left⟩)⟩
    tensorLE := ⟨fun _ _ h _ => h⟩
    leftDual_mem := fun h => h }

/-- Degenerate case: the whole category is a spherical subcategory. -/
theorem isSphericalSubcategory_top {C : Type*} [Category C] [MonoidalCategory C]
    [LeftRigidCategory C] [PivotalCategory C] : (⊤ : ObjectProperty C).IsSphericalSubcategory :=
  { isClosedUnderBinaryProducts := inferInstance
    tensorLE := ⟨fun _ _ _ _ => trivial⟩
    leftDual_mem := fun _ => trivial }

/-- Non-instance: degrees `≥ 1` in `Q2` are closed under `⊗` but not under duals. -/
theorem not_isSphericalSubcategory_ge_one :
    ¬ ObjectProperty.IsSphericalSubcategory (fun X : Q2 => 1 ≤ (X.as : ℚ)) := by
  intro h
  have := h.leftDual_mem (X := two) (by norm_num [two])
  change (1 : ℚ) ≤ ((two.as⁻¹ : ℚˣ) : ℚ) at this
  norm_num [two] at this

/-- Non-instance: the degrees `{2, 1/2}` in `Q2` are closed under duals but not under `⊗`. -/
theorem not_isSphericalSubcategory_two_half :
    ¬ ObjectProperty.IsSphericalSubcategory
      (fun X : Q2 => (X.as : ℚ) = 2 ∨ (X.as : ℚ) = 1 / 2) := by
  intro h
  have := h.tensorLE.prop_tensor two two (by norm_num [two]) (by norm_num [two])
  change ((two.as * two.as : ℚˣ) : ℚ) = 2 ∨ ((two.as * two.as : ℚˣ) : ℚ) = 1 / 2 at this
  norm_num [two] at this

section Projective

open Limits

variable {C : Type*} [Category C] [MonoidalCategory C] [LeftRigidCategory C]

/-- `a ⊗ p` is projective if `p` is (`a ⊗ -` has the epi-preserving right adjoint
`ᘁa ⊗ -`). -/
theorem projective_tensor_of_projective_right (A : C) {P : C} (hP : Projective P) :
    Projective (A ⊗ P) :=
  have := Functor.preservesEpimorphisms_of_adjunction (tensorLeftAdjunction (ᘁ(ᘁA)) (ᘁA))
  (tensorLeftAdjunction (ᘁA) A).map_projective P hP

variable [BraidedCategory C]

/-- `e ▷ p` is epi if `e` is (`- ⊗ p ≅ p ⊗ -` through the braiding). -/
instance epi_whiskerRight {Z W : C} (e : Z ⟶ W) [Epi e] (P : C) : Epi (e ▷ P) := by
  have := Functor.preservesEpimorphisms_of_adjunction (tensorLeftAdjunction (ᘁP) P)
  have : e ▷ P = (β_ Z P).hom ≫ P ◁ e ≫ (β_ W P).inv := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [this]
  have : Epi (P ◁ e) := (tensorLeft P).map_epi e
  infer_instance

/-- The left dual of a projective object is projective: `Hom(ᘁp, -) ≅ Hom(𝟙, - ⊗ p)`,
and `e ▷ p` is a split epimorphism onto the projective `w ⊗ p`. -/
theorem projective_leftDual {P : C} (hP : Projective P) : Projective (ᘁP) :=
  { factors := fun {Z W} f e _ => by
      let Φ := fun Y => tensorRightHomEquiv (𝟙_ C) (ᘁP) P Y
      have := projective_tensor_of_projective_right W hP
      obtain ⟨s, hs⟩ := Projective.factors (𝟙 (W ⊗ P)) (e ▷ P)
      refine ⟨(λ_ _).inv ≫ (Φ Z).symm (Φ W ((λ_ _).hom ≫ f) ≫ s), ?_⟩
      rw [Category.assoc, Iso.inv_comp_eq]
      apply (Φ W).injective
      simp only [Φ, tensorRightHomEquiv_naturality, Equiv.apply_symm_apply, Category.assoc, hs,
        Category.comp_id] }

variable [Preadditive C] [HasBinaryBiproducts C]

/-- Projective objects are closed under binary products (= biproducts). -/
instance isClosedUnderBinaryProducts_projective :
    ObjectProperty.IsClosedUnderBinaryProducts (fun X : C => Projective X) :=
  { limitsOfShape_le := fun X => fun ⟨p⟩ => by
      have := p.prop_diag_obj ⟨.left⟩
      have := p.prop_diag_obj ⟨.right⟩
      exact Projective.of_iso ((biprod.isoProd _ _ ≪≫
        (HasLimit.isoOfNatIso (diagramIsoPair p.diag)).symm) ≪≫
          (p.isLimit.conePointUniqueUpToIso (limit.isLimit _)).symm) inferInstance }

/-- Projective objects form a spherical subcategory. -/
theorem isSphericalSubcategory_projective :
    ObjectProperty.IsSphericalSubcategory (fun X : C => Projective X) :=
  { isClosedUnderBinaryProducts := inferInstance
    tensorLE := ⟨fun _ _ _ hY => projective_tensor_of_projective_right _ hY⟩
    leftDual_mem := projective_leftDual }

end Projective

section Examples

open Limits

/-- Projective representations of a finite group form a spherical subcategory of
`FDRep k G` (the group-algebra case of projective modules over a Hopf algebra). -/
theorem isSphericalSubcategory_projective_fdRep (k : Type) [Field k] (G : Type) [Group G]
    [Finite G] :
    letI : LeftRigidCategory (FDRep k G) := BraidedCategory.leftRigidCategoryOfRightRigidCategory
    ObjectProperty.IsSphericalSubcategory (fun X : FDRep k G => Projective X) :=
  letI : LeftRigidCategory (FDRep k G) := BraidedCategory.leftRigidCategoryOfRightRigidCategory
  have : HasBinaryBiproducts (FDRep k G) := HasBinaryBiproducts.of_hasBinaryProducts
  isSphericalSubcategory_projective

/-- `K × K` with its projections is a product in `FGModuleCat K`. -/
def prodFan (K : Type) [Field K] :
    BinaryFan (FGModuleCat.of K K) (FGModuleCat.of K K) :=
  BinaryFan.mk (P := FGModuleCat.of K (K × K)) (FGModuleCat.ofHom (LinearMap.fst K K K))
    (FGModuleCat.ofHom (LinearMap.snd K K K))

/-- `prodFan K` is a limit. -/
def prodFanIsLimit (K : Type) [Field K] : IsLimit (prodFan K) :=
  BinaryFan.IsLimit.mk _ (fun f g => FGModuleCat.ofHom (f.hom.hom.prod g.hom.hom))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun f g m h₁ h₂ => by
      ext x
      exact Prod.ext (congrArg (fun φ => φ.hom.hom x) h₁) (congrArg (fun φ => φ.hom.hom x) h₂))

/-- Non-instance: lines (`finrank ≤ 1`) in `FGModuleCat K` are closed under `⊗` and duals but not
under direct sums, `K ⊕ K` having dimension `2`. -/
theorem not_isSphericalSubcategory_finrank_le_one (K : Type) [Field K] :
    letI : LeftRigidCategory (FGModuleCat K) :=
      BraidedCategory.leftRigidCategoryOfRightRigidCategory
    ¬ ObjectProperty.IsSphericalSubcategory (fun V : FGModuleCat K => Module.finrank K V ≤ 1) := by
  let : LeftRigidCategory (FGModuleCat K) := BraidedCategory.leftRigidCategoryOfRightRigidCategory
  intro h
  have := h.isClosedUnderBinaryProducts
  have hK : Module.finrank K (FGModuleCat.of K K) ≤ 1 := (Module.finrank_self K).le
  have := ObjectProperty.prop_of_isLimit_binaryFan
    (fun V : FGModuleCat K => Module.finrank K V ≤ 1) (prodFanIsLimit K) hK hK
  change Module.finrank K (K × K) ≤ 1 at this
  simp at this

end Examples

section Inhabitants

/-- The sign character `n ↦ (-1)^n` of `ℤ`, with values in `ℚˣ`. -/
def signChar : Multiplicative ℤ →* ℚˣ := zpowersHom ℚˣ (-1)

/-- `signChar² = 1`. -/
theorem signChar_mul_self (g : Multiplicative ℤ) : signChar g * signChar g = 1 := by
  rw [signChar, zpowersHom_apply, ← mul_zpow, neg_one_mul, neg_neg, one_zpow]

/-- The twist is not trivial, `signChar 1 = -1`. -/
theorem signChar_ofAdd_one : signChar (Multiplicative.ofAdd 1) = -1 := by
  rw [signChar, zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- The ℤ-graded rational lines with the sign-twisted pivotal structure `i_n = (-1)^n` are
spherical: `tr_L(f) = (-1)^n f = tr_R(f)` on the line of degree `n`. -/
theorem isSpherical_signLines : PivotalCategory.IsSpherical (Tw ℚ (Multiplicative ℤ) signChar) :=
  isSpherical_tw signChar_mul_self

/-- The sign-twisted ℤ-graded rational lines are an additive spherical category over `ℚ`:
`End(𝟙) = ℚ` and every hom space has dimension `≤ 1`. -/
theorem isAdditiveSpherical_signLines :
    IsAdditiveSpherical (Tw ℚ (Multiplicative ℤ) signChar) ℚ :=
  isAdditiveSpherical_tw signChar_mul_self

/-- The sign-twisted ℤ-graded rational lines are non-degenerate: `Θ(f, g) = (-1)^n f g`. -/
theorem isNondegenerateSpherical_signLines :
    IsNondegenerateSpherical (Tw ℚ (Multiplicative ℤ) signChar) ℚ :=
  isNondegenerateSpherical_tw signChar_mul_self

/-- The twist is genuinely non-trivial, `dim_q(1) = -1` on the line of degree `1` (the
trivial pivotal structure gives `1`); Barrett–Westbury's `dim_q(a) = dim_q(â)` still holds. -/
theorem leftDim_one_signLines :
    leftDim (⟨Multiplicative.ofAdd 1⟩ : Tw ℚ (Multiplicative ℤ) signChar) = (-1 : ℚ) • 𝟙 _ := by
  rw [leftDim_tw]
  change ((signChar (Multiplicative.ofAdd 1) : ℚˣ) : ℚ) • 𝟙 _ = _
  rw [signChar_ofAdd_one, Units.val_neg, Units.val_one]

/-- Left duals on `FDRep k G` from Mathlib's right duals through the braiding. -/
@[instance_reducible]
def fdRepLeftRigid (k : Type) [Field k] (G : Type) [Group G] : LeftRigidCategory (FDRep k G) :=
  BraidedCategory.leftRigidCategoryOfRightRigidCategory

attribute [local instance] fdRepLeftRigid

/-- Projective representations of `ℤ/2` over `𝔽₂` form a spherical subcategory of
`FDRep 𝔽₂ (ℤ/2)`. This is the modular case of the source's example (p. 26, projective modules
over the non-semisimple Hopf algebra `𝔽₂[ℤ/2]`), where the class is a proper one. -/
theorem isSphericalSubcategory_projective_fdRep_zmod2 :
    ObjectProperty.IsSphericalSubcategory
      (fun X : FDRep (ZMod 2) (Multiplicative (ZMod 2)) => Projective X) :=
  isSphericalSubcategory_projective_fdRep (ZMod 2) (Multiplicative (ZMod 2))

end Inhabitants

section MatVec

open scoped Canon.Models.KMatVec

/-- Finite-dimensional rational vector spaces are a non-degenerate additive spherical category.
An object is a finite index type `I`, the space `ℚ^I`; a morphism `ℚ^I → ℚ^J` is an `I × J`
matrix, composed by matrix product; `⊗` is the Kronecker product; `ᘁX = X`, with unit and counit
the identity matrix, and the pivotal structure is the identity. Both traces are the matrix trace,
`End(𝟙) = ℚ`, and `Θ(f, g) = tr(f g)` is separated by matrix units, `tr(f E_{ji}) = f_{ij}`.
It is equivalent (not proved here) to modules over the Hopf algebra `ℚ`. This is the case `H = ℚ`
of the source's Example 6.2(1), an item on involutory Hopf algebras (printed p. 24, pdf p. 24),
which asserts that the category is spherical; it does not assert that it is non-degenerate.
The proof works over every field.
See more: Barrett, Westbury, Invariants of piecewise-linear 3-manifolds, Definition 2.8, printed
p. 7, pdf p. 7 (the definition of a non-degenerate spherical category). -/
theorem isNondegenerateSpherical_matVec :
    IsNondegenerateSpherical (Canon.Models.KMatVec.Obj ℚ) ℚ :=
  { leftTrace_eq_rightTrace := fun f => Canon.Models.KMatVec.ltr_eq_rtr f
    bijective_smul_id := Canon.Models.KMatVec.bijective_smul_id
    finiteDimensional_hom := fun _ _ => inferInstance
    nondegenerate := fun _ _ => ⟨fun f hf => Canon.Models.KMatVec.eq_zero_of_ltr_comp_left f hf,
      fun g hg => Canon.Models.KMatVec.eq_zero_of_ltr_comp_right g hg⟩ }

/-- The left half of the `nondegenerate` field restated with `leftTrace`; the `J` of the
source's Theorem 2.9 (pdf p. 7) is zero here. True in every non-degenerate spherical category;
neither `J` nor `C/J` is formed, so this is no check of Theorem 2.9. -/
theorem negligible_eq_zero_matVec {A B : Canon.Models.KMatVec.Obj ℚ} (f : A ⟶ B)
    (hf : ∀ g : B ⟶ A, leftTrace (f ≫ g) = 0) : f = 0 :=
  Canon.Models.KMatVec.eq_zero_of_ltr_comp_left f hf

/-- Over rational matrix vector spaces, the left trace is multiplicative under `⊗`: the trace
of a Kronecker product is the product of the traces, computed directly (the spherical condition
is not used here). This is a fact about the parent `PivotalCategory.IsSpherical`, which the
sign-twisted lines satisfy too; the source states it in a line printed after Theorem 2.9.
See more: Barrett, Westbury, after Theorem 2.9, p. 7. -/
theorem leftTrace_tensorHom_matVec {X Y : Canon.Models.KMatVec.Obj ℚ} (f : X ⟶ X)
    (g : Y ⟶ Y) : leftTrace (f ⊗ₘ g) = leftTrace f ≫ leftTrace g :=
  Canon.Models.KMatVec.ltr_tensorHom f g

/-- The quantum dimension of the plane `ℚ²` is `2`: it is neither `1` nor `-1`, the only
dimensions in the sign-twisted lines (`leftDim_tw`); non-invertibility of the plane is not
proved here. -/
theorem leftDim_plane_matVec :
    leftDim (Canon.Models.KMatVec.plane : Canon.Models.KMatVec.Obj ℚ) = (2 : ℚ) • 𝟙 _ := by
  have h := Canon.Models.KMatVec.ltr_id_fin (k := ℚ) 2
  rw [Nat.cast_ofNat] at h
  exact h

/-- Helper, a comparison of the two models (names no declaration of the module and does not see
`Θ`; not a separation clause for `nondegenerate`): every hom space of the sign-twisted lines has
dimension at most `1`, while `End(ℚ²)` here has dimension `4`. -/
theorem finrank_separation_matVec :
    (∀ X Y : Tw ℚ (Multiplicative ℤ) signChar, Module.finrank ℚ (X ⟶ Y) ≤ 1) ∧
      Module.finrank ℚ ((Canon.Models.KMatVec.plane : Canon.Models.KMatVec.Obj ℚ) ⟶
        Canon.Models.KMatVec.plane) = 4 :=
  ⟨fun X Y => (Submodule.finrank_le (diag ℚ X.as Y.as)).trans (Module.finrank_self ℚ).le,
    Canon.Models.KMatVec.finrank_end_plane⟩

/-- The trace pairing on matrix units: `Θ(E_{ij}, E_{lm}) = 1` if `j = l` and `m = i`, and `0`
otherwise (the Gram matrix of the trace form in the basis of matrix units). -/
theorem tracePairing_elem_matVec {A B : Canon.Models.KMatVec.Obj ℚ} (i : A.I) (j : B.I)
    (l : B.I) (m : A.I) :
    tracePairing ℚ A B (Canon.Models.KMatVec.elem i j) (Canon.Models.KMatVec.elem l m) =
      (if j = l ∧ m = i then (1 : ℚ) else 0) • 𝟙 _ := by
  apply Canon.Models.KMatVec.hom_ext
  intro u v
  change Canon.Models.KMatVec.mat (Canon.Models.KMatVec.ltr
    (Canon.Models.KMatVec.elem i j ≫ Canon.Models.KMatVec.elem l m)) u v = _
  rw [Canon.Models.KMatVec.mat_ltr, Canon.Models.KMatVec.mat_smul, Canon.Models.KMatVec.mat_id]
  simp only [Canon.Models.KMatVec.mat_comp, Canon.Models.KMatVec.mat_elem, ite_and, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Canon.Models.KMatVec.unit_eq_iff]
  split_ifs <;> simp_all only [not_true_eq_false]

/-- Isotropy of the trace pairing at the plane: the matrix unit `E_{01}` pairs to `0`
with itself and to `1` with `E_{10}`. -/
theorem tracePairing_isotropic_matVec :
    tracePairing ℚ (Canon.Models.KMatVec.plane : Canon.Models.KMatVec.Obj ℚ)
        Canon.Models.KMatVec.plane
        (Canon.Models.KMatVec.elem (0 : Fin 2) (1 : Fin 2))
        (Canon.Models.KMatVec.elem (0 : Fin 2) (1 : Fin 2)) = 0 ∧
      tracePairing ℚ (Canon.Models.KMatVec.plane : Canon.Models.KMatVec.Obj ℚ)
        Canon.Models.KMatVec.plane
        (Canon.Models.KMatVec.elem (0 : Fin 2) (1 : Fin 2))
        (Canon.Models.KMatVec.elem (1 : Fin 2) (0 : Fin 2)) = 𝟙 _ := by
  refine ⟨(tracePairing_elem_matVec (A := Canon.Models.KMatVec.plane)
    (B := Canon.Models.KMatVec.plane) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2)).trans ?_,
    (tracePairing_elem_matVec (A := Canon.Models.KMatVec.plane)
    (B := Canon.Models.KMatVec.plane) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2)).trans ?_⟩
  · rw [if_neg fun h => (by decide : (1 : Fin 2) ≠ 0) h.1, zero_smul]
  · rw [if_pos ⟨rfl, rfl⟩, one_smul]

/-- The foil at the sign-twisted lines: there the trace pairing is anisotropic, `Θ(f, f) = 0`
forces `f = 0` (`Θ(f, f) = ±f²`), so the isotropy of `tracePairing_isotropic_matVec` fails. -/
theorem tracePairing_self_eq_zero_signLines (X : Tw ℚ (Multiplicative ℤ) signChar) :
    ∀ f : X ⟶ X, tracePairing ℚ X X f f = 0 → f = 0 := by
  intro f h
  apply hom_ext
  have h2 := congrArg v h
  change v (leftTrace (f ≫ f)) = v 0 at h2
  rw [v_leftTrace, v_comp, v_zero] at h2
  rw [v_zero]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact mul_self_eq_zero.1 h3
  · exact absurd h3 (Units.ne_zero _)

end MatVec

section Sides

variable {C : Type*} [Category C] [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C]

/-- Agreement: in a spherical category the right dimension of an object is its left dimension,
the quantum dimension of the source; outside spherical categories the two differ
(`leftDim_rightDim_two`). -/
theorem rightDim_eq_leftDim [PivotalCategory.IsSpherical C] (A : C) : rightDim A = leftDim A :=
  (PivotalCategory.IsSpherical.leftTrace_eq_rightTrace (𝟙 A)).symm

/-- Agreement: in a spherical category the right trace of every endomorphism is its left
trace, the one trace of the source; outside spherical categories the two differ
(`leftTrace_rightTrace_two`). -/
theorem rightTrace_eq_leftTrace [PivotalCategory.IsSpherical C] {A : C} (f : A ⟶ A) :
    rightTrace f = leftTrace f :=
  (PivotalCategory.IsSpherical.leftTrace_eq_rightTrace f).symm

/-- Characterisation: in every pivotal category the left dimension of the dual of an object is
the right dimension of the object, `dim_L(ᘁA) = dim_R(A)`. -/
theorem leftDim_leftDual (A : C) : leftDim (ᘁA) = rightDim A := by
  rw [leftDim, rightDim, leftTrace, rightTrace, Category.id_comp, Category.comp_id,
    (PivotalUnit.pivot_leftDual' A).1, leftAdjointMate_comp_evaluation]

/-- Agreement: in a spherical category an object and its dual have the same dimension,
`dim(ᘁA) = dim(A)`, the condition on dimensions by which tensor categories are called
spherical. -/
theorem leftDim_leftDual_of_isSpherical [PivotalCategory.IsSpherical C] (A : C) :
    leftDim (ᘁA) = leftDim A := by
  rw [leftDim_leftDual, rightDim_eq_leftDim]

/-- Characterisation: in every pivotal category the right trace of an endomorphism `f` is the
left trace of its mate `ᘁf`, an endomorphism of the dual object; for `f = 𝟙` this is
`leftDim_leftDual`. -/
theorem leftTrace_leftAdjointMate {A : C} (f : A ⟶ A) : leftTrace (ᘁf) = rightTrace f := by
  rw [leftTrace, rightTrace, (PivotalUnit.pivot_leftDual' A).1, ← comp_leftAdjointMate,
    leftAdjointMate_comp_evaluation]

/-- Characterisation: in every pivotal category the right trace is cyclic,
`tr_R(f ≫ g) = tr_R(g ≫ f)`, as the left trace is. -/
theorem rightTrace_comp_comm {A B : C} (f : A ⟶ B) (g : B ⟶ A) :
    rightTrace (f ≫ g) = rightTrace (g ≫ f) := by
  rw [← leftTrace_leftAdjointMate, ← leftTrace_leftAdjointMate, comp_leftAdjointMate,
    comp_leftAdjointMate]
  exact leftTrace_comp_comm _ _

/-- Value: in every pivotal category the left trace of an endomorphism of the unit is that
endomorphism, whatever the pivotal isomorphism of the unit is called. -/
theorem leftTrace_unit (f : 𝟙_ C ⟶ 𝟙_ C) : leftTrace f = f := by
  letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
  have hpe : (ᘁ(𝟙_ C)) ◁ (pivot (𝟙_ C)).hom ≫ ε_ (ᘁ(ᘁ(𝟙_ C))) (ᘁ(𝟙_ C)) =
      (PivotalUnit.unitDualIso C).hom ▷ 𝟙_ C ≫ (λ_ _).hom := by
    have h := (PivotalUnit.pivotUnit_and_unitScalar (C := C)).2
    simp only [PivotalUnit.unitScalar, PivotalUnit.pe] at h
    rw [← cancel_epi ((λ_ (𝟙_ C)).inv ≫ (PivotalUnit.unitDualIso C).inv ▷ 𝟙_ C), Category.assoc,
      Category.assoc, h, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id]
  have hη : η_ (ᘁ(𝟙_ C)) (𝟙_ C) = (PivotalUnit.unitDualIso C).inv ≫ (ρ_ _).inv := by
    simp [PivotalUnit.unitDualIso]
  rw [leftTrace, MonoidalCategory.whiskerLeft_comp, Category.assoc, hpe, hη, Category.assoc,
    whisker_exchange_assoc, leftUnitor_naturality, ← rightUnitor_inv_naturality_assoc,
    Iso.inv_hom_id_assoc, unitors_equal, Iso.inv_hom_id_assoc]

/-- Value: the unit object has dimension one on either side, in every pivotal category. -/
theorem leftDim_rightDim_tensorUnit : leftDim (𝟙_ C) = 𝟙 _ ∧ rightDim (𝟙_ C) = 𝟙 _ := by
  letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
  refine ⟨leftTrace_unit _, ?_⟩
  rw [← leftDim_leftDual, leftDim]
  calc leftTrace (𝟙 (ᘁ(𝟙_ C)))
      = leftTrace ((PivotalUnit.unitDualIso C).hom ≫ (PivotalUnit.unitDualIso C).inv) := by
        rw [Iso.hom_inv_id]
    _ = leftTrace (𝟙 (𝟙_ C)) := by rw [leftTrace_comp_comm, Iso.inv_hom_id]
    _ = 𝟙 _ := leftTrace_unit _

/-- On the sign-twisted lines, a spherical category, the trace of an endomorphism `f` of
the line of degree `n` is `(-1)^n f`, whichever side closes the loop. -/
theorem rightTrace_signLines (X : Tw ℚ (Multiplicative ℤ) signChar) (f : X ⟶ X) :
    rightTrace f = leftTrace f ∧ v (rightTrace f) = (signChar X.as : ℚ) * v f := by
  have hinv : (signChar X.as)⁻¹ = signChar X.as :=
    inv_eq_of_mul_eq_one_right (signChar_mul_self X.as)
  refine ⟨hom_ext ?_, ?_⟩
  · rw [v_leftTrace, v_rightTrace, hinv, mul_comm]
  · rw [v_rightTrace, hinv]

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Characterisation: the trace pairing is symmetric under exchange of its two arguments,
`Θ(f, g) = tr_L(f ≫ g) = tr_L(g ≫ f) = Θ(g, f)`. -/
theorem tracePairing_comm {A B : C} (f : A ⟶ B) (g : B ⟶ A) :
    tracePairing k A B f g = leftTrace (f ≫ g) ∧
      tracePairing k A B f g = tracePairing k B A g f :=
  ⟨rfl, leftTrace_comp_comm f g⟩

/-- Agreement: in an additive spherical category over `k` every endomorphism `s` of the unit is
`c • 𝟙` for a scalar `c`, and the trace pairing is linear for it, `Θ(c • f, g) = s ≫ Θ(f, g)`:
the pairing is bilinear over the ring of endomorphisms of the unit, as the source has it. -/
theorem tracePairing_smul_unit [IsAdditiveSpherical C k] (s : 𝟙_ C ⟶ 𝟙_ C) :
    ∃ c : k, s = c • 𝟙 (𝟙_ C) ∧ ∀ {A B : C} (f : A ⟶ B) (g : B ⟶ A),
      tracePairing k A B (c • f) g = s ≫ tracePairing k A B f g := by
  obtain ⟨c, rfl⟩ := (IsAdditiveSpherical.bijective_smul_id (C := C) (k := k)).2 s
  exact ⟨c, rfl, fun f g => by
    rw [map_smul, LinearMap.smul_apply, Linear.smul_comp, Category.id_comp]⟩

/-- The traces are multiplicative: in an additive spherical category the left trace of `f ⊗ g`
is the product of the left traces of `f` and `g`, and so is the right trace. -/
theorem leftTrace_rightTrace_tensorHom [IsAdditiveSpherical C k] {A B : C} (f : A ⟶ A)
    (g : B ⟶ B) : leftTrace (f ⊗ₘ g) = leftTrace f ≫ leftTrace g ∧
      rightTrace (f ⊗ₘ g) = rightTrace f ≫ rightTrace g := by
  have hη : η_ (ᘁ(A ⊗ B)) (A ⊗ B) ≫ (leftDualTensorIso A B).hom ▷ (A ⊗ B) =
      η_ (ᘁB) B ⊗≫ (ᘁB) ◁ (η_ (ᘁA) A ▷ B) ⊗≫ 𝟙 _ := by
    have h := @coevaluation_comp_leftAdjointMate C _ _ (A ⊗ B) (A ⊗ B)
      ⟨(ᘁB : C) ⊗ (ᘁA : C)⟩ (LeftRigidCategory.leftDual (A ⊗ B)) (𝟙 _)
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
    refine Eq.trans ?_ (h.trans (Eq.trans (b := η_ (ᘁB) B ⊗≫ ((ᘁB) ◁ η_ (ᘁA) A) ▷ B ⊗≫
      𝟙 (((ᘁB) ⊗ (ᘁA)) ⊗ (A ⊗ B)))
      rfl (by monoidal)))
    rfl
  have hL : leftTrace (f ⊗ₘ g) = leftTrace f ≫ leftTrace g := by
    obtain ⟨c, hc⟩ := (IsAdditiveSpherical.bijective_smul_id (C := C) (k := k)).2 (leftTrace f)
    change η_ (ᘁ(A ⊗ B)) (A ⊗ B) ≫ (ᘁ(A ⊗ B)) ◁ ((f ⊗ₘ g) ≫ (pivot (A ⊗ B)).hom) ≫
      ε_ (ᘁ(ᘁ(A ⊗ B))) (ᘁ(A ⊗ B)) = _
    have hpe := PivotalUnit.pe_tensor A B
    simp only [PivotalUnit.pe] at hpe
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hpe, whisker_exchange_assoc,
      ← Category.assoc, hη, MonoidalCategory.tensorHom_def]
    calc _ = η_ (ᘁB) B ⊗≫ (ᘁB) ◁ ((η_ (ᘁA) A ≫ (ᘁA) ◁ f) ▷ B) ⊗≫
          (ᘁB) ◁ (((ᘁA) ⊗ A) ◁ g ≫
            ((ᘁA) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA)) (ᘁA)) ▷ B) ⊗≫
          (ᘁB) ◁ (pivot B).hom ≫ ε_ (ᘁ(ᘁB)) (ᘁB) := by monoidal
      _ = η_ (ᘁB) B ⊗≫ (ᘁB) ◁ ((η_ (ᘁA) A ≫ (ᘁA) ◁ f) ▷ B) ⊗≫
          (ᘁB) ◁ (((ᘁA) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA)) (ᘁA)) ▷ B ≫ 𝟙_ C ◁ g) ⊗≫
          (ᘁB) ◁ (pivot B).hom ≫ ε_ (ᘁ(ᘁB)) (ᘁB) := by rw [whisker_exchange]
      _ = η_ (ᘁB) B ≫ (ᘁB) ◁ ((λ_ B).inv ≫
          (η_ (ᘁA) A ≫ (ᘁA) ◁ (f ≫ (pivot A).hom) ≫ ε_ (ᘁ(ᘁA)) (ᘁA)) ▷ B ≫ (λ_ B).hom ≫ g ≫
            (pivot B).hom) ≫ ε_ (ᘁ(ᘁB)) (ᘁB) := by monoidal
      _ = leftTrace f ≫ leftTrace g := by
        change η_ (ᘁB) B ≫ (ᘁB) ◁ ((λ_ B).inv ≫ leftTrace f ▷ B ≫ (λ_ B).hom ≫ g ≫
            (pivot B).hom) ≫ ε_ (ᘁ(ᘁB)) (ᘁB) = _
        rw [← hc, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
        simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp,
          MonoidalLinear.whiskerLeft_smul, Iso.inv_hom_id_assoc]
        rfl
  exact ⟨hL, by simp only [rightTrace_eq_leftTrace, hL]⟩

/-- Value: the quantum dimension is multiplicative in an additive spherical category. -/
theorem leftDim_rightDim_tensor [IsAdditiveSpherical C k] (A B : C) :
    leftDim (A ⊗ B) = leftDim A ≫ leftDim B ∧ rightDim (A ⊗ B) = rightDim A ≫ rightDim B := by
  have h := leftTrace_rightTrace_tensorHom k (𝟙 A) (𝟙 B)
  rwa [id_tensorHom_id] at h

/-- Value: on the sign-twisted lines the pairing of `f` and `g` at the line of degree `n` is
`(-1)^n f g`. -/
theorem tracePairing_signLines {X Y : Tw ℚ (Multiplicative ℤ) signChar} (f : X ⟶ Y)
    (g : Y ⟶ X) : v (tracePairing ℚ X Y f g) = (signChar X.as : ℚ) * (v f * v g) := by
  change v (leftTrace (f ≫ g)) = _
  rw [v_leftTrace, v_comp, mul_comm]

end Sides

section Dimensions

variable {C : Type*} [Category C] [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C]

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The left trace as a linear map. -/
def leftTraceₗ (A : C) : (A ⟶ A) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) where
  toFun := leftTrace
  map_add' := by
    intros; simp only [leftTrace, Preadditive.add_comp, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.comp_add]
  map_smul' := by
    intros; simp only [leftTrace, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, RingHom.id_apply]

/-- The right trace as a linear map. -/
def rightTraceₗ (A : C) : (A ⟶ A) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) where
  toFun := rightTrace
  map_add' := by
    intros; simp only [rightTrace, Preadditive.comp_add, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp]
  map_smul' := by
    intros; simp only [rightTrace, Linear.comp_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, RingHom.id_apply]

/-- Agreement: for a semisimple category the condition on dimensions gives the condition on
traces. Let the identity of every object `A` of a pivotal category `C`, linear over a field `k`,
be a finite sum `∑ π i ≫ ι i` of morphisms through objects `X i` whose endomorphisms are the
scalars, as it is in a fusion category over an algebraically closed field, with simple objects
`X i`. If every object whose endomorphisms are the scalars has the dimension of its dual,
`dim(ᘁX) = dim(X)`, then `C` is spherical: the two traces of every endomorphism agree. -/
theorem isSpherical_of_forall_leftDim_leftDual
    (hC : ∀ A : C, ∃ (I : Type) (_ : Fintype I) (X : I → C) (π : ∀ i, A ⟶ X i)
      (ι : ∀ i, X i ⟶ A), ∑ i, π i ≫ ι i = 𝟙 A ∧ ∀ i (g : X i ⟶ X i), ∃ c : k, g = c • 𝟙 (X i))
    (hdim : ∀ X : C, (∀ g : X ⟶ X, ∃ c : k, g = c • 𝟙 X) → leftDim (ᘁX) = leftDim X) :
    PivotalCategory.IsSpherical C := by
  refine ⟨fun {A} f => ?_⟩
  obtain ⟨I, _, X, π, ι, hsum, hX⟩ := hC A
  have hL : leftTrace f = ∑ i, leftTrace (ι i ≫ f ≫ π i) := by
    conv_lhs => rw [← Category.comp_id f, ← hsum, Preadditive.comp_sum]
    change leftTraceₗ k A _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      change leftTrace _ = _
      rw [← Category.assoc, leftTrace_comp_comm]
  have hR : rightTrace f = ∑ i, rightTrace (ι i ≫ f ≫ π i) := by
    conv_lhs => rw [← Category.comp_id f, ← hsum, Preadditive.comp_sum]
    change rightTraceₗ k A _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      change rightTrace _ = _
      rw [← Category.assoc, rightTrace_comp_comm]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨c, hc⟩ := hX i (ι i ≫ f ≫ π i)
  rw [hc]
  change leftTraceₗ k (X i) (c • 𝟙 (X i)) = rightTraceₗ k (X i) (c • 𝟙 (X i))
  rw [map_smul, map_smul]
  change c • leftDim (X i) = c • rightDim (X i)
  rw [← hdim (X i) (hX i), leftDim_leftDual]

/-- Agreement: in a semisimple category, one in which the identity of every object is a finite
sum `∑ π i ≫ ι i` of morphisms through objects whose endomorphisms are the scalars, the
category is spherical if and only if every object has the dimension of its dual,
`dim(ᘁA) = dim(A)`: there the condition on the traces of all endomorphisms and the condition on
dimensions say the same. -/
theorem isSpherical_iff_forall_leftDim_leftDual
    (hC : ∀ A : C, ∃ (I : Type) (_ : Fintype I) (X : I → C) (π : ∀ i, A ⟶ X i)
      (ι : ∀ i, X i ⟶ A), ∑ i, π i ≫ ι i = 𝟙 A ∧ ∀ i (g : X i ⟶ X i), ∃ c : k, g = c • 𝟙 (X i)) :
    PivotalCategory.IsSpherical C ↔ ∀ A : C, leftDim (ᘁA) = leftDim A :=
  ⟨fun _ A => leftDim_leftDual_of_isSpherical A, fun h =>
    isSpherical_of_forall_leftDim_leftDual k hC fun X _ => h X⟩

end Dimensions

section TwistedLines

/-- Example: on the twisted lines every object has scalar endomorphisms, and the dimensions
decide sphericity. The `χ`-twisted lines are spherical if and only if `χ(g)² = 1` for every `g`:
the line of degree `g` has dimension `χ(g)` and its dual has dimension `χ(g)⁻¹`. -/
theorem isSpherical_tw_iff : PivotalCategory.IsSpherical (Tw k G χ) ↔ ∀ g, χ g * χ g = 1 := by
  rw [isSpherical_iff_forall_leftDim_leftDual k fun A : Tw k G χ =>
    ⟨Unit, inferInstance, fun _ => A, fun _ => 𝟙 A, fun _ => 𝟙 A, by simp,
      fun _ g => ⟨v g, hom_ext (by simp)⟩⟩]
  refine ⟨fun h g => ?_, fun h X => leftDim_leftDual_tw_of_sq h X⟩
  have := congrArg v (h ⟨g⟩)
  rw [leftDim_tw, leftDim_tw, leftDual_as, map_inv] at this
  simp only [v_smul, v_id, smul_eq_mul, mul_one] at this
  rw [← Units.ext_iff] at this
  nth_rewrite 1 [← this]
  exact inv_mul_cancel _

/-- On the twisted lines both traces are multiplicative under the tensor product: the trace of
`f ⊗ g` is the product of the traces, the twist being a character. -/
theorem leftTrace_rightTrace_tensorHom_tw {X Y : Tw k G χ} (f : X ⟶ X) (g : Y ⟶ Y) :
    leftTrace (f ⊗ₘ g) = leftTrace f ≫ leftTrace g ∧
      rightTrace (f ⊗ₘ g) = rightTrace f ≫ rightTrace g := by
  constructor <;> apply hom_ext
  · rw [v_leftTrace, v_comp, v_leftTrace, v_leftTrace, v_tensorHom, tensor_as, map_mul,
      Units.val_mul]
    ring
  · rw [v_rightTrace, v_comp, v_rightTrace, v_rightTrace, v_tensorHom, tensor_as, map_mul,
      mul_inv, Units.val_mul]
    ring

end TwistedLines

section Matrices

open scoped Canon.Models.KMatVec

open Canon.Models.KMatVec in
/-- Example: the rational vector spaces `ℚ^I`, with matrices for morphisms, are spherical by the
condition on dimensions. The identity matrix of `ℚ^I` is the sum over `i` of the products of
the column `E_{i,*}` with the row `E_{*,i}`, morphisms through the unit object `ℚ`, whose
endomorphisms are the scalars; and an object and its dual have the same index set. -/
theorem isSpherical_matVec_of_leftDim :
    (∀ A : Obj ℚ, ∃ (I : Type) (_ : Fintype I) (X : I → Obj ℚ) (π : ∀ i, A ⟶ X i)
      (ι : ∀ i, X i ⟶ A), ∑ i, π i ≫ ι i = 𝟙 A ∧
        ∀ i (g : X i ⟶ X i), ∃ c : ℚ, g = c • 𝟙 (X i)) ∧
      (∀ A : Obj ℚ, leftDim (ᘁA) = leftDim A) ∧ PivotalCategory.IsSpherical (Obj ℚ) := by
  have hC : ∀ A : Obj ℚ, ∃ (I : Type) (_ : Fintype I) (X : I → Obj ℚ) (π : ∀ i, A ⟶ X i)
      (ι : ∀ i, X i ⟶ A), ∑ i, π i ≫ ι i = 𝟙 A ∧
        ∀ i (g : X i ⟶ X i), ∃ c : ℚ, g = c • 𝟙 (X i) := fun A =>
    ⟨A.I, inferInstance, fun _ => 𝟙_ _, fun i => elem i PUnit.unit, fun i => elem PUnit.unit i,
      Canon.Models.KMatVec.hom_ext fun a b => by
        rw [mat_sum]
        simp only [mat_comp, mat_elem, mat_id, sum_unit, and_true, true_and, mul_ite, mul_one,
          mul_zero]
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ b)],
      fun _ g => (bijective_smul_id (k := ℚ)).2 g |>.imp fun _ h => h.symm⟩
  have hdim : ∀ A : Obj ℚ, leftDim (ᘁA) = leftDim A := fun A =>
    Canon.Models.KMatVec.hom_ext fun u v => by
      change mat (ltr (𝟙 (ᘁA))) u v = mat (ltr (𝟙 A)) u v
      rw [mat_ltr, mat_ltr]
      rfl
  exact ⟨hC, hdim, isSpherical_of_forall_leftDim_leftDual ℚ hC fun X _ => hdim X⟩

open Canon.Models.KMatVec in
/-- On the rational vector spaces the right trace of an endomorphism is the trace of
its matrix, and the right dimension of `ℚ^n` is `n`, its ordinary dimension; the plane has
right dimension `2`. -/
theorem rightTrace_matVec_and_rightDim_fin {X : Obj ℚ} (f : X ⟶ X) (n : ℕ) :
    (∀ u v, mat (rightTrace f) u v = ∑ i, mat f i i) ∧
      rightDim (⟨Fin n⟩ : Obj ℚ) = (n : ℚ) • 𝟙 (𝟙_ (Obj ℚ)) ∧
      rightDim (plane : Obj ℚ) = (2 : ℚ) • 𝟙 (𝟙_ (Obj ℚ)) := by
  have h : ∀ m : ℕ, rightDim (⟨Fin m⟩ : Obj ℚ) = (m : ℚ) • 𝟙 (𝟙_ (Obj ℚ)) := fun m =>
    (ltr_eq_rtr (𝟙 (⟨Fin m⟩ : Obj ℚ))).symm.trans (ltr_id_fin m)
  refine ⟨fun u v => mat_rtr f u v, h n, ?_⟩
  have h2 := h 2
  rw [Nat.cast_ofNat] at h2
  exact h2

end Matrices

section SuperLines

/-- The character `-1 ↦ -1` of the group `ℤˣ = {1, -1}` with two elements. -/
def superChar : ℤˣ →* ℚˣ := Units.map (Int.castRingHom ℚ : ℤ →* ℚ)

lemma superChar_neg_one : superChar (-1) = -1 := by
  ext; simp [superChar]

/-- Example: the super-lines. Let the group `ℤˣ = {1, -1}` with two elements twist its lines by
the character `-1 ↦ -1`; these are the simple objects of the super vector spaces `Rep(ℤ/2, z)`
with their spherical structure. The trace of the identity of the odd line is `-1`, its
super-dimension, on either side, and that of the even line is `1`. -/
theorem rightTrace_id_superLines :
    rightTrace (𝟙 (⟨-1⟩ : Tw ℚ ℤˣ superChar)) = (-1 : ℚ) • 𝟙 (𝟙_ _) ∧
      leftTrace (𝟙 (⟨-1⟩ : Tw ℚ ℤˣ superChar)) = (-1 : ℚ) • 𝟙 (𝟙_ _) ∧
      rightTrace (𝟙 (⟨1⟩ : Tw ℚ ℤˣ superChar)) = 𝟙 (𝟙_ _) := by
  refine ⟨hom_ext ?_, hom_ext ?_, hom_ext ?_⟩
  · rw [v_rightTrace, superChar_neg_one, v_smul ℚ, v_id, v_id]; norm_num
  · rw [v_leftTrace, superChar_neg_one, v_smul ℚ, v_id, v_id]; norm_num
  · rw [v_rightTrace]; simp

/-- Example: the same lines with the trivial twist, the simple objects of `Rep(ℤ/2, z)` with the
spherical structure of trivial twist. The trace of the identity of each line is `1`, its
dimension as a vector space. -/
theorem rightTrace_id_trivialTwist (g : ℤˣ) :
    rightTrace (𝟙 (⟨g⟩ : Tw ℚ ℤˣ 1)) = 𝟙 (𝟙_ _) ∧
      leftTrace (𝟙 (⟨g⟩ : Tw ℚ ℤˣ 1)) = 𝟙 (𝟙_ _) := by
  refine ⟨hom_ext ?_, hom_ext ?_⟩
  · rw [v_rightTrace]; simp
  · rw [v_leftTrace]; simp

end SuperLines

section Arrows

/-- The objects of `Ar k V`, the integers. -/
structure Ar (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V]
    [IsCentralScalar k V] : Type where
  /-- The degree. -/ as : ℤ

variable {V : Type} [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]

/-- The elements `c + x` of `k ⊕ V` allowed in degree `d`: scalars `c` in degree `0`,
vectors `x` in degree `1`, and nothing else. -/
def arDeg (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V]
    [IsCentralScalar k V] (d : ℤ) : Submodule k (TrivSqZeroExt k V) where
  carrier := {x | (d ≠ 0 → x.fst = 0) ∧ (d ≠ 1 → x.snd = 0)}
  add_mem' {a b} ha hb := ⟨fun h => by rw [TrivSqZeroExt.fst_add, ha.1 h, hb.1 h, add_zero],
    fun h => by rw [TrivSqZeroExt.snd_add, ha.2 h, hb.2 h, add_zero]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' c x hx := ⟨fun h => by rw [TrivSqZeroExt.fst_smul, hx.1 h, smul_zero],
    fun h => by rw [TrivSqZeroExt.snd_smul, hx.2 h, smul_zero]⟩

namespace Ar

lemma inl_mem {d : ℤ} (h : d = 0) (c : k) :
    (TrivSqZeroExt.inl c : TrivSqZeroExt k V) ∈ arDeg k V d :=
  ⟨fun h' => (h' h).elim, fun _ => rfl⟩

lemma inr_mem {d : ℤ} (h : d = 1) (x : V) :
    (TrivSqZeroExt.inr x : TrivSqZeroExt k V) ∈ arDeg k V d :=
  ⟨fun _ => rfl, fun h' => (h' h).elim⟩

lemma mul_mem {i j l : ℤ} {x y : TrivSqZeroExt k V} (hx : x ∈ arDeg k V i)
    (hy : y ∈ arDeg k V j) (h : i + j = l) : x * y ∈ arDeg k V l := by
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · rw [TrivSqZeroExt.fst_mul]
    by_cases hi : i = 0
    · rw [hy.1 (by omega), mul_zero]
    · rw [hx.1 hi, zero_mul]
  · rw [TrivSqZeroExt.snd_mul]
    have h1 : x.fst • y.snd = 0 := by
      by_cases hj : j = 1
      · rw [hx.1 (by omega), zero_smul]
      · rw [hy.2 hj, smul_zero]
    have h2 : MulOpposite.op y.fst • x.snd = 0 := by
      by_cases hi : i = 1
      · rw [hy.1 (by omega), MulOpposite.op_zero, zero_smul]
      · rw [hx.2 hi, smul_zero]
    rw [h1, h2, add_zero]

lemma mem_of_eq {i j : ℤ} {x : TrivSqZeroExt k V} (hx : x ∈ arDeg k V i) (h : i = j) :
    x ∈ arDeg k V j := h ▸ hx

/-- The category structure: the morphisms from `m` to `n` are the elements of degree
`n - m`, and composition is the product of `k ⊕ V`, in which two vectors multiply to zero. -/
instance : Category (Ar k V) where
  Hom X Y := ↥(arDeg k V (Y.as - X.as))
  id _ := ⟨1, by rw [← TrivSqZeroExt.inl_one]; exact Ar.inl_mem (sub_self _) 1⟩
  comp f g := ⟨f.1 * g.1, Ar.mul_mem f.2 g.2 (by ring)⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

/-- The element of `k ⊕ V` of a morphism. -/
def v {X Y : Ar k V} (f : X ⟶ Y) : TrivSqZeroExt k V := f.1

lemma hom_ext {X Y : Ar k V} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

/-- The morphism with scalar `c` between objects of equal degree. -/
def ofEq {A B : Ar k V} (h : A.as = B.as) (c : k) : A ⟶ B :=
  ⟨TrivSqZeroExt.inl c, inl_mem (by rw [h, sub_self]) c⟩

/-- The isomorphism with scalar `1` between objects of equal degree. -/
def isoOfEq {A B : Ar k V} (h : A.as = B.as) : A ≅ B where
  hom := ofEq h 1
  inv := ofEq h.symm 1
  hom_inv_id := Subtype.ext (by
    change (TrivSqZeroExt.inl 1 : TrivSqZeroExt k V) * TrivSqZeroExt.inl 1 = 1
    rw [TrivSqZeroExt.inl_one, one_mul])
  inv_hom_id := Subtype.ext (by
    change (TrivSqZeroExt.inl 1 : TrivSqZeroExt k V) * TrivSqZeroExt.inl 1 = 1
    rw [TrivSqZeroExt.inl_one, one_mul])

/-- The arrow `x` from an object to the object of the next degree. -/
def arrow {A B : Ar k V} (h : B.as = A.as + 1) (x : V) : A ⟶ B :=
  ⟨TrivSqZeroExt.inr x, inr_mem (by rw [h]; ring) x⟩

@[simp] lemma v_comp {X Y Z : Ar k V} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl
@[simp] lemma v_id (X : Ar k V) : v (𝟙 X) = 1 := rfl
@[simp] lemma v_ofEq {A B : Ar k V} (h : A.as = B.as) (c : k) :
    v (ofEq h c) = TrivSqZeroExt.inl c := rfl
@[simp] lemma v_isoOfEq_hom {A B : Ar k V} (h : A.as = B.as) : v (isoOfEq h).hom = 1 :=
  TrivSqZeroExt.inl_one V
@[simp] lemma v_isoOfEq_inv {A B : Ar k V} (h : A.as = B.as) : v (isoOfEq h).inv = 1 :=
  TrivSqZeroExt.inl_one V

/-- The monoidal structure `m ⊗ n = m + n`, with the product of `k ⊕ V` on morphisms
and identity coherence maps. -/
instance arMonoidalStruct : MonoidalCategoryStruct (Ar k V) where
  tensorObj X Y := ⟨X.as + Y.as⟩
  whiskerLeft X _ _ f := ⟨f.1, mem_of_eq f.2 (by simp)⟩
  whiskerRight f Y := ⟨f.1, mem_of_eq f.2 (by simp)⟩
  tensorHom f g := ⟨f.1 * g.1, mul_mem f.2 g.2 (by simp; ring)⟩
  tensorUnit := ⟨0⟩
  associator X Y Z := isoOfEq (add_assoc X.as Y.as Z.as)
  leftUnitor X := isoOfEq (zero_add X.as)
  rightUnitor X := isoOfEq (add_zero X.as)

@[simp] lemma v_whiskerLeft (X : Ar k V) {Y Z : Ar k V} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] lemma v_whiskerRight {X Y : Ar k V} (f : X ⟶ Y) (Z : Ar k V) : v (f ▷ Z) = v f := rfl
@[simp] lemma v_tensorHom {X₁ Y₁ X₂ Y₂ : Ar k V} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] lemma v_associator_hom (X Y Z : Ar k V) : v (α_ X Y Z).hom = 1 := v_isoOfEq_hom _
@[simp] lemma v_associator_inv (X Y Z : Ar k V) : v (α_ X Y Z).inv = 1 := v_isoOfEq_inv _
@[simp] lemma v_leftUnitor_hom (X : Ar k V) : v (λ_ X).hom = 1 := v_isoOfEq_hom _
@[simp] lemma v_leftUnitor_inv (X : Ar k V) : v (λ_ X).inv = 1 := v_isoOfEq_inv _
@[simp] lemma v_rightUnitor_hom (X : Ar k V) : v (ρ_ X).hom = 1 := v_isoOfEq_hom _
@[simp] lemma v_rightUnitor_inv (X : Ar k V) : v (ρ_ X).inv = 1 := v_isoOfEq_inv _

/-- The monoidal category `Ar k V`. -/
instance : MonoidalCategory (Ar k V) where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp; ring)
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp; ring)
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- `ᘁm = -m`, with unit and counit `1`. -/
instance : LeftRigidCategory (Ar k V) where
  leftDual X :=
    { leftDual := ⟨-X.as⟩
      exact :=
        { coevaluation' := ofEq (by exact (neg_add_cancel X.as).symm) 1
          evaluation' := ofEq (by exact add_neg_cancel X.as) 1
          coevaluation_evaluation' := hom_ext (by simp)
          evaluation_coevaluation' := hom_ext (by simp) } }

@[simp] lemma v_coevaluation (X : Ar k V) : v (η_ (ᘁX) X) = 1 := TrivSqZeroExt.inl_one V
@[simp] lemma v_evaluation (X : Ar k V) : v (ε_ (ᘁX) X) = 1 := TrivSqZeroExt.inl_one V

/-- The pivotal structure with `i_m = 1`. -/
instance : PivotalCategory (Ar k V) where
  pivot X := isoOfEq (by exact (neg_neg X.as).symm)
  pivot_naturality {X Y} f := by
    apply hom_ext
    simp only [leftAdjointMate, v_comp, v_isoOfEq_hom, v_whiskerLeft, v_whiskerRight,
      v_leftUnitor_inv, v_rightUnitor_hom, v_associator_hom, v_coevaluation, v_evaluation]
    ring
  pivot_tensor X Y := by
    apply hom_ext
    simp [leftAdjointMate, leftDualTensorIso, leftDualIso, ExactPairing.tensor_coevaluation,
      ExactPairing.tensor_evaluation, monoidalComp]

@[simp] lemma v_pivot_hom (X : Ar k V) : v (pivot X).hom = 1 := v_isoOfEq_hom _
@[simp] lemma v_pivot_inv (X : Ar k V) : v (pivot X).inv = 1 := v_isoOfEq_inv _

/-- Hom spaces are `k`-modules, composition is bilinear. -/
instance : Preadditive (Ar k V) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(arDeg k V (Y.as - X.as)))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

/-- The `k`-linear structure. -/
instance : Linear k (Ar k V) where
  homModule X Y := inferInstanceAs (Module k ↥(arDeg k V (Y.as - X.as)))
  smul_comp _ _ _ r f g := Subtype.ext (smul_mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (mul_smul_comm r f.1 g.1)

instance : MonoidalPreadditive (Ar k V) :=
  { whiskerLeft_zero := rfl
    zero_whiskerRight := rfl
    whiskerLeft_add := fun _ _ => rfl
    add_whiskerRight := fun _ _ => rfl }

instance : MonoidalLinear k (Ar k V) :=
  { whiskerLeft_smul := fun _ _ _ _ _ => rfl
    smul_whiskerRight := fun _ _ _ _ _ => rfl }

@[simp] lemma v_smul {X Y : Ar k V} (r : k) (f : X ⟶ Y) : v (r • f) = r • v f := rfl

lemma v_leftTrace {X : Ar k V} (f : X ⟶ X) : v (leftTrace f) = v f := by
  simp [leftTrace]

lemma v_rightTrace {X : Ar k V} (f : X ⟶ X) : v (rightTrace f) = v f := by
  simp [rightTrace]

end Ar

/-- The arrows from degree `0` to degree `1`, a copy of `V`. -/
def Ar.arrowₗ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V]
    [IsCentralScalar k V] : V →ₗ[k] ((⟨0⟩ : Ar k V) ⟶ ⟨1⟩) where
  toFun x := Ar.arrow (zero_add 1).symm x
  map_add' x y := Ar.hom_ext (TrivSqZeroExt.inr_add k x y)
  map_smul' c x := Ar.hom_ext (TrivSqZeroExt.inr_smul k c x)

/-- Example: the lines of integer degree with a space `V` of arrows from each degree to the
next, two arrows composing to zero, are spherical: both traces of an endomorphism, a scalar, are
that scalar. -/
theorem isSpherical_ar : PivotalCategory.IsSpherical (Ar k V) :=
  ⟨fun f => Ar.hom_ext (by rw [Ar.v_leftTrace, Ar.v_rightTrace])⟩

/-- Example: in the lines with arrows the endomorphisms of the unit object are the scalars. -/
theorem bijective_smul_id_ar : Function.Bijective fun c : k => c • 𝟙 (𝟙_ (Ar k V)) := by
  refine ⟨fun a b h => ?_, fun s => ⟨(Ar.v s).fst, Ar.hom_ext (TrivSqZeroExt.ext ?_ ?_)⟩⟩
  · simpa using congrArg (fun f => (Ar.v f).fst) h
  · simp
  · rw [Ar.v_smul, Ar.v_id, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_one, smul_zero]
    exact (s.2.2 (by simp)).symm

/-- Non-example: the lines with arrows are an additive spherical category exactly when the
space `V` of arrows is finite dimensional. For `V` of infinite dimension they are spherical and
the endomorphisms of the unit are the scalars, but the morphisms from degree `0` to degree `1`
are not of finite dimension. -/
theorem isAdditiveSpherical_ar_iff : IsAdditiveSpherical (Ar k V) k ↔ FiniteDimensional k V := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.finiteDimensional_hom (⟨0⟩ : Ar k V) ⟨1⟩
    exact FiniteDimensional.of_injective (Ar.arrowₗ k V) fun x y hxy =>
      TrivSqZeroExt.inr_injective (congrArg Ar.v hxy)
  · have : FiniteDimensional k (TrivSqZeroExt k V) := inferInstanceAs (FiniteDimensional k (k × V))
    exact { toIsSpherical := isSpherical_ar
            bijective_smul_id := bijective_smul_id_ar
            finiteDimensional_hom := fun X Y =>
              inferInstanceAs (FiniteDimensional k ↥(arDeg k V (Y.as - X.as))) }

open Polynomial in
/-- Non-example: the rational lines whose arrows are the polynomials are spherical, and the
endomorphisms of their unit are the scalars, but they are not an additive spherical category:
the polynomials are not of finite dimension. -/
theorem not_isAdditiveSpherical_ar_polynomial :
    PivotalCategory.IsSpherical (Ar ℚ ℚ[X]) ∧
      (Function.Bijective fun c : ℚ => c • 𝟙 (𝟙_ (Ar ℚ ℚ[X]))) ∧
      ¬ IsAdditiveSpherical (Ar ℚ ℚ[X]) ℚ :=
  ⟨isSpherical_ar, bijective_smul_id_ar, fun h =>
    Polynomial.not_finite (isAdditiveSpherical_ar_iff.1 h)⟩

/-- Non-example: the lines with one arrow `ε` from each degree to the next, `ε ≫ ε = 0`, are an
additive spherical category, and the trace pairing of the endomorphisms of each object is
nondegenerate, but the category is not nondegenerate: there is no morphism back from degree
`1` to degree `0`, so the arrow `ε` pairs to zero with every morphism. -/
theorem not_isNondegenerateSpherical_ar :
    IsAdditiveSpherical (Ar k k) k ∧ (∀ A : Ar k k, (tracePairing k A A).Nondegenerate) ∧
      ¬ IsNondegenerateSpherical (Ar k k) k := by
  refine ⟨isAdditiveSpherical_ar_iff.2 inferInstance, fun A => ⟨fun f hf => ?_, fun g hg => ?_⟩,
    fun h => ?_⟩
  · have := congrArg Ar.v (hf (𝟙 A))
    rw [tracePairing, LinearMap.mk₂_apply, Category.comp_id, Ar.v_leftTrace] at this
    exact Ar.hom_ext this
  · have := congrArg Ar.v (hg (𝟙 A))
    rw [tracePairing, LinearMap.mk₂_apply, Category.id_comp, Ar.v_leftTrace] at this
    exact Ar.hom_ext this
  · have h0 : Ar.arrowₗ k k 1 = 0 := (h.nondegenerate (⟨0⟩ : Ar k k) ⟨1⟩).1 _ fun g => by
      have hg : g = 0 := Ar.hom_ext (TrivSqZeroExt.ext (g.2.1 (by simp)) (g.2.2 (by simp)))
      rw [hg, map_zero]
    exact one_ne_zero (TrivSqZeroExt.inr_injective (congrArg Ar.v h0))

end Arrows

section Finiteness

variable {C : Type*} [Category C] [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C]

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Characterisation: in an additive spherical category the endomorphisms of an object are an
algebra of finite dimension, so a one-sided inverse of an endomorphism is its inverse. -/
theorem comp_eq_id_comm [IsAdditiveSpherical C k] {A : C} {f g : A ⟶ A} (h : f ≫ g = 𝟙 A) :
    g ≫ f = 𝟙 A := by
  have := IsAdditiveSpherical.finiteDimensional_hom (k := k) A A
  have hinj : Function.Injective (Linear.rightComp k A f) := fun x y hxy => by
    have := congrArg (· ≫ g) hxy
    simpa [h] using this
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj (𝟙 A)
  have hxg : x = g := by
    have := congrArg (· ≫ g) hx
    simpa [h] using this
  rw [← hxg]
  exact hx

/-- In a nondegenerate spherical category the space `A ⟶ B` is at most as large as
`B ⟶ A`: the trace pairing embeds it into the dual of `B ⟶ A`. -/
theorem finrank_hom_le [IsNondegenerateSpherical C k] (A B : C) :
    Module.finrank k (A ⟶ B) ≤ Module.finrank k (B ⟶ A) := by
  have := IsAdditiveSpherical.finiteDimensional_hom (k := k) A B
  have := IsAdditiveSpherical.finiteDimensional_hom (k := k) B A
  have := IsAdditiveSpherical.finiteDimensional_hom (k := k) (𝟙_ C) (𝟙_ C)
  have hE : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 := by
    have hφ : Function.Bijective (LinearMap.toSpanSingleton k (𝟙_ C ⟶ 𝟙_ C) (𝟙 (𝟙_ C))) :=
      IsAdditiveSpherical.bijective_smul_id (C := C) (k := k)
    rw [← (LinearEquiv.ofBijective _ hφ).finrank_eq, Module.finrank_self]
  have hinj : Function.Injective (tracePairing k A B) :=
    LinearMap.ker_eq_bot.1 (LinearMap.separatingLeft_iff_ker_eq_bot.1
      (IsNondegenerateSpherical.nondegenerate A B).1)
  calc Module.finrank k (A ⟶ B)
      ≤ Module.finrank k ((B ⟶ A) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C)) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = Module.finrank k (B ⟶ A) := by rw [Module.finrank_linearMap, hE, mul_one]

/-- Characterisation: in a nondegenerate spherical category the spaces `A ⟶ B` and `B ⟶ A` have
the same dimension, the trace pairing being perfect. This is what nondegeneracy asks beyond the
endomorphisms of single objects (`not_isNondegenerateSpherical_ar`). -/
theorem finrank_hom_comm [IsNondegenerateSpherical C k] (A B : C) :
    Module.finrank k (A ⟶ B) = Module.finrank k (B ⟶ A) :=
  le_antisymm (finrank_hom_le k A B) (finrank_hom_le k B A)

end Finiteness

/-! ### The encoding with right duals

`CategoryTheory.PivotalCategoryB` is a pivotal structure `X ≅ Xᘁᘁ` over Mathlib's right duals,
with its own traces and its own sphericity. In a rigid category the two encodings are compared
through an identification of the two duals of an object. -/

section RightDuals

/-- Two exact pairings of one pair of objects with the same evaluation have the same
coevaluation. -/
lemma coevaluation_eq_of_evaluation_eq {C : Type*} [Category C] [MonoidalCategory C] {X Y : C}
    (p₁ p₂ : ExactPairing X Y)
    (h : @ExactPairing.evaluation _ _ _ X Y p₁ = @ExactPairing.evaluation _ _ _ X Y p₂) :
    @ExactPairing.coevaluation _ _ _ X Y p₁ = @ExactPairing.coevaluation _ _ _ X Y p₂ := by
  have z₁ := @ExactPairing.evaluation_coevaluation'' _ _ _ X Y p₁
  have z₂ := @ExactPairing.coevaluation_evaluation'' _ _ _ X Y p₂
  generalize @ExactPairing.coevaluation _ _ _ X Y p₁ = η₁ at z₁ ⊢
  generalize @ExactPairing.coevaluation _ _ _ X Y p₂ = η₂ at z₂ ⊢
  rw [h] at z₁
  generalize @ExactPairing.evaluation _ _ _ X Y p₂ = ε at z₁ z₂
  calc η₁ = η₁ ⊗≫ X ◁ (Y ◁ η₂ ⊗≫ ε ▷ Y) ⊗≫ 𝟙 _ := by rw [z₂]; monoidal
    _ = 𝟙 _ ⊗≫ (η₁ ▷ 𝟙_ C ≫ (X ⊗ Y) ◁ η₂) ⊗≫ X ◁ ε ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η₂ ≫ η₁ ▷ (X ⊗ Y)) ⊗≫ X ◁ ε ▷ Y ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = η₂ ⊗≫ (η₁ ▷ X ⊗≫ X ◁ ε) ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = η₂ := by rw [z₁]; monoidal

/-- Two exact pairings of one pair of objects with the same coevaluation have the same
evaluation. -/
lemma evaluation_eq_of_coevaluation_eq {C : Type*} [Category C] [MonoidalCategory C] {X Y : C}
    (p₁ p₂ : ExactPairing X Y)
    (h : @ExactPairing.coevaluation _ _ _ X Y p₁ = @ExactPairing.coevaluation _ _ _ X Y p₂) :
    @ExactPairing.evaluation _ _ _ X Y p₁ = @ExactPairing.evaluation _ _ _ X Y p₂ := by
  have z₁ := @ExactPairing.coevaluation_evaluation'' _ _ _ X Y p₁
  have z₂ := @ExactPairing.evaluation_coevaluation'' _ _ _ X Y p₂
  generalize @ExactPairing.evaluation _ _ _ X Y p₁ = ε₁ at z₁ ⊢
  generalize @ExactPairing.evaluation _ _ _ X Y p₂ = ε₂ at z₂ ⊢
  rw [h] at z₁
  generalize @ExactPairing.coevaluation _ _ _ X Y p₂ = η at z₁ z₂
  calc ε₁ = 𝟙 _ ⊗≫ Y ◁ (η ▷ X ⊗≫ X ◁ ε₂) ⊗≫ ε₁ := by rw [z₂]; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ η ▷ X ⊗≫ ((Y ⊗ X) ◁ ε₂ ≫ ε₁ ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ η ▷ X ⊗≫ (ε₁ ▷ (Y ⊗ X) ≫ 𝟙_ C ◁ ε₂) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Y ◁ η ⊗≫ ε₁ ▷ Y) ▷ X ⊗≫ ε₂ := by monoidal
    _ = ε₂ := by rw [z₁]; monoidal

variable {C : Type*} [Category C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
  [PivotalCategoryB C]

/-- The pivot `A ≅ ᘁᘁA` over left duals and the pivot `A ≅ Aᘁᘁ` over right duals agree
at the object `A`. The first makes the left dual `ᘁA` a right dual of `A`, by the coevaluation
`𝟙 ⟶ ᘁᘁA ⊗ ᘁA ≅ A ⊗ ᘁA`; the second makes the right dual `Aᘁ` a left dual of `A`, by the
evaluation `A ⊗ Aᘁ ≅ Aᘁᘁ ⊗ Aᘁ ⟶ 𝟙`. They agree when one isomorphism `θ : ᘁA ≅ Aᘁ` of the two
duals carries the first coevaluation to the coevaluation `𝟙 ⟶ A ⊗ Aᘁ` of the right dual and the
evaluation `A ⊗ ᘁA ⟶ 𝟙` of the left dual to the second evaluation. -/
def PivotsAgree (A : C) : Prop :=
  ∃ θ : (ᘁA : C) ≅ (Aᘁ : C),
    η_ A (Aᘁ : C) = η_ (ᘁ(ᘁA : C) : C) (ᘁA : C) ≫ ((pivot A).inv ⊗ₘ θ.hom) ∧
    (PivotalCategoryB.pivotalIso A).hom ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) =
      A ◁ θ.inv ≫ ε_ (ᘁA : C) A

/-- The two encodings of the duals: where the pivot over left duals and the pivot over right
duals agree, the right trace is the right trace `PivotalCategoryB.rightTrace` of the encoding
with right duals. -/
theorem rightTrace_eq_pivotalCategoryB_rightTrace {A : C} (h : PivotsAgree A) (f : A ⟶ A) :
    rightTrace f = PivotalCategoryB.rightTrace f := by
  obtain ⟨θ, hη, hε⟩ := h
  calc rightTrace f
      = η_ (ᘁ(ᘁA : C) : C) (ᘁA : C) ≫ ((pivot A).inv ⊗ₘ θ.hom) ≫ f ▷ (Aᘁ : C) ≫
          A ◁ θ.inv ≫ ε_ (ᘁA : C) A := by
        rw [rightTrace, MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp, comp_whiskerRight, Category.assoc]
    _ = PivotalCategoryB.rightTrace f := by
        rw [PivotalCategoryB.rightTrace, comp_whiskerRight, Category.assoc, hε, hη,
          Category.assoc]

/-- The two encodings of the duals: where the pivot over left duals and the pivot over right
duals agree, the left trace is the left trace `PivotalCategoryB.leftTrace` of the encoding with
right duals. Here the other halves of the two pairings are needed: a pairing is determined by
its evaluation, and by its coevaluation. -/
theorem leftTrace_eq_pivotalCategoryB_leftTrace {A : C} (h : PivotsAgree A) (f : A ⟶ A) :
    leftTrace f = PivotalCategoryB.leftTrace f := by
  obtain ⟨θ, hη, hε⟩ := h
  have ha : η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ≫ (Aᘁ : C) ◁ (PivotalCategoryB.pivotalIso A).inv =
      η_ (ᘁA : C) A ≫ θ.hom ▷ A :=
    coevaluation_eq_of_evaluation_eq
      (@exactPairingCongrRight C _ _ (Aᘁ : C) A ((Aᘁ : C)ᘁ : C) _ (PivotalCategoryB.pivotalIso A))
      (@exactPairingCongrLeft C _ _ (Aᘁ : C) (ᘁA : C) A _ θ.symm) hε
  have hb : ε_ A (Aᘁ : C) = (Aᘁ : C) ◁ (pivot A).hom ≫ θ.inv ▷ (ᘁ(ᘁA : C) : C) ≫
      ε_ (ᘁ(ᘁA : C) : C) (ᘁA : C) :=
    evaluation_eq_of_coevaluation_eq inferInstance
      (@exactPairingCongr C _ _ A (ᘁ(ᘁA : C) : C) (Aᘁ : C) (ᘁA : C) _ (pivot A) θ.symm)
      (by rw [hη, tensorHom_def']; exact (Category.assoc _ _ _).symm)
  calc leftTrace f
      = η_ (ᘁA : C) A ≫ θ.hom ▷ A ≫ (Aᘁ : C) ◁ f ≫ (Aᘁ : C) ◁ (pivot A).hom ≫
          θ.inv ▷ (ᘁ(ᘁA : C) : C) ≫ ε_ (ᘁ(ᘁA : C) : C) (ᘁA : C) := by
        rw [leftTrace, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
          ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
          MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = PivotalCategoryB.leftTrace f := by
        rw [PivotalCategoryB.leftTrace, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          reassoc_of% ha, hb]

/-- The two encodings of the duals: where the two pivots agree, the left dimension is the
dimension `PivotalCategoryB.dim` of the encoding with right duals. -/
theorem leftDim_eq_pivotalCategoryB_dim {A : C} (h : PivotsAgree A) :
    leftDim A = PivotalCategoryB.dim A :=
  leftTrace_eq_pivotalCategoryB_leftTrace h (𝟙 A)

/-- The two encodings of the duals: when the two pivots agree at every object, the category is
spherical in the encoding with left duals exactly when it is spherical,
`CategoryTheory.IsSpherical`, in the encoding with right duals. -/
theorem isSpherical_iff_isSpherical_pivotalCategoryB (h : ∀ A : C, PivotsAgree A) :
    PivotalCategory.IsSpherical C ↔ CategoryTheory.IsSpherical C := by
  constructor
  · intro hs
    exact ⟨fun {A} f => by
      rw [← leftTrace_eq_pivotalCategoryB_leftTrace (h A),
        ← rightTrace_eq_pivotalCategoryB_rightTrace (h A)]
      exact hs.leftTrace_eq_rightTrace f⟩
  · intro hs
    exact ⟨fun {A} f => by
      rw [leftTrace_eq_pivotalCategoryB_leftTrace (h A),
        rightTrace_eq_pivotalCategoryB_rightTrace (h A)]
      exact hs.leftTrace_eq_rightTrace f⟩

end RightDuals

section TwistedLinesRightDuals

variable {k : Type} [Field k] {G : Type} [Group G] {χ : G →* kˣ}

/-- `gᘁ = g⁻¹`, with unit and counit `1`. -/
instance : RightRigidCategory (Tw k G χ) where
  rightDual X :=
    { rightDual := ⟨X.as⁻¹⟩
      exact :=
        { coevaluation' := ofEq (by exact (mul_inv_cancel X.as).symm) 1
          evaluation' := ofEq (by exact inv_mul_cancel X.as) 1
          coevaluation_evaluation' := hom_ext (by simp)
          evaluation_coevaluation' := hom_ext (by simp) } }

/-- The twisted lines are rigid. -/
instance : RigidCategory (Tw k G χ) where

@[simp] lemma rightDual_as (X : Tw k G χ) : (Xᘁ : Tw k G χ).as = X.as⁻¹ := rfl
@[simp] lemma v_coevaluation_rightDual (X : Tw k G χ) : v (η_ X (Xᘁ : Tw k G χ)) = 1 := rfl
@[simp] lemma v_evaluation_rightDual (X : Tw k G χ) : v (ε_ X (Xᘁ : Tw k G χ)) = 1 := rfl
@[simp] lemma v_coevaluation'_rightDual (X : Tw k G χ) :
    v (@ExactPairing.coevaluation' _ _ _ X (Xᘁ : Tw k G χ) _) = 1 := rfl
@[simp] lemma v_evaluation'_rightDual (X : Tw k G χ) :
    v (@ExactPairing.evaluation' _ _ _ X (Xᘁ : Tw k G χ) _) = 1 := rfl

/-- The pivotal structure over right duals with `i_g = χ(g)⁻¹`. -/
instance : PivotalCategoryB (Tw k G χ) where
  pivotalIso X := isoOfEq (by exact (inv_inv X.as).symm) (χ X.as)⁻¹
  pivotalIso_naturality {X Y} f := by
    apply hom_ext
    simp only [rightAdjointMate, v_comp, v_isoOfEq_hom, v_whiskerLeft, v_whiskerRight,
      v_leftUnitor_hom, v_rightUnitor_inv, v_associator_inv, v_coevaluation_rightDual,
      v_evaluation_rightDual]
    by_cases h : X.as = Y.as
    · rw [h]; ring
    · rw [v_eq_zero f h]; ring
  pivotalIso_tensor X Y := by
    apply hom_ext
    simp [doubleDualTensorHom, rightAdjointMate, rightDualTensorIso, rightDualIso,
      ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation, monoidalComp]
    exact mul_comm _ _

@[simp] lemma v_pivotalIso_hom (X : Tw k G χ) :
    v (PivotalCategoryB.pivotalIso X).hom = ↑(χ X.as)⁻¹ := rfl
@[simp] lemma v_pivotalIso_inv (X : Tw k G χ) :
    v (PivotalCategoryB.pivotalIso X).inv = χ X.as := by
  change ((((χ X.as)⁻¹)⁻¹ : kˣ) : k) = _
  rw [inv_inv]

/-- On the lines twisted by `χ` the two pivots agree: the pivot `χ(g)` over the left
duals and the pivot `χ(g)⁻¹` over the right duals, both duals of `g` being `g⁻¹`, are matched
by the scalar `χ(g)` between the two duals. -/
theorem pivotsAgree_tw (X : Tw k G χ) : PivotsAgree X :=
  ⟨isoOfEq rfl (χ X.as), hom_ext (by simp), hom_ext (by simp)⟩

/-- On the lines twisted by `χ` the two pivots agree at every object, the traces of the
encoding with right duals are those of the encoding with left duals, and their scalars,
computed from the loops over the right duals themselves, are `f χ(g)` on the left and
`χ(g)⁻¹ f` on the right. -/
theorem pivotalCategoryB_leftTrace_rightTrace_tw {X : Tw k G χ} (f : X ⟶ X) :
    PivotsAgree X ∧ PivotalCategoryB.leftTrace f = leftTrace f ∧
      PivotalCategoryB.rightTrace f = rightTrace f ∧
      v (PivotalCategoryB.leftTrace f) = v f * χ X.as ∧
      v (PivotalCategoryB.rightTrace f) = ↑(χ X.as)⁻¹ * v f :=
  ⟨pivotsAgree_tw X, (leftTrace_eq_pivotalCategoryB_leftTrace (pivotsAgree_tw X) f).symm,
    (rightTrace_eq_pivotalCategoryB_rightTrace (pivotsAgree_tw X) f).symm,
    by simp [PivotalCategoryB.leftTrace, mul_comm],
    by simp [PivotalCategoryB.rightTrace, mul_comm]⟩

/-- In `Q2` the two loops through `1_2` of the encoding with right duals have the
values of `leftTrace_rightTrace_two`: `2` closed on the left and `1/2` closed on the right. -/
theorem pivotalCategoryB_leftTrace_rightTrace_two :
    PivotalCategoryB.leftTrace (𝟙 two) = leftTrace (𝟙 two) ∧
      PivotalCategoryB.leftTrace (𝟙 two) = (2 : ℚ) • 𝟙 (𝟙_ Q2) ∧
      PivotalCategoryB.rightTrace (𝟙 two) = rightTrace (𝟙 two) ∧
      PivotalCategoryB.rightTrace (𝟙 two) = (1 / 2 : ℚ) • 𝟙 (𝟙_ Q2) := by
  rw [← leftTrace_eq_pivotalCategoryB_leftTrace (pivotsAgree_tw two),
    ← rightTrace_eq_pivotalCategoryB_rightTrace (pivotsAgree_tw two)]
  exact ⟨rfl, leftTrace_rightTrace_two.1, rfl, leftTrace_rightTrace_two.2⟩

/-- On the twisted lines the two notions of sphericity hold together, exactly when
`χ² = 1`. -/
theorem isSpherical_pivotalCategoryB_tw_iff :
    (CategoryTheory.IsSpherical (Tw k G χ) ↔ PivotalCategory.IsSpherical (Tw k G χ)) ∧
      (CategoryTheory.IsSpherical (Tw k G χ) ↔ ∀ g, χ g * χ g = 1) :=
  ⟨(isSpherical_iff_isSpherical_pivotalCategoryB pivotsAgree_tw).symm,
    (isSpherical_iff_isSpherical_pivotalCategoryB pivotsAgree_tw).symm.trans isSpherical_tw_iff⟩

end TwistedLinesRightDuals

section TensorCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C]
  [Abelian C] [MonoidalPreadditive C]

/-- Agreement with the definition by dimensions, with no semisimplicity: in an abelian pivotal
category, linear over an algebraically closed field and with finite dimensional endomorphism
spaces, as every tensor category is, the traces of all endomorphisms agree if and only if every
object has the dimension of its dual, `dim(ᘁA) = dim(A)`. -/
theorem isSpherical_iff_forall_leftDim_leftDual_abelian (k : Type*) [Field k] [IsAlgClosed k]
    [Linear k C] [MonoidalLinear k C] (hfin : ∀ A : C, FiniteDimensional k (A ⟶ A)) :
    PivotalCategory.IsSpherical C ↔ ∀ A : C, leftDim (ᘁA) = leftDim A :=
  ⟨fun _ A => leftDim_leftDual_of_isSpherical A, fun h =>
    PivotalCategory.isSpherical_of_forall_leftDim_eq_rightDim k hfin fun A => by
      rw [← leftDim_leftDual A, h A]⟩

/-- Characterisation: on a short exact sequence the dimension on either side is additive, so in a
tensor category the condition on dimensions need only be asked of the simple objects. -/
theorem leftDim_rightDim_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    leftDim S.X₂ = leftDim S.X₁ + leftDim S.X₃ ∧ rightDim S.X₂ = rightDim S.X₁ + rightDim S.X₃ :=
  ⟨PivotalCategory.leftTrace_shortExact hS (by simp) (by simp),
    PivotalCategory.rightTrace_shortExact hS (by simp) (by simp)⟩

end TensorCategory

section Sweedler

open Hopf (IsPivotalElem Sweedler)

variable (k : Type) [Field k]

/-- The left duals of the representations of Sweedler's algebra `H₄`: the dual spaces,
made left duals by the action of the grouplike `g`. -/
@[instance_reducible]
def sweedlerLeftRigid : LeftRigidCategory (Hopf.FDRep k (Sweedler k)) where
  leftDual M :=
    { leftDual := Mᘁ
      exact := exactPairingCongrRight
        (Hopf.FDRep.pivotalIso (g := (Sweedler.g : Sweedler k))
          ⟨Sweedler.isGroupLikeElem_g, fun a => by
            rw [Sweedler.antipode_antipode_eq_conj, Sweedler.antipode_g]⟩ M) }

attribute [local instance] sweedlerLeftRigid

/-- Example: the representations of Sweedler's four dimensional Hopf algebra `H₄`, with the
pivotal structure given by left multiplication by its grouplike element `g`, form a spherical
category, the two traces of `f` being `Tr (g f)` and `Tr (g⁻¹ f)` with `g = g⁻¹`. This pivotal
category is not semisimple, and the two dimensional representation has dimension `0`. -/
theorem exists_isSpherical_sweedler :
    ∃ _ : PivotalCategory (Hopf.FDRep k (Sweedler k)),
      PivotalCategory.IsSpherical (Hopf.FDRep k (Sweedler k)) ∧
        leftDim (⟨Fin 2 → k, Sweedler.rep⟩ : Hopf.FDRep k (Sweedler k)) = 0 := by
  have hg : IsPivotalElem k (Sweedler.g : Sweedler k) :=
    ⟨Sweedler.isGroupLikeElem_g, fun a => by
      rw [Sweedler.antipode_antipode_eq_conj, Sweedler.antipode_g]⟩
  let : RigidCategory (Hopf.FDRep k (Sweedler k)) := {}
  let P := Hopf.FDRep.pivotalCategory hg
  let φ : MonoidalCategory.PivotalStructure (Hopf.FDRep k (Sweedler k)) :=
    { iso := Hopf.FDRep.pivotalIso hg
      naturality := Hopf.FDRep.pivotalIso_hom_naturality hg
      tensor := Hopf.FDRep.pivotalIso_hom_tensor hg }
  let := φ.toPivotalCategory
  refine ⟨φ.toPivotalCategory, ?_, ?_⟩
  all_goals
    have hagree : ∀ A : Hopf.FDRep k (Sweedler k), PivotsAgree A := fun A =>
      ⟨φ.leftRightDualIso A,
        Eq.trans (coevaluation_eq_of_evaluation_eq
          (inferInstance : ExactPairing A (Aᘁ : Hopf.FDRep k (Sweedler k)))
          (@exactPairingCongr _ _ _ A _ (Aᘁ : Hopf.FDRep k (Sweedler k)) (ᘁA) _ (φ.pivotLeft A)
            (φ.leftRightDualIso A).symm) (by
              change ε_ A Aᘁ = (Aᘁ : Hopf.FDRep k (Sweedler k)) ◁ (φ.pivotLeft A).hom ≫
                (φ.leftRightDualIso A).inv ▷ _ ≫ ε_ _ (ᘁA : Hopf.FDRep k (Sweedler k))
              rw [whisker_exchange_assoc, φ.whisker_pivotLeft_ev, ← comp_whiskerRight_assoc,
                Iso.inv_hom_id, id_whiskerRight, Category.id_comp])) (by
          rw [tensorHom_def']
          exact Category.assoc _ _ _),
        by
          rw [← φ.whisker_leftRightDualIso_ev, ← MonoidalCategory.whiskerLeft_comp_assoc,
            Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
          rfl⟩
  · refine (isSpherical_iff_isSpherical_pivotalCategoryB hagree).2
      ((Hopf.FDRep.isSpherical_iff hg).2 fun M f => ?_)
    rw [Sweedler.antipode_g]
  · rw [leftDim_eq_pivotalCategoryB_dim (hagree _)]
    refine (Hopf.FDRep.leftTrace_eq hg _).trans ?_
    rw [Hopf.FDRep.id_val, Hopf.quantumTraceB, LinearMap.comp_id, Sweedler.antipode_g]
    change LinearMap.trace k (Fin 2 → k) (Sweedler.rep Sweedler.g) •
      𝟙 (𝟙_ (Hopf.FDRep k (Sweedler k))) = 0
    rw [Sweedler.trace_rep_g, zero_smul]

end Sweedler

end CategoryTheory.SphericalSanity
