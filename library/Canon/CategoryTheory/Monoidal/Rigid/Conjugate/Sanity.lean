import Canon.CategoryTheory.Monoidal.Rigid.Conjugate
import Canon.CategoryTheory.Monoidal.Spherical.Basic.Sanity
import Canon.TensorCat.StarOperation
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section

namespace CategoryTheory.ConjugateSanity

open MonoidalCategory Limits

universe v u

section Abstract

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

theorem dagger_whiskerLeft [IsDaggerMonoidal C] (X : C) {Y Z : C} (f : Y ⟶ Z) :
    (X ◁ f)† = X ◁ f† := by
  rw [← id_tensorHom, IsDaggerMonoidal.dagger_tensorHom, DaggerCategory.dagger_id, id_tensorHom]

theorem dagger_whiskerRight [IsDaggerMonoidal C] {Y Z : C} (f : Y ⟶ Z) (X : C) :
    (f ▷ X)† = f† ▷ X := by
  rw [← tensorHom_id, IsDaggerMonoidal.dagger_tensorHom, DaggerCategory.dagger_id, tensorHom_id]

omit [MonoidalCategory C] in
theorem dagger_iso_hom {X Y : C} (e : X ≅ Y) [IsUnitary e.hom] : e.hom† = e.inv := by
  calc e.hom† = e.inv ≫ e.hom ≫ e.hom† := by simp
    _ = e.inv := by rw [IsUnitary.hom_dagger_id, Category.comp_id]

omit [MonoidalCategory C] in
theorem dagger_iso_inv {X Y : C} (e : X ≅ Y) [IsUnitary e.hom] : e.inv† = e.hom := by
  rw [← dagger_iso_hom, DaggerCategory.dagger_dagger]

/-- The adjoint of one conjugate equation is the other zigzag law. -/
theorem dagger_zigzag [IsDaggerMonoidal C] {A B : C} {f : 𝟙_ C ⟶ A ⊗ B} {g : 𝟙_ C ⟶ B ⊗ A}
    (h : B ◁ f ≫ (α_ B A B).inv ≫ g† ▷ B = (ρ_ B).hom ≫ (λ_ B).inv) :
    g ▷ B ≫ (α_ B A B).hom ≫ B ◁ f† = (λ_ B).hom ≫ (ρ_ B).inv := by
  have h' := congrArg (fun k => k†) h
  simp only [DaggerCategory.dagger_comp, dagger_whiskerLeft, dagger_whiskerRight,
    DaggerCategory.dagger_dagger, dagger_iso_hom, dagger_iso_inv, Category.assoc] at h'
  exact h'

/-- Agreement (conjugate equations): a solution `(r, r̄)` makes `X̄` a left dual of `X` in
Mathlib's sense, with unit `r` and counit `r̄*`. -/
theorem exists_exactPairing_of_conjugateEquations [IsDaggerMonoidal C] {X Xbar : C}
    {r : 𝟙_ C ⟶ Xbar ⊗ X} {rbar : 𝟙_ C ⟶ X ⊗ Xbar} (h : ConjugateEquations r rbar) :
    ∃ P : ExactPairing Xbar X, P.coevaluation' = r ∧ P.evaluation' = rbar† :=
  ⟨{ coevaluation' := r, evaluation' := rbar†, coevaluation_evaluation' := h.1,
     evaluation_coevaluation' := dagger_zigzag h.2 }, rfl, rfl⟩

/-- Characterisation (duality via conjugates is two-sided): a solution of the conjugate equations
also makes `X̄` a right dual of `X`, with unit `r̄` and counit `r*`. -/
theorem exists_rightPairing_of_conjugateSolution [IsDaggerMonoidal C] {X : C}
    (s : ConjugateSolution X) :
    ∃ Q : ExactPairing X s.conj, Q.coevaluation' = s.rbar ∧ Q.evaluation' = s.r† :=
  ⟨{ coevaluation' := s.rbar, evaluation' := s.r†,
     coevaluation_evaluation' := s.conjugateEquations.2,
     evaluation_coevaluation' := dagger_zigzag s.conjugateEquations.1 }, rfl, rfl⟩

/-- Characterisation: the conjugate of a solution of the conjugate equations is a two-sided
dual. -/
theorem nonempty_twoSidedDual_of_conjugateSolution [IsDaggerMonoidal C] {X : C}
    (s : ConjugateSolution X) : Nonempty (TwoSidedDual X) :=
  ⟨⟨s.conj, (exists_exactPairing_of_conjugateEquations s.conjugateEquations).choose,
    (exists_rightPairing_of_conjugateSolution s).choose⟩⟩

omit [DaggerCategory C] in
/-- Characterisation: a two-sided dual makes `X` both left and right dualisable. -/
theorem twoSidedDual_hasLeftDual_hasRightDual {X : C} (D : TwoSidedDual X) :
    Nonempty (HasLeftDual X) ∧ Nonempty (HasRightDual X) :=
  ⟨⟨{ leftDual := D.obj, exact := D.leftPairing }⟩,
    ⟨{ rightDual := D.obj, exact := D.rightPairing }⟩⟩

omit [DaggerCategory C] in
/-- Degenerate: the unit object is its own two-sided dual. -/
theorem nonempty_twoSidedDual_unit : Nonempty (TwoSidedDual (𝟙_ C)) :=
  ⟨{ obj := 𝟙_ C, leftPairing := exactPairingUnit, rightPairing := exactPairingUnit }⟩

/-- Characterisation: a category with conjugates is rigid on both sides. -/
theorem hasLeftDual_hasRightDual_of_hasConjugates [IsDaggerMonoidal C] [HasConjugates C]
    (X : C) : Nonempty (HasLeftDual X) ∧ Nonempty (HasRightDual X) :=
  let s := (HasConjugates.nonempty_conjugateSolution X).some
  twoSidedDual_hasLeftDual_hasRightDual (nonempty_twoSidedDual_of_conjugateSolution s).some

section Linear

variable [Preadditive C] [Linear ℂ C]

/-- The zero solution `(X, 0, 0)` of a zero object. -/
def zeroSolution {X : C} (hX : IsZero X) : ConjugateSolution X where
  conj := X
  r := 0
  rbar := 0
  conjugateEquations :=
    ⟨(hX.of_iso (ρ_ X)).eq_of_src _ _, (hX.of_iso (ρ_ X)).eq_of_src _ _⟩

omit [Linear ℂ C] in
/-- Degenerate: the zero solution of a zero object is normalized, with `r* r = 0`. -/
theorem zeroSolution_isNormalized {X : C} (hX : IsZero X) :
    (zeroSolution hX).IsNormalized ∧ (zeroSolution hX).r ≫ (zeroSolution hX).r† = 0 := by
  simp [zeroSolution, ConjugateSolution.IsNormalized]

/-- Degenerate: the zero solution of a zero object is standard (the empty decomposition). -/
theorem zeroSolution_isStandard {X : C} (hX : IsZero X) : (zeroSolution hX).IsStandard :=
  ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, hX.eq_of_src _ _⟩,
    ⟨fun i => i.elim0, fun i => i.elim0, hX.eq_of_src _ _⟩,
    (Finset.sum_eq_zero fun i _ => i.elim0).symm⟩

omit [MonoidalCategory C] [Linear ℂ C] in
/-- Degenerate (completeness): the empty family decomposes `X` iff `X` is a zero object, since
`Σ_∅ w_i* w_i = 0` must equal `id_X`. -/
theorem isIsometricDecomposition_empty_iff (X : C) :
    IsIsometricDecomposition (X := X) (Y := (Fin.elim0 : Fin 0 → C)) (fun i => i.elim0) ↔
      IsZero X := by
  unfold IsIsometricDecomposition
  simp [IsZero.iff_id_eq_zero, eq_comm]

/-- Characterisation: for a simple object (`End X = ℂ`), a normalized solution is standard
(one summand, `w = w̄ = id`). -/
theorem isStandard_of_simple {X : C} (hX : Function.Bijective fun c : ℂ => c • 𝟙 X)
    (s : ConjugateSolution X) (hs : s.IsNormalized) : s.IsStandard :=
  ⟨1, fun _ => X, fun _ => s, fun _ => 𝟙 X, fun _ => 𝟙 s.conj, fun _ => hX, fun _ => hs,
    ⟨fun _ => by simp, fun i j h => absurd (Subsingleton.elim i j) h, by simp⟩,
    ⟨fun _ => by simp, fun i j h => absurd (Subsingleton.elim i j) h, by simp⟩, by simp⟩

omit [MonoidalCategory C] in
/-- Characterisation: in a star category the adjoint of `0` is `0`. -/
theorem dagger_zero [IsStarCategory C] {X Y : C} : (0 : X ⟶ Y)† = 0 := by
  simpa using IsStarCategory.dagger_smul (C := C) (0 : ℂ) (0 : X ⟶ Y)

/-- Characterisation: for a positive ∗-operation, `r* r ≠ 0` for every solution of the conjugate
equations of a nonzero object (`d(X) > 0`). -/
theorem comp_dagger_ne_zero [IsPositiveStar C] [MonoidalPreadditive C] {X : C}
    (hX : ¬ IsZero X) (s : ConjugateSolution X) : s.r ≫ s.r† ≠ 0 := by
  intro h
  have hr := IsPositiveStar.eq_zero_of_comp_dagger_eq_zero s.r h
  have h1 := s.conjugateEquations.1
  rw [hr, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at h1
  apply hX
  rw [IsZero.iff_id_eq_zero]
  have e : 𝟙 X = (ρ_ X).inv ≫ ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (λ_ X).hom := by simp
  rw [e, ← h1]
  simp

end Linear

end Abstract

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C] (k : Type) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Agreement: a non-degenerate spherical category (Barrett–Westbury) is a non-degenerate pivotal
category. -/
theorem isNondegeneratePivotal_of_spherical [PivotalCategory.IsNondegenerateSpherical C k] :
    IsNondegeneratePivotal C k :=
  ⟨fun A B => PivotalCategory.IsNondegenerateSpherical.nondegenerate A B⟩

/-- Characterisation (right separation): if `tr(f ≫ g) = 0` for every `f : X ⟶ Y`, then
`g = 0`. -/
theorem eq_zero_of_leftTrace_comp [IsNondegeneratePivotal C k] {X Y : C} (g : Y ⟶ X)
    (h : ∀ f : X ⟶ Y, PivotalCategory.leftTrace (f ≫ g) = 0) : g = 0 :=
  (IsNondegeneratePivotal.nondegenerate (C := C) (k := k) X Y).2 g fun f => by
    simpa [PivotalCategory.tracePairing] using h f

/-- Characterisation (left separation): if `tr(f ≫ g) = 0` for every `g : Y ⟶ X`, then
`f = 0`. -/
theorem eq_zero_of_leftTrace_comp' [IsNondegeneratePivotal C k] {X Y : C} (f : X ⟶ Y)
    (h : ∀ g : Y ⟶ X, PivotalCategory.leftTrace (f ≫ g) = 0) : f = 0 :=
  (IsNondegeneratePivotal.nondegenerate (C := C) (k := k) X Y).1 f fun g => by
    simpa [PivotalCategory.tracePairing] using h g

/-- Degenerate: in a non-degenerate pivotal category, an object all of whose endomorphisms have
zero left trace is a zero object (pair `id_X` against every `g`). -/
theorem isZero_of_leftTrace [IsNondegeneratePivotal C k] (X : C)
    (h : ∀ g : X ⟶ X, PivotalCategory.leftTrace g = 0) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  exact eq_zero_of_leftTrace_comp' k (𝟙 X) fun g => by rw [Category.id_comp]; exact h g

end Pivotal

section Twisted

open SphericalSanity PivotalCategory

/-- Instance (model): the twisted graded lines `Tw k G χ` of `Spherical.Basic.Sanity` (`ᘁg = g⁻¹`,
pivotal structure `i_g = χ(g)`) form a non-degenerate pivotal category for every character `χ`:
`Θ(f, g) = χ(a) f g`. -/
theorem isNondegeneratePivotal_tw {k : Type} [Field k] {G : Type} [Group G] (χ : G →* kˣ) :
    IsNondegeneratePivotal (Tw k G χ) k where
  nondegenerate A B := by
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
      · exact hom_ext (v_eq_zero g h)

/-- Instance (model): `Q2` (the twist `χ = id` on `ℚˣ`) is a non-degenerate pivotal category
that is not spherical, so it is not reached through `isNondegeneratePivotal_of_spherical`. -/
theorem isNondegeneratePivotal_q2_not_isSpherical :
    IsNondegeneratePivotal Q2 ℚ ∧ ¬ PivotalCategory.IsSpherical Q2 :=
  ⟨isNondegeneratePivotal_tw _, not_isSpherical_q2⟩

end Twisted

/-- The hom space, `ℂ` in equal degrees and `0` otherwise. -/
def homSpace (a b : ℤ) : Submodule ℂ ℂ := if a = b then ⊤ else ⊥

theorem mem_homSpace {a b : ℤ} {z : ℂ} : z ∈ homSpace a b ↔ (a ≠ b → z = 0) := by
  unfold homSpace; split_ifs with h <;> simp [h]

theorem mul_mem {a b c : ℤ} {x y : ℂ} (hx : x ∈ homSpace a b) (hy : y ∈ homSpace b c) :
    x * y ∈ homSpace a c := by
  rw [mem_homSpace] at *
  intro h
  by_cases h1 : a = b
  · rw [hy fun e => h (h1.trans e), mul_zero]
  · rw [hx h1, zero_mul]

theorem tensor_mem {a b c d : ℤ} {x y : ℂ} (hx : x ∈ homSpace a b) (hy : y ∈ homSpace c d) :
    x * y ∈ homSpace (a + c) (b + d) := by
  rw [mem_homSpace] at *
  intro h
  by_cases h1 : a = b
  · rw [hy fun e => h (by rw [h1, e]), mul_zero]
  · rw [hx h1, zero_mul]

theorem eq_mem {a b : ℤ} (h : a = b) (x : ℂ) : x ∈ homSpace a b :=
  mem_homSpace.2 fun h' => absurd h h'

theorem star_mem {a b : ℤ} {x : ℂ} (hx : x ∈ homSpace a b) : star x ∈ homSpace b a := by
  rw [mem_homSpace] at *
  intro h
  rw [hx (Ne.symm h), star_zero]

theorem whiskerLeft_mem (a : ℤ) {b c : ℤ} {x : ℂ} (hx : x ∈ homSpace b c) :
    x ∈ homSpace (a + b) (a + c) := by
  simpa using tensor_mem (eq_mem rfl 1) hx

theorem whiskerRight_mem {b c : ℤ} {x : ℂ} (hx : x ∈ homSpace b c) (a : ℤ) :
    x ∈ homSpace (b + a) (c + a) := by
  simpa using tensor_mem hx (eq_mem rfl 1)

/-- An object of graded lines, its degree. -/
structure ZL where
  /-- The degree. -/
  as : ℤ

/-- The line of degree `a`. -/
abbrev L (a : ℤ) : ZL := ⟨a⟩

/-- Composition multiplies scalars. -/
instance ZL.categoryStruct : CategoryStruct ZL where
  Hom X Y := homSpace X.as Y.as
  id _ := ⟨1, eq_mem rfl 1⟩
  comp f g := ⟨Subtype.val f * Subtype.val g, mul_mem (Subtype.property f) (Subtype.property g)⟩

namespace ZL

/-- The scalar of a morphism. -/
def v {X Y : ZL} (f : X ⟶ Y) : ℂ := Subtype.val (p := fun z => z ∈ homSpace X.as Y.as) f

theorem hom_ext {X Y : ZL} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

theorem hom_ext_iff {X Y : ZL} {f g : X ⟶ Y} : f = g ↔ v f = v g :=
  ⟨fun h => h ▸ rfl, hom_ext⟩

theorem v_eq_zero {X Y : ZL} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 :=
  mem_homSpace.1 (Subtype.property (p := fun z => z ∈ homSpace X.as Y.as) f) h

@[simp] theorem v_id (X : ZL) : v (𝟙 X) = 1 := rfl
@[simp] theorem v_comp {X Y Z : ZL} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl

/-- Graded lines form a category. -/
instance category : Category ZL where
  id_comp _ := hom_ext (by simp)
  comp_id _ := hom_ext (by simp)
  assoc _ _ _ := hom_ext (by simp [mul_assoc])

/-- The hom spaces are abelian groups. -/
instance preadditive : Preadditive ZL where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSpace X.as Y.as))
  add_comp _ _ _ f f' g := hom_ext (add_mul (v f) (v f') (v g))
  comp_add _ _ _ f g g' := hom_ext (mul_add (v f) (v g) (v g'))

@[simp] theorem v_zero (X Y : ZL) : v (0 : X ⟶ Y) = 0 := rfl
@[simp] theorem v_add {X Y : ZL} (f g : X ⟶ Y) : v (f + g) = v f + v g := rfl

/-- The hom spaces are complex vector spaces. -/
instance linear : Linear ℂ ZL where
  homModule X Y := inferInstanceAs (Module ℂ (homSpace X.as Y.as))
  smul_comp _ _ _ c f g := hom_ext (mul_assoc c (v f) (v g))
  comp_smul _ _ _ f c g := hom_ext (mul_left_comm (v f) c (v g))

@[simp] theorem v_smul {X Y : ZL} (c : ℂ) (f : X ⟶ Y) : v (c • f) = c * v f := rfl

/-- The morphism with scalar `1` between lines of equal degree. -/
def isoOfEq {X Y : ZL} (h : X.as = Y.as) : X ≅ Y where
  hom := ⟨1, eq_mem h 1⟩
  inv := ⟨1, eq_mem h.symm 1⟩
  hom_inv_id := hom_ext (mul_one (1 : ℂ))
  inv_hom_id := hom_ext (mul_one (1 : ℂ))

/-- The tensor product adds degrees and multiplies scalars. -/
instance monoidalStruct : MonoidalCategoryStruct ZL where
  tensorObj X Y := ⟨X.as + Y.as⟩
  whiskerLeft X _ _ f := ⟨v f, whiskerLeft_mem X.as (Subtype.property f)⟩
  whiskerRight f Y := ⟨v f, whiskerRight_mem (Subtype.property f) Y.as⟩
  tensorHom f g := ⟨v f * v g, tensor_mem (Subtype.property f) (Subtype.property g)⟩
  tensorUnit := ⟨0⟩
  associator X Y Z := isoOfEq (add_assoc X.as Y.as Z.as)
  leftUnitor X := isoOfEq (zero_add X.as)
  rightUnitor X := isoOfEq (add_zero X.as)

@[simp] theorem v_whiskerLeft (X : ZL) {Y Z : ZL} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] theorem v_whiskerRight {X Y : ZL} (f : X ⟶ Y) (Z : ZL) : v (f ▷ Z) = v f := rfl
@[simp] theorem v_tensorHom {X₁ Y₁ X₂ Y₂ : ZL} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] theorem v_associator_hom (X Y Z : ZL) : v (α_ X Y Z).hom = 1 := rfl
@[simp] theorem v_associator_inv (X Y Z : ZL) : v (α_ X Y Z).inv = 1 := rfl
@[simp] theorem v_leftUnitor_hom (X : ZL) : v (λ_ X).hom = 1 := rfl
@[simp] theorem v_leftUnitor_inv (X : ZL) : v (λ_ X).inv = 1 := rfl
@[simp] theorem v_rightUnitor_hom (X : ZL) : v (ρ_ X).hom = 1 := rfl
@[simp] theorem v_rightUnitor_inv (X : ZL) : v (ρ_ X).inv = 1 := rfl

/-- Graded lines form a monoidal category. -/
instance monoidal : MonoidalCategory ZL where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp [mul_left_comm, mul_assoc])
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp [mul_assoc])
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- `⊗` is bilinear. -/
instance monoidalPreadditive : MonoidalPreadditive ZL where
  whiskerLeft_zero := hom_ext (by simp)
  zero_whiskerRight := hom_ext (by simp)
  whiskerLeft_add _ _ := hom_ext (by simp)
  add_whiskerRight _ _ := hom_ext (by simp)

/-- The dagger is complex conjugation. -/
instance dagger : DaggerCategory ZL where
  dagger f := ⟨star (v f), star_mem (Subtype.property f)⟩
  dagger_id _ := hom_ext (show star (1 : ℂ) = 1 from star_one ℂ)
  dagger_comp f g := hom_ext (star_mul (v f) (v g))
  dagger_dagger f := hom_ext (star_star (v f))

@[simp] theorem v_dagger {X Y : ZL} (f : X ⟶ Y) : v f† = star (v f) := rfl

/-- Graded lines are dagger monoidal. -/
instance isDaggerMonoidal : IsDaggerMonoidal ZL where
  dagger_tensorHom _ _ := hom_ext (by simp)
  isUnitary_associator _ _ _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩
  isUnitary_leftUnitor _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩
  isUnitary_rightUnitor _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩

/-- `r : 𝟙 ⟶ L (-a) ⊗ L a` with scalar `z`. -/
def cup (a : ℤ) (z : ℂ) : 𝟙_ ZL ⟶ L (-a) ⊗ L a := ⟨z, eq_mem (neg_add_cancel a).symm z⟩

/-- `r̄ : 𝟙 ⟶ L a ⊗ L (-a)` with scalar `z`. -/
def cupBar (a : ℤ) (z : ℂ) : 𝟙_ ZL ⟶ L a ⊗ L (-a) := ⟨z, eq_mem (add_neg_cancel a).symm z⟩

@[simp] theorem v_cup (a : ℤ) (z : ℂ) : v (cup a z) = z := rfl
@[simp] theorem v_cupBar (a : ℤ) (z : ℂ) : v (cupBar a z) = z := rfl

/-- The scalar form of the first conjugate equation. -/
theorem v_eq₁ {X : ZL} (s : ConjugateSolution X) : v s.r * star (v s.rbar) = 1 := by
  simpa using congrArg v s.conjugateEquations.1

/-- A normalized solution in `ZL` has `|r| = 1`. -/
theorem v_r_of_isNormalized {X : ZL} (s : ConjugateSolution X) (hn : s.IsNormalized) :
    v s.r * star (v s.r) = 1 := by
  have e1 := v_eq₁ s
  have e2 : v s.r * star (v s.r) = v s.rbar * star (v s.rbar) := by
    simpa only [v_comp, v_dagger] using congrArg v hn
  have e3 : star (v s.r) * v s.rbar = 1 := by
    simpa only [star_mul', star_star, star_one] using congrArg star e1
  have hx : (v s.r * star (v s.r)) * (v s.r * star (v s.r)) = 1 := by
    linear_combination (star (v s.r) * v s.rbar) * e1 + e3 + (v s.r * star (v s.r)) * e2
  have hc : v s.r * star (v s.r) = (Complex.normSq (v s.r) : ℂ) := Complex.mul_conj (v s.r)
  rw [hc] at hx ⊢
  have hn' : Complex.normSq (v s.r) * Complex.normSq (v s.r) = 1 := by exact_mod_cast hx
  rcases mul_self_eq_one_iff.1 hn' with h | h
  · rw [h]; simp
  · linarith [Complex.normSq_nonneg (v s.r)]

end ZL

open ZL

/-- Test (model): in graded lines, `(r, r̄) = (z, w)` solves the conjugate equations for
`L a` and `L (-a)` iff `z w̄ = 1`. -/
theorem conjugateEquations_iff (a : ℤ) (z w : ℂ) :
    ConjugateEquations (cup a z) (cupBar a w) ↔ z * star w = 1 := by
  simp only [ConjugateEquations, hom_ext_iff, v_comp, v_whiskerLeft, v_whiskerRight, v_dagger,
    v_associator_inv, v_rightUnitor_hom, v_leftUnitor_inv, v_cup, v_cupBar, one_mul, mul_one]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have := congrArg star h
  simp only [star_mul', star_star, star_one] at this
  rw [mul_comm]; exact this

/-- Test (model): `L (-1)` is a conjugate of `L 1`. -/
theorem isConjugate_L_one : IsConjugate (L 1) (L (-1)) :=
  ⟨cup 1 1, cupBar 1 1, (conjugateEquations_iff 1 1 1).2 (by simp)⟩

/-- Non-instance (model): `L 1` is not a conjugate of itself. -/
theorem not_isConjugate_L_one_self : ¬ IsConjugate (L 1) (L 1) := by
  rintro ⟨r, rbar, h1, -⟩
  have hr : v r = 0 := v_eq_zero r (show (0 : ℤ) ≠ 1 + 1 by norm_num)
  have := congrArg v h1
  simp [hr] at this

/-- Instance (model): graded lines have conjugates (`L a ↦ L (-a)`, `r = r̄ = 1`). -/
theorem hasConjugates_ZL : HasConjugates ZL :=
  ⟨fun X => ⟨⟨L (-X.as), cup X.as 1, cupBar X.as 1, (conjugateEquations_iff _ 1 1).2 (by simp)⟩⟩⟩

/-- The solution `(L (-a), 1, 1)`. -/
def sol1 (a : ℤ) : ConjugateSolution (L a) :=
  ⟨L (-a), cup a 1, cupBar a 1, (conjugateEquations_iff a 1 1).2 (by simp)⟩

/-- The solution `(L (-1), 2, 1/2)`. -/
def sol2 : ConjugateSolution (L 1) :=
  ⟨L (-1), cup 1 2, cupBar 1 2⁻¹, (conjugateEquations_iff 1 2 2⁻¹).2 (by norm_num)⟩

/-- Instance (model): `(L (-a), 1, 1)` is normalized. -/
theorem sol1_isNormalized (a : ℤ) : (sol1 a).IsNormalized :=
  hom_ext (by simp [sol1])

/-- Non-instance (model): the solution `(L (-1), 2, 1/2)` is not normalized. -/
theorem not_sol2_isNormalized : ¬ sol2.IsNormalized := by
  intro h
  have := congrArg v h
  simp only [sol2, v_comp, v_dagger, v_cup, v_cupBar, star_inv₀, star_ofNat] at this
  norm_num at this

/-- Non-instance (model, completeness): the empty family is not an isometric decomposition of the
nonzero line `L 0`, as `Σ_∅ w_i* w_i = 0 ≠ id`. -/
theorem not_isIsometricDecomposition_empty_L_zero :
    ¬ IsIsometricDecomposition (X := L 0) (Y := (Fin.elim0 : Fin 0 → ZL)) (fun i => i.elim0) := by
  rintro ⟨-, -, h⟩
  simpa using congrArg v h

/-- Every `L a` is simple. -/
theorem simple_L (a : ℤ) : Function.Bijective fun c : ℂ => c • 𝟙 (L a) :=
  ⟨fun c c' h => by simpa using congrArg v h, fun f => ⟨v f, hom_ext (by simp)⟩⟩

/-- Characterisation (model): in graded lines every standard solution is normalized. -/
theorem isNormalized_of_isStandard {X : ZL} (s : ConjugateSolution X) (hs : s.IsStandard) :
    s.IsNormalized := by
  obtain ⟨n, Xi, sol, w, wbar, -, hnorm, ⟨hw1, hw2, hw3⟩, ⟨hb1, -, -⟩, hr⟩ := hs
  have hw1' : ∀ i, v (w i) * star (v (w i)) = 1 := fun i => by
    simpa using congrArg v (hw1 i)
  obtain rfl : n = 1 := by
    rcases n with _ | _ | n
    · have := congrArg v hw3
      simp at this
    · rfl
    · exfalso
      have h01 := congrArg v (hw2 0 1 fun h => by simpa using congrArg Fin.val h)
      simp only [v_comp, v_dagger, v_zero, mul_eq_zero, star_eq_zero] at h01
      rcases h01 with h | h
      · have := hw1' 0; simp [h] at this
      · have := hw1' 1; simp [h] at this
  rw [Fin.sum_univ_one] at hr
  have hA := v_r_of_isNormalized (sol 0) (hnorm 0)
  have hB : v (wbar 0) * star (v (wbar 0)) = 1 := by simpa using congrArg v (hb1 0)
  have hW := hw1' 0
  have hv : v s.r = v (sol 0).r * (v (wbar 0) * v (w 0)) := by rw [hr]; rfl
  have hR : v s.r * star (v s.r) = 1 := by
    rw [hv, star_mul', star_mul']
    linear_combination (v (wbar 0) * star (v (wbar 0)) * (v (w 0) * star (v (w 0)))) * hA +
      (v (w 0) * star (v (w 0))) * hB + hW
  have e1 := v_eq₁ s
  have e3 : star (v s.r) * v s.rbar = 1 := by
    simpa only [star_mul', star_star, star_one] using congrArg star e1
  apply hom_ext
  simp only [v_comp, v_dagger]
  linear_combination (1 + v s.rbar * star (v s.rbar)) * hR - (star (v s.r) * v s.rbar) * e1 - e3

/-- Instance (model): complex conjugation is a positive ∗-operation on graded lines. -/
theorem isPositiveStar_ZL : IsPositiveStar ZL where
  dagger_add _ _ := hom_ext (by simp)
  dagger_smul _ _ := hom_ext (by simp)
  eq_zero_of_comp_dagger_eq_zero f h := hom_ext (by simpa using congrArg v h)

open SphericalSanity in
/-- `Q2` is a non-degenerate pivotal category; its objects
are lines, so this is the rank-1 witness only. -/
theorem isNondegPivotal_q2 : IsNondegeneratePivotal Q2 ℚ := isNondegeneratePivotal_tw _

/-- Witness: the line `L 1` of `ZL` has the two-sided dual `L (-1)`, an object different from
`L 1` (which is not self-dual), with unit and counit the scalar `1` on both sides (left pairing
`(r, r̄*)`, right pairing `(r̄, r*)`).
Catalogue: qt-def-two-sided-dual-object. -/
def twoSidedDual_prepWitness : TwoSidedDual (L 1) where
  obj := L (-1)
  leftPairing :=
    { coevaluation' := cup 1 1
      evaluation' := (cupBar 1 1)†
      coevaluation_evaluation' := (sol1 1).conjugateEquations.1
      evaluation_coevaluation' := dagger_zigzag (sol1 1).conjugateEquations.2 }
  rightPairing :=
    { coevaluation' := cupBar 1 1
      evaluation' := (cup 1 1)†
      coevaluation_evaluation' := (sol1 1).conjugateEquations.2
      evaluation_coevaluation' := dagger_zigzag (sol1 1).conjugateEquations.1 }

/-- Witness: the solution `(L (-1), r = 2, r̄ = 1/2)` of the conjugate equations of the nonzero
line `L 1`; its conjugate `L (-1)` differs from `L 1`, and it is not normalized
(`not_sol2_isNormalized`).
Catalogue: qt-def-solution-of-the-conjugate-equations. -/
def conjSol_prepWitness : ConjugateSolution (L 1) :=
  ⟨L (-1), cup 1 2, cupBar 1 2⁻¹, (conjugateEquations_iff 1 2 2⁻¹).2 (by norm_num)⟩

/-- Witness: graded lines `ZL` have conjugates, `L a ↦ L (-a)` with `r = r̄ = 1`; every object is
nonzero and `L a` is not its own conjugate for `a ≠ 0`.
Catalogue: qt-def-category-with-conjugates. -/
theorem hasConjugates_prepWitness : HasConjugates ZL :=
  ⟨fun X => ⟨⟨L (-X.as), cup X.as 1, cupBar X.as 1, (conjugateEquations_iff _ 1 1).2 (by simp)⟩⟩⟩

/-- Witness: complex conjugation on the hom spaces `ℂ` of `ZL` is a ∗-operation: additive and
antilinear (`(c f)* = c̄ f*`, with `c̄ ≠ c` for non-real `c`).
Catalogue: qt-def-star-category-structure. -/
theorem isStarCat_prepWitness : IsStarCategory ZL where
  dagger_add _ _ := hom_ext (by simp)
  dagger_smul _ _ := hom_ext (by simp)

/-- Witness: complex conjugation on `ZL` is a positive ∗-operation (`f f* = |f|² = 0` forces
`f = 0`), on a category with nonzero morphisms.
Catalogue: qt-def-positivity-of-a-star-structure. -/
theorem isPosStar_prepWitness : IsPositiveStar ZL where
  dagger_add _ _ := hom_ext (by simp)
  dagger_smul _ _ := hom_ext (by simp)
  eq_zero_of_comp_dagger_eq_zero f h := hom_ext (by simpa using congrArg v h)

open SphericalSanity in
/-- Witness: `Vec_{ℤ/2}` over `ℂ` (two non-isomorphic simple objects `1`, `g`, `g ⊗ g = 1`) with
the trivial pivotal structure is a non-degenerate pivotal category.
Catalogue: qt-def-non-degenerate-pivotal-category. -/
theorem vecZ2_prepWitness :
    IsNondegeneratePivotal (Tw ℂ (Multiplicative (ZMod 2)) 1) ℂ :=
  isNondegeneratePivotal_tw 1

section RigidAgreement

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

omit [MonoidalCategory C] in
/-- `a⁻¹ ≫ f ≫ b` is the identity iff `f = a ≫ b⁻¹`. -/
theorem inv_comp_comp_hom_eq_id_iff {P Q A : C} (a : P ≅ A) (b : Q ≅ A) (f : P ⟶ Q) :
    a.inv ≫ f ≫ b.hom = 𝟙 A ↔ f = a.hom ≫ b.inv := by
  constructor
  · intro h
    calc f = a.hom ≫ (a.inv ≫ f ≫ b.hom) ≫ b.inv := by simp
      _ = a.hom ≫ b.inv := by rw [h, Category.id_comp]
  · rintro rfl
    simp

/-- Agreement (Baez–Dolan, rigid monoidal category): `X` has a right dual in Mathlib's sense
(`HasRightDual X`, an `ExactPairing X Xᘁ`) iff there are an object `X*` and maps
`i_X : 𝟙 ⟶ X ⊗ X*`, `e_X : X* ⊗ X ⟶ 𝟙` whose triangle composites
`X ≅ 𝟙 ⊗ X ⟶ X ⊗ X* ⊗ X ⟶ X ⊗ 𝟙 ≅ X` and `X* ≅ X* ⊗ 𝟙 ⟶ X* ⊗ X ⊗ X* ⟶ 𝟙 ⊗ X* ≅ X*` are
identities.
Catalogue: qt-def-rigid-monoidal-category. -/
theorem hasRightDual_agreement (X : C) :
    Nonempty (HasRightDual X) ↔ ∃ (Y : C) (i : 𝟙_ C ⟶ X ⊗ Y) (e : Y ⊗ X ⟶ 𝟙_ C),
      (λ_ X).inv ≫ (i ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e) ≫ (ρ_ X).hom = 𝟙 X ∧
        (ρ_ Y).inv ≫ (Y ◁ i ≫ (α_ Y X Y).inv ≫ e ▷ Y) ≫ (λ_ Y).hom = 𝟙 Y := by
  simp only [inv_comp_comp_hom_eq_id_iff]
  constructor
  · rintro ⟨D⟩
    exact ⟨D.rightDual, η_ X D.rightDual, ε_ X D.rightDual,
      ExactPairing.evaluation_coevaluation X D.rightDual,
      ExactPairing.coevaluation_evaluation X D.rightDual⟩
  · rintro ⟨Y, i, e, h1, h2⟩
    exact ⟨{ rightDual := Y, exact := ⟨i, e, h2, h1⟩ }⟩

/-- Agreement (Baez–Dolan, rigid monoidal category): a right rigid category in Mathlib's sense is
one in which every object `X` has a dual `X*` with unit, counit and both triangle identities.
Catalogue: qt-def-rigid-monoidal-category. -/
theorem rightRigidCategory_agreement :
    Nonempty (RightRigidCategory C) ↔ ∀ X : C, ∃ (Y : C) (i : 𝟙_ C ⟶ X ⊗ Y) (e : Y ⊗ X ⟶ 𝟙_ C),
      (λ_ X).inv ≫ (i ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e) ≫ (ρ_ X).hom = 𝟙 X ∧
        (ρ_ Y).inv ≫ (Y ◁ i ≫ (α_ Y X Y).inv ≫ e ▷ Y) ≫ (λ_ Y).hom = 𝟙 Y := by
  refine ⟨fun ⟨_⟩ X => (hasRightDual_agreement X).1 ⟨inferInstance⟩, fun h => ?_⟩
  exact ⟨{ rightDual := fun X => ((hasRightDual_agreement X).2 (h X)).some }⟩

end RigidAgreement

section LeftDualOnly

attribute [local instance] endofunctorMonoidalCategory

/-- Non-example: an object with a left dual need not have a two-sided dual. Among the endofunctors
of the chain `false < true` (tensor product: composition), the constant functor at `true` has the
constant functor at `false` as a left dual, the pairing being the adjunction between them, but it
has no right dual: the evaluation of one would have a component `true ⟶ false`. -/
theorem exists_exactPairing_isEmpty_twoSidedDual :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (X Y : C),
      Nonempty (ExactPairing Y X) ∧ IsEmpty (TwoSidedDual X) := by
  refine ⟨Bool ⥤ Bool, inferInstance, inferInstance, (Functor.const Bool).obj true,
    (Functor.const Bool).obj false, ⟨?_⟩, ⟨fun D => ?_⟩⟩
  · exact
      { coevaluation' := { app := fun b => homOfLE (Bool.le_true b) }
        evaluation' := { app := fun b => homOfLE (Bool.false_le b) }
        coevaluation_evaluation' := by ext; apply Subsingleton.elim
        evaluation_coevaluation' := by ext; apply Subsingleton.elim }
  · exact absurd (show true ≤ false from leOfHom (D.rightPairing.evaluation'.app false))
      (by decide)

end LeftDualOnly

section StarOperations

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- The dagger of a dagger category over `ℂ` is additive and conjugate-homogeneous exactly when it
is a `∗`-operation, no tensor product being considered. -/
theorem isStarCategory_iff_exists_starOperation :
    IsStarCategory C ↔
      ∃ S : TensorCat.StarOperation C none, ∀ {X Y : C} (f : X ⟶ Y), S.dagger f = f† := by
  refine ⟨fun _ => ⟨{
    dagger :=
      { toFun := fun f => f†
        map_add' := IsStarCategory.dagger_add
        map_smul' := IsStarCategory.dagger_smul }
    dagger_comp := DaggerCategory.dagger_comp
    dagger_dagger := DaggerCategory.dagger_dagger
    dagger_tensorHom := fun _ hm => nomatch hm }, fun _ => rfl⟩,
    fun ⟨S, h⟩ => ⟨fun f g => ?_, fun c f => ?_⟩⟩
  · rw [← h, ← h, ← h, map_add]
  · rw [← h, ← h, map_smulₛₗ]
    rfl

/-- On a monoidal category a `∗`-operation also commutes with the tensor product of morphisms,
which `IsStarCategory` does not ask. -/
theorem exists_starOperation_some_iff (M : MonoidalCategory C) :
    (∃ S : TensorCat.StarOperation C (some M), ∀ {X Y : C} (f : X ⟶ Y), S.dagger f = f†) ↔
      IsStarCategory C ∧ ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), (f ⊗ₘ g)† = f† ⊗ₘ g† := by
  rw [isStarCategory_iff_exists_starOperation]
  refine ⟨fun ⟨S, h⟩ => ⟨⟨{
    toDaggerCategory := S.toDaggerCategory
    dagger_tensorHom := fun _ hm => nomatch hm }, h⟩, fun f g => ?_⟩, fun ⟨⟨S, h⟩, ht⟩ => ⟨{
    toDaggerCategory := S.toDaggerCategory
    dagger_tensorHom := fun m hm _ _ _ _ f g => ?_ }, h⟩⟩
  · rw [← h, ← h, ← h, S.dagger_tensorHom M rfl]
  · obtain rfl : M = m := Option.some.inj hm
    rw [h, h, h, ht]

end StarOperations

end CategoryTheory.ConjugateSanity
