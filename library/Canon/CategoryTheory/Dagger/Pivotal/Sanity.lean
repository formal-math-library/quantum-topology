import Canon.CategoryTheory.Dagger.Pivotal
import Canon.Lemmas.CategoryTheory.Dagger.DualUnitary
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CategoryTheory.DaggerPivotalSanity

open MonoidalCategory PivotalCategory

universe v u

/-- Characterisation (Lemma 7.6, with (c) as the definition): in a dagger pivotal category the
pivotal structure is the canonical morphism (7.1). -/
theorem pivot_hom_eq_daggerPivot {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [DaggerCategory C] [LeftRigidCategory C] [PivotalCategory C] [IsDaggerPivotal C] (A : C) :
    (pivot A).hom = daggerPivot A := by
  rw [daggerPivot, IsDaggerPivotal.dagger_coevaluation, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]
  simp

noncomputable section

/-- The parameters of the test model. -/
structure Par where
  /-- Cup scalar base: `η_a = r ^ a`. -/
  r : ℂ
  /-- Pivot scalar base: `i_a = e ^ a`. -/
  e : ℂ
  /-- Braiding scalar base: `c_{a,b} = q ^ (a b)`. -/
  q : ℂ
  /-- Trace weight base: `Tr^x f = w ^ x f`. -/
  w : ℂ
  hr : r ≠ 0
  he : e ≠ 0
  hq : q ≠ 0
  hw : w ≠ 0

/-- An object of graded lines, its degree. -/
structure GL (p : Par) where
  /-- The degree. -/
  as : ℤ

/-- A morphism of graded lines, a scalar between lines of equal degree. -/
structure GL.Hom {p : Par} (X Y : GL p) where
  /-- Morphisms preserve the degree. -/
  eq : X.as = Y.as
  /-- The scalar. -/
  val : ℂ

/-- Composition multiplies scalars. -/
instance GL.categoryStruct (p : Par) : CategoryStruct (GL p) where
  Hom := GL.Hom
  id _ := ⟨rfl, 1⟩
  comp f g := ⟨(GL.Hom.eq f).trans (GL.Hom.eq g), GL.Hom.val f * GL.Hom.val g⟩

namespace GL

variable {p : Par}

/-- The scalar of a morphism. -/
def v {X Y : GL p} (f : X ⟶ Y) : ℂ := GL.Hom.val f

/-- The morphism with scalar `z`. -/
def mk' {X Y : GL p} (h : X.as = Y.as) (z : ℂ) : X ⟶ Y := GL.Hom.mk h z

theorem v_eq {X Y : GL p} (f : X ⟶ Y) : X.as = Y.as := GL.Hom.eq f

theorem hom_ext' {X Y : GL p} : ∀ {f g : GL.Hom X Y}, f.val = g.val → f = g
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem hom_ext {X Y : GL p} {f g : X ⟶ Y} (h : v f = v g) : f = g := hom_ext' h

@[simp] theorem v_mk' {X Y : GL p} (h : X.as = Y.as) (z : ℂ) : v (mk' h z) = z := rfl
@[simp] theorem v_id (X : GL p) : v (𝟙 X) = 1 := rfl
@[simp] theorem v_comp {X Y Z : GL p} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl

/-- Graded lines form a category. -/
instance category : Category (GL p) where
  id_comp _ := hom_ext (by simp)
  comp_id _ := hom_ext (by simp)
  assoc _ _ _ := hom_ext (by simp [mul_assoc])

/-- The isomorphism with scalar `1` between lines of equal degree. -/
def isoOfEq {X Y : GL p} (h : X.as = Y.as) : X ≅ Y where
  hom := mk' h 1
  inv := mk' h.symm 1
  hom_inv_id := hom_ext (by simp)
  inv_hom_id := hom_ext (by simp)

/-- The tensor product adds degrees and multiplies scalars. -/
instance monoidalStruct : MonoidalCategoryStruct (GL p) where
  tensorObj X Y := ⟨X.as + Y.as⟩
  whiskerLeft X _ _ f := mk' (congrArg (X.as + ·) (v_eq f)) (v f)
  whiskerRight f Y := mk' (congrArg (· + Y.as) (v_eq f)) (v f)
  tensorHom f g := mk' (congrArg₂ (· + ·) (v_eq f) (v_eq g)) (v f * v g)
  tensorUnit := ⟨0⟩
  associator X Y Z := isoOfEq (add_assoc X.as Y.as Z.as)
  leftUnitor X := isoOfEq (zero_add X.as)
  rightUnitor X := isoOfEq (add_zero X.as)

@[simp] theorem tensorObj_as (X Y : GL p) : (X ⊗ Y).as = X.as + Y.as := rfl
@[simp] theorem tensorUnit_as : (𝟙_ (GL p)).as = 0 := rfl
@[simp] theorem v_whiskerLeft (X : GL p) {Y Z : GL p} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] theorem v_whiskerRight {X Y : GL p} (f : X ⟶ Y) (Z : GL p) : v (f ▷ Z) = v f := rfl
@[simp] theorem v_tensorHom {X₁ Y₁ X₂ Y₂ : GL p} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] theorem v_associator_hom (X Y Z : GL p) : v (α_ X Y Z).hom = 1 := rfl
@[simp] theorem v_associator_inv (X Y Z : GL p) : v (α_ X Y Z).inv = 1 := rfl
@[simp] theorem v_leftUnitor_hom (X : GL p) : v (λ_ X).hom = 1 := rfl
@[simp] theorem v_leftUnitor_inv (X : GL p) : v (λ_ X).inv = 1 := rfl
@[simp] theorem v_rightUnitor_hom (X : GL p) : v (ρ_ X).hom = 1 := rfl
@[simp] theorem v_rightUnitor_inv (X : GL p) : v (ρ_ X).inv = 1 := rfl

/-- Graded lines form a monoidal category. -/
instance monoidal : MonoidalCategory (GL p) where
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

/-- The dagger is the complex conjugate of the scalar. -/
instance dagger : DaggerCategory (GL p) where
  dagger f := mk' (v_eq f).symm (star (v f))
  dagger_id _ := hom_ext (by simp)
  dagger_comp _ _ := hom_ext (by simp [mul_comm])
  dagger_dagger _ := hom_ext (by simp)

@[simp] theorem v_dagger {X Y : GL p} (f : X ⟶ Y) : v f† = star (v f) := rfl

/-- Graded lines are dagger monoidal. -/
instance isDaggerMonoidal : IsDaggerMonoidal (GL p) where
  dagger_tensorHom _ _ := hom_ext (by simp)
  isUnitary_associator _ _ _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩
  isUnitary_leftUnitor _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩
  isUnitary_rightUnitor _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩

/-- Scalars slide along wires. -/
instance isSpacial : IsSpacial (GL p) where
  slide _ _ := hom_ext (by simp)

/-- The pairing of `ᘁX = -X` with `X`: cup `r ^ deg X`, cap `(r ^ deg X)⁻¹`. -/
@[instance_reducible] def pairing (X : GL p) : ExactPairing (⟨-X.as⟩ : GL p) X where
  coevaluation' := mk' (neg_add_cancel X.as).symm (p.r ^ X.as)
  evaluation' := mk' (add_neg_cancel X.as) (p.r ^ X.as)⁻¹
  coevaluation_evaluation' := hom_ext (by simp [zpow_ne_zero X.as p.hr])
  evaluation_coevaluation' := hom_ext (by simp [zpow_ne_zero X.as p.hr])

/-- Graded lines are left rigid (Selinger: right autonomous). -/
instance leftRigid : LeftRigidCategory (GL p) where
  leftDual X := { leftDual := ⟨-X.as⟩, exact := pairing X }

@[simp] theorem leftDual_as (X : GL p) : (ᘁX).as = -X.as := rfl
@[simp] theorem v_coev (X : GL p) : v (η_ (ᘁX) X) = p.r ^ X.as := rfl
@[simp] theorem v_ev (X : GL p) : v (ε_ (ᘁX) X) = (p.r ^ X.as)⁻¹ := rfl

theorem v_leftAdjointMate {X Y : GL p} [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y) :
    v (ᘁf) = v (η_ (ᘁX) X) * v f * v (ε_ (ᘁY) Y) := by
  simp only [leftAdjointMate, v_comp, v_whiskerLeft, v_whiskerRight, v_leftUnitor_inv,
    v_associator_hom, v_rightUnitor_hom]
  ring

/-- The pivotal structure `i_a = e ^ a`. -/
instance pivotal : PivotalCategory (GL p) where
  pivot A :=
    { hom := mk' (neg_neg A.as).symm (p.e ^ A.as)
      inv := mk' (neg_neg A.as) (p.e ^ A.as)⁻¹
      hom_inv_id := hom_ext (by simp [zpow_ne_zero A.as p.he])
      inv_hom_id := hom_ext (by simp [zpow_ne_zero A.as p.he]) }
  pivot_naturality {A B} f := by
    obtain ⟨a⟩ := A
    obtain ⟨b⟩ := B
    obtain rfl : a = b := v_eq f
    have := p.hr
    apply hom_ext
    simp [v_leftAdjointMate, zpow_neg]
    field_simp
  pivot_tensor A B := by
    have := p.hr
    have := p.he
    apply hom_ext
    simp [v_leftAdjointMate, leftDualTensorIso, leftDualIso, ExactPairing.tensor_coevaluation,
      ExactPairing.tensor_evaluation, monoidalComp, zpow_add₀ p.hr, zpow_add₀ p.he, zpow_neg]
    field_simp

@[simp] theorem v_pivot_hom (A : GL p) : v (pivot A).hom = p.e ^ A.as := rfl
@[simp] theorem v_pivot_inv (A : GL p) : v (pivot A).inv = (p.e ^ A.as)⁻¹ := rfl

/-- The braiding `X ⊗ Y ⟶ Y ⊗ X` with scalar `q ^ (deg X * deg Y)`. -/
instance braided : BraidedCategory (GL p) where
  braiding X Y :=
    { hom := mk' (add_comm X.as Y.as) (p.q ^ (X.as * Y.as))
      inv := mk' (add_comm Y.as X.as) (p.q ^ (-(X.as * Y.as)))
      hom_inv_id := hom_ext (by
        simp only [v_comp, v_mk', v_id, zpow_neg]; exact mul_inv_cancel₀ (zpow_ne_zero _ p.hq))
      inv_hom_id := hom_ext (by
        simp only [v_comp, v_mk', v_id, zpow_neg]; exact inv_mul_cancel₀ (zpow_ne_zero _ p.hq)) }
  braiding_naturality_right _ _ _ f := hom_ext (by simp [v_eq f, mul_comm])
  braiding_naturality_left f _ := hom_ext (by simp [v_eq f, mul_comm])
  hexagon_forward _ _ _ := hom_ext (by simp [mul_add, zpow_add₀ p.hq])
  hexagon_reverse X Y Z := hom_ext (by
    simp only [v_comp, v_whiskerLeft, v_whiskerRight, v_associator_inv, v_mk', tensorObj_as]
    rw [add_mul, zpow_add₀ p.hq]; ring)

@[simp] theorem v_braiding_hom (X Y : GL p) : v (β_ X Y).hom = p.q ^ (X.as * Y.as) := rfl

theorem v_braidedTwist (A : GL p) :
    v (braidedTwist A) = p.e ^ A.as * p.r ^ A.as * p.r ^ A.as * p.q ^ (A.as * A.as) := by
  simp [braidedTwist, zpow_neg]
  ring

/-- The right trace `Tr^X f = w ^ deg X · f`. -/
def rightTrace (p : Par) : RightTrace (GL p) where
  trace X A B f := mk' (by
      have h : A.as + X.as = B.as + X.as := v_eq f
      exact add_right_cancel h) (p.w ^ X.as * v f)
  tightening _ _ _ _ _ _ _ _ := hom_ext (by simp only [v_comp, v_mk', v_whiskerRight]; ring)
  sliding {X Y A B} f g := by
    obtain ⟨x⟩ := X
    obtain ⟨y⟩ := Y
    obtain rfl : y = x := v_eq g
    exact hom_ext (by simp only [v_comp, v_mk', v_whiskerLeft]; ring)
  vanishing_unit _ := hom_ext (by simp)
  vanishing_tensor _ _ _ _ _ := hom_ext (by simp [zpow_add₀ p.hw]; ring)
  strength _ _ _ _ _ _ _ := hom_ext (by simp; ring)

/-- The left trace `Tr^X f = w ^ deg X · f`. -/
def leftTrace (p : Par) : LeftTrace (GL p) where
  trace X A B f := mk' (by
      have h : X.as + A.as = X.as + B.as := v_eq f
      exact add_left_cancel h) (p.w ^ X.as * v f)
  tightening _ _ _ _ _ _ _ _ := hom_ext (by simp only [v_comp, v_mk', v_whiskerLeft]; ring)
  sliding {X Y A B} f g := by
    obtain ⟨x⟩ := X
    obtain ⟨y⟩ := Y
    obtain rfl : y = x := v_eq g
    exact hom_ext (by simp only [v_comp, v_mk', v_whiskerRight]; ring)
  vanishing_unit _ := hom_ext (by simp)
  vanishing_tensor _ _ _ _ _ := hom_ext (by simp [zpow_add₀ p.hw]; ring)
  strength _ _ _ _ _ _ _ := hom_ext (by simp; ring)

@[simp] theorem v_rightTrace (X : GL p) {A B : GL p} (f : A ⊗ X ⟶ B ⊗ X) :
    v ((rightTrace p).trace X f) = p.w ^ X.as * v f := rfl
@[simp] theorem v_leftTrace (X : GL p) {A B : GL p} (f : X ⊗ A ⟶ X ⊗ B) :
    v ((leftTrace p).trace X f) = p.w ^ X.as * v f := rfl

end GL

open GL

/-- All parameters `1` (trivial cups, pivot, braiding and trace weight). -/
def pOne : Par := ⟨1, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero⟩
/-- Real cups `r = 2`, trivial pivot and braiding, trace weight `w = 2`. -/
def pTwo : Par := ⟨2, 1, 1, 2, two_ne_zero, one_ne_zero, one_ne_zero, two_ne_zero⟩
/-- Complex cups `r = i`, trivial pivot and braiding. -/
def pCupI : Par := ⟨Complex.I, 1, 1, 1, Complex.I_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero⟩
/-- Trivial cups, sign pivot `e = -1`. -/
def pSign : Par := ⟨1, -1, 1, 1, one_ne_zero, by norm_num, one_ne_zero, one_ne_zero⟩
/-- Trivial cups and pivot, unitary braiding `q = i`, trace weight `w = i`. -/
def pI : Par := ⟨1, 1, Complex.I, Complex.I, one_ne_zero, one_ne_zero, Complex.I_ne_zero,
  Complex.I_ne_zero⟩
/-- Super lines, braiding `q = -1` (a symmetry). -/
def pSuper : Par := ⟨1, 1, -1, 1, one_ne_zero, one_ne_zero, by norm_num, one_ne_zero⟩
/-- Trivial cups and pivot, non-unitary braiding `q = 2`. -/
def pQTwo : Par := ⟨1, 1, 2, 1, one_ne_zero, one_ne_zero, two_ne_zero, one_ne_zero⟩

@[simp] theorem pOne_r : pOne.r = 1 := rfl
@[simp] theorem pOne_e : pOne.e = 1 := rfl
@[simp] theorem pOne_q : pOne.q = 1 := rfl
@[simp] theorem pOne_w : pOne.w = 1 := rfl
@[simp] theorem pTwo_r : pTwo.r = 2 := rfl
@[simp] theorem pTwo_e : pTwo.e = 1 := rfl
@[simp] theorem pTwo_q : pTwo.q = 1 := rfl
@[simp] theorem pTwo_w : pTwo.w = 2 := rfl
@[simp] theorem pCupI_r : pCupI.r = Complex.I := rfl
@[simp] theorem pCupI_e : pCupI.e = 1 := rfl
@[simp] theorem pCupI_q : pCupI.q = 1 := rfl
@[simp] theorem pCupI_w : pCupI.w = 1 := rfl
@[simp] theorem pSign_r : pSign.r = 1 := rfl
@[simp] theorem pSign_e : pSign.e = -1 := rfl
@[simp] theorem pSign_q : pSign.q = 1 := rfl
@[simp] theorem pSign_w : pSign.w = 1 := rfl
@[simp] theorem pI_r : pI.r = 1 := rfl
@[simp] theorem pI_e : pI.e = 1 := rfl
@[simp] theorem pI_q : pI.q = Complex.I := rfl
@[simp] theorem pI_w : pI.w = Complex.I := rfl
@[simp] theorem pSuper_r : pSuper.r = 1 := rfl
@[simp] theorem pSuper_e : pSuper.e = 1 := rfl
@[simp] theorem pSuper_q : pSuper.q = -1 := rfl
@[simp] theorem pSuper_w : pSuper.w = 1 := rfl
@[simp] theorem pQTwo_r : pQTwo.r = 1 := rfl
@[simp] theorem pQTwo_e : pQTwo.e = 1 := rfl
@[simp] theorem pQTwo_q : pQTwo.q = 2 := rfl
@[simp] theorem pQTwo_w : pQTwo.w = 1 := rfl

theorem star_I : star Complex.I = -Complex.I := by
  rw [Complex.star_def, Complex.conj_I]

/-- A unit-modulus power times its conjugate. -/
theorem zpow_mul_star_zpow {q : ℂ} (h : q * star q = 1) (n : ℤ) : q ^ n * star (q ^ n) = 1 := by
  rw [star_zpow₀, ← mul_zpow, h, one_zpow]

/-- With real cups (`r = 2`) the canonical morphism (7.1) at degree `1` is the identity
scalar `1`. -/
theorem v_daggerPivot_pTwo : v (daggerPivot (⟨1⟩ : GL pTwo)) = 1 := by
  norm_num [daggerPivot]

/-- With complex cups (`r = i`) the canonical morphism (7.1) at degree `1` is `-1`, not
the identity. -/
theorem v_daggerPivot_pCupI : v (daggerPivot (⟨1⟩ : GL pCupI)) = -1 := by
  simp [daggerPivot, star_I]

/-- Instance: graded lines with real cups `r = 2` and trivial pivot are dagger pivotal. -/
theorem isDaggerPivotal_pTwo : IsDaggerPivotal (GL pTwo) :=
  { toIsDaggerMonoidal := inferInstance
    dagger_coevaluation := fun _ => hom_ext (by simp [star_zpow₀, zpow_neg]) }

/-- Non-instance: the sign pivot `i_a = (-1) ^ a` on a dagger monoidal category with dual cups
`1` is a pivotal structure, but not a dagger pivotal one. -/
theorem not_isDaggerPivotal_pSign : ¬ IsDaggerPivotal (GL pSign) := by
  intro h
  have := congrArg v (h.dagger_coevaluation ⟨1⟩)
  norm_num at this

/-- Non-instance: complex cups `r = i` with the trivial pivot are not dagger pivotal, since the
pivot would have to be `daggerPivot`, which is `-1` in degree `1`. -/
theorem not_isDaggerPivotal_pCupI : ¬ IsDaggerPivotal (GL pCupI) := by
  intro h
  have := congrArg v (h.dagger_coevaluation ⟨1⟩)
  simp [star_I] at this
  norm_num [Complex.ext_iff] at this

/-- Instance: a unitary braiding `q = i` makes graded lines dagger braided pivotal. -/
theorem isDaggerBraidedPivotal_pI : IsDaggerBraidedPivotal (GL pI) :=
  { toIsDaggerMonoidal := inferInstance
    dagger_coevaluation := fun _ => hom_ext (by simp)
    isUnitary_braiding := fun X Y => ⟨hom_ext (by
        simp only [v_comp, v_dagger, v_braiding_hom, v_id]
        exact zpow_mul_star_zpow (by simp [star_I]) _), hom_ext (by
        simp only [v_comp, v_dagger, v_braiding_hom, v_id]
        rw [mul_comm]; exact zpow_mul_star_zpow (by simp [star_I]) _)⟩ }

/-- Non-instance: with the non-unitary braiding `q = 2` graded lines are dagger pivotal but not
dagger braided pivotal. -/
theorem isDaggerPivotal_and_not_isDaggerBraidedPivotal_pQTwo :
    IsDaggerPivotal (GL pQTwo) ∧ ¬ IsDaggerBraidedPivotal (GL pQTwo) := by
  refine ⟨{ toIsDaggerMonoidal := inferInstance
            dagger_coevaluation := fun _ => hom_ext (by simp) }, fun h => ?_⟩
  have := congrArg v ((h.isUnitary_braiding ⟨1⟩ ⟨1⟩).hom_dagger_id)
  norm_num at this

/-- Instance: graded lines with trivial cups and pivot are dagger spacial pivotal. -/
theorem isDaggerSpacialPivotal_pI : IsDaggerSpacialPivotal (GL pI) :=
  { toIsDaggerMonoidal := inferInstance
    dagger_coevaluation := fun _ => hom_ext (by simp)
    slide := IsSpacial.slide
    spherical := fun _ => hom_ext (by simp) }

/-- Non-instance: graded lines with real cups `r = 2` are dagger pivotal and spacial (3.2) but not
dagger spacial pivotal: the spherical axiom fails in degree `1` (`4 ≠ 1/4`). -/
theorem not_isDaggerSpacialPivotal_pTwo :
    IsSpacial (GL pTwo) ∧ ¬ IsDaggerSpacialPivotal (GL pTwo) := by
  refine ⟨inferInstance, fun h => ?_⟩
  have := congrArg v (h.spherical (𝟙 (⟨1⟩ : GL pTwo)))
  norm_num at this

/-- Instance: graded lines with trivial cups and pivot are dagger spherical. -/
theorem isDaggerSpherical_pI : IsDaggerSpherical (GL pI) :=
  { toIsDaggerMonoidal := inferInstance
    dagger_coevaluation := fun _ => hom_ext (by simp)
    spherical := fun _ => hom_ext (by simp) }

/-- Non-instance: graded lines with real cups `r = 2` are dagger pivotal but not dagger spherical:
the left loop of `id_1` is `4`, the right loop `1/4`. -/
theorem not_isDaggerSpherical_pTwo : ¬ IsDaggerSpherical (GL pTwo) := by
  intro h
  have := congrArg v (h.spherical (𝟙 (⟨1⟩ : GL pTwo)))
  norm_num at this

/-- With braiding `q = i` the twist at degree `1` is `i` (the curl of `c_{A,A**}`, not of
its inverse, which would give `-i`). -/
theorem v_braidedTwist_pI : v (braidedTwist (⟨1⟩ : GL pI)) = Complex.I := by
  simp [braidedTwist]

/-- Super lines are symmetric, `c_{1,1} ∘ c_{1,1} = id`, but the twist in degree `1` is the
parity `-1`. -/
theorem braiding_sq_and_v_braidedTwist_pSuper :
    (β_ (⟨1⟩ : GL pSuper) ⟨1⟩).hom ≫ (β_ (⟨1⟩ : GL pSuper) ⟨1⟩).hom = 𝟙 _ ∧
      v (braidedTwist (⟨1⟩ : GL pSuper)) = -1 := by
  refine ⟨hom_ext ?_, ?_⟩
  · simp
  · rw [v_braidedTwist]; simp

/-- With real cups `r = 2` and trivial braiding the twist in degree `1` is `4`: it sees the
cups through `i_A` and `b_A`. -/
theorem v_braidedTwist_pTwo : v (braidedTwist (⟨1⟩ : GL pTwo)) = 4 := by
  rw [v_braidedTwist]; norm_num

/-- Instance: graded lines with trivial cups and pivot and unitary braiding `q = i` are dagger
tortile (the twist `i ^ (a²)` is unitary). -/
theorem isDaggerTortile_pI : IsDaggerTortile (GL pI) :=
  { toIsDaggerBraidedPivotal := isDaggerBraidedPivotal_pI
    isUnitary_braidedTwist := fun A => ⟨hom_ext (by
        rw [v_comp, v_dagger, v_braidedTwist, v_id]
        simpa using zpow_mul_star_zpow (q := Complex.I) (by simp [star_I]) (A.as * A.as)),
      hom_ext (by
        rw [v_comp, v_dagger, v_braidedTwist, v_id, mul_comm]
        simpa using zpow_mul_star_zpow (q := Complex.I) (by simp [star_I]) (A.as * A.as))⟩ }

/-- Non-instance: graded lines with real cups `r = 2` and trivial braiding are dagger braided
pivotal but not dagger tortile: the twist `4` in degree `1` is not unitary. -/
theorem not_isDaggerTortile_pTwo :
    IsDaggerBraidedPivotal (GL pTwo) ∧ ¬ IsDaggerTortile (GL pTwo) := by
  refine ⟨{ toIsDaggerPivotal := isDaggerPivotal_pTwo
            isUnitary_braiding := fun _ _ => ⟨hom_ext (by simp),
              hom_ext (by simp)⟩ }, fun h => ?_⟩
  have := congrArg v ((h.isUnitary_braidedTwist ⟨1⟩).hom_dagger_id)
  rw [v_comp, v_dagger, v_braidedTwist] at this
  norm_num at this

/-- Instance: graded lines with all parameters `1` are dagger compact closed. -/
theorem isDaggerCompactClosed_pOne : IsDaggerCompactClosed (GL pOne) :=
  { toIsDaggerMonoidal := inferInstance
    dagger_coevaluation := fun _ => hom_ext (by simp)
    isUnitary_braiding := fun _ _ => ⟨hom_ext (by simp), hom_ext (by simp)⟩
    isUnitary_braidedTwist := fun _ => ⟨hom_ext (by simp [v_braidedTwist]),
      hom_ext (by simp [v_braidedTwist])⟩
    braidedTwist_eq_id := fun _ => hom_ext (by simp [v_braidedTwist]) }

/-- Non-instance: super lines are dagger tortile with a symmetric braiding, but not dagger compact
closed, since the twist in degree `1` is `-1`. -/
theorem not_isDaggerCompactClosed_pSuper :
    IsDaggerTortile (GL pSuper) ∧ ¬ IsDaggerCompactClosed (GL pSuper) := by
  have hs : (-1 : ℂ) * star (-1 : ℂ) = 1 := by simp
  refine ⟨{ toIsDaggerMonoidal := inferInstance
            dagger_coevaluation := fun _ => hom_ext (by simp)
            isUnitary_braiding := fun X Y => ⟨hom_ext (by
                simpa using zpow_mul_star_zpow hs (X.as * Y.as)), hom_ext (by
                rw [v_comp, v_dagger, mul_comm]
                simpa using zpow_mul_star_zpow hs (X.as * Y.as))⟩
            isUnitary_braidedTwist := fun A => ⟨hom_ext (by
                rw [v_comp, v_dagger, v_braidedTwist, v_id]
                simpa using zpow_mul_star_zpow hs (A.as * A.as)), hom_ext (by
                rw [v_comp, v_dagger, v_braidedTwist, v_id, mul_comm]
                simpa using zpow_mul_star_zpow hs (A.as * A.as))⟩ }, fun h => ?_⟩
  have := congrArg v (h.braidedTwist_eq_id ⟨1⟩)
  rw [v_braidedTwist] at this
  norm_num at this

/-- Instance: the right trace with real weight `w = 2` is a dagger trace. -/
theorem rightTrace_isDagger_pTwo : (rightTrace pTwo).IsDagger := fun _ _ _ _ =>
  hom_ext (by simp [star_zpow₀])

/-- Non-instance: the right trace with weight `w = i` is a right trace but not a dagger trace:
over a wire of degree `1`, `(Tr id)† = -i ≠ i = Tr (id†)`. -/
theorem not_rightTrace_isDagger_pI : ¬ (rightTrace pI).IsDagger := by
  intro h
  have := congrArg v (h ⟨1⟩ (𝟙 ((⟨0⟩ : GL pI) ⊗ ⟨1⟩)))
  simp [star_I] at this
  norm_num [Complex.ext_iff] at this

/-- Instance: the left trace with real weight `w = 2` is a dagger trace. -/
theorem leftTrace_isDagger_pTwo : (leftTrace pTwo).IsDagger := fun _ _ _ _ =>
  hom_ext (by simp [star_zpow₀])

/-- Non-instance: the left trace with weight `w = i` is not a dagger trace. -/
theorem not_leftTrace_isDagger_pI : ¬ (leftTrace pI).IsDagger := by
  intro h
  have := congrArg v (h ⟨1⟩ (𝟙 ((⟨1⟩ : GL pI) ⊗ ⟨0⟩)))
  simp [star_I] at this
  norm_num [Complex.ext_iff] at this

/-- Agreement (Selinger §7.3, p. 54; Lemma 7.5): in a dagger pivotal category the mirror image
(Canon's `DaggerCategory.dagger`) of the rotated box (Mathlib's `leftAdjointMate`) is the rotated
box of the mirror image, `f*† = f†*`, so the fourth box of `f : A → B` is well defined. The proof
daggers the mate identity `η_B ≫ f* ⊗ id = η_A ≫ id ⊗ f`, rewrites `η†` by Lemma 7.6(c), and
cancels the pivotal structure by its naturality.
Catalogue: qt-not-graphical-boxes-for-f-f-f-f-in-dagger-pivotal-categories. -/
theorem dagger_leftAdjointMate_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [DaggerCategory C] [LeftRigidCategory C] [PivotalCategory C] [IsDaggerPivotal C]
    {A B : C} (f : A ⟶ B) :
    DaggerCategory.dagger (leftAdjointMate f) = leftAdjointMate (DaggerCategory.dagger f) := by
  have hR : ∀ {X Y : C} (g : X ⟶ Y) (Z : C), (g ▷ Z)† = g† ▷ Z := fun g Z => by
    rw [← tensorHom_id, IsDaggerMonoidal.dagger_tensorHom, DaggerCategory.dagger_id,
      tensorHom_id]
  have hL : ∀ (Z : C) {X Y : C} (g : X ⟶ Y), (Z ◁ g)† = Z ◁ g† := by
    intro Z X Y g
    rw [← id_tensorHom, IsDaggerMonoidal.dagger_tensorHom, DaggerCategory.dagger_id,
      id_tensorHom]
  have h1 := congrArg (fun g => g†) (coevaluation_comp_leftAdjointMate f)
  simp only [DaggerCategory.dagger_comp, hR, hL, IsDaggerPivotal.dagger_coevaluation] at h1
  rw [← whisker_exchange_assoc, ← leftAdjointMate_comp_evaluation, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, pivot_naturality] at h1
  have h2 : leftAdjointMate (DaggerCategory.dagger (leftAdjointMate f)) =
      leftAdjointMate (leftAdjointMate (DaggerCategory.dagger f)) := by
    have h := congrArg (tensorLeftHomEquiv B (ᘁ(ᘁA)) (ᘁA) (𝟙_ C)) h1
    simpa only [tensorLeftHomEquiv_whiskerLeft_comp_evaluation, cancel_mono, cancel_epi] using h
  have h3 : leftAdjointMate (leftAdjointMate (DaggerCategory.dagger (leftAdjointMate f))) =
      leftAdjointMate (leftAdjointMate (leftAdjointMate (DaggerCategory.dagger f))) := by
    rw [h2]
  rw [← cancel_mono (pivot (ᘁB)).hom, pivot_naturality, pivot_naturality, h3]

end

end CategoryTheory.DaggerPivotalSanity

namespace ComplementaryLemmas.DaggerPivotalSanity

universe v u

open CategoryTheory MonoidalCategory PivotalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [LeftRigidCategory C]

/-- From the second definition of the source to the first: in a dagger pivotal category the
canonical isomorphisms `I* ≅ I` and `(A ⊗ B)* ≅ B* ⊗ A*` are unitary. The other condition of the
first definition, `f*† = f†*`, is `dagger_leftAdjointMate_agreement`. -/
theorem isUnitary_canonicalIsos [PivotalCategory C] [IsDaggerPivotal C] :
    IsUnitary (leftDualUnitIso C).hom ∧ ∀ A B : C, IsUnitary (leftDualTensorIso A B).hom :=
  ⟨DaggerDuals.isUnitary_leftDualUnitIso IsDaggerPivotal.dagger_coevaluation,
    DaggerDuals.isUnitary_leftDualTensorIso IsDaggerPivotal.dagger_coevaluation⟩

/-- A dagger monoidal category with duals has at most one pivotal structure that makes it a dagger
pivotal category: the one given by the adjoints of the units of the duality. -/
theorem pivotalCategory_eq (P Q : PivotalCategory C) (hP : @IsDaggerPivotal C _ _ _ _ P)
    (hQ : @IsDaggerPivotal C _ _ _ _ Q) : P = Q := by
  have h : P.pivot = Q.pivot := funext fun A => Iso.ext
    ((@CategoryTheory.DaggerPivotalSanity.pivot_hom_eq_daggerPivot C _ _ _ _ P hP A).trans
      (@CategoryTheory.DaggerPivotalSanity.pivot_hom_eq_daggerPivot C _ _ _ _ Q hQ A).symm)
  obtain ⟨p, _, _⟩ := P
  obtain ⟨q, _, _⟩ := Q
  obtain rfl : p = q := h
  rfl

/-- From the first definition of the source to the second: if `f*† = f†*` for all morphisms and the
isomorphisms `(A ⊗ B)* ≅ B* ⊗ A*` are unitary, then there is exactly one pivotal structure that
makes the category a dagger pivotal category. -/
theorem existsUnique_isDaggerPivotal [IsDaggerMonoidal C]
    (h : ∀ {A B : C} (f : A ⟶ B), (ᘁf)† = ᘁ(f†))
    (hT : ∀ A B : C, IsUnitary (leftDualTensorIso A B).hom) :
    ∃! P : PivotalCategory C, @IsDaggerPivotal C _ _ _ _ P :=
  have hP : @IsDaggerPivotal C _ _ _ _ (DaggerDuals.pivotalCategory h hT) :=
    letI := DaggerDuals.pivotalCategory h hT
    { dagger_coevaluation := DaggerDuals.dagger_coevaluation }
  ⟨_, hP, fun Q hQ => pivotalCategory_eq Q _ hQ hP⟩

end ComplementaryLemmas.DaggerPivotalSanity
