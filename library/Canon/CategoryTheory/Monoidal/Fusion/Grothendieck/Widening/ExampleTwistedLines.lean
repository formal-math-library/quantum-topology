import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section

namespace CategoryTheory.FusionGrothendieckExample

open MonoidalCategory Limits

/-- A function `ω : G × G × G → ℂ` is a normalised 3-cocycle: its values are nonzero, it satisfies
the pentagon identity `ω(a,b,c) ω(a,b+c,d) ω(b,c,d) = ω(a+b,c,d) ω(a,b,c+d)`, and it is `1`
whenever one argument is `0`. -/
def IsNormCocycle {G : Type} [AddCommGroup G] (ω : G → G → G → ℂ) : Prop :=
  (∀ a b c, ω a b c ≠ 0) ∧
    (∀ a b c d, ω a b c * ω a (b + c) d * ω b c d = ω (a + b) c d * ω a b (c + d)) ∧
    ∀ a b, ω 0 a b = 1 ∧ ω a 0 b = 1 ∧ ω a b 0 = 1

/-- A simple object of `Vec_G^ω`: the line of degree `as`; the type is the category of simple
lines of Vec_G^ω, not fusion. The cocycle `ω` is a parameter of the type, so that `TLine G ω`
and `TLine G ω'` are different categories. -/
structure TLine (G : Type) (ω : G → G → G → ℂ) where
  /-- The degree. -/
  as : G

variable {G : Type} {ω : G → G → G → ℂ}

/-- The scalars allowed as morphisms from `X` to `Y`: all of `ℂ` if the degrees agree, else `0`. -/
def homSub (X Y : TLine G ω) : Submodule ℂ ℂ where
  carrier := {z | X.as ≠ Y.as → z = 0}
  add_mem' {a b} ha hb := by
    change X.as ≠ Y.as → a = 0 at ha
    change X.as ≠ Y.as → b = 0 at hb
    change X.as ≠ Y.as → a + b = 0
    intro h; rw [ha h, hb h, add_zero]
  zero_mem' := by change X.as ≠ Y.as → (0 : ℂ) = 0; exact fun _ => rfl
  smul_mem' c z hz := by
    change X.as ≠ Y.as → z = 0 at hz
    change X.as ≠ Y.as → c • z = 0
    intro h; rw [hz h, smul_zero]

/-- Composition of morphisms multiplies their scalars. -/
def lcomp {X Y Z : TLine G ω} (f : homSub X Y) (g : homSub Y Z) : homSub X Z :=
  ⟨f.1 * g.1, show X.as ≠ Z.as → f.1 * g.1 = 0 from fun h => by
    by_cases hXY : X.as = Y.as
    · rw [(g.2 : Y.as ≠ Z.as → g.1 = 0) (fun e => h (hXY.trans e)), mul_zero]
    · rw [(f.2 : X.as ≠ Y.as → f.1 = 0) hXY, zero_mul]⟩

/-- The lines of `Vec_G^ω` form a category: morphisms are scalars, composition is product. -/
instance category : Category (TLine G ω) where
  Hom X Y := homSub X Y
  id X := ⟨1, show X.as ≠ X.as → (1 : ℂ) = 0 from fun h => (h rfl).elim⟩
  comp := lcomp
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

/-- The scalar of a morphism. -/
def v {X Y : TLine G ω} (f : X ⟶ Y) : ℂ := Subtype.val (f : homSub X Y)

/-- Morphisms with the same scalar are equal. -/
theorem hom_ext {X Y : TLine G ω} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

/-- A morphism between lines of different degrees is zero. -/
theorem v_eq_zero {X Y : TLine G ω} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 :=
  ((f : homSub X Y).2 : X.as ≠ Y.as → v f = 0) h

/-- The morphism with scalar `z` between lines of equal degree. -/
def ofEq {X Y : TLine G ω} (h : X.as = Y.as) (z : ℂ) : X ⟶ Y :=
  ⟨z, show X.as ≠ Y.as → z = 0 from fun h' => (h' h).elim⟩

/-- The morphism with scalar `z`, given that `z = 0` across degrees. -/
def mk {X Y : TLine G ω} (z : ℂ) (hz : X.as ≠ Y.as → z = 0) : X ⟶ Y := ⟨z, hz⟩

/-- The scalar of `ofEq h z` is `z`. -/
@[simp] theorem v_ofEq {X Y : TLine G ω} (h : X.as = Y.as) (z : ℂ) : v (ofEq h z) = z := rfl
/-- The scalar of `mk z hz` is `z`. -/
@[simp] theorem v_mk {X Y : TLine G ω} (z : ℂ) (hz : X.as ≠ Y.as → z = 0) :
    v (mk z hz) = z := rfl
/-- The identity has scalar `1`. -/
@[simp] theorem v_id (X : TLine G ω) : v (𝟙 X) = 1 := rfl
/-- The scalar of a composite is the product of the scalars. -/
@[simp] theorem v_comp {X Y Z : TLine G ω} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g :=
  rfl

/-- A morphism is between equal objects or has scalar `0`. -/
theorem deg_cases {X Y : TLine G ω} (f : X ⟶ Y) : X = Y ∨ v f = 0 := by
  by_cases h : X.as = Y.as
  · exact Or.inl (congrArg TLine.mk h)
  · exact Or.inr (v_eq_zero f h)

/-- Isomorphic lines have the same degree. -/
theorem as_eq_of_iso {X Y : TLine G ω} (e : X ≅ Y) : X.as = Y.as := by
  by_contra h
  have h1 : v e.hom * v e.inv = 1 := congrArg v e.hom_inv_id
  rw [v_eq_zero e.hom h, zero_mul] at h1
  exact zero_ne_one h1

/-- The lines of `Vec_G^ω` form a preadditive category (sums of scalars). -/
instance preadditive : Preadditive (TLine G ω) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSub X Y))
  add_comp _ _ _ f f' g := hom_ext (add_mul (v f) (v f') (v g))
  comp_add _ _ _ f g g' := hom_ext (mul_add (v f) (v g) (v g'))

/-- The zero morphism has scalar `0`. -/
@[simp] theorem v_zero {X Y : TLine G ω} : v (0 : X ⟶ Y) = 0 := rfl

/-- The lines of `Vec_G^ω` form a `ℂ`-linear category. -/
instance linear : Linear ℂ (TLine G ω) where
  homModule X Y := inferInstanceAs (Module ℂ (homSub X Y))
  smul_comp _ _ _ c f g := hom_ext (mul_assoc c (v f) (v g))
  comp_smul _ _ _ f c g := hom_ext (mul_left_comm (v f) c (v g))

/-- Every line is a simple object. -/
instance simple (X : TLine G ω) : Simple X where
  mono_isIso_iff_nonzero f _ := by
    constructor
    · intro _ h0
      have h1 : v f * v (inv f) = 1 := congrArg v (IsIso.hom_inv_id f)
      have h2 : v f = 0 := by rw [h0]; rfl
      rw [h2, zero_mul] at h1
      exact zero_ne_one h1
    · intro h0
      have hv : v f ≠ 0 := fun h => h0 (hom_ext h)
      have hd := not_not.1 (fun hd => hv (v_eq_zero f hd))
      exact ⟨⟨ofEq hd.symm (v f)⁻¹, hom_ext (mul_inv_cancel₀ hv), hom_ext (inv_mul_cancel₀ hv)⟩⟩

/-- No line is a zero object (its identity has scalar `1`). -/
theorem not_isZero (X : TLine G ω) : ¬ IsZero X := fun h =>
  one_ne_zero (congrArg v (h.eq_of_src (𝟙 X) 0))

variable [AddCommGroup G] [hω : Fact (IsNormCocycle ω)]

/-- The monoidal data of the category of simple lines of Vec_G^ω, not fusion: degrees add,
scalars multiply, the associator of `(⟨a⟩, ⟨b⟩, ⟨c⟩)` is `ω(a, b, c)`, the unitors are `1`. -/
instance monoidalStruct : MonoidalCategoryStruct (TLine G ω) where
  tensorObj X Y := ⟨X.as + Y.as⟩
  whiskerLeft X _ _ f := mk (v f) (fun h => v_eq_zero f (fun e => h (congrArg (X.as + ·) e)))
  whiskerRight f Y := mk (v f) (fun h => v_eq_zero f (fun e => h (congrArg (· + Y.as) e)))
  tensorHom f g := mk (v f * v g) (fun h => by
    rcases deg_cases f with rfl | hf
    · rw [v_eq_zero g (fun e => h (congrArg (_ + ·) e)), mul_zero]
    · rw [hf, zero_mul])
  tensorUnit := ⟨0⟩
  associator X Y Z :=
    { hom := ofEq (add_assoc X.as Y.as Z.as) (ω X.as Y.as Z.as)
      inv := ofEq (add_assoc X.as Y.as Z.as).symm (ω X.as Y.as Z.as)⁻¹
      hom_inv_id := hom_ext (mul_inv_cancel₀ (hω.out.1 _ _ _))
      inv_hom_id := hom_ext (inv_mul_cancel₀ (hω.out.1 _ _ _)) }
  leftUnitor X :=
    { hom := ofEq (zero_add X.as) 1
      inv := ofEq (zero_add X.as).symm 1
      hom_inv_id := hom_ext (mul_one 1)
      inv_hom_id := hom_ext (mul_one 1) }
  rightUnitor X :=
    { hom := ofEq (add_zero X.as) 1
      inv := ofEq (add_zero X.as).symm 1
      hom_inv_id := hom_ext (mul_one 1)
      inv_hom_id := hom_ext (mul_one 1) }

/-- The degree of `X ⊗ Y` is the sum of the degrees. -/
@[simp] theorem tensorObj_as (X Y : TLine G ω) : (X ⊗ Y).as = X.as + Y.as := rfl
/-- The unit object has degree `0`. -/
@[simp] theorem tensorUnit_as : (𝟙_ (TLine G ω)).as = 0 := rfl
/-- Whiskering on the left keeps the scalar. -/
@[simp] theorem v_whiskerLeft (X : TLine G ω) {Y Z : TLine G ω} (f : Y ⟶ Z) :
    v (X ◁ f) = v f := rfl
/-- Whiskering on the right keeps the scalar. -/
@[simp] theorem v_whiskerRight {X Y : TLine G ω} (f : X ⟶ Y) (Z : TLine G ω) :
    v (f ▷ Z) = v f := rfl
/-- The tensor product of morphisms multiplies the scalars. -/
@[simp] theorem v_tensorHom {X₁ Y₁ X₂ Y₂ : TLine G ω} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
/-- The associator of `(X, Y, Z)` has scalar `ω(deg X, deg Y, deg Z)`. -/
@[simp] theorem v_associator_hom (X Y Z : TLine G ω) :
    v (α_ X Y Z).hom = ω X.as Y.as Z.as := rfl
/-- The inverse associator has the inverse scalar. -/
@[simp] theorem v_associator_inv (X Y Z : TLine G ω) :
    v (α_ X Y Z).inv = (ω X.as Y.as Z.as)⁻¹ := rfl
/-- The left unitor has scalar `1`. -/
@[simp] theorem v_leftUnitor_hom (X : TLine G ω) : v (λ_ X).hom = 1 := rfl
/-- The inverse left unitor has scalar `1`. -/
@[simp] theorem v_leftUnitor_inv (X : TLine G ω) : v (λ_ X).inv = 1 := rfl
/-- The right unitor has scalar `1`. -/
@[simp] theorem v_rightUnitor_hom (X : TLine G ω) : v (ρ_ X).hom = 1 := rfl
/-- The inverse right unitor has scalar `1`. -/
@[simp] theorem v_rightUnitor_inv (X : TLine G ω) : v (ρ_ X).inv = 1 := rfl

/-- A monoidal structure on the category of simple lines of Vec_G^ω, not fusion: the pentagon is
the cocycle identity of `ω`, the triangle its normalisation `ω(a, 0, c) = 1`. -/
instance monoidal : MonoidalCategory (TLine G ω) where
  tensorHom_def _ _ := hom_ext (by simp only [v_tensorHom, v_comp, v_whiskerRight, v_whiskerLeft])
  id_tensorHom_id _ _ := hom_ext (by simp only [v_tensorHom, v_id, mul_one])
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by
    simp only [v_comp, v_tensorHom, mul_left_comm, mul_assoc])
  whiskerLeft_id _ _ := hom_ext (by simp only [v_whiskerLeft, v_id])
  id_whiskerRight _ _ := hom_ext (by simp only [v_whiskerRight, v_id])
  associator_naturality f₁ f₂ f₃ := hom_ext (by
    rcases deg_cases f₁ with rfl | h₁
    · rcases deg_cases f₂ with rfl | h₂
      · rcases deg_cases f₃ with rfl | h₃
        · simp only [v_comp, v_tensorHom, v_associator_hom]; ring
        · simp only [v_comp, v_tensorHom, v_associator_hom, h₃]; ring
      · simp only [v_comp, v_tensorHom, v_associator_hom, h₂]; ring
    · simp only [v_comp, v_tensorHom, v_associator_hom, h₁]; ring)
  leftUnitor_naturality _ := hom_ext (by
    simp only [v_comp, v_whiskerLeft, v_leftUnitor_hom, mul_one, one_mul])
  rightUnitor_naturality _ := hom_ext (by
    simp only [v_comp, v_whiskerRight, v_rightUnitor_hom, mul_one, one_mul])
  pentagon W X Y Z := hom_ext (by
    have h := hω.out.2.1 W.as X.as Y.as Z.as
    simp only [v_comp, v_whiskerRight, v_whiskerLeft, v_associator_hom, tensorObj_as]
    linear_combination h)
  triangle X Y := hom_ext (by
    have h := (hω.out.2.2 X.as Y.as).2.1
    simp only [v_comp, v_associator_hom, v_whiskerLeft, v_leftUnitor_hom, v_whiskerRight,
      v_rightUnitor_hom, mul_one, tensorUnit_as]
    exact h)

/-- For `a + b = 0`, `ω(a, b, a) ω(b, a, b) = 1`: the pentagon at `(a, b, a, b)` with the
normalisation. -/
theorem cocycle_zigzag {a b : G} (h : a + b = 0) : ω a b a * ω b a b = 1 := by
  have p := hω.out.2.1 a b a b
  have hba : b + a = 0 := by rw [add_comm]; exact h
  rw [hba, h, (hω.out.2.2 a b).2.1, (hω.out.2.2 a b).1, (hω.out.2.2 a b).2.2] at p
  linear_combination p

/-- Lines of opposite degrees are dual: coevaluation of scalar `1`, evaluation of scalar
`ω(a, b, a)⁻¹`. -/
@[instance_reducible] def pair (X Y : TLine G ω) (h : X.as + Y.as = 0) : ExactPairing X Y where
  coevaluation' := ofEq h.symm 1
  evaluation' := ofEq ((add_comm Y.as X.as).trans h) (ω X.as Y.as X.as)⁻¹
  coevaluation_evaluation' := hom_ext (by
    have z := cocycle_zigzag (ω := ω) h
    simp only [v_comp, v_whiskerLeft, v_ofEq, v_associator_inv, v_whiskerRight,
      v_rightUnitor_hom, v_leftUnitor_inv, one_mul, mul_one]
    rw [inv_eq_of_mul_eq_one_left z, mul_inv_cancel₀ (hω.out.1 _ _ _)])
  evaluation_coevaluation' := hom_ext (by
    simp only [v_comp, v_whiskerRight, v_ofEq, v_associator_hom, v_whiskerLeft,
      v_leftUnitor_hom, v_rightUnitor_inv, one_mul, mul_one]
    exact mul_inv_cancel₀ (hω.out.1 _ _ _))

/-- Right rigidity of the category of simple lines of Vec_G^ω, not fusion: `⟨a⟩ᘁ = ⟨-a⟩`. -/
instance rightRigid : RightRigidCategory (TLine G ω) where
  rightDual X := { rightDual := ⟨-X.as⟩, exact := pair X ⟨-X.as⟩ (add_neg_cancel X.as) }

/-- Left rigidity of the category of simple lines of Vec_G^ω, not fusion: `ᘁ⟨a⟩ = ⟨-a⟩`. -/
instance leftRigid : LeftRigidCategory (TLine G ω) where
  leftDual X := { leftDual := ⟨-X.as⟩, exact := pair ⟨-X.as⟩ X (neg_add_cancel X.as) }

omit [AddCommGroup G] hω in
/-- No short exact sequence in the category of simple lines of Vec_G^ω, not fusion: a mono and
an epi between lines have nonzero scalars, so their composite is not `0`. -/
theorem not_shortExact (S : ShortComplex (TLine G ω)) : ¬ S.ShortExact := by
  intro hS
  have hf : v S.f ≠ 0 := fun h0 => by
    have hm : Mono S.f := hS.mono_f
    rw [hom_ext (g := 0) h0] at hm
    exact not_isZero _ (IsZero.of_mono_zero S.X₁ S.X₂)
  have hg : v S.g ≠ 0 := fun h0 => by
    have he : Epi S.g := hS.epi_g
    rw [hom_ext (g := 0) h0] at he
    exact not_isZero _ (IsZero.of_epi_zero S.X₂ S.X₃)
  exact mul_ne_zero hf hg (congrArg v S.zero)

/-- `K₀` of the category of simple lines of Vec_G^ω, not fusion, is the monoid ring of the
isomorphism classes, the relation being empty. -/
def k0Equiv : GrothendieckRing (TLine G ω) ≃+* MonoidAlgebra ℤ (Skeleton (TLine G ω)) :=
  RingEquiv.ofRingHom
    (RingQuot.lift ⟨RingHom.id _, fun _ _ h => by
      obtain ⟨S, hS, -⟩ := h
      exact (not_shortExact S hS).elim⟩)
    (RingQuot.mkRingHom _)
    (RingHom.ext fun x => by
      simp only [RingHom.comp_apply, RingQuot.lift_mkRingHom_apply, RingHom.id_apply])
    (RingQuot.ringQuot_ext _ _ (RingHom.ext fun x => by
      simp only [RingHom.comp_apply, RingQuot.lift_mkRingHom_apply, RingHom.id_apply]))

/-- Under `k0Equiv` the class `[X]` is the basis element of the isomorphism class of `X`. -/
theorem k0Equiv_cls (X : TLine G ω) :
    k0Equiv (GrothendieckRing.cls X) = MonoidAlgebra.single (toSkeleton X) 1 := by
  change RingQuot.lift _ (RingQuot.mkRingHom _ _) = _
  rw [RingQuot.lift_mkRingHom_apply]
  rfl

omit [AddCommGroup G] hω in
/-- The degree of the object that the skeleton picks in the class of `X` is that of `X`. -/
theorem as_toSkeleton (X : TLine G ω) :
    ((fromSkeleton (TLine G ω)).obj (toSkeleton X)).as = X.as :=
  (as_eq_of_iso (toSkeleton_eq_iff.mp rfl).some).symm

/-- The isomorphism classes of the category of simple lines of Vec_G^ω, not fusion, under `⊗`
form the group `G`. -/
def skelEquiv : Skeleton (TLine G ω) ≃* Multiplicative G where
  toFun s := Multiplicative.ofAdd ((fromSkeleton (TLine G ω)).obj s).as
  invFun g := toSkeleton (⟨g.toAdd⟩ : TLine G ω)
  left_inv s := toSkeleton_fromSkeleton_obj s
  right_inv g := by
    change Multiplicative.ofAdd ((fromSkeleton (TLine G ω)).obj
      (toSkeleton (⟨g.toAdd⟩ : TLine G ω))).as = g
    rw [as_toSkeleton]; rfl
  map_mul' s t := by
    obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = s := ⟨_, toSkeleton_fromSkeleton_obj s⟩
    obtain ⟨Y, rfl⟩ : ∃ Y, toSkeleton Y = t := ⟨_, toSkeleton_fromSkeleton_obj t⟩
    rw [← Skeleton.toSkeleton_tensorObj]
    change Multiplicative.ofAdd ((fromSkeleton (TLine G ω)).obj (toSkeleton (X ⊗ Y))).as =
      Multiplicative.ofAdd ((fromSkeleton (TLine G ω)).obj (toSkeleton X)).as *
        Multiplicative.ofAdd ((fromSkeleton (TLine G ω)).obj (toSkeleton Y)).as
    rw [as_toSkeleton, as_toSkeleton, as_toSkeleton]
    rfl

/-- Distinct degrees have distinct classes in `K₀` of the category of simple lines of Vec_G^ω,
not fusion. -/
theorem cls_injective {a b : G} (h : GrothendieckRing.cls (⟨a⟩ : TLine G ω) =
    GrothendieckRing.cls (⟨b⟩ : TLine G ω)) : a = b := by
  have h1 := congrArg k0Equiv h
  rw [k0Equiv_cls, k0Equiv_cls] at h1
  have h2 : toSkeleton (⟨a⟩ : TLine G ω) = toSkeleton ⟨b⟩ :=
    MonoidAlgebra.of_injective (R := ℤ) h1
  exact as_eq_of_iso (toSkeleton_eq_toSkeleton_iff.mp h2).some

/-- The simple class of a line. -/
def simpleOf (X : TLine G ω) : SimpleClass (TLine G ω) :=
  ⟨_root_.Quotient.mk (isIsomorphicSetoid (TLine G ω)) X, simple _⟩

/-- The chosen representative of the simple class of `X` has the class of `X` in `K₀`. -/
theorem cls_simpleOf (X : TLine G ω) :
    GrothendieckRing.cls (simpleOf X).1.out = GrothendieckRing.cls X := by
  have e : Nonempty ((simpleOf X).1.out ≅ X) :=
    _root_.Quotient.mk_out (s := isIsomorphicSetoid (TLine G ω)) X
  unfold GrothendieckRing.cls
  rw [congr_toSkeleton_of_iso e.some]

variable (ω₁ ω₂ : G → G → G → ℂ) [Fact (IsNormCocycle ω₁)] [Fact (IsNormCocycle ω₂)]

/-- The ring isomorphism `K₀(TLine G ω₁) ≅ ℤ[G] ≅ K₀(TLine G ω₂)`, `TLine G ω` being the
category of simple lines of Vec_G^ω, not fusion. -/
def k0Iso : GrothendieckRing (TLine G ω₁) ≃+* GrothendieckRing (TLine G ω₂) :=
  k0Equiv.trans ((MonoidAlgebra.mapDomainRingEquiv ℤ
    ((skelEquiv (ω := ω₁)).trans (skelEquiv (ω := ω₂)).symm)).trans k0Equiv.symm)

/-- The isomorphism sends the class of the line `⟨g⟩` to the class of the line `⟨g⟩`. -/
theorem k0Iso_cls (X : TLine G ω₁) :
    k0Iso ω₁ ω₂ (GrothendieckRing.cls X) = GrothendieckRing.cls (⟨X.as⟩ : TLine G ω₂) := by
  rw [k0Iso, RingEquiv.trans_apply, RingEquiv.trans_apply, k0Equiv_cls, RingEquiv.symm_apply_eq,
    k0Equiv_cls, MonoidAlgebra.mapDomainRingEquiv_single]
  congr 1
  change toSkeleton (⟨Multiplicative.toAdd (Multiplicative.ofAdd
    ((fromSkeleton (TLine G ω₁)).obj (toSkeleton X)).as)⟩ : TLine G ω₂) = _
  rw [as_toSkeleton]
  rfl

/-- For any two normalised 3-cocycles on `G`, `TLine G ω₁` and `TLine G ω₂` (the category of
simple lines of Vec_G^ω, not fusion) are Grothendieck equivalent: `K₀ = ℤ[G]` for both, the
simple `⟨g⟩` going to the simple `⟨g⟩`.
Catalogue: qt-def-grothendieck-equivalence. -/
theorem isGrothendieckEquivalent_tLine :
    IsGrothendieckEquivalent (TLine G ω₁) (TLine G ω₂) := by
  refine ⟨k0Iso ω₁ ω₂, fun i => ⟨simpleOf ⟨i.1.out.as⟩, ?_⟩,
    fun j => ⟨simpleOf ⟨j.1.out.as⟩, ?_⟩⟩
  · rw [k0Iso_cls, cls_simpleOf]
  · rw [RingEquiv.symm_apply_eq, cls_simpleOf, k0Iso_cls]

/-- The trivial cocycle `ω = 1`. -/
def triv (G : Type) : G → G → G → ℂ := fun _ _ _ => 1

/-- The trivial cocycle is a normalised 3-cocycle. -/
instance factTriv (G : Type) [AddCommGroup G] : Fact (IsNormCocycle (triv G)) :=
  ⟨⟨fun _ _ _ => one_ne_zero, fun _ _ _ _ => by simp only [triv, mul_one],
    fun _ _ => ⟨rfl, rfl, rfl⟩⟩⟩

/-- The sign of the semion cocycle: `-1` at `(1, 1, 1)`, `1` elsewhere. -/
def semionSign (a b c : ZMod 2) : ℤ := if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1

/-- The semion 3-cocycle `ω(a, b, c) = (-1)^{abc}` on `ℤ/2`. -/
def semion (a b c : ZMod 2) : ℂ := (semionSign a b c : ℂ)

/-- The semion sign satisfies the pentagon (cocycle) identity. -/
theorem semionSign_pentagon : ∀ a b c d : ZMod 2,
    semionSign a b c * semionSign a (b + c) d * semionSign b c d =
      semionSign (a + b) c d * semionSign a b (c + d) := by decide

/-- The semion sign is `1` as soon as one argument is `0`. -/
theorem semionSign_norm : ∀ a b : ZMod 2,
    semionSign 0 a b = 1 ∧ semionSign a 0 b = 1 ∧ semionSign a b 0 = 1 := by decide

/-- The semion sign never vanishes. -/
theorem semionSign_ne_zero : ∀ a b c : ZMod 2, semionSign a b c ≠ 0 := by decide

/-- The semion function is a normalised 3-cocycle on `ℤ/2`. -/
instance factSemion : Fact (IsNormCocycle semion) :=
  ⟨⟨fun a b c => Int.cast_ne_zero.2 (semionSign_ne_zero a b c),
    fun a b c d => by simp only [semion]; exact_mod_cast semionSign_pentagon a b c d,
    fun a b => by
      obtain ⟨h1, h2, h3⟩ := semionSign_norm a b
      simp only [semion, h1, h2, h3, Int.cast_one, and_self]⟩⟩

/-- **The example.** For `G = ℤ/2`, the category of simple lines of Vec_G^ω, not fusion, with
`ω = 1` and with the semion cocycle are Grothendieck equivalent: both have `K₀ = ℤ[ℤ/2]`, with
`[⟨1⟩]² = [⟨0⟩]`, and the based isomorphism matches the simples degree by degree.
Catalogue: qt-def-grothendieck-equivalence. -/
theorem isGrothendieckEquivalent_vecZ2_semion :
    IsGrothendieckEquivalent (TLine (ZMod 2) (triv (ZMod 2))) (TLine (ZMod 2) semion) :=
  isGrothendieckEquivalent_tLine _ _

/-- In the semion category `K₀` is not degenerate: `[⟨1⟩]² = [⟨0⟩] = 1` and `[⟨1⟩] ≠ [⟨0⟩]`. -/
theorem cls_semion_one :
    GrothendieckRing.cls (⟨1⟩ : TLine (ZMod 2) semion) * GrothendieckRing.cls ⟨1⟩ =
        GrothendieckRing.cls (⟨0⟩ : TLine (ZMod 2) semion) ∧
      GrothendieckRing.cls (⟨0⟩ : TLine (ZMod 2) semion) = 1 ∧
      GrothendieckRing.cls (⟨1⟩ : TLine (ZMod 2) semion) ≠ GrothendieckRing.cls ⟨0⟩ := by
  refine ⟨?_, ?_, fun h => absurd (cls_injective h) (by decide)⟩
  · have e : (⟨1⟩ : TLine (ZMod 2) semion) ⊗ ⟨1⟩ = ⟨0⟩ := by
      change (⟨(1 : ZMod 2) + 1⟩ : TLine (ZMod 2) semion) = ⟨0⟩
      rw [show (1 : ZMod 2) + 1 = 0 by decide]
    unfold GrothendieckRing.cls
    rw [← map_mul, ← map_mul, ← Skeleton.toSkeleton_tensorObj, e]
  · unfold GrothendieckRing.cls
    rw [← map_one (RingQuot.mkRingHom _), ← map_one (MonoidAlgebra.of ℤ _), Skeleton.one_eq]
    rfl

/-- The two categories differ: the associator of `(⟨1⟩, ⟨1⟩, ⟨1⟩)` is `1` for `ω = 1` and `-1` for
the semion cocycle. -/
theorem associator_vecZ2_ne_semion :
    v (α_ (⟨1⟩ : TLine (ZMod 2) (triv (ZMod 2))) ⟨1⟩ ⟨1⟩).hom = 1 ∧
      v (α_ (⟨1⟩ : TLine (ZMod 2) semion) ⟨1⟩ ⟨1⟩).hom = -1 := by
  refine ⟨rfl, ?_⟩
  rw [v_associator_hom]
  change ((semionSign 1 1 1 : ℤ) : ℂ) = -1
  rw [show semionSign 1 1 1 = -1 by decide]
  push_cast
  rfl

/-- The semion cocycle is not cohomologous to `1`: no nowhere-zero `μ : ℤ/2 × ℤ/2 → ℂ` has
`ω(a,b,c) μ(a+b,c) μ(a,b) = μ(b,c) μ(a,b+c)` for all `a, b, c`. (This is what bars a monoidal
equivalence `Vec_{ℤ/2} ≌ Vec_{ℤ/2}^ω` that is the identity on simples; not proved here as such.) -/
theorem semion_not_coboundary (μ : ZMod 2 → ZMod 2 → ℂ) (hμ : ∀ a b, μ a b ≠ 0) :
    ¬ ∀ a b c : ZMod 2, semion a b c * μ (a + b) c * μ a b = μ b c * μ a (b + c) := by
  intro h
  have h1 := h 1 0 1
  have h2 := h 1 1 1
  have e : (1 : ZMod 2) + 1 = 0 := by decide
  have s1 : semion 1 0 1 = 1 := by
    change ((semionSign 1 0 1 : ℤ) : ℂ) = 1
    rw [show semionSign 1 0 1 = 1 by decide, Int.cast_one]
  have s2 : semion 1 1 1 = -1 := by
    change ((semionSign 1 1 1 : ℤ) : ℂ) = -1
    rw [show semionSign 1 1 1 = -1 by decide, Int.cast_neg, Int.cast_one]
  rw [s1, add_zero, zero_add] at h1
  rw [s2, e] at h2
  have hk : μ 1 1 * (μ 1 0 - μ 0 1) = 0 := by linear_combination h1
  have hk' : μ 1 0 = μ 0 1 :=
    sub_eq_zero.1 ((mul_eq_zero.1 hk).resolve_left (hμ 1 1))
  have h3 : (2 : ℂ) * (μ 0 1 * μ 1 1) = 0 := by linear_combination -h2 - μ 1 1 * hk'
  exact mul_ne_zero two_ne_zero (mul_ne_zero (hμ 0 1) (hμ 1 1)) h3

/-- **The near miss.** For `G = ℤ/2` and `G = ℤ/3` (`ω = 1`), the categories of simple lines of
Vec_G^ω, not fusion, are not Grothendieck equivalent: a based isomorphism of `K₀` would match
the three simple classes for `ℤ/3` injectively with the two for `ℤ/2`.
Catalogue: qt-def-grothendieck-equivalence. -/
theorem not_isGrothendieckEquivalent_vecZ2_vecZ3 :
    ¬ IsGrothendieckEquivalent (TLine (ZMod 2) (triv (ZMod 2)))
      (TLine (ZMod 3) (triv (ZMod 3))) := by
  rintro ⟨e, -, hback⟩
  have key : ∀ g : ZMod 3, ∃ h : ZMod 2,
      e.symm (GrothendieckRing.cls (⟨g⟩ : TLine (ZMod 3) (triv (ZMod 3)))) =
        GrothendieckRing.cls (⟨h⟩ : TLine (ZMod 2) (triv (ZMod 2))) := by
    intro g
    obtain ⟨i, hi⟩ := hback (simpleOf ⟨g⟩)
    rw [cls_simpleOf] at hi
    exact ⟨i.1.out.as, hi⟩
  choose F hF using key
  have hinj : Function.Injective F := by
    intro g₁ g₂ h12
    have h : e.symm (GrothendieckRing.cls (⟨g₁⟩ : TLine (ZMod 3) (triv (ZMod 3)))) =
        e.symm (GrothendieckRing.cls (⟨g₂⟩ : TLine (ZMod 3) (triv (ZMod 3)))) := by
      rw [hF g₁, hF g₂, h12]
    exact cls_injective (e.symm.injective h)
  have hle := Fintype.card_le_of_injective F hinj
  rw [ZMod.card, ZMod.card] at hle
  omega

end CategoryTheory.FusionGrothendieckExample
