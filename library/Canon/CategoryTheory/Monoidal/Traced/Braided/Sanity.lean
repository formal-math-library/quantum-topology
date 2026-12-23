import Canon.CategoryTheory.Monoidal.Traced.Braided
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.Ring

namespace CategoryTheory

open MonoidalCategory

namespace TracedBraidedModel

variable (M : Type) [CommGroup M]

/-- The isomorphism `1` between two objects of `SingleObj M`. -/
def unitIso (X Y : SingleObj M) : X ≅ Y where
  hom := (1 : M)
  inv := (1 : M)
  hom_inv_id := mul_one (1 : M)
  inv_hom_id := mul_one (1 : M)

/-- `SingleObj M` is monoidal with tensor product the multiplication of `M`. -/
@[instance_reducible] def scalarMonoidal : MonoidalCategory (SingleObj M) where
  tensorObj _ _ := SingleObj.star M
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := ((f : M) * (g : M) : M)
  tensorUnit := SingleObj.star M
  associator _ _ _ := unitIso M _ _
  leftUnitor _ := unitIso M _ _
  rightUnitor _ := unitIso M _ _
  tensorHom_def f g := mul_comm (f : M) g
  id_tensorHom_id _ _ := mul_one (1 : M)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := mul_mul_mul_comm (g₁ : M) g₂ f₁ f₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ :=
    (one_mul _).trans ((mul_assoc (f₁ : M) f₂ f₃).trans (mul_one _).symm)
  leftUnitor_naturality f := (one_mul (f : M)).trans (mul_one (f : M)).symm
  rightUnitor_naturality f := (one_mul (f : M)).trans (mul_one (f : M)).symm
  pentagon _ _ _ _ := mul_one ((1 : M) * 1)
  triangle _ _ := mul_one (1 : M)

attribute [local instance] scalarMonoidal

/-- The graded scalar model. -/
abbrev Model := SingleObj M × Discrete (Multiplicative ℕ)

/-- The object of degree `n`. -/
def obj (n : ℕ) : Model M := (SingleObj.star M, Discrete.mk (Multiplicative.ofAdd n))

variable {M}

/-- The degree of an object. -/
def deg (X : Model M) : ℕ := Multiplicative.toAdd X.2.as

/-- The scalar of a morphism. -/
def sc {X Y : Model M} (f : X ⟶ Y) : M := f.1

/-- The morphism `X ⟶ Y` with scalar `m` (for `X.2 = Y.2`). -/
def mkHom (m : M) {X Y : Model M} (h : X.2.as = Y.2.as) : X ⟶ Y := (m, Discrete.eqToHom h)

lemma sc_ext {X Y : Model M} {f g : X ⟶ Y} (h : sc f = sc g) : f = g :=
  Prod.hom_ext h (Subsingleton.elim _ _)

lemma deg_eq {X Y : Model M} (f : X ⟶ Y) : deg X = deg Y :=
  congrArg Multiplicative.toAdd (Discrete.eq_of_hom f.2)

@[simp] lemma deg_tensor (X Y : Model M) : deg (X ⊗ Y) = deg X + deg Y := rfl
@[simp] lemma deg_unit : deg (𝟙_ (Model M)) = 0 := rfl
omit [CommGroup M] in
@[simp] lemma deg_obj (n : ℕ) : deg (obj M n) = n := rfl
@[simp] lemma sc_mkHom (m : M) {X Y : Model M} (h : X.2.as = Y.2.as) : sc (mkHom m h) = m := rfl
@[simp] lemma sc_comp {X Y Z : Model M} (f : X ⟶ Y) (g : Y ⟶ Z) : sc (f ≫ g) = sc g * sc f :=
  rfl
@[simp] lemma sc_id (X : Model M) : sc (𝟙 X) = 1 := rfl
@[simp] lemma sc_whiskerLeft (X : Model M) {Y Z : Model M} (f : Y ⟶ Z) : sc (X ◁ f) = sc f := rfl
@[simp] lemma sc_whiskerRight {Y Z : Model M} (f : Y ⟶ Z) (X : Model M) : sc (f ▷ X) = sc f :=
  rfl
@[simp] lemma sc_tensorHom {X₁ Y₁ X₂ Y₂ : Model M} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    sc (f ⊗ₘ g) = sc f * sc g := rfl
@[simp] lemma sc_associator_hom (X Y Z : Model M) : sc (α_ X Y Z).hom = 1 := rfl
@[simp] lemma sc_associator_inv (X Y Z : Model M) : sc (α_ X Y Z).inv = 1 := rfl
@[simp] lemma sc_leftUnitor_hom (X : Model M) : sc (λ_ X).hom = 1 := rfl
@[simp] lemma sc_leftUnitor_inv (X : Model M) : sc (λ_ X).inv = 1 := rfl
@[simp] lemma sc_rightUnitor_hom (X : Model M) : sc (ρ_ X).hom = 1 := rfl
@[simp] lemma sc_rightUnitor_inv (X : Model M) : sc (ρ_ X).inv = 1 := rfl

/-- The automorphism of `X` with scalar `m`. -/
def scalarAut (m : M) (X : Model M) : X ≅ X where
  hom := mkHom m rfl
  inv := mkHom m⁻¹ rfl
  hom_inv_id := sc_ext (by simp only [sc_comp, sc_mkHom, sc_id, inv_mul_cancel])
  inv_hom_id := sc_ext (by simp only [sc_comp, sc_mkHom, sc_id, mul_inv_cancel])

@[simp] lemma sc_scalarAut_hom (m : M) (X : Model M) : sc (scalarAut m X).hom = m := rfl
@[simp] lemma sc_scalarAut_inv (m : M) (X : Model M) : sc (scalarAut m X).inv = m⁻¹ := rfl

/-- The right trace `Tr^X f = sc f · p^{deg X}`. -/
def trR (p : M) (X : Model M) {A B : Model M} (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B :=
  mkHom (sc f * p ^ deg X) (mul_right_cancel (Discrete.eq_of_hom f.2))

/-- The left trace `Tr^X f = sc f · r^{deg X}`. -/
def trL (r : M) (X : Model M) {A B : Model M} (f : X ⊗ A ⟶ X ⊗ B) : A ⟶ B :=
  mkHom (sc f * r ^ deg X) (mul_left_cancel (Discrete.eq_of_hom f.2))

@[simp] lemma sc_trR (p : M) (X : Model M) {A B : Model M} (f : A ⊗ X ⟶ B ⊗ X) :
    sc (trR p X f) = sc f * p ^ deg X := rfl
@[simp] lemma sc_trL (r : M) (X : Model M) {A B : Model M} (f : X ⊗ A ⟶ X ⊗ B) :
    sc (trL r X f) = sc f * r ^ deg X := rfl

/-- The graded right trace of weight `p`. -/
def rightTrace (p : M) : RightTrace (Model M) where
  trace := trR p
  tightening := by
    intros; exact sc_ext (by simp only [sc_trR, sc_comp, sc_whiskerRight]; ac_rfl)
  sliding := by
    intro X Y A B f g
    exact sc_ext (by simp only [sc_trR, sc_comp, sc_whiskerLeft, deg_eq g]; ac_rfl)
  vanishing_unit := by
    intros; exact sc_ext (by simp only [sc_trR, sc_comp, sc_rightUnitor_hom, sc_rightUnitor_inv,
      deg_unit, pow_zero, mul_one, one_mul])
  vanishing_tensor := by
    intros; exact sc_ext (by simp only [sc_trR, sc_comp, sc_associator_hom, sc_associator_inv,
      deg_tensor, pow_add, one_mul, mul_one]; ac_rfl)
  strength := by
    intros; exact sc_ext (by simp only [sc_trR, sc_comp, sc_associator_hom, sc_associator_inv,
      sc_tensorHom, one_mul, mul_one]; ac_rfl)

/-- The graded left trace of weight `r`. -/
def leftTrace (r : M) : LeftTrace (Model M) where
  trace := trL r
  tightening := by
    intros; exact sc_ext (by simp only [sc_trL, sc_comp, sc_whiskerLeft]; ac_rfl)
  sliding := by
    intro X Y A B f g
    exact sc_ext (by simp only [sc_trL, sc_comp, sc_whiskerRight, deg_eq g]; ac_rfl)
  vanishing_unit := by
    intros; exact sc_ext (by simp only [sc_trL, sc_comp, sc_leftUnitor_hom, sc_leftUnitor_inv,
      deg_unit, pow_zero, mul_one, one_mul])
  vanishing_tensor := by
    intros; exact sc_ext (by simp only [sc_trL, sc_comp, sc_associator_hom, sc_associator_inv,
      deg_tensor, pow_add, one_mul, mul_one]; ac_rfl)
  strength := by
    intros; exact sc_ext (by simp only [sc_trL, sc_comp, sc_associator_hom, sc_associator_inv,
      sc_tensorHom, one_mul, mul_one]; ac_rfl)

@[simp] lemma sc_rightTrace (p : M) (X : Model M) {A B : Model M} (f : A ⊗ X ⟶ B ⊗ X) :
    sc ((rightTrace p).trace X f) = sc f * p ^ deg X := rfl
@[simp] lemma sc_leftTrace (r : M) (X : Model M) {A B : Model M} (f : X ⊗ A ⟶ X ⊗ B) :
    sc ((leftTrace r).trace X f) = sc f * r ^ deg X := rfl

/-- The graded planar trace with right weight `p` and left weight `r` (pivoting only
constrains objects of degree `0`). -/
def planarTrace (p r : M) : PlanarTrace (Model M) where
  right := rightTrace p
  left := leftTrace r
  interchange := by
    intros; exact sc_ext (by simp only [sc_rightTrace, sc_leftTrace, sc_comp,
      sc_associator_hom, sc_associator_inv, one_mul, mul_one]; ac_rfl)
  left_pivoting := by
    intro A B f
    have h : deg A + deg B = 0 := (deg_eq f).symm
    have hA : deg A = 0 := by omega
    have hB : deg B = 0 := by omega
    exact sc_ext (by simp only [sc_rightTrace, sc_leftTrace, sc_comp, sc_whiskerLeft,
      sc_whiskerRight, sc_leftUnitor_hom, sc_leftUnitor_inv, sc_rightUnitor_hom,
      sc_rightUnitor_inv, sc_associator_hom, sc_associator_inv, hA, hB, pow_zero, mul_one,
      one_mul])
  right_pivoting := by
    intro A B f
    have h : deg A + deg B = 0 := deg_eq f
    have hA : deg A = 0 := by omega
    have hB : deg B = 0 := by omega
    exact sc_ext (by simp only [sc_rightTrace, sc_leftTrace, sc_comp, sc_whiskerLeft,
      sc_whiskerRight, sc_leftUnitor_hom, sc_leftUnitor_inv, sc_rightUnitor_hom,
      sc_rightUnitor_inv, sc_associator_hom, sc_associator_inv, hA, hB, pow_zero, mul_one,
      one_mul])

@[simp] lemma planarTrace_right (p r : M) : (planarTrace p r).right = rightTrace p := rfl
@[simp] lemma planarTrace_left (p r : M) : (planarTrace p r).left = leftTrace r := rfl

/-- The braiding `c_{X,Y}` of scalar `q^{deg X · deg Y}`. -/
def braidIso (q : M) (X Y : Model M) : X ⊗ Y ≅ Y ⊗ X where
  hom := mkHom (q ^ (deg X * deg Y)) (mul_comm _ _)
  inv := mkHom (q ^ (deg X * deg Y))⁻¹ (mul_comm _ _)
  hom_inv_id := sc_ext (by simp only [sc_comp, sc_mkHom, sc_id, inv_mul_cancel])
  inv_hom_id := sc_ext (by simp only [sc_comp, sc_mkHom, sc_id, mul_inv_cancel])

@[simp] lemma sc_braidIso_hom (q : M) (X Y : Model M) :
    sc (braidIso q X Y).hom = q ^ (deg X * deg Y) := rfl
@[simp] lemma sc_braidIso_inv (q : M) (X Y : Model M) :
    sc (braidIso q X Y).inv = (q ^ (deg X * deg Y))⁻¹ := rfl

/-- The graded model is braided by `c_{X,Y} = q^{deg X · deg Y}`. -/
@[reducible] def braided (q : M) : BraidedCategory (Model M) where
  braiding := braidIso q
  braiding_naturality_right X Y Z f := sc_ext (by
    simp only [sc_comp, sc_whiskerLeft, sc_whiskerRight, sc_braidIso_hom, deg_eq f]; ac_rfl)
  braiding_naturality_left f Z := sc_ext (by
    simp only [sc_comp, sc_whiskerLeft, sc_whiskerRight, sc_braidIso_hom, deg_eq f]; ac_rfl)
  hexagon_forward X Y Z := sc_ext (by
    simp only [sc_comp, sc_whiskerLeft, sc_whiskerRight, sc_braidIso_hom, sc_associator_hom,
      deg_tensor, mul_add, pow_add, one_mul, mul_one]; ac_rfl)
  hexagon_reverse X Y Z := sc_ext (by
    simp only [sc_comp, sc_whiskerLeft, sc_whiskerRight, sc_braidIso_hom, sc_associator_inv,
      deg_tensor, add_mul, pow_add, one_mul, mul_one])

@[simp] lemma sc_braiding_hom (q : M) (X Y : Model M) :
    sc (@BraidedCategory.braiding (Model M) _ _ (braided q) X Y).hom = q ^ (deg X * deg Y) :=
  rfl
@[simp] lemma sc_braiding_inv (q : M) (X Y : Model M) :
    sc (@BraidedCategory.braiding (Model M) _ _ (braided q) X Y).inv =
      (q ^ (deg X * deg Y))⁻¹ :=
  rfl

/-- For `q * q = 1` the braiding `q^{deg X · deg Y}` is symmetric. -/
@[reducible] def symmetric (q : M) (hq : q * q = 1) : SymmetricCategory (Model M) where
  toBraidedCategory := braided q
  symmetry X Y := sc_ext (by
    simp only [sc_comp, sc_braiding_hom, sc_id]
    rw [Nat.mul_comm (deg Y), ← mul_pow, hq, one_pow])

/-- The Koszul sign braiding `(-1)^{deg X · deg Y}` on the model over `ℤˣ` (the graded
model of super vector spaces). -/
@[reducible] def signSymmetric : SymmetricCategory (Model ℤˣ) :=
  symmetric (-1) (Int.units_mul_self _)

end TracedBraidedModel

open TracedBraidedModel

attribute [local instance] TracedBraidedModel.scalarMonoidal

/-- Every graded planar trace with equal left and right weights is spherical.
Catalogue: qt-def-spherical-traced-category. -/
theorem SphericalTrace.exists_equal_weights {M : Type} [CommGroup M] (p : M) :
    ∃ S : SphericalTrace (Model M), S.toPlanarTrace = planarTrace p p :=
  ⟨{ toPlanarTrace := planarTrace p p
     spherical := fun _ => sc_ext (by simp only [planarTrace_left, planarTrace_right,
       sc_leftTrace, sc_rightTrace, sc_comp, sc_leftUnitor_hom, sc_leftUnitor_inv,
       sc_rightUnitor_hom, sc_rightUnitor_inv, mul_one, one_mul]) }, rfl⟩

/-- Non-instance (Remark 5.11): the graded planar trace with weights `p = ofAdd 1`,
`r = p⁻¹` over `Multiplicative ℤ` (braided traced by `BraidedTrace.exists_inverse_weights`) is
not spherical: the left and right dimensions of the degree-one object are `p⁻¹ ≠ p`.
Catalogue: qt-def-spherical-traced-category. -/
theorem SphericalTrace.not_exists_inverse_weights :
    ¬∃ S : SphericalTrace (Model (Multiplicative ℤ)),
      S.toPlanarTrace = planarTrace (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)⁻¹ := by
  rintro ⟨S, hS⟩
  have h := congrArg sc (S.spherical (𝟙 (obj (Multiplicative ℤ) 1)))
  rw [hS] at h
  exact absurd h (by decide)

/-- For every braiding weight `q`, the graded planar trace with inverse weights `(p, p⁻¹)` is
braided traced.
Catalogue: qt-def-braided-traced-category. -/
theorem BraidedTrace.exists_inverse_weights {M : Type} [CommGroup M] (q p : M) :
    letI := braided q
    ∃ T : BraidedTrace (Model M), T.toPlanarTrace = planarTrace p p⁻¹ :=
  letI := braided q
  by
    refine ⟨{ toPlanarTrace := planarTrace p p⁻¹
              curl_cancel := fun A => sc_ext ?_ }, rfl⟩
    simp only [planarTrace_left, planarTrace_right, sc_comp, sc_leftTrace, sc_rightTrace,
      sc_braiding_hom, sc_braiding_inv, sc_id]
    rw [mul_mul_mul_comm, mul_inv_cancel, one_mul, inv_pow, inv_mul_cancel]

/-- Non-instance (Lemma 5.8(a), the degree argument): over `Multiplicative ℤ` with trivial
braiding, the planar graded trace with weights `(1, ofAdd 1)` is not braided traced, since
(5.4) multiplies the degree-one object by `ofAdd 1 ≠ 1`.
Catalogue: qt-def-braided-traced-category. -/
theorem BraidedTrace.not_exists_one_ofAdd :
    letI := braided (1 : Multiplicative ℤ)
    ¬∃ T : BraidedTrace (Model (Multiplicative ℤ)),
      T.toPlanarTrace = planarTrace 1 (Multiplicative.ofAdd 1) :=
  letI := braided (1 : Multiplicative ℤ)
  by
    rintro ⟨T, hT⟩
    have h := congrArg sc (T.curl_cancel (obj (Multiplicative ℤ) 1))
    rw [hT] at h
    exact absurd h (by decide)

/-- In the graded model with weights `(p, p⁻¹)`, `a = deg A`, the induced twists are the scalars
`θ_A = Tr_L c = q^{a²} p^{-a}`, `θ_A⁻¹ = Tr_R c⁻¹ = q^{-a²} p^a`, `θ'_A = Tr_R c = q^{a²} p^a` and
`θ'_A⁻¹ = Tr_L c⁻¹ = q^{-a²} p^{-a}`.
Catalogue: qt-con-twist-induced-by-a-braided-traced-structure. -/
theorem BraidedTrace.sc_twist_model {M : Type} [CommGroup M] (q p : M) :
    letI := braided q
    ∀ T : BraidedTrace (Model M), T.toPlanarTrace = planarTrace p p⁻¹ → ∀ A : Model M,
      sc (T.twist A) = q ^ (deg A * deg A) * p⁻¹ ^ deg A ∧
      sc (T.twistInv A) = (q ^ (deg A * deg A))⁻¹ * p ^ deg A ∧
      sc (T.twist' A) = q ^ (deg A * deg A) * p ^ deg A ∧
      sc (T.twistInv' A) = (q ^ (deg A * deg A))⁻¹ * p⁻¹ ^ deg A :=
  letI := braided q
  by
    intro T hT A
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [BraidedTrace.twist, BraidedTrace.twistInv, BraidedTrace.twist',
        BraidedTrace.twistInv', hT, planarTrace_left, planarTrace_right, sc_leftTrace,
        sc_rightTrace, sc_braiding_hom, sc_braiding_inv]

/-- Non-canonicity (Remark 5.9): over `Multiplicative ℤ` with weights `(ofAdd 1, (ofAdd 1)⁻¹)`
the two induced twists `Tr_L c` and `Tr_R c` differ on the degree-one object.
Catalogue: qt-con-twist-induced-by-a-braided-traced-structure. -/
theorem BraidedTrace.twist_ne_twist' :
    letI := braided (1 : Multiplicative ℤ)
    ∀ T : BraidedTrace (Model (Multiplicative ℤ)),
      T.toPlanarTrace = planarTrace (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)⁻¹ →
      T.twist (obj _ 1) ≠ T.twist' (obj _ 1) :=
  letI := braided (1 : Multiplicative ℤ)
  by
    intro T hT h
    have h' := congrArg sc h
    simp only [BraidedTrace.twist, BraidedTrace.twist', hT] at h'
    exact absurd h' (by decide)

/-- In the graded model the induced twist satisfies the balance equation (3.3)
`θ_{X ⊗ Y} = c_{Y,X} ∘ (θ_Y ⊗ θ_X) ∘ c_{X,Y}` (Remark 5.9 in its easiest instance).
Catalogue: qt-con-twist-induced-by-a-braided-traced-structure. -/
theorem BraidedTrace.twist_tensor_model {M : Type} [CommGroup M] (q p : M) :
    letI := braided q
    ∀ T : BraidedTrace (Model M), T.toPlanarTrace = planarTrace p p⁻¹ →
      ∀ X Y : Model M,
        T.twist (X ⊗ Y) = (β_ X Y).hom ≫ (T.twist Y ⊗ₘ T.twist X) ≫ (β_ Y X).hom :=
  letI := braided q
  by
    intro T hT X Y
    refine sc_ext ?_
    simp only [BraidedTrace.twist, hT, planarTrace_left, sc_leftTrace, sc_comp, sc_tensorHom,
      sc_braiding_hom, deg_tensor]
    rw [show (deg X + deg Y) * (deg X + deg Y) =
        deg X * deg X + deg Y * deg Y + deg X * deg Y + deg Y * deg X by ring]
    simp only [pow_add]
    ac_rfl

/-- By (5.4), `θ⁻¹ = Tr_R c⁻¹` is a left inverse of the induced twist `θ = Tr_L c`, in every
braided traced category.
Catalogue: qt-con-twist-induced-by-a-braided-traced-structure. -/
theorem BraidedTrace.twistInv_comp_twist {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (T : BraidedTrace C) (A : C) : T.twistInv A ≫ T.twist A = 𝟙 A :=
  T.curl_cancel A

/-- For every braiding weight `q`, the trivial-weight right trace with twist `θ_X = q^{(deg X)²}`
is balanced traced.
Catalogue: qt-def-balanced-traced-category. -/
theorem BalancedTrace.exists_model {M : Type} [CommGroup M] (q : M) :
    letI := braided q
    ∃ T : BalancedTrace (Model M), T.toRightTrace = rightTrace 1 ∧
      ∀ X, sc (T.twist X).hom = q ^ (deg X * deg X) :=
  letI := braided q
  by
    refine ⟨{ toRightTrace := rightTrace 1
              twist := fun X => scalarAut (q ^ (deg X * deg X)) X
              twist_naturality := fun f => sc_ext ?_
              twist_unit := sc_ext ?_
              twist_tensor := fun X Y => sc_ext ?_
              yanking := fun X => sc_ext ?_
              yanking_inv := fun X => sc_ext ?_ }, rfl, fun _ => rfl⟩
    · simp only [sc_comp, sc_scalarAut_hom, deg_eq f]; ac_rfl
    · simp only [sc_scalarAut_hom, sc_id, deg_unit, mul_zero, pow_zero]
    · simp only [sc_comp, sc_tensorHom, sc_scalarAut_hom, sc_braiding_hom, deg_tensor]
      rw [show (deg X + deg Y) * (deg X + deg Y) =
          deg X * deg X + deg Y * deg Y + deg X * deg Y + deg Y * deg X by ring]
      simp only [pow_add]
      ac_rfl
    · simp only [sc_rightTrace, sc_braiding_hom, sc_scalarAut_hom, one_pow, mul_one]
    · simp only [sc_rightTrace, sc_braiding_inv, sc_scalarAut_inv, one_pow, mul_one]

/-- Non-instance (Remark 5.18): over `Multiplicative ℤ` with trivial braiding, the right trace of
weight `ofAdd 1` admits no twist: yanking forces `θ = ofAdd 1` and `θ⁻¹ = ofAdd 1` on the
degree-one object.
Catalogue: qt-def-balanced-traced-category. -/
theorem BalancedTrace.not_exists_ofAdd :
    letI := braided (1 : Multiplicative ℤ)
    ¬∃ T : BalancedTrace (Model (Multiplicative ℤ)),
      T.toRightTrace = rightTrace (Multiplicative.ofAdd 1) :=
  letI := braided (1 : Multiplicative ℤ)
  by
    rintro ⟨T, hT⟩
    have h := (T.twist (obj _ 1)).hom_inv_id
    rw [← T.yanking, ← T.yanking_inv, hT] at h
    exact absurd (congrArg sc h) (by decide)

/-- Left yanking (the ⸢shoe string⸣): the derived left trace sends `c_{X,X}` to `θ_X`.
Catalogue: qt-con-left-trace-defined-from-the-right-trace-in-a-balanced-traced. -/
theorem BalancedTrace.leftTrace_braiding {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (T : BalancedTrace C) (X : C) :
    T.leftTrace X (β_ X X).hom = (T.twist X).hom := by
  rw [BalancedTrace.leftTrace, Iso.inv_hom_id_assoc, T.yanking]

/-- Left yanking for the inverse: the derived left trace sends `c_{X,X}⁻¹` to `θ_X⁻¹`.
Catalogue: qt-con-left-trace-defined-from-the-right-trace-in-a-balanced-traced. -/
theorem BalancedTrace.leftTrace_braiding_inv {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (T : BalancedTrace C) (X : C) :
    T.leftTrace X (β_ X X).inv = (T.twist X).inv := by
  rw [BalancedTrace.leftTrace, Iso.inv_hom_id, Category.comp_id, T.yanking_inv]

/-- In the graded model the derived left trace of a right trace of weight `p` is the left trace
of the same weight, `Tr^X_L f = sc f · p^{deg X}`, for every braiding weight `q` (the braidings
cancel; spherical in its easiest instance).
Catalogue: qt-con-left-trace-defined-from-the-right-trace-in-a-balanced-traced. -/
theorem BalancedTrace.sc_leftTrace_model {M : Type} [CommGroup M] (q p : M) :
    letI := braided q
    ∀ T : BalancedTrace (Model M), T.toRightTrace = rightTrace p →
      ∀ (X A B : Model M) (f : X ⊗ A ⟶ X ⊗ B), sc (T.leftTrace X f) = sc f * p ^ deg X :=
  letI := braided q
  by
    intro T hT X A B f
    have hab : deg A = deg B := by have := deg_eq f; simp only [deg_tensor] at this; omega
    simp only [BalancedTrace.leftTrace, hT, sc_rightTrace, sc_comp, sc_braiding_hom,
      sc_braiding_inv]
    rw [hab, mul_right_comm (q ^ _) (sc f), mul_inv_cancel, one_mul]

/-- Super trace: for a symmetric braiding weight `q` (`q * q = 1`), the right trace of weight `q`
is symmetric traced (for `q = -1 ∈ ℤˣ`, the super trace of super vector spaces).
Catalogue: qt-def-symmetric-traced-category-symmetric-monoidal-category-with-t. -/
theorem SymmetricTrace.exists_superTrace {M : Type} [CommGroup M] (q : M) (hq : q * q = 1) :
    letI := symmetric q hq
    ∃ T : SymmetricTrace (Model M), T.toRightTrace = rightTrace q :=
  letI := symmetric q hq
  by
    refine ⟨{ toRightTrace := rightTrace q
              yanking := fun X => sc_ext ?_ }, rfl⟩
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self (deg X)
    have hk' : deg X * deg X + deg X = k + k := by rw [← hk]; ring
    simp only [sc_rightTrace, sc_braiding_hom, sc_id]
    rw [← pow_add, hk', pow_add, ← mul_pow, hq, one_pow]

/-- Non-instance: with the Koszul sign braiding over `ℤˣ`, the trivial-weight right trace is not
symmetric traced (yanking fails on the odd line: `Tr(c) = -1`).
Catalogue: qt-def-symmetric-traced-category-symmetric-monoidal-category-with-t. -/
theorem SymmetricTrace.not_exists_one :
    letI := signSymmetric
    ¬∃ T : SymmetricTrace (Model ℤˣ), T.toRightTrace = rightTrace 1 :=
  letI := signSymmetric
  by
    rintro ⟨T, hT⟩
    have h := congrArg sc (T.yanking (obj ℤˣ 1))
    rw [hT] at h
    exact absurd h (by decide)

/-- The trivial-weight right trace with the trivial braiding is strict symmetric traced.
Catalogue: qt-def-strict-symmetric-traced-category. -/
theorem StrictSymmetricTrace.exists_trivial {M : Type} [CommGroup M] :
    letI := symmetric (1 : M) (mul_one 1)
    ∃ T : StrictSymmetricTrace (Model M), T.toRightTrace = rightTrace 1 :=
  letI := symmetric (1 : M) (mul_one 1)
  by
    exact ⟨{ toRightTrace := rightTrace 1
             yanking := fun _ => sc_ext (by
               simp only [sc_rightTrace, sc_braiding_hom, sc_id, one_pow, mul_one])
             trace_id := fun _ _ => sc_ext (by
               simp only [sc_rightTrace, sc_id, one_pow, mul_one]) },
      rfl⟩

/-- Non-instance: the super trace over `ℤˣ` (symmetric traced by
`SymmetricTrace.exists_superTrace`) is not strict: `Tr^X(id_{I ⊗ X}) = -1` on the odd line.
Catalogue: qt-def-strict-symmetric-traced-category. -/
theorem StrictSymmetricTrace.not_exists_superTrace :
    letI := signSymmetric
    ¬∃ T : StrictSymmetricTrace (Model ℤˣ), T.toRightTrace = rightTrace (-1) :=
  letI := signSymmetric
  by
    rintro ⟨T, hT⟩
    have h := congrArg sc (T.trace_id (𝟙_ _) (obj ℤˣ 1))
    rw [hT] at h
    exact absurd h (by decide)

namespace TracedBraidedModel

/-- The non-symmetric braiding `c_{X,Y} = t^{deg X · deg Y}`, `t = ofAdd 1`, on the graded
model over `Multiplicative ℤ`. -/
@[reducible] def braidedOfAdd : BraidedCategory (Model (Multiplicative ℤ)) :=
  braided (Multiplicative.ofAdd 1)

end TracedBraidedModel

namespace TracedBigradedModel

variable (M : Type) [CommGroup M]

/-- The bigraded scalar model, objects graded by `ℕ × ℕ`. -/
abbrev BiModel := SingleObj M × Discrete (Multiplicative (ℕ × ℕ))

/-- The object of bidegree `(a, b)`. -/
def biObj (a b : ℕ) : BiModel M := (SingleObj.star M, Discrete.mk (Multiplicative.ofAdd (a, b)))

variable {M}

/-- The bidegree of an object. -/
def bideg (X : BiModel M) : ℕ × ℕ := Multiplicative.toAdd X.2.as

/-- The scalar of a morphism. -/
def bsc {X Y : BiModel M} (f : X ⟶ Y) : M := f.1

/-- The morphism `X ⟶ Y` with scalar `m` (for `X.2 = Y.2`). -/
def bMkHom (m : M) {X Y : BiModel M} (h : X.2.as = Y.2.as) : X ⟶ Y := (m, Discrete.eqToHom h)

lemma bsc_ext {X Y : BiModel M} {f g : X ⟶ Y} (h : bsc f = bsc g) : f = g :=
  Prod.hom_ext h (Subsingleton.elim _ _)

lemma bideg_eq {X Y : BiModel M} (f : X ⟶ Y) : bideg X = bideg Y :=
  congrArg Multiplicative.toAdd (Discrete.eq_of_hom f.2)

@[simp] lemma bideg_tensor (X Y : BiModel M) : bideg (X ⊗ Y) = bideg X + bideg Y := rfl
@[simp] lemma bsc_bMkHom (m : M) {X Y : BiModel M} (h : X.2.as = Y.2.as) :
    bsc (bMkHom m h) = m := rfl
@[simp] lemma bsc_comp {X Y Z : BiModel M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    bsc (f ≫ g) = bsc g * bsc f := rfl
@[simp] lemma bsc_id (X : BiModel M) : bsc (𝟙 X) = 1 := rfl
@[simp] lemma bsc_whiskerLeft (X : BiModel M) {Y Z : BiModel M} (f : Y ⟶ Z) :
    bsc (X ◁ f) = bsc f := rfl
@[simp] lemma bsc_whiskerRight {Y Z : BiModel M} (f : Y ⟶ Z) (X : BiModel M) :
    bsc (f ▷ X) = bsc f := rfl
@[simp] lemma bsc_tensorHom {X₁ Y₁ X₂ Y₂ : BiModel M} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    bsc (f ⊗ₘ g) = bsc f * bsc g := rfl
@[simp] lemma bsc_associator_hom (X Y Z : BiModel M) : bsc (α_ X Y Z).hom = 1 := rfl
@[simp] lemma bsc_associator_inv (X Y Z : BiModel M) : bsc (α_ X Y Z).inv = 1 := rfl
@[simp] lemma bsc_rightUnitor_hom (X : BiModel M) : bsc (ρ_ X).hom = 1 := rfl
@[simp] lemma bsc_rightUnitor_inv (X : BiModel M) : bsc (ρ_ X).inv = 1 := rfl

/-- The right trace `Tr^X f = sc f` (every object has dimension `1`). -/
def biTr (X : BiModel M) {A B : BiModel M} (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B :=
  bMkHom (bsc f) (mul_right_cancel (Discrete.eq_of_hom f.2))

@[simp] lemma bsc_biTr (X : BiModel M) {A B : BiModel M} (f : A ⊗ X ⟶ B ⊗ X) :
    bsc (biTr X f) = bsc f := rfl

/-- The dimension-one right trace on the bigraded model. -/
def biRightTrace : RightTrace (BiModel M) where
  trace := biTr
  tightening := by
    intros; exact bsc_ext (by simp only [bsc_biTr, bsc_comp, bsc_whiskerRight])
  sliding := by
    intros; exact bsc_ext (by simp only [bsc_biTr, bsc_comp, bsc_whiskerLeft]; ac_rfl)
  vanishing_unit := by
    intros; exact bsc_ext (by simp only [bsc_biTr, bsc_comp, bsc_rightUnitor_hom,
      bsc_rightUnitor_inv, mul_one, one_mul])
  vanishing_tensor := by
    intros; exact bsc_ext (by simp only [bsc_biTr, bsc_comp, bsc_associator_hom,
      bsc_associator_inv, mul_one, one_mul])
  strength := by
    intros; exact bsc_ext (by simp only [bsc_biTr, bsc_comp, bsc_associator_hom,
      bsc_associator_inv, bsc_tensorHom, one_mul, mul_one])

@[simp] lemma bsc_biRightTrace (X : BiModel M) {A B : BiModel M} (f : A ⊗ X ⟶ B ⊗ X) :
    bsc ((biRightTrace (M := M)).trace X f) = bsc f := rfl

/-- The braiding exponent `a d + b c` of bidegrees `(a, b)` and `(c, d)`. -/
def ex (X Y : BiModel M) : ℕ := (bideg X).1 * (bideg Y).2 + (bideg X).2 * (bideg Y).1

lemma ex_tensor_left (X Y Z : BiModel M) : ex (X ⊗ Y) Z = ex X Z + ex Y Z := by
  simp only [ex, bideg_tensor, Prod.fst_add, Prod.snd_add]; ring

lemma ex_tensor_right (X Y Z : BiModel M) : ex X (Y ⊗ Z) = ex X Y + ex X Z := by
  simp only [ex, bideg_tensor, Prod.fst_add, Prod.snd_add]; ring

omit [CommGroup M] in
lemma ex_comm (X Y : BiModel M) : ex X Y = ex Y X := by simp only [ex]; ring

omit [CommGroup M] in
lemma ex_self (X : BiModel M) :
    ex X X = (bideg X).1 * (bideg X).2 + (bideg X).1 * (bideg X).2 := by simp only [ex]; ring

/-- The braiding `c_{X,Y}` of scalar `q^{ex X Y}`. -/
def biBraidIso (q : M) (X Y : BiModel M) : X ⊗ Y ≅ Y ⊗ X where
  hom := bMkHom (q ^ ex X Y) (mul_comm _ _)
  inv := bMkHom (q ^ ex X Y)⁻¹ (mul_comm _ _)
  hom_inv_id := bsc_ext (by simp only [bsc_comp, bsc_bMkHom, bsc_id, inv_mul_cancel])
  inv_hom_id := bsc_ext (by simp only [bsc_comp, bsc_bMkHom, bsc_id, mul_inv_cancel])

@[simp] lemma bsc_biBraidIso_hom (q : M) (X Y : BiModel M) :
    bsc (biBraidIso q X Y).hom = q ^ ex X Y := rfl
@[simp] lemma bsc_biBraidIso_inv (q : M) (X Y : BiModel M) :
    bsc (biBraidIso q X Y).inv = (q ^ ex X Y)⁻¹ := rfl

/-- The bigraded model is braided by `c_{X,Y} = q^{ex X Y}`. -/
@[reducible] def biBraided (q : M) : BraidedCategory (BiModel M) where
  braiding := biBraidIso q
  braiding_naturality_right X Y Z f := bsc_ext (by
    simp only [bsc_comp, bsc_whiskerLeft, bsc_whiskerRight, bsc_biBraidIso_hom, ex,
      bideg_eq f]; ac_rfl)
  braiding_naturality_left f Z := bsc_ext (by
    simp only [bsc_comp, bsc_whiskerLeft, bsc_whiskerRight, bsc_biBraidIso_hom, ex,
      bideg_eq f]; ac_rfl)
  hexagon_forward X Y Z := bsc_ext (by
    simp only [bsc_comp, bsc_whiskerLeft, bsc_whiskerRight, bsc_biBraidIso_hom,
      bsc_associator_hom, ex_tensor_right, pow_add, one_mul, mul_one]; ac_rfl)
  hexagon_reverse X Y Z := bsc_ext (by
    simp only [bsc_comp, bsc_whiskerLeft, bsc_whiskerRight, bsc_biBraidIso_hom,
      bsc_associator_inv, ex_tensor_left, pow_add, one_mul, mul_one])

@[simp] lemma bsc_biBraiding_hom (q : M) (X Y : BiModel M) :
    bsc (@BraidedCategory.braiding (BiModel M) _ _ (biBraided q) X Y).hom = q ^ ex X Y := rfl

/-- For `q * q = 1` the braiding `q^{ex X Y}` is symmetric. -/
@[reducible] def biSymmetric (q : M) (hq : q * q = 1) : SymmetricCategory (BiModel M) where
  toBraidedCategory := biBraided q
  symmetry X Y := bsc_ext (by
    simp only [bsc_comp, bsc_biBraiding_hom, bsc_id]
    rw [ex_comm Y X, ← mul_pow, hq, one_pow])

/-- The sign braiding `(-1)^{a d + b c}` on the bigraded model over `ℤˣ`. -/
@[reducible] def koszulBiSymmetric : SymmetricCategory (BiModel ℤˣ) :=
  biSymmetric (-1) (Int.units_mul_self _)

end TracedBigradedModel

open TracedBigradedModel

/-- Inhabitant: the graded planar trace over `Multiplicative ℤ` with both weights `t = ofAdd 1`
(the degree-one object has dimension `t ≠ 1`) is spherical.
Catalogue: qt-def-spherical-traced-category. -/
def sphericalTraceGraded : SphericalTrace (Model (Multiplicative ℤ)) where
  toPlanarTrace := planarTrace (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  spherical _ := sc_ext (by simp only [planarTrace_left, planarTrace_right, sc_leftTrace,
    sc_rightTrace, sc_comp, sc_leftUnitor_hom, sc_leftUnitor_inv, sc_rightUnitor_hom,
    sc_rightUnitor_inv, mul_one, one_mul])

section BraidedInhabitant

attribute [local instance] TracedBraidedModel.braidedOfAdd

/-- Inhabitant: with the non-symmetric braiding `t^{deg X · deg Y}` over `Multiplicative ℤ`, the
graded planar trace with weights `(t, t⁻¹)`, `t = ofAdd 1`, is braided traced (and, by
`SphericalTrace.not_exists_inverse_weights`, not spherical).
Catalogue: qt-def-braided-traced-category. -/
def braidedTraceGraded : BraidedTrace (Model (Multiplicative ℤ)) where
  toPlanarTrace := planarTrace (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)⁻¹
  curl_cancel _ := sc_ext (by
    simp only [planarTrace_left, planarTrace_right, sc_comp, sc_leftTrace, sc_rightTrace,
      sc_braiding_hom, sc_braiding_inv, sc_id]
    rw [mul_mul_mul_comm, mul_inv_cancel, one_mul, inv_pow, inv_mul_cancel])

end BraidedInhabitant

section SymmetricInhabitant

attribute [local instance] TracedBraidedModel.signSymmetric

/-- Inhabitant: the super trace (weight `-1`) on the graded model over `ℤˣ` with the Koszul sign
braiding is symmetric traced.
Catalogue: qt-def-symmetric-traced-category-symmetric-monoidal-category-with-t. -/
def superSymmetricTrace : SymmetricTrace (Model ℤˣ) where
  toRightTrace := rightTrace (-1)
  yanking X := sc_ext (by
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self (deg X)
    have hk' : deg X * deg X + deg X = k + k := by rw [← hk]; ring
    simp only [sc_rightTrace, sc_braiding_hom, sc_id]
    rw [← pow_add, hk', pow_add, ← mul_pow, Int.units_mul_self, one_pow])

end SymmetricInhabitant

section StrictInhabitant

attribute [local instance] TracedBigradedModel.koszulBiSymmetric

/-- Inhabitant: the dimension-one trace on the bigraded model over `ℤˣ` with the symmetric sign
braiding `(-1)^{a d + b c}` is strict symmetric traced.
Catalogue: qt-def-strict-symmetric-traced-category. -/
def strictSymmetricTraceBigraded : StrictSymmetricTrace (BiModel ℤˣ) where
  toRightTrace := biRightTrace
  yanking X := bsc_ext (by
    simp only [bsc_biRightTrace, bsc_biBraiding_hom, bsc_id]
    rw [ex_self, pow_add, ← mul_pow, Int.units_mul_self, one_pow])
  trace_id _ _ := bsc_ext (by simp only [bsc_biRightTrace, bsc_id])

/-- Non-degeneracy of `strictSymmetricTraceBigraded`: its braiding of the bidegree-`(1, 0)` and
bidegree-`(0, 1)` objects is the sign `-1`, not the identity.
Catalogue: qt-def-strict-symmetric-traced-category. -/
theorem StrictSymmetricTrace.bsc_braiding_biObj :
    bsc (β_ (biObj ℤˣ 1 0) (biObj ℤˣ 0 1)).hom = -1 := by
  simp only [bsc_biBraiding_hom]; decide

end StrictInhabitant

/-- Test (non-triviality of `sphericalTraceGraded`): the right dimension of the degree-one
object is the weight `t = ofAdd 1`, not `1`. -/
theorem sc_sphericalTraceGraded_dim_one :
    sc (sphericalTraceGraded.right.trace (obj _ 1) (𝟙 (𝟙_ _ ⊗ obj (Multiplicative ℤ) 1))) =
      Multiplicative.ofAdd 1 := by
  show sc ((planarTrace (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)).right.trace
    (obj _ 1) (𝟙 _)) = _
  simp only [planarTrace_right, sc_rightTrace, sc_id, deg_obj, pow_one, one_mul]

theorem sphericalTraceGraded_dim_one_ne_one :
    sc (sphericalTraceGraded.right.trace (obj _ 1) (𝟙 (𝟙_ _ ⊗ obj (Multiplicative ℤ) 1))) ≠
      1 := by
  rw [sc_sphericalTraceGraded_dim_one]; decide

section BraidedTest

attribute [local instance] TracedBraidedModel.braidedOfAdd

/-- Test (non-triviality of `braidedTraceGraded`): the right dimension of the degree-one object
is `t = ofAdd 1 ≠ 1`. -/
theorem sc_braidedTraceGraded_dim_one :
    sc (braidedTraceGraded.right.trace (obj _ 1) (𝟙 (𝟙_ _ ⊗ obj (Multiplicative ℤ) 1))) =
      Multiplicative.ofAdd 1 := by
  show sc ((planarTrace (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)⁻¹).right.trace
    (obj _ 1) (𝟙 _)) = _
  simp only [planarTrace_right, sc_rightTrace, sc_id, deg_obj, pow_one, one_mul]

/-- The braiding of `braidedTraceGraded`'s carrier is not symmetric on the degree-one
object: `c_{1,1} = t`, so `c_{1,1} ∘ c_{1,1} = t² ≠ id`. -/
theorem sc_braiding_obj_one_obj_one :
    sc (β_ (obj (Multiplicative ℤ) 1) (obj (Multiplicative ℤ) 1)).hom = Multiplicative.ofAdd 1 := by
  simp only [sc_braiding_hom, deg_obj, mul_one, pow_one]

end BraidedTest

section SymmetricTest

attribute [local instance] TracedBraidedModel.signSymmetric

/-- Test (non-triviality of `superSymmetricTrace`): the super dimension of the odd line is
`-1`, the trace of the identity of the degree-one object. -/
theorem sc_superSymmetricTrace_dim_one :
    sc (superSymmetricTrace.trace (obj ℤˣ 1) (𝟙 (𝟙_ _ ⊗ obj ℤˣ 1))) = -1 := by
  show sc ((rightTrace (-1)).trace (obj _ 1) (𝟙 _)) = _
  simp only [sc_rightTrace, sc_id, deg_obj, pow_one, one_mul]

end SymmetricTest

section BalancedInhabitant

attribute [local instance] TracedBraidedModel.braidedOfAdd

/-- Inhabitant: with the braiding `t^{deg X · deg Y}` over `Multiplicative ℤ`, the dimension-one
right trace with the NON-TRIVIAL twist `θ_X = t^{(deg X)²}` (`θ = t ≠ id` on the degree-one
object) is balanced traced: the closed form of `BalancedTrace.exists_model`.
Catalogue: qt-def-balanced-traced-category. -/
def balancedTraceGraded : BalancedTrace (Model (Multiplicative ℤ)) where
  toRightTrace := rightTrace 1
  twist X := scalarAut (Multiplicative.ofAdd 1 ^ (deg X * deg X)) X
  twist_naturality f := sc_ext (by simp only [sc_comp, sc_scalarAut_hom, deg_eq f]; ac_rfl)
  twist_unit := sc_ext (by simp only [sc_scalarAut_hom, sc_id, deg_unit, mul_zero, pow_zero])
  twist_tensor X Y := sc_ext (by
    simp only [sc_comp, sc_tensorHom, sc_scalarAut_hom, sc_braiding_hom, deg_tensor, ← pow_add]
    congr 1
    ring)
  yanking X := sc_ext (by
    simp only [sc_rightTrace, sc_braiding_hom, sc_scalarAut_hom, one_pow, mul_one])
  yanking_inv X := sc_ext (by
    simp only [sc_rightTrace, sc_braiding_inv, sc_scalarAut_inv, one_pow, mul_one])

/-- The twist of `balancedTraceGraded` on the degree-one object is `t = ofAdd 1`. -/
theorem sc_balancedTraceGraded_twist_one :
    sc (balancedTraceGraded.twist (obj _ 1)).hom = Multiplicative.ofAdd 1 := by
  show sc (scalarAut _ _).hom = _
  simp only [sc_scalarAut_hom, deg_obj, mul_one, pow_one]

/-- The twist of `balancedTraceGraded` is not the identity. -/
theorem balancedTraceGraded_twist_one_ne_id :
    (balancedTraceGraded.twist (obj _ 1)).hom ≠ 𝟙 (obj (Multiplicative ℤ) 1) := fun h => by
  have h' := congrArg sc h
  rw [sc_balancedTraceGraded_twist_one, sc_id] at h'
  exact absurd h' (by decide)

end BalancedInhabitant

section SuperBalancedInhabitant

attribute [local instance] TracedBraidedModel.signSymmetric

/-- Inhabitant: on the graded model over `ℤˣ` with the Koszul sign braiding, the dimension-one
right trace with the parity twist `θ_X = (-1)^{(deg X)²} = (-1)^{deg X}` (`θ = -1 ≠ id` on the odd
line) is balanced traced: a symmetric carrier with a non-trivial twist.
Catalogue: qt-def-balanced-traced-category. -/
def superBalancedTrace : BalancedTrace (Model ℤˣ) where
  toRightTrace := rightTrace 1
  twist X := scalarAut ((-1 : ℤˣ) ^ (deg X * deg X)) X
  twist_naturality f := sc_ext (by simp only [sc_comp, sc_scalarAut_hom, deg_eq f]; ac_rfl)
  twist_unit := sc_ext (by simp only [sc_scalarAut_hom, sc_id, deg_unit, mul_zero, pow_zero])
  twist_tensor X Y := sc_ext (by
    simp only [sc_comp, sc_tensorHom, sc_scalarAut_hom, sc_braiding_hom, deg_tensor, ← pow_add]
    congr 1
    ring)
  yanking X := sc_ext (by
    simp only [sc_rightTrace, sc_braiding_hom, sc_scalarAut_hom, one_pow, mul_one])
  yanking_inv X := sc_ext (by
    simp only [sc_rightTrace, sc_braiding_inv, sc_scalarAut_inv, one_pow, mul_one])

/-- The twist of `superBalancedTrace` on the odd line is `-1`. -/
theorem sc_superBalancedTrace_twist_one : sc (superBalancedTrace.twist (obj _ 1)).hom = -1 := by
  show sc (scalarAut _ _).hom = _
  simp only [sc_scalarAut_hom, deg_obj, mul_one, pow_one]

/-- The twist of `superBalancedTrace` is not the identity. -/
theorem superBalancedTrace_twist_one_ne_id :
    (superBalancedTrace.twist (obj _ 1)).hom ≠ 𝟙 (obj ℤˣ 1) := fun h => by
  have h' := congrArg sc h
  rw [sc_superBalancedTrace_twist_one, sc_id] at h'
  exact absurd h' (by decide)

end SuperBalancedInhabitant

section TwistValueTests

attribute [local instance] TracedBraidedModel.braidedOfAdd

/-- On the degree-two object of `braidedTraceGraded` (braiding `t^{deg X · deg Y}`,
weights `(t, t⁻¹)`, `t = ofAdd 1`) the induced twist `θ = Tr_L c` has scalar `t^4 · t⁻² = t²`, so
it is not the identity (scalar `1`), the fallback value of an endomorphism.
Catalogue: qt-con-twist-induced-by-a-braided-traced-structure. -/
theorem BraidedTrace.twist_test_graded_two :
    sc (BraidedTrace.twist braidedTraceGraded (obj (Multiplicative ℤ) 2)) =
        Multiplicative.ofAdd 2 ∧
      BraidedTrace.twist braidedTraceGraded (obj (Multiplicative ℤ) 2) ≠ 𝟙 _ := by
  have h := (BraidedTrace.sc_twist_model (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    braidedTraceGraded rfl (obj _ 2)).1
  simp only [deg_obj] at h
  refine ⟨h.trans (by decide), fun h' => ?_⟩
  have h'' := congrArg sc h'
  rw [h, sc_id] at h''
  exact absurd h'' (by decide)

/-- On the degree-two object of `braidedTraceGraded` the inverse twist
`θ⁻¹ = Tr_R c⁻¹` has scalar `t⁻⁴ · t² = t⁻²`, so it is not the identity (scalar `1`).
Catalogue: qt-con-twist-induced-by-a-braided-traced-structure. -/
theorem BraidedTrace.twistInv_test_graded_two :
    sc (BraidedTrace.twistInv braidedTraceGraded (obj (Multiplicative ℤ) 2)) =
        Multiplicative.ofAdd (-2) ∧
      BraidedTrace.twistInv braidedTraceGraded (obj (Multiplicative ℤ) 2) ≠ 𝟙 _ := by
  have h := (BraidedTrace.sc_twist_model (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    braidedTraceGraded rfl (obj _ 2)).2.1
  simp only [deg_obj] at h
  refine ⟨h.trans (by decide), fun h' => ?_⟩
  have h'' := congrArg sc h'
  rw [h, sc_id] at h''
  exact absurd h'' (by decide)

/-- On the degree-two object of `braidedTraceGraded` the second induced twist
`θ' = Tr_R c` has scalar `t^4 · t² = t⁶`, so it is not the identity (scalar `1`).
Catalogue: qt-con-twist-induced-by-a-braided-traced-structure. -/
theorem BraidedTrace.twist'_test_graded_two :
    sc (BraidedTrace.twist' braidedTraceGraded (obj (Multiplicative ℤ) 2)) =
        Multiplicative.ofAdd 6 ∧
      BraidedTrace.twist' braidedTraceGraded (obj (Multiplicative ℤ) 2) ≠ 𝟙 _ := by
  have h := (BraidedTrace.sc_twist_model (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    braidedTraceGraded rfl (obj _ 2)).2.2.1
  simp only [deg_obj] at h
  refine ⟨h.trans (by decide), fun h' => ?_⟩
  have h'' := congrArg sc h'
  rw [h, sc_id] at h''
  exact absurd h'' (by decide)

/-- On the degree-two object of `braidedTraceGraded` the inverse second twist
`θ'⁻¹ = Tr_L c⁻¹` has scalar `t⁻⁴ · t⁻² = t⁻⁶`, so it is not the identity (scalar `1`).
Catalogue: qt-con-twist-induced-by-a-braided-traced-structure. -/
theorem BraidedTrace.twistInv'_test_graded_two :
    sc (BraidedTrace.twistInv' braidedTraceGraded (obj (Multiplicative ℤ) 2)) =
        Multiplicative.ofAdd (-6) ∧
      BraidedTrace.twistInv' braidedTraceGraded (obj (Multiplicative ℤ) 2) ≠ 𝟙 _ := by
  have h := (BraidedTrace.sc_twist_model (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    braidedTraceGraded rfl (obj _ 2)).2.2.2
  simp only [deg_obj] at h
  refine ⟨h.trans (by decide), fun h' => ?_⟩
  have h'' := congrArg sc h'
  rw [h, sc_id] at h''
  exact absurd h'' (by decide)

/-- In `balancedTraceGraded` (braiding `t^{deg X · deg Y}`, right trace of weight `1`,
twist `t^{(deg X)²}`) the derived left trace of the braiding `c_{X,X}` of the degree-one object
has scalar `t = ofAdd 1`, so it is not the identity (scalar `1`), the fallback value.
Catalogue: qt-con-left-trace-defined-from-the-right-trace-in-a-balanced-traced. -/
theorem BalancedTrace.leftTrace_test_graded_one :
    sc (BalancedTrace.leftTrace balancedTraceGraded (obj (Multiplicative ℤ) 1)
        (β_ (obj (Multiplicative ℤ) 1) (obj (Multiplicative ℤ) 1)).hom) =
        Multiplicative.ofAdd 1 ∧
      BalancedTrace.leftTrace balancedTraceGraded (obj (Multiplicative ℤ) 1)
        (β_ (obj (Multiplicative ℤ) 1) (obj (Multiplicative ℤ) 1)).hom ≠ 𝟙 _ := by
  rw [BalancedTrace.leftTrace_braiding]
  exact ⟨sc_balancedTraceGraded_twist_one, balancedTraceGraded_twist_one_ne_id⟩

end TwistValueTests

end CategoryTheory
