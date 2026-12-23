/-
Tests of the operations of linear Gray categories.
-/
import Canon.DefectTQFT.Gray.Operations
import Canon.AlgebraicTopology.TQFT.Defect.GrayDuals
import Canon.CategoryTheory.Tricategory.Gray.Sanity
import Canon.Lemmas.DefectTQFT.Gray.Bordisms
import Canon.Lemmas.DefectTQFT.Gray.IndiscreteModel
import Canon.Lemmas.FurtherTheory.Gray.RealisationLaws
import Mathlib.Algebra.Field.ZMod

/-!
Operations with one cell in each dimension below three and scalars as 3-morphisms form a linear Gray
category exactly when all four scaling factors are `1`. In realised operations interchange holds
strictly exactly when every tensorator is an identity, and on the endomorphisms of an identity
1-morphism the tensorator is a braiding. With the laws the operations are those of a linear Gray
category, and without them they need not be.
-/

namespace DefectTQFT.GrayOperationsSanity

universe w v u u₀
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- One object, one 1-morphism and one 2-morphism, scalars as 3-morphisms: the vertical,
horizontal and Gray compositions are the product times `cv`, `ch`, `cb`; the tensorator is `ct`. -/
def scalarOperations (cv ch cb ct : ℚ) : GrayOperations.{0, 0, 0, 0} ℚ False where
  Obj := Unit
  Hom₁ _ _ := Unit
  Hom₂ _ _ := Unit
  Hom₃ _ _ := ℚ
  id₁ _ := ()
  comp₁ _ _ := ()
  id₂ _ := ()
  comp₂ _ _ := ()
  box₂ _ _ := ()
  id₃ _ := 1
  comp₃ := cv • LinearMap.mul ℚ ℚ
  hcomp₃ := ch • LinearMap.mul ℚ ℚ
  box₃ := cb • LinearMap.mul ℚ ℚ
  tensorator _ _ := ct

/-- Every object has an identity 1-morphism, whether or not other 1-morphisms start at it. -/
theorem nonempty_hom₁_self (O : GrayOperations.{0, 0, 0, 0} ℚ False) (a : O.Obj) :
    Nonempty (O.Hom₁ a a) :=
  ⟨O.id₁ a⟩

theorem heq_id {C : Type*} [Category C] {X Y : C} (h : X = Y) : HEq (𝟙 X) (𝟙 Y) := by
  subst h; rfl

theorem heq_eqToHom {C : Type*} [Category C] {X Y : C} (h : X = Y) : HEq (eqToHom h) (𝟙 X) := by
  subst h; rfl

/-- In the linear Gray category of a group with one element, 2-morphisms are unique. -/
theorem hom_heq {a b a' b' : SingleObj PUnit.{1}}
    {f g : GrayCategory.OfGroupoidHom ℚ a b} {f' g' : GrayCategory.OfGroupoidHom ℚ a' b'}
    (η : f ⟶ g) (θ : f' ⟶ g') : HEq η θ := by
  obtain ⟨f⟩ := f; obtain ⟨g⟩ := g; obtain ⟨f'⟩ := f'; obtain ⟨g'⟩ := g'
  cases a; cases b; cases a'; cases b'; cases f; cases g; cases f'; cases g'
  obtain ⟨_⟩ := η; obtain ⟨_⟩ := θ; rfl

/-- Equal scalars are the same 3-morphism. -/
theorem cell_heq {x y : ℚ} (h : x = y) : HEq x y := heq_of_eq h

theorem one_mul_product (x y : ℚ) : ((1 : ℚ) • LinearMap.mul ℚ ℚ) x y = x * y := by simp

theorem one_mul_padded (x y : ℚ) : ((1 : ℚ) • LinearMap.mul ℚ ℚ) x y = (x * 1) * (1 * y) := by
  simp

theorem one_padded : (1 : ℚ) = 1 * (1 * 1) := by norm_num

theorem heq_id' {B : Type*} [Bicategory B] {x x' y y' : B} (hx : x = x') (hy : y = y') {φ : x' ⟶ y'}
    {ψ : x ⟶ y} (h : HEq φ ψ) : HEq (𝟙 φ) (𝟙 ψ) := by
  subst hx hy
  obtain rfl := eq_of_heq h
  rfl

theorem isIso_of_heq {B : Type*} [Bicategory B] {x x' y y' : B} (hx : x = x') (hy : y = y')
    {φ₁ φ₂ : x ⟶ y} {ψ₁ ψ₂ : x' ⟶ y'} (h₁ : HEq φ₁ ψ₁) (h₂ : HEq φ₂ ψ₂) {η : φ₁ ⟶ φ₂}
    {θ : ψ₁ ⟶ ψ₂} (h : HEq η θ) (hθ : IsIso θ) : IsIso η := by
  subst hx hy
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h
  exact hθ

theorem comp_heq {B : Type*} [Bicategory B] {x x' y y' z z' : B} (hx : x = x') (hy : y = y')
    (hz : z = z') {φ : x ⟶ y} {φ' : x' ⟶ y'} {ψ : y ⟶ z} {ψ' : y' ⟶ z'} (h : HEq φ φ')
    (h' : HEq ψ ψ') : HEq (φ ≫ ψ) (φ' ≫ ψ') := by
  subst hx hy hz
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq h'
  rfl

section Realised

variable {k : Type*} [Field k] {O : GrayOperations.{w, v, u, u₀} k False} (R : O.Realisation)
include R

/-- In a realised set of operations the vertical composition is associative. -/
theorem comp₃_assoc {a b : O.Obj} {f g : O.Hom₁ a b} {X Y W V : O.Hom₂ f g} (φ : O.Hom₃ X Y)
    (ψ : O.Hom₃ Y W) (χ : O.Hom₃ W V) :
    O.comp₃ (O.comp₃ φ ψ) χ = O.comp₃ φ (O.comp₃ ψ χ) := by
  apply R.e₃.injective
  simp [R.map_comp₃]

/-- The identity is neutral for vertical composition. -/
theorem id_comp₃ {a b : O.Obj} {f g : O.Hom₁ a b} {X Y : O.Hom₂ f g} (φ : O.Hom₃ X Y) :
    O.comp₃ (O.id₃ X) φ = φ := by
  apply R.e₃.injective
  simp [R.map_comp₃, R.map_id₃]

/-- The horizontal composite of identities is the identity. -/
theorem hcomp₃_id {a b : O.Obj} {f g h : O.Hom₁ a b} (X : O.Hom₂ f g) (Y : O.Hom₂ g h) :
    O.hcomp₃ (O.id₃ X) (O.id₃ Y) = O.id₃ (O.comp₂ X Y) := by
  apply R.e₃.injective
  apply eq_of_heq
  refine (R.map_hcomp₃ _ _).trans ?_
  simp only [R.map_id₃, id_whiskerRight, whiskerLeft_id, Category.comp_id]
  exact heq_id (R.map_comp₂ X Y).symm

omit R in
theorem scalar_realisation : (scalarOperations 1 1 1 1).IsLinearGrayCategory := by
  refine ⟨{
    G := GrayCategory.ofGroupoid ℚ (SingleObj PUnit.{1})
    e₀ := Equiv.refl _
    e₁ := ⟨fun _ => ⟨𝟙 _⟩, fun _ => (), fun _ => rfl, fun ⟨_⟩ => rfl⟩
    e₂ := ⟨fun _ => ⟨rfl⟩, fun _ => (), fun _ => rfl, fun ⟨_⟩ => rfl⟩
    e₃ := LinearEquiv.refl ℚ ℚ
    map_id₁ := fun _ => rfl
    map_comp₁ := ?_
    map_id₂ := fun _ => rfl
    map_comp₂ := fun _ _ => rfl
    map_box₂ := ?_
    map_id₃ := fun _ => rfl
    map_comp₃ := ?_
    map_hcomp₃ := ?_
    map_box₃ := ?_
    map_tensorator := ?_ }⟩
  all_goals intros
  · exact congrArg GrayCategory.OfGroupoidHom.mk (Category.id_comp _).symm
  · exact hom_heq _ _
  · exact one_mul_product _ _
  · exact cell_heq (one_mul_product _ _)
  · exact cell_heq (one_mul_padded _ _)
  · exact cell_heq one_padded

omit R in
theorem cv_eq_one {cv ch cb ct : ℚ} (R : (scalarOperations cv ch cb ct).Realisation) : cv = 1 := by
  have h := id_comp₃ R (a := ()) (b := ()) (f := ()) (g := ()) (X := ()) (Y := ()) (1 : ℚ)
  change cv * (1 * 1) = 1 at h
  simpa using h

omit R in
theorem ch_eq_one {cv ch cb ct : ℚ} (R : (scalarOperations cv ch cb ct).Realisation) : ch = 1 := by
  have h := hcomp₃_id R (a := ()) (b := ()) (f := ()) (g := ()) (h := ()) () ()
  change ch * (1 * 1) = 1 at h
  simpa using h

/-- The Gray product of identities is the identity. -/
theorem box₃_id {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f')
    (Y : O.Hom₂ g g') : O.box₃ (O.id₃ X) (O.id₃ Y) = O.id₃ (O.box₂ X Y) := by
  apply R.e₃.injective
  apply eq_of_heq
  refine (R.map_box₃ _ _).trans ?_
  rw [R.map_id₃, R.map_id₃, R.map_id₃, GrayCategory.grayProduct₂,
    ← CategoryTheory.prod_id, ← CategoryTheory.prod_id,
    PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id, id_whiskerRight, whiskerLeft_id, Category.comp_id]
  exact heq_id' (R.map_comp₁ f g) (R.map_comp₁ f' g') (R.map_box₂ X Y).symm

theorem map_box_id_right {a b c : O.Obj} {f f' : O.Hom₁ a b} (X : O.Hom₂ f f') (g : O.Hom₁ b c) :
    HEq (R.e₂ (O.box₂ X (O.id₂ g))) ((R.G.comp _ _ _).map (R.e₂ X ×ₘ 𝟙 (R.e₁ g))) := by
  refine (R.map_box₂ X _).trans (heq_of_eq ?_)
  obtain ⟨e, -⟩ := (R.G.comp_isCubical _ _ _).1 (R.e₁ f', R.e₁ g)
  rw [R.map_id₂, GrayCategory.grayProduct, show (𝟙 (R.e₁ f') ×ₘ 𝟙 (R.e₁ g)) =
    𝟙 (R.e₁ f', R.e₁ g) from rfl, e, Strict.comp_id]

theorem map_box_id_left {a b c : O.Obj} (f : O.Hom₁ a b) {g g' : O.Hom₁ b c} (Y : O.Hom₂ g g') :
    HEq (R.e₂ (O.box₂ (O.id₂ f) Y)) ((R.G.comp _ _ _).map (𝟙 (R.e₁ f) ×ₘ R.e₂ Y)) := by
  refine (R.map_box₂ _ Y).trans (heq_of_eq ?_)
  obtain ⟨e, -⟩ := (R.G.comp_isCubical _ _ _).1 (R.e₁ f, R.e₁ g)
  rw [R.map_id₂, GrayCategory.grayProduct, show (𝟙 (R.e₁ f) ×ₘ 𝟙 (R.e₁ g)) =
    𝟙 (R.e₁ f, R.e₁ g) from rfl, e, Strict.id_comp]

/-- In realised operations the Gray product of two 2-morphisms is the composite of its two
whiskerings, the front factor first. -/
theorem box₂_eq_whiskerings {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c}
    (X : O.Hom₂ f f') (Y : O.Hom₂ g g') :
    O.box₂ X Y = O.comp₂ (O.box₂ X (O.id₂ g)) (O.box₂ (O.id₂ f') Y) := by
  apply R.e₂.injective
  apply eq_of_heq
  refine (R.map_box₂ X Y).trans (HEq.symm ?_)
  rw [R.map_comp₂]
  exact comp_heq (R.map_comp₁ f g) (R.map_comp₁ f' g) (R.map_comp₁ f' g') (map_box_id_right R X g)
    (map_box_id_left R f' Y)

omit R in
theorem comp_heq' {C : Type*} [Category C] {x x' y y' z z' : C} (hx : x = x') (hy : y = y')
    (hz : z = z') {φ : x ⟶ y} {φ' : x' ⟶ y'} {ψ : y ⟶ z} {ψ' : y' ⟶ z'} (h : HEq φ φ')
    (h' : HEq ψ ψ') : HEq (φ ≫ ψ) (φ' ≫ ψ') := by
  subst hx hy hz
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq h'
  rfl

/-- In realised operations the vertical and horizontal compositions satisfy interchange. -/
theorem interchange₃ {a b : O.Obj} {f g h : O.Hom₁ a b} {X X' X'' : O.Hom₂ f g}
    {Y Y' Y'' : O.Hom₂ g h} (φ : O.Hom₃ X X') (φ' : O.Hom₃ X' X'') (ψ : O.Hom₃ Y Y')
    (ψ' : O.Hom₃ Y' Y'') :
    O.hcomp₃ (O.comp₃ φ φ') (O.comp₃ ψ ψ') = O.comp₃ (O.hcomp₃ φ ψ) (O.hcomp₃ φ' ψ') := by
  apply R.e₃.injective
  apply eq_of_heq
  refine (R.map_hcomp₃ _ _).trans (HEq.symm ?_)
  rw [R.map_comp₃, R.map_comp₃, R.map_comp₃]
  refine (comp_heq' (R.map_comp₂ X Y) (R.map_comp₂ X' Y') (R.map_comp₂ X'' Y'')
    (R.map_hcomp₃ φ ψ) (R.map_hcomp₃ φ' ψ')).trans (heq_of_eq ?_)
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc]

/-- The tensorator is invertible. -/
theorem tensorator_invertible {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c}
    (X : O.Hom₂ f f') (Y : O.Hom₂ g g') : ∃ τ, O.comp₃ (O.tensorator X Y) τ = O.id₃ _ := by
  have : IsIso (R.e₃ (O.tensorator X Y)) :=
    isIso_of_heq (R.map_comp₁ f g) (R.map_comp₁ f' g')
      ((heq_of_eq (R.map_comp₂ _ _)).trans (comp_heq (R.map_comp₁ f g) (R.map_comp₁ f' g)
        (R.map_comp₁ f' g') (map_box_id_right R X g) (map_box_id_left R f' Y)))
      ((heq_of_eq (R.map_comp₂ _ _)).trans (comp_heq (R.map_comp₁ f g) (R.map_comp₁ f g')
        (R.map_comp₁ f' g') (map_box_id_left R f Y) (map_box_id_right R X g')))
      (R.map_tensorator X Y) inferInstance
  refine ⟨R.e₃.symm (CategoryTheory.inv (R.e₃ (O.tensorator X Y))), R.e₃.injective ?_⟩
  rw [R.map_comp₃, R.map_id₃, LinearEquiv.apply_symm_apply, IsIso.hom_inv_id]

omit R in
theorem cb_eq_one {cv ch cb ct : ℚ} (R : (scalarOperations cv ch cb ct).Realisation) : cb = 1 := by
  have h := box₃_id R (a := ()) (b := ()) (c := ()) (f := ()) (f' := ()) (g := ()) (g' := ()) () ()
  change cb * (1 * 1) = 1 at h
  simpa using h

omit R in
theorem heq_id_of_cubical {B : Type*} [Bicategory B] {x y : B} {φ ψ : x ⟶ y} (η : φ ≅ ψ)
    (h : ∃ e, η = eqToIso e) : HEq η.hom (𝟙 φ) := by
  obtain ⟨e, rfl⟩ := h
  exact heq_eqToHom e

/-- The tensorator of two identity 2-morphisms is an identity. -/
theorem tensorator_id₂ {a b c : O.Obj} (f : O.Hom₁ a b) (g : O.Hom₁ b c) :
    HEq (O.tensorator (O.id₂ f) (O.id₂ g))
      (O.id₃ (O.comp₂ (O.box₂ (O.id₂ f) (O.id₂ g)) (O.box₂ (O.id₂ f) (O.id₂ g)))) := by
  apply heq_of_eq
  apply R.e₃.injective
  rw [R.map_id₃]
  apply eq_of_heq
  refine (R.map_tensorator _ _).trans ?_
  rw [R.map_id₂, R.map_id₂]
  obtain ⟨e, he⟩ := (R.G.comp_isCubical _ _ _).2.1 (𝟙 (R.e₁ f)) (𝟙 (R.e₁ g)) (𝟙 (R.e₁ g))
  refine (heq_id_of_cubical (R.G.tensorator (𝟙 (R.e₁ f)) (𝟙 (R.e₁ g))) ?_).trans
    (heq_id' (R.map_comp₁ f g) (R.map_comp₁ f g) ?_)
  · refine ⟨rfl, ?_⟩
    rw [GrayCategory.tensorator, he]
    simp
  · refine ((heq_of_eq (R.map_comp₂ _ _)).trans (comp_heq (R.map_comp₁ f g) (R.map_comp₁ f g)
      (R.map_comp₁ f g) ((map_box_id_right R (O.id₂ f) g).trans (heq_of_eq ?_))
      ((map_box_id_left R f (O.id₂ g)).trans (heq_of_eq ?_)))).symm
    · rw [R.map_id₂]
    · rw [R.map_id₂]

omit R in
theorem heq_of_map₃ {S : O.Realisation} {a b : O.Obj} {f g : O.Hom₁ a b} {X Y Y' : O.Hom₂ f g}
    (h : Y = Y') {φ : O.Hom₃ X Y} {ψ : O.Hom₃ X Y'} (hφ : HEq (S.e₃ φ) (S.e₃ ψ)) : HEq φ ψ := by
  subst h; exact heq_of_eq (S.e₃.injective (eq_of_heq hφ))

/-- The tensorator of any 2-morphism with an identity 2-morphism is an identity. -/
theorem tensorator_id₂_right {a b c : O.Obj} {f f' : O.Hom₁ a b} (X : O.Hom₂ f f')
    (g : O.Hom₁ b c) :
    HEq (O.tensorator X (O.id₂ g))
      (O.id₃ (O.comp₂ (O.box₂ X (O.id₂ g)) (O.box₂ (O.id₂ f') (O.id₂ g)))) := by
  obtain ⟨e, he⟩ := GrayCategory.tensorator_id_right (G := R.G) (g := R.e₁ g) (R.e₂ X)
  have h₁ := (heq_of_eq (R.map_comp₂ (O.box₂ X (O.id₂ g)) (O.box₂ (O.id₂ f') (O.id₂ g)))).trans
    (comp_heq (R.map_comp₁ f g) (R.map_comp₁ f' g) (R.map_comp₁ f' g) (map_box_id_right R X g)
      ((map_box_id_left R f' (O.id₂ g)).trans (heq_of_eq (by rw [R.map_id₂]))))
  have h₂ := (heq_of_eq (R.map_comp₂ (O.box₂ (O.id₂ f) (O.id₂ g)) (O.box₂ X (O.id₂ g)))).trans
    (comp_heq (R.map_comp₁ f g) (R.map_comp₁ f g) (R.map_comp₁ f' g)
      ((map_box_id_left R f (O.id₂ g)).trans (heq_of_eq (by rw [R.map_id₂])))
      (map_box_id_right R X g))
  refine heq_of_map₃ (S := R) (R.e₂.injective (eq_of_heq
    (h₂.trans ((heq_of_eq e.symm).trans h₁.symm)))) ?_
  rw [R.map_id₃]
  refine (R.map_tensorator X (O.id₂ g)).trans ?_
  rw [R.map_id₂]
  exact (heq_id_of_cubical _ ⟨e, he⟩).trans
    (heq_id' (R.map_comp₁ f g) (R.map_comp₁ f' g) h₁.symm)

omit R in
theorem ct_eq_one {cv ch cb ct : ℚ} (R : (scalarOperations cv ch cb ct).Realisation) : ct = 1 :=
  eq_of_heq (tensorator_id₂ R (a := ()) (b := ()) (c := ()) () ())

omit R in
/-- The four scaled compositions form a linear Gray category exactly when none is scaled. -/
theorem isLinearGrayCategory_scalar_iff (cv ch cb ct : ℚ) :
    (scalarOperations cv ch cb ct).IsLinearGrayCategory ↔ cv = 1 ∧ ch = 1 ∧ cb = 1 ∧ ct = 1 := by
  constructor
  · rintro ⟨R⟩
    exact ⟨cv_eq_one R, ch_eq_one R, cb_eq_one R, ct_eq_one R⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact scalar_realisation

omit R in
theorem heq_transport {C : Type*} [Category C] {W X Y Z : C} (h : W = X) (φ : X ⟶ Y) (h' : Y = Z) :
    HEq (eqToHom h ≫ φ ≫ eqToHom h') φ := by
  subst h h'; simp

omit R in
theorem whiskerLeft_heq {B : Type*} [Bicategory B] [Bicategory.Strict B] {x y : B}
    {V : x ⟶ x} (hV : V = 𝟙 x) {φ ψ : x ⟶ y} (η : φ ⟶ ψ) : HEq (V ◁ η) η := by
  subst hV
  rw [id_whiskerLeft, Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv]
  exact heq_transport _ _ _

omit R in
theorem whiskerRight_heq {B : Type*} [Bicategory B] [Bicategory.Strict B] {x y : B}
    {V : y ⟶ y} (hV : V = 𝟙 y) {φ ψ : x ⟶ y} (η : φ ⟶ ψ) : HEq (η ▷ V) η := by
  subst hV
  rw [whiskerRight_id, Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv]
  exact heq_transport _ _ _

omit R in
theorem isLinearMap_of_heq {B : Type*} [Bicategory B] [∀ x y : B, Preadditive (x ⟶ y)]
    [∀ x y : B, Linear k (x ⟶ y)] {V : Type*} [AddCommGroup V] [Module k V] {x x' y y' : B}
    (hx : x = x') (hy : y = y') {φ₁ φ₂ : x ⟶ y} {ψ₁ ψ₂ : x' ⟶ y'} (h₁ : HEq φ₁ ψ₁)
    (h₂ : HEq φ₂ ψ₂) (L : V →ₗ[k] (φ₁ ⟶ φ₂)) (F : V → (ψ₁ ⟶ ψ₂))
    (h : ∀ v, HEq (L v) (F v)) : IsLinearMap k F := by
  subst hx hy
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl : F = L := funext fun v => (eq_of_heq (h v)).symm
  exact L.isLinear

set_option maxHeartbeats 1600000 in
/-- Linearity of the Gray category is a consequence of the bilinearity of the operations. -/
theorem isLinear_realisation : R.G.IsLinear k := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b f g h X Y Y'
    obtain ⟨a, rfl⟩ := R.e₀.surjective a; obtain ⟨b, rfl⟩ := R.e₀.surjective b
    obtain ⟨f, rfl⟩ := R.e₁.surjective f; obtain ⟨g, rfl⟩ := R.e₁.surjective g
    obtain ⟨h, rfl⟩ := R.e₁.surjective h; obtain ⟨X, rfl⟩ := R.e₂.surjective X
    obtain ⟨Y, rfl⟩ := R.e₂.surjective Y; obtain ⟨Y', rfl⟩ := R.e₂.surjective Y'
    have hF : IsLinearMap k fun ψ : O.Hom₃ Y Y' => R.e₂ X ◁ R.e₃ ψ :=
      isLinearMap_of_heq rfl rfl (heq_of_eq (R.map_comp₂ X Y)) (heq_of_eq (R.map_comp₂ X Y'))
        (R.e₃.toLinearMap.comp (O.hcomp₃ (O.id₃ X))) _ fun ψ =>
          (R.map_hcomp₃ _ ψ).trans (heq_of_eq (by simp [R.map_id₃]))
    simpa [Function.comp_def] using (hF.mk'.comp R.e₃.symm.toLinearMap).isLinear
  · intro a b f g h X X' Y
    obtain ⟨a, rfl⟩ := R.e₀.surjective a; obtain ⟨b, rfl⟩ := R.e₀.surjective b
    obtain ⟨f, rfl⟩ := R.e₁.surjective f; obtain ⟨g, rfl⟩ := R.e₁.surjective g
    obtain ⟨h, rfl⟩ := R.e₁.surjective h; obtain ⟨X, rfl⟩ := R.e₂.surjective X
    obtain ⟨X', rfl⟩ := R.e₂.surjective X'; obtain ⟨Y, rfl⟩ := R.e₂.surjective Y
    have hF : IsLinearMap k fun φ : O.Hom₃ X X' => R.e₃ φ ▷ R.e₂ Y :=
      isLinearMap_of_heq rfl rfl (heq_of_eq (R.map_comp₂ X Y)) (heq_of_eq (R.map_comp₂ X' Y))
        (R.e₃.toLinearMap.comp (O.hcomp₃.flip (O.id₃ Y))) _ fun φ =>
          (R.map_hcomp₃ φ _).trans (heq_of_eq (by simp [R.map_id₃]))
    simpa [Function.comp_def] using (hF.mk'.comp R.e₃.symm.toLinearMap).isLinear
  · intro a b c f
    obtain ⟨a, rfl⟩ := R.e₀.surjective a; obtain ⟨b, rfl⟩ := R.e₀.surjective b
    obtain ⟨c, rfl⟩ := R.e₀.surjective c; obtain ⟨f, rfl⟩ := R.e₁.surjective f
    have key : ∀ {g g' : R.G.Hom (R.e₀ b) (R.e₀ c)} (Y Y' : g ⟶ g'),
        IsLinearMap k fun ψ : Y ⟶ Y' =>
          (R.G.comp (R.e₀ a) (R.e₀ b) (R.e₀ c)).map₂ (f := 𝟙 (R.e₁ f) ×ₘ Y)
            (g := 𝟙 (R.e₁ f) ×ₘ Y') (𝟙 (𝟙 (R.e₁ f)) ×ₘ ψ) := by
      intro g g' Y Y'
      obtain ⟨g, rfl⟩ := R.e₁.surjective g; obtain ⟨g', rfl⟩ := R.e₁.surjective g'
      obtain ⟨Y, rfl⟩ := R.e₂.surjective Y; obtain ⟨Y', rfl⟩ := R.e₂.surjective Y'
      have hF : IsLinearMap k fun ψ : O.Hom₃ Y Y' =>
          (R.G.comp (R.e₀ a) (R.e₀ b) (R.e₀ c)).map₂ (f := 𝟙 (R.e₁ f) ×ₘ R.e₂ Y)
            (g := 𝟙 (R.e₁ f) ×ₘ R.e₂ Y') (𝟙 (𝟙 (R.e₁ f)) ×ₘ R.e₃ ψ) :=
        isLinearMap_of_heq (R.map_comp₁ f g) (R.map_comp₁ f g') (map_box_id_left R f Y)
          (map_box_id_left R f Y') (R.e₃.toLinearMap.comp (O.box₃ (O.id₃ (O.id₂ f)))) _
          fun ψ => (R.map_box₃ _ ψ).trans (by
            rw [R.map_id₃]
            generalize hU : R.e₂ (O.id₂ f) = U
            obtain rfl : U = 𝟙 (R.e₁ f) := hU.symm.trans (R.map_id₂ f)
            rw [GrayCategory.grayProduct₂]
            erw [PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]
            obtain ⟨e, -⟩ := (R.G.comp_isCubical _ _ _).1 (R.e₁ f, R.e₁ g)
            exact whiskerLeft_heq e _)
      simpa [Function.comp_def] using (hF.mk'.comp R.e₃.symm.toLinearMap).isLinear
    exact ⟨fun η θ => (key _ _).map_add η θ, fun r η => (key _ _).map_smul r η⟩
  · intro a b c g
    obtain ⟨a, rfl⟩ := R.e₀.surjective a; obtain ⟨b, rfl⟩ := R.e₀.surjective b
    obtain ⟨c, rfl⟩ := R.e₀.surjective c; obtain ⟨g, rfl⟩ := R.e₁.surjective g
    have key : ∀ {f f' : R.G.Hom (R.e₀ a) (R.e₀ b)} (X X' : f ⟶ f'),
        IsLinearMap k fun φ : X ⟶ X' =>
          (R.G.comp (R.e₀ a) (R.e₀ b) (R.e₀ c)).map₂ (f := X ×ₘ 𝟙 (R.e₁ g))
            (g := X' ×ₘ 𝟙 (R.e₁ g)) (φ ×ₘ 𝟙 (𝟙 (R.e₁ g))) := by
      intro f f' X X'
      obtain ⟨f, rfl⟩ := R.e₁.surjective f; obtain ⟨f', rfl⟩ := R.e₁.surjective f'
      obtain ⟨X, rfl⟩ := R.e₂.surjective X; obtain ⟨X', rfl⟩ := R.e₂.surjective X'
      have hF : IsLinearMap k fun φ : O.Hom₃ X X' =>
          (R.G.comp (R.e₀ a) (R.e₀ b) (R.e₀ c)).map₂ (f := R.e₂ X ×ₘ 𝟙 (R.e₁ g))
            (g := R.e₂ X' ×ₘ 𝟙 (R.e₁ g)) (R.e₃ φ ×ₘ 𝟙 (𝟙 (R.e₁ g))) :=
        isLinearMap_of_heq (R.map_comp₁ f g) (R.map_comp₁ f' g) (map_box_id_right R X g)
          (map_box_id_right R X' g) (R.e₃.toLinearMap.comp (O.box₃.flip (O.id₃ (O.id₂ g)))) _
          fun φ => (R.map_box₃ φ _).trans (by
            rw [R.map_id₃]
            generalize hU : R.e₂ (O.id₂ g) = U
            obtain rfl : U = 𝟙 (R.e₁ g) := hU.symm.trans (R.map_id₂ g)
            rw [GrayCategory.grayProduct₂]
            erw [PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]
            obtain ⟨e, -⟩ := (R.G.comp_isCubical _ _ _).1 (R.e₁ f', R.e₁ g)
            exact whiskerRight_heq e _)
      simpa [Function.comp_def] using (hF.mk'.comp R.e₃.symm.toLinearMap).isLinear
    exact ⟨fun η θ => (key _ _).map_add η θ, fun r η => (key _ _).map_smul r η⟩

end Realised

section Interchange

/-- The isomorphism is an identity: its ends are equal. -/
abbrev IsIdentity {C : Type*} [Category C] {x y : C} (i : x ≅ y) : Prop :=
  ∃ e, i = eqToIso e

variable {B C : Type*} [Bicategory B] [Bicategory C] [Bicategory.Strict B] [Bicategory.Strict C]
  (F : B ⥤ᵖ C) {p q r z : B}

/-- Of the four comparisons of a homomorphism on three composable 1-cells, the one of `fg, h` is
an identity if the other three are. -/
theorem mapComp_left_triv (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ z)
    (h₁ : IsIdentity (F.mapComp f g)) (h₂ : IsIdentity (F.mapComp g h))
    (h₃ : IsIdentity (F.mapComp f (g ≫ h))) : IsIdentity (F.mapComp (f ≫ g) h) := by
  obtain ⟨e₁, h₁⟩ := h₁; obtain ⟨e₂, h₂⟩ := h₂; obtain ⟨e₃, h₃⟩ := h₃
  refine ⟨(congrArg F.map (Category.assoc f g h)).trans (e₃.trans
    ((congrArg (F.map f ≫ ·) e₂).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ F.map h) e₁.symm)))), Iso.ext ?_⟩
  have key := F.mapComp_assoc_left_hom f g h
  rw [h₁, h₂, h₃, Strict.associator_eqToIso, Strict.associator_eqToIso] at key
  simp only [eqToIso.hom, eqToIso.inv, PrelaxFunctor.map₂_eqToHom, eqToHom_whiskerRight,
    whiskerLeft_eqToHom, eqToHom_trans, comp_eqToHom_iff] at key
  rw [eqToIso.hom, key]

/-- Of the four comparisons, the one of `f, gh` is an identity if the other three are. -/
theorem mapComp_right_triv (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ z)
    (h₁ : IsIdentity (F.mapComp f g)) (h₂ : IsIdentity (F.mapComp g h))
    (h₃ : IsIdentity (F.mapComp (f ≫ g) h)) : IsIdentity (F.mapComp f (g ≫ h)) := by
  obtain ⟨e₁, h₁⟩ := h₁; obtain ⟨e₂, h₂⟩ := h₂; obtain ⟨e₃, h₃⟩ := h₃
  refine ⟨(congrArg F.map (Category.assoc f g h).symm).trans (e₃.trans
    ((congrArg (· ≫ F.map h) e₁).trans ((Category.assoc _ _ _).trans
      (congrArg (F.map f ≫ ·) e₂.symm)))), Iso.ext ?_⟩
  have key := F.mapComp_assoc_right_hom f g h
  rw [h₁, h₂, h₃, Strict.associator_eqToIso, Strict.associator_eqToIso] at key
  simp only [eqToIso.hom, eqToIso.inv, PrelaxFunctor.map₂_eqToHom, eqToHom_whiskerRight,
    whiskerLeft_eqToHom, eqToHom_trans, comp_eqToHom_iff] at key
  rw [eqToIso.hom, key]

omit [Bicategory.Strict B] [Bicategory.Strict C] in
/-- Comparisons of equal pairs of 1-cells are identities together. -/
theorem mapComp_triv_congr {f f' : p ⟶ q} {g g' : q ⟶ r} (hf : f = f') (hg : g = g')
    (h : IsIdentity (F.mapComp f g)) : IsIdentity (F.mapComp f' g') := by
  subst hf hg; exact h

/-- **Interchange holds strictly exactly when all tensorators are identities**: the tensorators of
a Gray category are all identities exactly when its composition is a strict 2-functor on each pair
of hom-2-categories. -/
theorem tensorator_triv_iff (G : GrayCategory.{w, v, u, u₀}) (a b c : G.Obj) :
    (∀ {f f' : G.Hom a b} {g g' : G.Hom b c} (Y : f ⟶ f') (X : g ⟶ g'),
        IsIdentity (G.tensorator Y X)) ↔
      ∀ {x y z : G.Hom a b × G.Hom b c} (s : x ⟶ y) (t : y ⟶ z),
        IsIdentity ((G.comp a b c).mapComp s t) := by
  constructor
  · intro H x y z s t
    obtain ⟨x₁, x₂⟩ := x; obtain ⟨y₁, y₂⟩ := y; obtain ⟨z₁, z₂⟩ := z
    obtain ⟨f₁, g₁⟩ := s; obtain ⟨f₂, g₂⟩ := t
    -- an identity in each slot, the second cell first
    have swap : ∀ {p p' : G.Hom a b} {q q' : G.Hom b c} (Y : p ⟶ p') (X : q ⟶ q'),
        IsIdentity ((G.comp a b c).mapComp (𝟙 p ×ₘ X) (Y ×ₘ 𝟙 q')) := fun {p p' q q'} Y X => by
      obtain ⟨e, he⟩ := H Y X
      obtain ⟨e₁, h₁⟩ := (G.comp_isCubical a b c).2.1 Y (𝟙 q) X
      rw [GrayCategory.tensorator, h₁] at he
      have h' := congrArg Iso.hom he
      simp only [Iso.trans_hom, eqToIso.inv, Iso.symm_hom, eqToIso.hom, eqToHom_trans_assoc,
        eqToHom_comp_iff, eqToHom_trans] at h'
      exact ⟨(congrArg (fun r => (G.comp a b c).map r)
          (show (𝟙 p ×ₘ X) ≫ (Y ×ₘ 𝟙 q') = (Y ×ₘ 𝟙 q) ≫ (𝟙 p' ×ₘ X) from
            Prod.ext (by simp) (by simp))).trans (e₁.trans e), Iso.ext (h'.trans rfl)⟩
    -- the second cell of `s` before both cells of `t`
    have h₂ : IsIdentity ((G.comp a b c).mapComp (𝟙 y₁ ×ₘ g₁) (f₂ ×ₘ g₂)) := by
      refine mapComp_triv_congr _ rfl (show (f₂ ×ₘ 𝟙 y₂) ≫ (𝟙 z₁ ×ₘ g₂) = f₂ ×ₘ g₂ from
        Prod.ext (Category.comp_id _) (Category.id_comp _)) (mapComp_right_triv _ _ _ _
          (swap f₂ g₁) ((G.comp_isCubical a b c).2.1 f₂ (𝟙 y₂) g₂) ?_)
      exact mapComp_triv_congr _ (show f₂ ×ₘ g₁ = (𝟙 y₁ ×ₘ g₁) ≫ (f₂ ×ₘ 𝟙 y₂) from
        Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm) rfl
        ((G.comp_isCubical a b c).2.1 f₂ g₁ g₂)
    refine mapComp_triv_congr _ (show (f₁ ×ₘ 𝟙 x₂) ≫ (𝟙 y₁ ×ₘ g₁) = f₁ ×ₘ g₁ from
      Prod.ext (Category.comp_id _) (Category.id_comp _)) rfl (mapComp_left_triv _ _ _ _
        ((G.comp_isCubical a b c).2.1 f₁ (𝟙 x₂) g₁) h₂ ?_)
    exact mapComp_triv_congr _ rfl (show f₂ ×ₘ (g₁ ≫ g₂) = (𝟙 y₁ ×ₘ g₁) ≫ (f₂ ×ₘ g₂) from
      Prod.ext (Category.id_comp _).symm rfl) ((G.comp_isCubical a b c).2.2 f₁ f₂ (g₁ ≫ g₂))
  · intro H f f' g g' Y X
    obtain ⟨e₁, h₁⟩ := H (Y ×ₘ 𝟙 g) (𝟙 f' ×ₘ X)
    obtain ⟨e₂, h₂⟩ := H (𝟙 f ×ₘ X) (Y ×ₘ 𝟙 g')
    refine ⟨e₁.symm.trans ((congrArg _ (show (Y ×ₘ 𝟙 g) ≫ (𝟙 f' ×ₘ X) = (𝟙 f ×ₘ X) ≫ (Y ×ₘ 𝟙 g')
      from Prod.ext (by simp) (by simp))).trans e₂), Iso.ext ?_⟩
    rw [GrayCategory.tensorator, h₁, h₂]
    simp

end Interchange

section InterchangeRealised

variable {k : Type*} [Field k] {O : GrayOperations.{w, v, u, u₀} k False}

/-- Transporting along equalities of the ends does not change whether a 2-cell is an identity. -/
theorem triv_iff_of_heq {B : Type*} [Bicategory B] {x x' y y' : B} (hx : x = x') (hy : y = y')
    {φ₁ φ₂ : x ⟶ y} {ψ₁ ψ₂ : x' ⟶ y'} (h₁ : HEq φ₁ ψ₁) (h₂ : HEq φ₂ ψ₂) {η : φ₁ ⟶ φ₂}
    {θ : ψ₁ ⟶ ψ₂} (h : HEq η θ) : (∃ e, η = eqToHom e) ↔ ∃ e, θ = eqToHom e := by
  subst hx hy
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h
  exact Iff.rfl

/-- The two orders of `X` in front and `Y` behind coincide and the tensorator is the identity. -/
def InterchangesStrictly (O : GrayOperations.{w, v, u, u₀} k False) : Prop :=
  ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f') (Y : O.Hom₂ g g'),
    ∃ h : O.comp₂ (O.box₂ X (O.id₂ g)) (O.box₂ (O.id₂ f') Y) =
        O.comp₂ (O.box₂ (O.id₂ f) Y) (O.box₂ X (O.id₂ g')),
      O.tensorator X Y = cast (congrArg (O.Hom₃ _) h) (O.id₃ _)

/-- A transported identity 3-morphism goes to a transported identity. -/
theorem map_cast_id₃ (R : O.Realisation) {a b : O.Obj} {f g : O.Hom₁ a b} {V W : O.Hom₂ f g}
    (e : V = W) :
    R.e₃ (cast (congrArg (O.Hom₃ V) e) (O.id₃ V)) = eqToHom (congrArg R.e₂ e) := by
  subst e; simp [R.map_id₃]

/-- In realised operations every tensorator is an identity exactly when the composition of the
Gray category is a strict 2-functor, that is, when interchange holds strictly. -/
theorem interchangesStrictly_iff (R : O.Realisation) :
    InterchangesStrictly O ↔ ∀ (a b c : R.G.Obj) {x y z : R.G.Hom a b × R.G.Hom b c}
      (s : x ⟶ y) (t : y ⟶ z), IsIdentity ((R.G.comp a b c).mapComp s t) := by
  have key : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f')
      (Y : O.Hom₂ g g'), (∃ h : O.comp₂ (O.box₂ X (O.id₂ g)) (O.box₂ (O.id₂ f') Y) =
          O.comp₂ (O.box₂ (O.id₂ f) Y) (O.box₂ X (O.id₂ g')),
        O.tensorator X Y = cast (congrArg (O.Hom₃ _) h) (O.id₃ _)) ↔
      IsIdentity (R.G.tensorator (R.e₂ X) (R.e₂ Y)) := by
    intro a b c f f' g g' X Y
    have h := triv_iff_of_heq (R.map_comp₁ f g) (R.map_comp₁ f' g')
      ((heq_of_eq (R.map_comp₂ _ _)).trans (comp_heq (R.map_comp₁ f g) (R.map_comp₁ f' g)
        (R.map_comp₁ f' g') (map_box_id_right R X g) (map_box_id_left R f' Y)))
      ((heq_of_eq (R.map_comp₂ _ _)).trans (comp_heq (R.map_comp₁ f g) (R.map_comp₁ f g')
        (R.map_comp₁ f' g') (map_box_id_left R f Y) (map_box_id_right R X g')))
      (R.map_tensorator X Y)
    refine Iff.trans ⟨?_, ?_⟩ (h.trans ⟨fun ⟨e, he⟩ => ⟨e, Iso.ext he⟩,
      fun ⟨e, he⟩ => ⟨e, congrArg Iso.hom he⟩⟩)
    · rintro ⟨e, he⟩
      exact ⟨congrArg R.e₂ e, by rw [he]; exact map_cast_id₃ R e⟩
    · rintro ⟨e, he⟩
      exact ⟨R.e₂.injective e, R.e₃.injective (he.trans (map_cast_id₃ R (R.e₂.injective e)).symm)⟩
  constructor
  · intro H a b c
    refine (tensorator_triv_iff R.G a b c).1 fun {p p' q q'} Y X => ?_
    obtain ⟨a, rfl⟩ := R.e₀.surjective a; obtain ⟨b, rfl⟩ := R.e₀.surjective b
    obtain ⟨c, rfl⟩ := R.e₀.surjective c
    obtain ⟨p, rfl⟩ := R.e₁.surjective p; obtain ⟨p', rfl⟩ := R.e₁.surjective p'
    obtain ⟨q, rfl⟩ := R.e₁.surjective q; obtain ⟨q', rfl⟩ := R.e₁.surjective q'
    obtain ⟨Y, rfl⟩ := R.e₂.surjective Y; obtain ⟨X, rfl⟩ := R.e₂.surjective X
    exact (key Y X).1 (H Y X)
  · intro H a b c f f' g g' X Y
    exact (key X Y).2 ((tensorator_triv_iff R.G _ _ _).2 (H _ _ _) _ _)

/-- An endomorphism of an identity 1-morphism is unchanged by the Gray product with the identity
on either side. -/
theorem box_unit_heq (R : O.Realisation) {a : O.Obj} (X : O.Hom₂ (O.id₁ a) (O.id₁ a)) :
    O.comp₁ (O.id₁ a) (O.id₁ a) = O.id₁ a ∧ HEq (O.box₂ X (O.id₂ (O.id₁ a))) X ∧
      HEq (O.box₂ (O.id₂ (O.id₁ a)) X) X := by
  have h : O.comp₁ (O.id₁ a) (O.id₁ a) = O.id₁ a := R.e₁.injective (by
    rw [R.map_comp₁, R.map_id₁]; exact GrayCategory.id_comp_obj R.G _)
  have hinj : ∀ {f g : O.Hom₁ a a} (Z : O.Hom₂ f f) (Z' : O.Hom₂ g g), f = g →
      HEq (R.e₂ Z) (R.e₂ Z') → HEq Z Z' := by
    rintro f g Z Z' rfl hZ; exact heq_of_eq (R.e₂.injective (eq_of_heq hZ))
  refine ⟨h, hinj _ _ h ((map_box_id_right R X _).trans ?_),
    hinj _ _ h ((map_box_id_left R _ X).trans ?_)⟩
  · generalize R.e₂ X = Z
    generalize hu : R.e₁ (O.id₁ a) = u at Z
    obtain rfl : u = R.G.id (R.e₀ a) := hu.symm.trans (R.map_id₁ a)
    exact GrayCategory.comp_id_map R.G Z
  · generalize R.e₂ X = Z
    generalize hu : R.e₁ (O.id₁ a) = u at Z
    obtain rfl : u = R.G.id (R.e₀ a) := hu.symm.trans (R.map_id₁ a)
    have key : ∀ {P : R.G.Hom (R.e₀ a) (R.e₀ a) ⥤ᵖ R.G.Hom (R.e₀ a) (R.e₀ a)},
        P = Pseudofunctor.id _ → HEq (P.map Z) Z := by
      rintro P rfl; rfl
    exact key (R.G.id_comp (R.e₀ a) (R.e₀ a))

/-- **The braided special case.** On the endomorphisms of an identity 1-morphism the tensorator is
an invertible 3-morphism from `Y ⊗ X` to `X ⊗ Y`, a braiding of the composition. -/
theorem tensorator_braiding (R : O.Realisation) {a : O.Obj}
    (X Y : O.Hom₂ (O.id₁ a) (O.id₁ a)) :
    ∃ (β : O.Hom₃ (O.comp₂ X Y) (O.comp₂ Y X)) (β' : O.Hom₃ (O.comp₂ Y X) (O.comp₂ X Y)),
      HEq (O.tensorator X Y) β ∧ O.comp₃ β β' = O.id₃ _ := by
  have hh : ∀ {f : O.Hom₁ a a}, f = O.id₁ a → ∀ (P Q P' Q' : O.Hom₂ f f),
      HEq P X → HEq Q Y → HEq P' Y → HEq Q' X → ∀ (σ : O.Hom₃ (O.comp₂ P Q) (O.comp₂ P' Q'))
        (τ : O.Hom₃ (O.comp₂ P' Q') (O.comp₂ P Q)), O.comp₃ σ τ = O.id₃ _ →
      ∃ (β : O.Hom₃ (O.comp₂ X Y) (O.comp₂ Y X)) (β' : O.Hom₃ (O.comp₂ Y X) (O.comp₂ X Y)),
        HEq σ β ∧ O.comp₃ β β' = O.id₃ _ := by
    rintro f rfl P Q P' Q' hP hQ hP' hQ' σ τ hστ
    obtain rfl := eq_of_heq hP; obtain rfl := eq_of_heq hQ
    obtain rfl := eq_of_heq hP'; obtain rfl := eq_of_heq hQ'
    exact ⟨σ, τ, HEq.rfl, hστ⟩
  obtain ⟨τ, hτ⟩ := tensorator_invertible R X Y
  exact hh (box_unit_heq R X).1 _ _ _ _ (box_unit_heq R X).2.1 (box_unit_heq R Y).2.2
    (box_unit_heq R Y).2.2 (box_unit_heq R X).2.1 _ _ hτ

end InterchangeRealised

section OperationsOf

variable {k : Type*} [Field k] (G : GrayCategory.{w, v, u, u₀})
  [∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g)] [∀ a b (f g : G.Hom a b), Linear k (f ⟶ g)]

omit [∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g)] in
theorem grayProduct_id_right {a b c : G.Obj} {f f' : G.Hom a b} (X : f ⟶ f') (g : G.Hom b c) :
    G.grayProduct X (𝟙 g) = (G.comp a b c).map (X ×ₘ 𝟙 g) := by
  obtain ⟨e, -⟩ := (G.comp_isCubical a b c).1 (f', g)
  rw [GrayCategory.grayProduct, show (𝟙 f' ×ₘ 𝟙 g) = 𝟙 (f', g) from rfl, e, Strict.comp_id]

omit [∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g)] in
theorem grayProduct_id_left {a b c : G.Obj} (f : G.Hom a b) {g g' : G.Hom b c} (Y : g ⟶ g') :
    G.grayProduct (𝟙 f) Y = (G.comp a b c).map (𝟙 f ×ₘ Y) := by
  obtain ⟨e, -⟩ := (G.comp_isCubical a b c).1 (f, g)
  rw [GrayCategory.grayProduct, show (𝟙 f ×ₘ 𝟙 g) = 𝟙 (f, g) from rfl, e, Strict.id_comp]

/-- The operations of a linear Gray category. -/
def operationsOf (hG : G.IsLinear k) : GrayOperations.{w, v, u, u₀} k False where
  Obj := G.Obj
  Hom₁ := G.Hom
  Hom₂ f g := f ⟶ g
  Hom₃ X X' := X ⟶ X'
  id₁ := G.id
  comp₁ f g := (G.comp _ _ _).obj (f, g)
  id₂ f := 𝟙 f
  comp₂ X Y := X ≫ Y
  box₂ X Y := G.grayProduct X Y
  id₃ X := 𝟙 X
  comp₃ := LinearMap.mk₂ k (fun φ ψ => φ ≫ ψ) (by simp) (by simp) (by simp) (by simp)
  hcomp₃ {_ _ _ _ _ X X' Y Y'} :=
    LinearMap.mk₂ k (fun φ ψ => φ ▷ Y ≫ X' ◁ ψ)
      (fun φ φ' ψ => by rw [(hG.whiskerRight X X' Y).map_add φ φ', Preadditive.add_comp])
      (fun r φ ψ => by rw [(hG.whiskerRight X X' Y).map_smul r φ, Linear.smul_comp])
      (fun φ ψ ψ' => by rw [(hG.whiskerLeft X' Y Y').map_add ψ ψ', Preadditive.comp_add])
      (fun r φ ψ => by rw [(hG.whiskerLeft X' Y Y').map_smul r ψ, Linear.comp_smul])
  box₃ {a b c f f' g g' X X' Y Y'} :=
    LinearMap.mk₂ k (fun φ ψ => G.grayProduct₂ φ ψ)
      (fun φ φ' ψ => by
        have h := (hG.compRight a g).map₂_add φ φ'
        simp only [GrayCategory.grayProduct₂]
        erw [h, (hG.whiskerRight _ _ _).map_add, Preadditive.add_comp]
        rfl)
      (fun r φ ψ => by
        have h := (hG.compRight a g).map₂_smul r φ
        simp only [GrayCategory.grayProduct₂]
        erw [h, (hG.whiskerRight _ _ _).map_smul, Linear.smul_comp]
        rfl)
      (fun φ ψ ψ' => by
        have h := (hG.compLeft c f').map₂_add ψ ψ'
        simp only [GrayCategory.grayProduct₂]
        erw [h, (hG.whiskerLeft _ _ _).map_add, Preadditive.comp_add]
        rfl)
      (fun r φ ψ => by
        have h := (hG.compLeft c f').map₂_smul r ψ
        simp only [GrayCategory.grayProduct₂]
        erw [h, (hG.whiskerLeft _ _ _).map_smul, Linear.comp_smul]
        rfl)
  tensorator {_ _ _ f f' g g'} X Y :=
    eqToHom (by rw [grayProduct_id_right, grayProduct_id_left]) ≫ (G.tensorator X Y).hom ≫
      eqToHom (by rw [grayProduct_id_right, grayProduct_id_left])

/-- The operations of a linear Gray category are realised by it. -/
def realisationOf (hG : G.IsLinear k) : (operationsOf G hG).Realisation where
  G := G
  e₀ := Equiv.refl _
  e₁ := Equiv.refl _
  e₂ := Equiv.refl _
  e₃ := LinearEquiv.refl _ _
  map_id₁ _ := rfl
  map_comp₁ _ _ := rfl
  map_id₂ _ := rfl
  map_comp₂ _ _ := rfl
  map_box₂ _ _ := HEq.rfl
  map_id₃ _ := rfl
  map_comp₃ _ _ := rfl
  map_hcomp₃ _ _ := HEq.rfl
  map_box₃ _ _ := HEq.rfl
  map_tensorator _ _ := heq_transport _ _ _

/-- Every linear Gray category gives operations that form one: the notion gives back the one it
is built on. -/
theorem isLinearGrayCategory_operationsOf (hG : G.IsLinear k) :
    (operationsOf G hG).IsLinearGrayCategory :=
  ⟨realisationOf G hG⟩

end OperationsOf

section Braided

open Given_23d2ebc7.GivenExample.Sol

/-- There are realised operations whose tensorator is no identity: two shifts passing each other
give the scalar `2`. -/
theorem tensorator_shift_shift :
    (operationsOf gray gray_isLinear).IsLinearGrayCategory ∧
      val ((operationsOf gray gray_isLinear).tensorator (a := ()) (b := ()) (c := ())
        (f := O.one) (f' := O.shift) (g := O.one) (g' := O.shift) A.one A.one) = 2 := by
  refine ⟨isLinearGrayCategory_operationsOf gray gray_isLinear, ?_⟩
  change val (eqToHom _ ≫ (gray.tensorator (a := ()) (b := ()) (c := ()) (f := O.one)
    (f' := O.shift) (g := O.one) (g' := O.shift) A.one A.one).hom ≫ eqToHom _) = 2
  rw [← tensorator_val]
  exact eq_of_heq (heq_transport _ _ _)

end Braided

/-- In a linear Gray category an identity 3-morphism composed with itself is itself. -/
theorem id₃_idempotent (O : GrayOperations.{0, 0, 0, 0} ℚ False) (hO : O.IsLinearGrayCategory)
    {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g) : O.comp₃ (O.id₃ X) (O.id₃ X) = O.id₃ X := by
  obtain ⟨R⟩ := hO
  exact id_comp₃ R (O.id₃ X)

/-- In a linear Gray category an identity 1-morphism is a unit for the composition. -/
theorem id_comp₁ (O : GrayOperations.{0, 0, 0, 0} ℚ False) (hO : O.IsLinearGrayCategory)
    {a b : O.Obj} (f : O.Hom₁ a b) : O.comp₁ (O.id₁ a) f = f :=
  ((FurtherTheory.GrayRealisation.isLinearGrayCategory_iff_isCoherent O).1 hO).id_comp₁ f

section CoherentBraiding

variable {k : Type*} [Field k] {O : GrayOperations.{w, v, u, u₀} k False}

/-- The data with a realisation are exactly those that satisfy the axioms of a linear Gray category
written out on the operations: strict associativity and units, the whiskerings as strict
2-functors, and an invertible natural tensorator with its three families of equations. -/
theorem isLinearGrayCategory_iff_axioms (O : GrayOperations.{w, v, u, u₀} k False) :
    O.IsLinearGrayCategory ↔ O.IsCoherent :=
  FurtherTheory.GrayRealisation.isLinearGrayCategory_iff_isCoherent O

/-- The tensorator laws of a linear Gray category: trivial beside an identity, and on a composite
the paste of the tensorators of the factors. -/
theorem tensorator_laws (h : O.IsLinearGrayCategory) {a b c : O.Obj} {f f' f'' : O.Hom₁ a b}
    {g g' : O.Hom₁ b c} (X : O.Hom₂ f f') (X' : O.Hom₂ f' f'') (Y : O.Hom₂ g g') :
    HEq (O.tensorator (O.id₂ f) Y) (O.id₃ (O.box₂ (O.id₂ f) Y)) ∧
      HEq (O.tensorator (O.comp₂ X X') Y)
        (O.comp₃ (O.hcomp₃ (O.id₃ (O.box₂ X (O.id₂ g))) (O.tensorator X' Y))
          (O.castSource (((isLinearGrayCategory_iff_axioms O).1 h).comp₂_assoc _ _ _)
            (O.hcomp₃ (O.tensorator X Y) (O.id₃ (O.box₂ X' (O.id₂ g')))))) :=
  ⟨((isLinearGrayCategory_iff_axioms O).1 h).tensorator_id_left f Y,
    ((isLinearGrayCategory_iff_axioms O).1 h).tensorator_comp_left X X' Y⟩

/-- A composite of horizontal composites at equal cells. -/
theorem hcomp_congr {a b : O.Obj} {f f' g g' l l' : O.Hom₁ a b} (hf : f = f') (hg : g = g')
    (hl : l = l') {X₁ X₂ : O.Hom₂ f g} {Y₁ Y₂ : O.Hom₂ g l} {X₁' X₂' : O.Hom₂ f' g'}
    {Y₁' Y₂' : O.Hom₂ g' l'} (h₁ : HEq X₁ X₁') (h₂ : HEq X₂ X₂') (h₃ : HEq Y₁ Y₁')
    (h₄ : HEq Y₂ Y₂') {φ : O.Hom₃ X₁ X₂} {φ' : O.Hom₃ X₁' X₂'} {ψ : O.Hom₃ Y₁ Y₂}
    {ψ' : O.Hom₃ Y₁' Y₂'} (hφ : HEq φ φ') (hψ : HEq ψ ψ') :
    HEq (O.hcomp₃ φ ψ) (O.hcomp₃ φ' ψ') := by
  subst hf hg hl; cases h₁; cases h₂; cases h₃; cases h₄; cases hφ; cases hψ; rfl

/-- Vertical composites at equal cells. -/
theorem vcomp_congr {a b : O.Obj} {f f' g g' : O.Hom₁ a b} (hf : f = f') (hg : g = g')
    {X Y W : O.Hom₂ f g} {X' Y' W' : O.Hom₂ f' g'} (hX : HEq X X') (hY : HEq Y Y') (hW : HEq W W')
    {φ : O.Hom₃ X Y} {φ' : O.Hom₃ X' Y'} {ψ : O.Hom₃ Y W} {ψ' : O.Hom₃ Y' W'} (hφ : HEq φ φ')
    (hψ : HEq ψ ψ') : HEq (O.comp₃ φ ψ) (O.comp₃ φ' ψ') := by
  subst hf hg; cases hX; cases hY; cases hW; cases hφ; cases hψ; rfl

/-- Composites of 2-morphisms at equal cells. -/
theorem comp₂_heq {a b : O.Obj} {f f' g g' l l' : O.Hom₁ a b} (hf : f = f') (hg : g = g')
    (hl : l = l') {X : O.Hom₂ f g} {X' : O.Hom₂ f' g'} {Y : O.Hom₂ g l} {Y' : O.Hom₂ g' l'}
    (hX : HEq X X') (hY : HEq Y Y') : HEq (O.comp₂ X Y) (O.comp₂ X' Y') := by
  subst hf hg hl; cases hX; cases hY; rfl

/-- Rewriting the source of a 3-morphism does not change it. -/
theorem castSource_heq {a b : O.Obj} {f g : O.Hom₁ a b} {X X' Y : O.Hom₂ f g} (h : X = X')
    (φ : O.Hom₃ X Y) : HEq (O.castSource h φ) φ := by
  subst h; rfl

/-- Identity 3-morphisms of equal cells are equal. -/
theorem id₃_heq {a b : O.Obj} {f f' g g' : O.Hom₁ a b} (hf : f = f') (hg : g = g')
    {X : O.Hom₂ f g} {X' : O.Hom₂ f' g'} (hX : HEq X X') : HEq (O.id₃ X) (O.id₃ X') := by
  subst hf hg; cases hX; rfl

/-- A 3-morphism moved to equal cells. -/
theorem exists_heq {a b : O.Obj} {f f' g g' : O.Hom₁ a b} (hf : f = f') (hg : g = g')
    {X Y : O.Hom₂ f g} {X' Y' : O.Hom₂ f' g'} (hX : HEq X X') (hY : HEq Y Y') (φ : O.Hom₃ X Y) :
    ∃ ψ : O.Hom₃ X' Y', HEq φ ψ := by
  subst hf hg; cases hX; cases hY; exact ⟨φ, HEq.rfl⟩

/-- The 3-morphisms `β X Y` form a braiding of the composition of the 2-morphisms from the identity
of `a` to itself: they are invertible and natural, trivial on the unit and satisfy both hexagons. -/
def IsBraiding (hc : O.IsCoherent) (a : O.Obj)
    (β : ∀ X Y : O.Hom₂ (O.id₁ a) (O.id₁ a), O.Hom₃ (O.comp₂ X Y) (O.comp₂ Y X)) : Prop :=
  (∀ X Y, ∃ t, O.comp₃ (β X Y) t = O.id₃ _ ∧ O.comp₃ t (β X Y) = O.id₃ _) ∧
  (∀ {X X' Y Y'} (φ : O.Hom₃ X X') (ψ : O.Hom₃ Y Y'),
    O.comp₃ (O.hcomp₃ φ ψ) (β X' Y') = O.comp₃ (β X Y) (O.hcomp₃ ψ φ)) ∧
  (∀ Y, HEq (β (O.id₂ _) Y) (O.id₃ Y)) ∧
  (∀ X X' Y, HEq (β (O.comp₂ X X') Y) (O.comp₃ (O.hcomp₃ (O.id₃ X) (β X' Y))
    (O.castSource (hc.comp₂_assoc X Y X') (O.hcomp₃ (β X Y) (O.id₃ X'))))) ∧
  ∀ X Y Y', HEq (β X (O.comp₂ Y Y')) (O.comp₃ (O.hcomp₃ (β X Y) (O.id₃ Y'))
    (O.castSource (hc.comp₂_assoc Y X Y').symm (O.hcomp₃ (O.id₃ Y) (β X Y'))))

/-- **The braided monoidal category inside.** On the endomorphisms of an identity 1-morphism the
tensorator gives isomorphisms from the composite of `X`, `Y` to that of `Y`, `X` that form a
braiding of the composition. -/
theorem exists_braiding (h : O.IsLinearGrayCategory) (a : O.Obj) :
    ∃ β : ∀ X Y : O.Hom₂ (O.id₁ a) (O.id₁ a), O.Hom₃ (O.comp₂ X Y) (O.comp₂ Y X),
      (∀ X Y, HEq (O.tensorator X Y) (β X Y)) ∧
        IsBraiding ((isLinearGrayCategory_iff_axioms O).1 h) a β := by
  have hc := (isLinearGrayCategory_iff_axioms O).1 h
  have e := hc.id_comp₁ (O.id₁ a)
  have r : ∀ X : O.Hom₂ (O.id₁ a) (O.id₁ a), HEq (O.box₂ X (O.id₂ (O.id₁ a))) X :=
    fun X => hc.box₂_id₁ X
  have l : ∀ X : O.Hom₂ (O.id₁ a) (O.id₁ a), HEq (O.box₂ (O.id₂ (O.id₁ a)) X) X :=
    fun X => hc.id_box₂ X
  have hs := fun X Y => comp₂_heq e e e (r X) (l Y)
  have ht := fun X Y => comp₂_heq e e e (l Y) (r X)
  choose β hβ using fun X Y => exists_heq e e (hs X Y) (ht X Y) (O.tensorator X Y)
  refine ⟨β, hβ, fun X Y => ?_, fun {X X' Y Y'} φ ψ => ?_, fun Y => ?_, fun X X' Y => ?_,
    fun X Y Y' => ?_⟩
  · obtain ⟨t, h₁, h₂⟩ := hc.tensorator_invertible X Y
    obtain ⟨s, hst⟩ := exists_heq e e (ht X Y) (hs X Y) t
    exact ⟨s,
      eq_of_heq ((vcomp_congr e e (hs X Y) (ht X Y) (hs X Y) (hβ X Y) hst).symm.trans
        ((heq_of_eq h₁).trans (id₃_heq e e (hs X Y)))),
      eq_of_heq ((vcomp_congr e e (ht X Y) (hs X Y) (ht X Y) hst (hβ X Y)).symm.trans
        ((heq_of_eq h₂).trans (id₃_heq e e (ht X Y))))⟩
  · have hn := hc.tensorator_natural φ ψ
    exact eq_of_heq ((vcomp_congr e e (hs X Y) (hs X' Y') (ht X' Y')
      (hcomp_congr e e e (r X) (r X') (l Y) (l Y') (hc.box₃_id₁ φ) (hc.id_box₃ ψ))
      (hβ X' Y')).symm.trans ((heq_of_eq hn).trans (vcomp_congr e e (hs X Y) (ht X Y) (ht X' Y')
        (hβ X Y) (hcomp_congr e e e (l Y) (l Y') (r X) (r X') (hc.id_box₃ ψ) (hc.box₃_id₁ φ)))))
  · exact (hβ _ Y).symm.trans ((hc.tensorator_id_left _ Y).trans (id₃_heq e e (l Y)))
  · refine (hβ _ Y).symm.trans ((hc.tensorator_comp_left X X' Y).trans ?_)
    exact vcomp_congr e e (comp₂_heq e e e (r X) (hs X' Y)) (comp₂_heq e e e (r X) (ht X' Y))
      (comp₂_heq e e e (ht X Y) (r X'))
      (hcomp_congr e e e (r X) (r X) (hs X' Y) (ht X' Y) (id₃_heq e e (r X)) (hβ X' Y))
      ((castSource_heq _ _).trans ((hcomp_congr e e e (hs X Y) (ht X Y) (r X') (r X') (hβ X Y)
        (id₃_heq e e (r X'))).trans (castSource_heq _ _).symm))
  · refine (hβ X _).symm.trans ((hc.tensorator_comp_right X Y Y').trans ?_)
    exact vcomp_congr e e (comp₂_heq e e e (hs X Y) (l Y')) (comp₂_heq e e e (ht X Y) (l Y'))
      (comp₂_heq e e e (l Y) (ht X Y'))
      (hcomp_congr e e e (hs X Y) (ht X Y) (l Y') (l Y') (hβ X Y) (id₃_heq e e (l Y')))
      ((castSource_heq _ _).trans ((hcomp_congr e e e (l Y) (l Y) (hs X Y') (ht X Y')
        (id₃_heq e e (l Y)) (hβ X Y')).trans (castSource_heq _ _).symm))

end CoherentBraiding

/-- One object and one 1-morphism, the elements of a monoid as 2-morphisms, scalars between any two
of them as 3-morphisms, and any Gray product of 2-morphisms. -/
def wordOperations (M : Type) [Monoid M] (box : M → M → M) (χ : M → M → ℚ) :
    GrayOperations.{0, 0, 0, 0} ℚ False where
  Obj := Unit
  Hom₁ _ _ := Unit
  Hom₂ _ _ := M
  Hom₃ _ _ := ℚ
  id₁ _ := ()
  comp₁ _ _ := ()
  id₂ _ := (1 : M)
  comp₂ X Y := (X * Y : M)
  box₂ X Y := box X Y
  id₃ _ := 1
  comp₃ := LinearMap.mul ℚ ℚ
  hcomp₃ := LinearMap.mul ℚ ℚ
  box₃ := LinearMap.mul ℚ ℚ
  tensorator X Y := χ X Y

/-- Equal elements are equal 2-morphisms. -/
theorem word_heq (M : Type) {x y : M} (h : x = y) : HEq x y := heq_of_eq h

section Word

variable {M : Type} [Monoid M]

/-- Moving the source of a scalar does not change it. -/
theorem word_cast {X X' Y : M} (h : X = X') (c : ℚ) : (LinearMap.mul ℚ ℚ (LinearMap.mul ℚ ℚ 1 1)
    ((wordOperations M (· * ·) fun _ _ => 1).castSource (a := ()) (b := ()) (f := ()) (g := ())
      (Y := Y) h c) : ℚ) = c := by
  subst h; exact (congrArg (· * c) (one_mul (1 : ℚ))).trans (one_mul c)

theorem isCoherent_word : (wordOperations M (· * ·) fun _ _ => 1).IsCoherent := by
  have hM : ∀ x y : M, x * y = x * 1 * (1 * y) := fun x y => by simp
  have hM₁ : ∀ x y : M, x * y * 1 = x * 1 * (y * 1) := fun x y => by simp
  have hM₂ : ∀ x y : M, 1 * (x * y) = 1 * x * (1 * y) := fun x y => by simp
  have hℚ : ∀ x y : ℚ, x * y = x * 1 * (1 * y) := fun x y => by simp
  have hℚ₁ : ∀ x y : ℚ, x * y * 1 = x * 1 * (y * 1) := fun x y => by simp
  have hℚ₂ : ∀ x y : ℚ, 1 * (x * y) = 1 * x * (1 * y) := fun x y => by simp
  have hn : ∀ x y : ℚ, x * 1 * (1 * y) * 1 = 1 * (1 * y * (x * 1)) := fun x y => by ring
  constructor <;> intros
  case box₂_eq X Y => exact hM X Y
  case box₂_comp_id X Y _ => exact hM₁ X Y
  case box₂_id_comp X Y => exact hM₂ X Y
  case interchange φ φ' ψ ψ' => exact mul_mul_mul_comm (G := ℚ) φ φ' ψ ψ'
  case box₃_comp φ φ' ψ ψ' => exact mul_mul_mul_comm (G := ℚ) φ φ' ψ ψ'
  case box₃_eq φ ψ => exact cell_heq (hℚ φ ψ)
  case box₃_hcomp_id φ ψ _ => exact cell_heq (hℚ₁ φ ψ)
  case box₃_id_hcomp φ ψ => exact cell_heq (hℚ₂ φ ψ)
  case tensorator_invertible => exact ⟨(1 : ℚ), one_mul (M := ℚ) _, one_mul (M := ℚ) _⟩
  case tensorator_natural φ ψ => exact hn φ ψ
  case tensorator_comp_left =>
    refine cell_heq (x := (1 : ℚ)) ?_
    exact ((word_cast _ _).trans (one_mul (1 : ℚ))).symm
  case tensorator_comp_right =>
    refine cell_heq (x := (1 : ℚ)) ?_
    exact ((word_cast _ _).trans (one_mul (1 : ℚ))).symm
  case tensorator_box_middle => exact cell_heq (one_mul (M := ℚ) _).symm
  all_goals first
    | rfl
    | exact one_mul (M := M) _
    | exact mul_one (M := M) _
    | exact mul_assoc (G := M) _ _ _
    | exact word_heq M (one_mul (M := M) _)
    | exact word_heq M (mul_one (M := M) _)
    | exact word_heq M (mul_assoc (G := M) _ _ _)
    | exact one_mul (M := ℚ) _
    | exact mul_one (M := ℚ) _
    | exact mul_assoc (G := ℚ) _ _ _
    | exact cell_heq (one_mul (M := ℚ) _)
    | exact cell_heq (mul_one (M := ℚ) _)
    | exact cell_heq (mul_assoc (G := ℚ) _ _ _)

/-- With the elements of a monoid as 2-morphisms and scalars between any two of them, the laws
force the Gray product of `X` in front and `Y` behind to be `X`, then `Y`, and every tensorator to
be `1`; and this is a linear Gray category. -/
theorem isLinearGrayCategory_word_iff (box : M → M → M) (χ : M → M → ℚ) :
    (wordOperations M box χ).IsLinearGrayCategory ↔
      (∀ X Y, box X Y = X * Y) ∧ ∀ X Y, χ X Y = 1 := by
  constructor
  · intro h
    have hc := (isLinearGrayCategory_iff_axioms _).1 h
    have h₁ : ∀ X, box 1 X = X := fun X =>
      eq_of_heq (hc.id_box₂ (a := ()) (b := ()) (f := ()) (g := ()) X)
    have h₂ : ∀ X, box X 1 = X := fun X =>
      eq_of_heq (hc.box₂_id₁ (a := ()) (b := ()) (f := ()) (g := ()) X)
    refine ⟨fun X Y => ?_, fun X Y => ?_⟩
    · have e : box X Y = box X 1 * box 1 Y := hc.box₂_eq (a := ()) (b := ()) (c := ()) (f := ())
        (f' := ()) (g := ()) (g' := ()) X Y
      rw [e, h₁, h₂]
    · have e : (1 : ℚ) * 1 * (1 * 1) * χ X Y = χ 1 Y * (1 * 1 * (1 * 1)) :=
        hc.tensorator_natural (a := ()) (b := ()) (c := ()) (f := ()) (f' := ()) (g := ())
          (g' := ()) (X := (1 : M)) (X' := X) (Y := Y) (Y' := Y) (1 : ℚ) (1 : ℚ)
      have e' : χ 1 Y = 1 := eq_of_heq (hc.tensorator_id_left (a := ()) (b := ()) (c := ()) ()
        (g := ()) (g' := ()) Y)
      simpa [e'] using e
  · rintro ⟨h, h'⟩
    obtain rfl : box = (· * ·) := funext₂ h
    obtain rfl : χ = fun _ _ => 1 := funext₂ h'
    exact (isLinearGrayCategory_iff_axioms _).2 isCoherent_word

end Word

/-- **Interchange holds only up to the tensorator**: there is a linear Gray category in which the
two orders of a 2-morphism in front and one behind are different 2-morphisms. -/
theorem exists_orders_ne :
    ∃ (O : GrayOperations.{0, 0, 0, 0} ℚ False) (a : O.Obj) (f : O.Hom₁ a a) (X Y : O.Hom₂ f f),
      O.IsLinearGrayCategory ∧ O.comp₂ (O.box₂ X (O.id₂ f)) (O.box₂ (O.id₂ f) Y) ≠
        O.comp₂ (O.box₂ (O.id₂ f) Y) (O.box₂ X (O.id₂ f)) := by
  refine ⟨wordOperations (FreeMonoid Bool) (· * ·) fun _ _ => 1, (), (), FreeMonoid.of true,
    FreeMonoid.of false, (isLinearGrayCategory_word_iff _ _).2 ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  exact fun h => absurd (congrArg FreeMonoid.toList h) (by decide)

/-- The cells of a small category: its objects and morphisms, identities as the only 2-morphisms,
and scalar multiples of identities as 3-morphisms. -/
def identityOperations (C : Type) [SmallCategory C] : GrayOperations.{0, 0, 0, 0} ℚ False where
  Obj := C
  Hom₁ a b := a ⟶ b
  Hom₂ f g := PLift (f = g)
  Hom₃ _ _ := ℚ
  id₁ a := 𝟙 a
  comp₁ f g := f ≫ g
  id₂ _ := ⟨rfl⟩
  comp₂ X Y := ⟨X.down.trans Y.down⟩
  box₂ X Y := ⟨congrArg₂ _ X.down Y.down⟩
  id₃ _ := 1
  comp₃ := LinearMap.mul ℚ ℚ
  hcomp₃ := LinearMap.mul ℚ ℚ
  box₃ := LinearMap.mul ℚ ℚ
  tensorator _ _ := (1 : ℚ)

/-- Rewriting the source of a 3-morphism does not change the scalar. -/
theorem identity_cast {C : Type} [SmallCategory C] {a b : C} {f g : a ⟶ b}
    {X X' Y : PLift (f = g)} (h : X = X') (c : ℚ) : (LinearMap.mul ℚ ℚ (LinearMap.mul ℚ ℚ 1 1)
      ((identityOperations C).castSource (Y := Y) h c) : ℚ) = c := by
  subst h; exact (congrArg (· * c) (one_mul (1 : ℚ))).trans (one_mul c)

/-- Equalities of equal morphisms are equal. -/
theorem plift_heq {C : Type} [SmallCategory C] {a b : C} {f g f' g' : a ⟶ b} (hf : f = f')
    (hg : g = g') (X : PLift (f = g)) (X' : PLift (f' = g')) : HEq X X' := by
  subst hf hg; exact heq_of_eq (Subsingleton.elim _ _)

/-- **The Gray category of a trivial defect theory**: with the morphisms of a small category as
1-morphisms, identities as 2-morphisms and their scalar multiples as 3-morphisms, the operations
form a linear Gray category. -/
theorem isLinearGrayCategory_identityOperations (C : Type) [SmallCategory C] :
    (identityOperations C).IsLinearGrayCategory := by
  refine (isLinearGrayCategory_iff_axioms _).2 ?_
  have hℚ : ∀ x y : ℚ, x * y = x * 1 * (1 * y) := fun x y => by simp
  have hℚ₁ : ∀ x y : ℚ, x * y * 1 = x * 1 * (y * 1) := fun x y => by simp
  have hℚ₂ : ∀ x y : ℚ, 1 * (x * y) = 1 * x * (1 * y) := fun x y => by simp
  have hn : ∀ x y : ℚ, x * 1 * (1 * y) * 1 = 1 * (1 * y * (x * 1)) := fun x y => by ring
  constructor <;> intros
  case id_comp₁ f => exact Category.id_comp (obj := C) f
  case comp₁_id f => exact Category.comp_id (obj := C) f
  case comp₁_assoc f g h => exact Category.assoc (obj := C) f g h
  case box₂_assoc => exact plift_heq (C := C) (Category.assoc _ _ _) (Category.assoc _ _ _) _ _
  case id_box₂ => exact plift_heq (C := C) (Category.id_comp _) (Category.id_comp _) _ _
  case box₂_id₁ => exact plift_heq (C := C) (Category.comp_id _) (Category.comp_id _) _ _
  case interchange φ φ' ψ ψ' => exact mul_mul_mul_comm (G := ℚ) φ φ' ψ ψ'
  case box₃_comp φ φ' ψ ψ' => exact mul_mul_mul_comm (G := ℚ) φ φ' ψ ψ'
  case box₃_eq φ ψ => exact cell_heq (hℚ φ ψ)
  case box₃_hcomp_id φ ψ _ => exact cell_heq (hℚ₁ φ ψ)
  case box₃_id_hcomp φ ψ => exact cell_heq (hℚ₂ φ ψ)
  case tensorator_invertible => exact ⟨(1 : ℚ), one_mul (M := ℚ) _, one_mul (M := ℚ) _⟩
  case tensorator_natural φ ψ => exact hn φ ψ
  case tensorator_comp_left =>
    refine cell_heq (x := (1 : ℚ)) ?_
    exact ((identity_cast _ _).trans (one_mul (1 : ℚ))).symm
  case tensorator_comp_right =>
    refine cell_heq (x := (1 : ℚ)) ?_
    exact ((identity_cast _ _).trans (one_mul (1 : ℚ))).symm
  case tensorator_box_middle => exact cell_heq (one_mul (M := ℚ) _).symm
  all_goals first
    | rfl
    | exact one_mul (M := ℚ) _
    | exact mul_one (M := ℚ) _
    | exact mul_assoc (G := ℚ) _ _ _
    | exact cell_heq (one_mul (M := ℚ) _)
    | exact cell_heq (mul_one (M := ℚ) _)
    | exact cell_heq (mul_assoc (G := ℚ) _ _ _)

section Categories

variable {k : Type*} [Field k]

/-- **With the laws, the data are the linear Gray categories**: a Gray category realises some
operations exactly if it is linear for some structure of vector spaces on its 3-morphisms. -/
theorem exists_realisation_iff (G : GrayCategory.{w, v, u, u₀}) :
    (∃ (O : GrayOperations.{w, v, u, u₀} k False) (R : O.Realisation), R.G = G) ↔
      ∃ (_ : ∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g))
        (_ : ∀ a b (f g : G.Hom a b), Linear k (f ⟶ g)), G.IsLinear k := by
  constructor
  · rintro ⟨O, R, rfl⟩
    exact ⟨R.preadditive, R.linear, isLinear_realisation R⟩
  · rintro ⟨_, _, h⟩
    exact ⟨operationsOf G h, realisationOf G h, rfl⟩

end Categories

section Laws

variable {k : Type*} [Field k]

/-- The operations of a linear Gray category, without the laws. -/
def data (O : GrayOperations.{w, v, u, u₀} k) : GrayOperations.{w, v, u, u₀} k False :=
  { O with exists_equiv := False.elim }

/-- A linear Gray category, with its cells and operations written out, is realised by one. -/
theorem isLinearGrayCategory_data (O : GrayOperations.{w, v, u, u₀} k) :
    (data O).IsLinearGrayCategory := by
  obtain ⟨G, p, l, e₀, e₁, e₂, e₃, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h⟩ := O.exists_equiv trivial
  exact ⟨{
    G := G
    e₀ := e₀
    e₁ := e₁
    e₂ := e₂
    e₃ := e₃
    map_id₁ := h₁
    map_comp₁ := h₂
    map_id₂ := h₃
    map_comp₂ := h₄
    map_box₂ := h₅
    map_id₃ := h₆
    map_comp₃ := h₇
    map_hcomp₃ := h₈
    map_box₃ := h₉
    map_tensorator := h }⟩

/-- **The laws.** Operations are those of a linear Gray category exactly if they form one. -/
theorem exists_data_eq_iff (O : GrayOperations.{w, v, u, u₀} k False) :
    (∃ O' : GrayOperations.{w, v, u, u₀} k, data O' = O) ↔ O.IsLinearGrayCategory := by
  constructor
  · rintro ⟨O', rfl⟩
    exact isLinearGrayCategory_data O'
  · rintro ⟨R⟩
    exact ⟨{ O with exists_equiv := fun _ => ⟨R.G, R.preadditive, R.linear, R.e₀, R.e₁, R.e₂, R.e₃,
      R.map_id₁, R.map_comp₁, R.map_id₂, R.map_comp₂, R.map_box₂, R.map_id₃, R.map_comp₃,
      R.map_hcomp₃, R.map_box₃, R.map_tensorator⟩ }, rfl⟩

/-- **The definition of the source.** Cells with operations that satisfy the axioms of a linear Gray
category, written out on the operations, are one and the same thing as a `GrayOperations k`. -/
theorem exists_data_eq_iff_axioms (O : GrayOperations.{w, v, u, u₀} k False) :
    (∃ O' : GrayOperations.{w, v, u, u₀} k, data O' = O) ↔ O.IsCoherent :=
  (exists_data_eq_iff O).trans (isLinearGrayCategory_iff_axioms O)

/-- Composition of 1-morphisms is strictly associative and unital, composition of 2-morphisms too,
and every tensorator is invertible. -/
theorem strict_and_invertible (O : GrayOperations.{w, v, u, u₀} k) {a b c d : O.Obj}
    {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (h : O.Hom₁ c d) (X : O.Hom₂ f f') (Y : O.Hom₂ g g') :
    O.comp₁ (O.comp₁ f g) h = O.comp₁ f (O.comp₁ g h) ∧ O.comp₁ (O.id₁ a) f = f ∧
      O.comp₂ X (O.id₂ f') = X ∧ ∃ τ, O.comp₃ (O.tensorator X Y) τ = O.id₃ _ := by
  have hc := (isLinearGrayCategory_iff_axioms _).1 (isLinearGrayCategory_data O)
  obtain ⟨τ, hτ, -⟩ := hc.tensorator_invertible X Y
  exact ⟨hc.comp₁_assoc f g h, hc.id_comp₁ f, hc.comp₂_id X, τ, hτ⟩

/-- **A Gray category has its cells and operations written out exactly if it is linear** for some
structure of vector spaces on its 3-morphisms. -/
theorem exists_realisation_data_iff (G : GrayCategory.{w, v, u, u₀}) :
    (∃ (O : GrayOperations.{w, v, u, u₀} k) (R : (data O).Realisation), R.G = G) ↔
      ∃ (_ : ∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g))
        (_ : ∀ a b (f g : G.Hom a b), Linear k (f ⟶ g)), G.IsLinear k := by
  rw [← exists_realisation_iff]
  constructor
  · rintro ⟨O, R, h⟩
    exact ⟨data O, R, h⟩
  · rintro ⟨O, R, h⟩
    obtain ⟨O, rfl⟩ := (exists_data_eq_iff O).2 ⟨R⟩
    exact ⟨O, R, h⟩

/-- **The field matters**: the Gray category whose 3-morphisms are the field with two elements is
linear over this field and not over the rational numbers. -/
theorem exists_zmod_and_not_exists_rat (A : Type) [AddCommGroup A] :
    (∃ (O : GrayOperations.{0, 0, 0, 0} (ZMod 2)) (R : (data O).Realisation),
      R.G = IndiscreteGray.gray (ZMod 2) A) ∧
    ¬ ∃ (O : GrayOperations.{0, 0, 0, 0} ℚ) (R : (data O).Realisation),
      R.G = IndiscreteGray.gray (ZMod 2) A := by
  refine ⟨(exists_realisation_data_iff _).2 ⟨_, _, IndiscreteGray.isLinear _ A⟩, fun h => ?_⟩
  obtain ⟨P, L, -⟩ := (exists_realisation_data_iff _).1 h
  let f := (IndiscreteGray.gray (ZMod 2) A).id PUnit.unit
  let _ := P _ _ f f
  let _ := L _ _ f f
  have h₀ (x : 𝟙 f ⟶ 𝟙 f) : x = 0 := by
    have hx : Nat.card (𝟙 f ⟶ 𝟙 f) • x = 0 := card_nsmul_eq_zero'
    rw [show Nat.card (𝟙 f ⟶ 𝟙 f) = 2 from Nat.card_zmod 2, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_eq_zero] at hx
    exact hx.resolve_left (by norm_num)
  exact zero_ne_one (α := ZMod 2) ((h₀ (0 : ZMod 2)).trans (h₀ (1 : ZMod 2)).symm)

/-- The scaled compositions of scalars are those of a Gray category exactly when none is scaled. -/
theorem exists_data_eq_scalar_iff (cv ch cb ct : ℚ) :
    (∃ O : GrayOperations.{0, 0, 0, 0} ℚ, data O = scalarOperations cv ch cb ct) ↔
      cv = 1 ∧ ch = 1 ∧ cb = 1 ∧ ct = 1 :=
  (exists_data_eq_iff _).trans (isLinearGrayCategory_scalar_iff cv ch cb ct)

/-- With the elements of a monoid as 2-morphisms and scalars between any two of them, the operations
are those of a Gray category exactly when the Gray product puts the factor in front first and every
tensorator is `1`. -/
theorem exists_data_eq_word_iff {M : Type} [Monoid M] (box : M → M → M) (χ : M → M → ℚ) :
    (∃ O : GrayOperations.{0, 0, 0, 0} ℚ, data O = wordOperations M box χ) ↔
      (∀ X Y, box X Y = X * Y) ∧ ∀ X Y, χ X Y = 1 :=
  (exists_data_eq_iff _).trans (isLinearGrayCategory_word_iff box χ)

end Laws

section Crossings

/-- Of three numbers, the first counts lines in front, the second lines behind and the third
crossings of the two kinds. The scalars from `p` to `q` are all rational numbers if `q` has the
lines of `p` and at least as many crossings, and only zero otherwise. -/
def crossingScalars (p q : ℕ × ℕ × ℕ) : Submodule ℚ ℚ where
  carrier := {x | ¬ (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 ≤ q.2.2) → x = 0}
  add_mem' hx hy h := by simp [hx h, hy h]
  zero_mem' _ := rfl
  smul_mem' r x hx h := by simp [hx h]

/-- Products of scalars. -/
def crossingProduct {p p' q q' r r' : ℕ × ℕ × ℕ}
    (h : p.1 = p'.1 ∧ p.2.1 = p'.2.1 ∧ p.2.2 ≤ p'.2.2 →
      q.1 = q'.1 ∧ q.2.1 = q'.2.1 ∧ q.2.2 ≤ q'.2.2 →
        r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ r.2.2 ≤ r'.2.2) :
    crossingScalars p p' →ₗ[ℚ] crossingScalars q q' →ₗ[ℚ] crossingScalars r r' :=
  LinearMap.mk₂ ℚ (fun x y => ⟨x.1 * y.1, fun hr => by
      by_contra hxy
      exact hr (h (by_contra fun hp => hxy (by rw [x.2 hp, zero_mul]))
        (by_contra fun hq => hxy (by rw [y.2 hq, mul_zero])))⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_left_comm _ _ _))

/-- Operations whose 3-morphisms can make crossings and cannot undo them. In a composite the lines
behind of the first 2-morphism cross those in front of the second. -/
def crossingOperations : GrayOperations.{0, 0, 0, 0} ℚ False where
  Obj := Unit
  Hom₁ _ _ := Unit
  Hom₂ _ _ := ℕ × ℕ × ℕ
  Hom₃ p q := crossingScalars p q
  id₁ _ := ()
  comp₁ _ _ := ()
  id₂ _ := (0, 0, 0)
  comp₂ p q := (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2 + p.2.1 * q.1)
  box₂ p q := (p.1, q.2.1, 0)
  id₃ p := ⟨1, fun h => absurd ⟨rfl, rfl, le_rfl⟩ h⟩
  comp₃ := crossingProduct fun h h' => ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩
  hcomp₃ := crossingProduct fun h h' => ⟨congrArg₂ _ h.1 h'.1, congrArg₂ _ h.2.1 h'.2.1,
    add_le_add (add_le_add h.2.2 h'.2.2) (Nat.mul_le_mul h.2.1.le h'.1.le)⟩
  box₃ := crossingProduct fun h h' => ⟨h.1, h'.2.1, le_rfl⟩
  tensorator p q := ⟨1, fun h => absurd ⟨by simp, by simp, by simp⟩ h⟩

/-- **The tensorator has a direction, and its inverse is no part of the data**: there are operations
with a tensorator that is not zero, though only zero goes back from `Y`, then `X` to `X`, then
`Y`. -/
theorem exists_tensorator_one_way :
    ∃ (O : GrayOperations.{0, 0, 0, 0} ℚ False) (a : O.Obj) (f : O.Hom₁ a a) (X Y : O.Hom₂ f f),
      O.tensorator X Y ≠ 0 ∧ O.id₃ (O.comp₂ (O.box₂ X (O.id₂ f)) (O.box₂ (O.id₂ f) Y)) ≠ 0 ∧
        ∀ φ : O.Hom₃ (O.comp₂ (O.box₂ (O.id₂ f) Y) (O.box₂ X (O.id₂ f)))
          (O.comp₂ (O.box₂ X (O.id₂ f)) (O.box₂ (O.id₂ f) Y)), φ = 0 := by
  refine ⟨crossingOperations, (), (), (1, 0, 0), (0, 1, 0), ?_, ?_, fun φ => ?_⟩
  · exact fun h => one_ne_zero (congrArg Subtype.val h : (1 : ℚ) = 0)
  · exact fun h => one_ne_zero (congrArg Subtype.val h : (1 : ℚ) = 0)
  · exact Subtype.ext (φ.2 (by decide))

end Crossings

section Theories

open MonoidalCategory

variable {k : Type w} [Field k]

/-- Operations as morphisms of vector spaces: the sphere of two 2-morphisms is the space of
3-morphisms between them. -/
noncomputable def bordisms (O : GrayOperations.{w, v, u, u₀} k False) :
    GrayBordisms.{w, w + 1, v, u, u₀} (ModuleCat.{w} k) where
  Obj := O.Obj
  Hom₁ := O.Hom₁
  Hom₂ := O.Hom₂
  id₁ := O.id₁
  comp₁ := O.comp₁
  id₂ := O.id₂
  comp₂ := O.comp₂
  box₂ := O.box₂
  sphere X Y := ModuleCat.of k (O.Hom₃ X Y)
  idBall X := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (O.id₃ X))
  vcomp := ModuleCat.ofHom (TensorProduct.lift O.comp₃)
  hcomp := ModuleCat.ofHom (TensorProduct.lift O.hcomp₃)
  box := ModuleCat.ofHom (TensorProduct.lift O.box₃)
  crossing X Y := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (O.tensorator X Y))

/-- All operations are what a field theory gives to spheres and balls, so the data are no more
general than what such a construction produces. -/
theorem operations_bordisms (O : GrayOperations.{w, v, u, u₀} k False) :
    (bordisms O).operations (𝟭 (ModuleCat.{w} k)) = O := by
  cases O
  simp only [GrayBordisms.operations, bordisms]
  congr <;> funext <;> exact one_smul k _

end Theories

/-- Data whose laws are not asked need not satisfy them. -/
theorem exists_not_isLinearGrayCategory :
    ∃ O : GrayOperations.{0, 0, 0, 0} ℚ False, ¬ O.IsLinearGrayCategory :=
  ⟨scalarOperations 1 1 1 2, fun h => by
    have := ((isLinearGrayCategory_scalar_iff 1 1 1 2).1 h).2.2.2
    norm_num at this⟩

end DefectTQFT.GrayOperationsSanity
