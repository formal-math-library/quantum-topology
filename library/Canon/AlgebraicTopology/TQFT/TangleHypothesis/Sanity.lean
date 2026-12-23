import Canon.AlgebraicTopology.TQFT.TangleHypothesis
import Canon.AlgebraicTopology.TQFT.Extended.Duals
import Canon.CategoryTheory.Globular.Basic
import Canon.CategoryTheory.Globular.Reflexive
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.ZMod.Basic

universe w v u

namespace CategoryTheory.TangleHypothesisSanity

open Bicategory

section Duals

variable (A : Type) [CommMonoid A]

/-- The Gray monoid on the one-object locally discrete 2-category of a commutative
monoid `A` (1-cells the elements of `A`, only identity 2-cells). -/
def commGrayMonoid : GrayMonoid (LocallyDiscrete (SingleObj A)) where
  tensorObj _ _ := ⟨SingleObj.star A⟩
  tensorUnit := ⟨SingleObj.star A⟩
  tensorObj_assoc _ _ _ := rfl
  tensorObj_unit_left _ := rfl
  tensorObj_unit_right _ := rfl
  leftTensor _ _ _ := 𝟭 _
  rightTensor _ _ _ := 𝟭 _
  leftTensor_id _ _ := rfl
  leftTensor_comp _ _ _ _ _ _ := rfl
  rightTensor_id _ _ := rfl
  rightTensor_comp _ _ _ _ _ _ := rfl
  leftTensor_whiskerLeft := by intros; exact Subsingleton.elim _ _
  leftTensor_whiskerRight := by intros; exact Subsingleton.elim _ _
  rightTensor_whiskerLeft := by intros; exact Subsingleton.elim _ _
  rightTensor_whiskerRight := by intros; exact Subsingleton.elim _ _
  leftTensor_unit _ _ := HEq.rfl
  rightTensor_unit _ _ := HEq.rfl
  leftTensor_tensor _ _ _ _ := HEq.rfl
  rightTensor_tensor _ _ _ _ := HEq.rfl
  leftTensor_rightTensor _ _ _ _ := HEq.rfl
  interchange f g := eqToIso (Discrete.ext (by
    show g.as * f.as = f.as * g.as
    exact mul_comm _ _))
  interchange_naturality_left := by intros; exact Subsingleton.elim _ _
  interchange_naturality_right := by intros; exact Subsingleton.elim _ _
  interchange_comp_left := by intros; exact Subsingleton.elim _ _
  interchange_comp_right := by intros; exact Subsingleton.elim _ _
  leftTensor_interchange := by intros; exact heq_of_eq (Subsingleton.elim _ _)
  rightTensor_interchange := by intros; exact heq_of_eq (Subsingleton.elim _ _)
  interchange_middle := by intros; exact heq_of_eq (Subsingleton.elim _ _)

/-- Duals on the one-object 2-category of `ℤ` (multiplicatively): the object is self-dual
with `i_x = e_x = 1`, `f† = f⁻¹`, and `α̂` the reversed equality. -/
def intDuals : (commGrayMonoid (Multiplicative ℤ)).Duals where
  dual x := x
  duality _ :=
    { coev := 𝟙 _
      ev := 𝟙 _
      zigzagLeft := eqToIso rfl
      zigzagRight := eqToIso rfl }
  dagger f := Discrete.mk (show Multiplicative ℤ from (@id (Multiplicative ℤ) f.as)⁻¹)
  adj f :=
    { unit := eqToHom (Discrete.ext (mul_inv_cancel (@id (Multiplicative ℤ) f.as)).symm)
      counit := eqToHom (Discrete.ext (inv_mul_cancel (@id (Multiplicative ℤ) f.as)))
      left_triangle := Subsingleton.elim _ _
      right_triangle := Subsingleton.elim _ _ }
  hat α := eqToHom (LocallyDiscrete.eq_of_hom α).symm
  hat_comp _ _ := Subsingleton.elim _ _
  hat_hat _ := Subsingleton.elim _ _
  dual_dual _ := rfl
  dual_tensorObj _ _ := rfl
  dagger_dagger f := Discrete.ext (inv_inv (@id (Multiplicative ℤ) f.as))
  dagger_comp f g :=
    Discrete.ext (mul_inv_rev (@id (Multiplicative ℤ) g.as) (@id (Multiplicative ℤ) f.as))
  dagger_ev _ := rfl
  hat_counit _ := Subsingleton.elim _ _

/-- The axioms of a monoidal 2-category with duals are satisfiable by a non-trivial example: the
one-object 2-category of the group `ℤ`, with `f† = f⁻¹`. -/
theorem nonempty_duals_int : Nonempty (commGrayMonoid (Multiplicative ℤ)).Duals :=
  ⟨intDuals⟩

/-- Duals are inverses when there are no non-identity 2-morphisms: for any duals on the
one-object 2-category of a commutative group, `f† = f⁻¹` (forced by the counit `ε_f`). -/
theorem dagger_as_eq_inv {G : Type} [CommGroup G] (D : (commGrayMonoid G).Duals)
    {x y : LocallyDiscrete (SingleObj G)} (f : x ⟶ y) :
    @id G (D.dagger f).as = (@id G f.as)⁻¹ := by
  have h := congrArg Discrete.as (LocallyDiscrete.eq_of_hom (D.adj f).counit)
  simp only [LocallyDiscrete.comp_as, LocallyDiscrete.id_as, SingleObj.comp_as_mul,
    SingleObj.id_as_one] at h
  exact eq_inv_of_mul_eq_one_left h

/-- Non-instance: the one-object 2-category of the monoid `ℕ` has no duals, since the 1-morphism
`1 ∈ ℕ` would need a dual `f†` with `ε_f : f ≫ f† ⟶ 𝟙`, i.e. an additive inverse. -/
theorem isEmpty_duals_nat : IsEmpty (commGrayMonoid (Multiplicative ℕ)).Duals := by
  refine ⟨fun D => ?_⟩
  let x : LocallyDiscrete (SingleObj (Multiplicative ℕ)) := ⟨SingleObj.star _⟩
  have h := congrArg Discrete.as (LocallyDiscrete.eq_of_hom
    (D.adj (Discrete.mk (Multiplicative.ofAdd 1) : x ⟶ x)).counit)
  simp only [LocallyDiscrete.comp_as, LocallyDiscrete.id_as, SingleObj.comp_as_mul,
    SingleObj.id_as_one] at h
  have h2 := congrArg Multiplicative.toAdd h
  simp at h2

/-- The 2-morphism duality preserves identities, `(1_f)^ = 1_f` (from `(αβ)^ = β̂α̂`, `α̂̂ = α`). -/
theorem hat_id {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : GrayMonoid B}
    (D : M.Duals) {x y : B} (f : x ⟶ y) : D.hat (𝟙 f) = 𝟙 f :=
  calc D.hat (𝟙 f) = 𝟙 f ≫ D.hat (𝟙 f) := (Category.id_comp _).symm
    _ = D.hat (D.hat (𝟙 f)) ≫ D.hat (𝟙 f) := by rw [D.hat_hat]
    _ = D.hat (𝟙 f ≫ D.hat (𝟙 f)) := (D.hat_comp _ _).symm
    _ = 𝟙 f := by rw [Category.id_comp, D.hat_hat]

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : GrayMonoid B}

/-- The triangle identity of `i_x† ⊣ i_x` on `i_x†`: `ι_{i_x}` and `ε_{i_x}` cancel on `i_x†`. -/
theorem leftZigzag_saddleUnit_death (D : M.Duals) (x : B) :
    leftZigzag (D.saddleUnit x) (D.death x) = (λ_ _).hom ≫ (ρ_ _).inv :=
  (D.adj _).left_triangle

/-- Test (p.27, Figure 34): the triangle identity `i_x ⇒ i_x i_x† i_x ⇒ i_x` on `i_x`,
`(ι_{i_x} ⊗ 1_{i_x}) ; (1_{i_x} ⊗ ε_{i_x}) = 1_{i_x}` — a saddle followed by a death cancels. -/
theorem rightZigzag_saddleUnit_death (D : M.Duals) (x : B) :
    rightZigzag (D.saddleUnit x) (D.death x) = (ρ_ _).hom ≫ (λ_ _).inv :=
  (D.adj _).right_triangle

/-- The other handle cancellation: a birth followed by the saddle `ε_{e_x}` cancels. -/
theorem rightZigzag_birth_saddleCounit (D : M.Duals) (x : B) :
    rightZigzag (D.birth x) (D.saddleCounit x) = (ρ_ _).hom ≫ (λ_ _).inv :=
  (D.adj _).right_triangle

end Duals

section GradedDuals

/-- The objects of the graded delooping, a type synonym for `G`. -/
def Par (G : Type) (_ : Type) : Type := G

/-- A 1-cell `a ⟶ b` of the graded delooping, an element of `X` with `a = b`. -/
@[ext] structure GHom (G X : Type) (a b : G) where
  /-- The value. -/
  val : X
  /-- The endpoints agree. -/
  eq : a = b

variable {G X : Type} [AddCommMonoid G] [CommMonoid X]

instance : Category (Par G X) where
  Hom a b := GHom G X a b
  id _ := ⟨1, rfl⟩
  comp f g := ⟨f.val * g.val, f.eq.trans g.eq⟩
  id_comp _ := GHom.ext (one_mul _)
  comp_id _ := GHom.ext (mul_one _)
  assoc _ _ _ := GHom.ext (mul_assoc _ _ _)

/-- The graded delooping of `X` over `G`, a locally discrete strict 2-category. -/
abbrev Grd (G X : Type) [AddCommMonoid G] [CommMonoid X] : Type := LocallyDiscrete (Par G X)

/-- The object of `Grd G X` at `g`. -/
abbrev obj (g : G) : Grd G X := ⟨(g : Par G X)⟩

/-- The element of `G` of an object of `Grd G X`. -/
abbrev deg (a : Grd G X) : G := a.as

/-- Objects of `Grd G X` are determined by their element of `G`. -/
theorem obj_ext {a b : Grd G X} (h : deg a = deg b) : a = b := by
  cases a; cases b; exact congrArg LocallyDiscrete.mk h

/-- The value in `X` of a 1-cell of `Grd G X`. -/
def val {a b : Grd G X} (f : a ⟶ b) : X := f.as.val

/-- A 1-cell of `Grd G X` has equal endpoints. -/
theorem src_eq {a b : Grd G X} (f : a ⟶ b) : a = b := obj_ext f.as.eq

/-- The 1-cell with value `x` along an equality of objects. -/
def homOf {a b : Grd G X} (h : a = b) (x : X) : a ⟶ b := ⟨⟨x, congrArg LocallyDiscrete.as h⟩⟩

/-- The endo-1-cell with value `x`. -/
abbrev hom1 {a : Grd G X} (x : X) : a ⟶ a := homOf rfl x

@[simp] theorem val_homOf {a b : Grd G X} (h : a = b) (x : X) : val (homOf h x) = x := rfl

@[simp] theorem val_id (a : Grd G X) : val (𝟙 a) = 1 := rfl

@[simp] theorem val_comp {a b c : Grd G X} (f : a ⟶ b) (g : b ⟶ c) :
    val (f ≫ g) = val f * val g := rfl

/-- 1-cells of `Grd G X` with equal values are equal. -/
theorem hom_ext {a b : Grd G X} {f g : a ⟶ b} (h : val f = val g) : f = g :=
  Discrete.ext (GHom.ext h)

@[simp] theorem val_eqToHom {a b : Grd G X} (p : a = b) : val (eqToHom p) = 1 := by
  subst p; rfl

/-- The 2-isomorphism between 1-cells of equal value. -/
def isoOfVal {a b : Grd G X} {f g : a ⟶ b} (h : val f = val g) : f ≅ g := eqToIso (hom_ext h)

/-- 2-cells of `Grd G X` whose source 1-cells have equal sources and equal values are
`HEq` (2-cells are unique). -/
theorem heq₂ {a b c d : Grd G X} {f g : a ⟶ b} {f' g' : c ⟶ d} (η : f ⟶ g) (θ : f' ⟶ g')
    (hac : a = c) (hf : val f = val f') : HEq η θ := by
  subst hac
  obtain rfl : b = d := (src_eq f).symm.trans (src_eq f')
  obtain rfl := hom_ext hf
  obtain rfl := LocallyDiscrete.eq_of_hom η
  obtain rfl := LocallyDiscrete.eq_of_hom θ
  exact heq_of_eq (Subsingleton.elim _ _)

/-- The functor on hom-categories induced by a map `t` of degrees, keeping values. -/
def tensorFun (t : G → G) {x y : Grd G X} :
    (x ⟶ y) ⥤ ((obj (t (deg x)) : Grd G X) ⟶ obj (t (deg y))) where
  obj f := homOf (congrArg (fun z : Grd G X => (obj (t (deg z)) : Grd G X)) (src_eq f)) (val f)
  map {f g} α :=
    eqToHom (hom_ext (show val f = val g from congrArg val (LocallyDiscrete.eq_of_hom α)))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

@[simp] theorem val_tensorFun_obj (t : G → G) {x y : Grd G X} (f : x ⟶ y) :
    val ((tensorFun t).obj f) = val f := rfl

/-- Functors into hom-categories of `Grd G X` with equal endpoints and equal values
are `HEq`. -/
theorem heq_fun {x y x' y' x'' y'' : Grd G X} (hx : x' = x'') (hy : y' = y'')
    (F : (x ⟶ y) ⥤ (x' ⟶ y')) (F' : (x ⟶ y) ⥤ (x'' ⟶ y''))
    (h : ∀ f, val (F.obj f) = val (F'.obj f)) : HEq F F' := by
  subst hx hy
  exact heq_of_eq (Functor.ext (fun f => hom_ext (h f)) (fun _ _ _ => Subsingleton.elim _ _))

/-- The Gray monoid on `Grd G X`: `a ⊗ b = a + b` on objects, values kept along 1-cells,
unit `0`; the interchanger is the commutativity of `X` (all 2-cells are identities). -/
def grdGray : GrayMonoid (Grd G X) where
  tensorObj a b := obj (deg a + deg b)
  tensorUnit := obj 0
  tensorObj_assoc _ _ _ := obj_ext (add_assoc _ _ _)
  tensorObj_unit_left _ := obj_ext (zero_add _)
  tensorObj_unit_right _ := obj_ext (add_zero _)
  leftTensor a := tensorFun (deg a + ·)
  rightTensor b := tensorFun (· + deg b)
  leftTensor_id _ _ := hom_ext rfl
  leftTensor_comp _ _ _ _ _ _ := hom_ext rfl
  rightTensor_id _ _ := hom_ext rfl
  rightTensor_comp _ _ _ _ _ _ := hom_ext rfl
  leftTensor_whiskerLeft := by intros; exact Subsingleton.elim _ _
  leftTensor_whiskerRight := by intros; exact Subsingleton.elim _ _
  rightTensor_whiskerLeft := by intros; exact Subsingleton.elim _ _
  rightTensor_whiskerRight := by intros; exact Subsingleton.elim _ _
  leftTensor_unit _ _ :=
    heq_fun (obj_ext (zero_add _)) (obj_ext (zero_add _)) _ _ (fun _ => rfl)
  rightTensor_unit _ _ :=
    heq_fun (obj_ext (add_zero _)) (obj_ext (add_zero _)) _ _ (fun _ => rfl)
  leftTensor_tensor _ _ _ _ := heq_fun (obj_ext (add_assoc _ _ _).symm)
    (obj_ext (add_assoc _ _ _).symm) _ _ (fun _ => rfl)
  rightTensor_tensor _ _ _ _ := heq_fun (obj_ext (add_assoc _ _ _))
    (obj_ext (add_assoc _ _ _)) _ _ (fun _ => rfl)
  leftTensor_rightTensor _ _ _ _ := heq_fun (obj_ext (add_assoc _ _ _).symm)
    (obj_ext (add_assoc _ _ _).symm) _ _ (fun _ => rfl)
  interchange _ _ := isoOfVal (mul_comm _ _)
  interchange_naturality_left := by intros; exact Subsingleton.elim _ _
  interchange_naturality_right := by intros; exact Subsingleton.elim _ _
  interchange_comp_left := by intros; exact Subsingleton.elim _ _
  interchange_comp_right := by intros; exact Subsingleton.elim _ _
  leftTensor_interchange _ _ _ _ _ _ _ := heq₂ _ _ (obj_ext (add_assoc _ _ _).symm) rfl
  rightTensor_interchange _ _ _ _ _ _ _ := heq₂ _ _ (obj_ext (add_assoc _ _ _)) rfl
  interchange_middle _ _ _ _ _ _ _ := heq₂ _ _ (obj_ext (add_assoc _ _ _)) rfl

@[simp] theorem val_leftTensor (a : Grd G X) {x y : Grd G X} (f : x ⟶ y) :
    val ((grdGray.leftTensor a).obj f) = val f := rfl

@[simp] theorem val_rightTensor (b : Grd G X) {x y : Grd G X} (f : x ⟶ y) :
    val ((grdGray.rightTensor b).obj f) = val f := rfl

/-- The Gray monoid `Grd G X` is not thin at the 1-level when `X` is non-trivial: two
endo-1-cells of the unit object with distinct values are distinct. -/
theorem hom1_ne_of_ne {x y : X} (h : x ≠ y) :
    (hom1 (a := (grdGray : GrayMonoid (Grd G X)).tensorUnit) x) ≠ hom1 y :=
  fun e => h (congrArg val e)

end GradedDuals

section GradedDualsGroup

variable {G X : Type} [AddCommGroup G] [CommGroup X]

/-- Model: duals on the graded delooping of a commutative group `X` over an abelian group `G`:
`a* = -a` with `i_a = e_a = 1`, `f† = f⁻¹` (unit and counit the equalities `f⁻¹ f = 1 = f f⁻¹`),
`α̂` the reversed equality (all 2-cells are identities). -/
def grdDuals : (grdGray : GrayMonoid (Grd G X)).Duals where
  dual a := obj (-deg a)
  duality a :=
    { coev := homOf (obj_ext (add_neg_cancel (deg a)).symm) 1
      ev := homOf (obj_ext (neg_add_cancel (deg a))) 1
      zigzagLeft := isoOfVal (by simp)
      zigzagRight := isoOfVal (by simp) }
  dagger f := homOf (src_eq f).symm (val f)⁻¹
  adj f :=
    { unit := eqToHom (hom_ext (by simp))
      counit := eqToHom (hom_ext (by simp))
      left_triangle := Subsingleton.elim _ _
      right_triangle := Subsingleton.elim _ _ }
  hat α := eqToHom (LocallyDiscrete.eq_of_hom α).symm
  hat_comp _ _ := Subsingleton.elim _ _
  hat_hat _ := Subsingleton.elim _ _
  dual_dual _ := obj_ext (neg_neg _)
  dual_tensorObj _ _ := obj_ext (neg_add_rev _ _)
  dagger_dagger _ := hom_ext (inv_inv _)
  dagger_comp _ _ := hom_ext (mul_inv_rev _ _)
  dagger_ev _ := hom_ext (by simp)
  hat_counit _ := Subsingleton.elim _ _

/-- Model: a monoidal 2-category with duals on the graded delooping `Grd (ℤ/2) ℤ`: two objects
`0` (the unit) and `1` with `1 ⊗ 1 = 0`, so the non-unit object `1` is invertible and self-dual
(`1* = -1 = 1`); `Hom(a, a) = ℤ` (multiplicatively) with `f† = f⁻¹`; identity 2-cells only. This
is the smallest instance with two objects and non-identity 1-cells of the rules of Baez–Dolan §7
(`x** = x`, `(x ⊗ y)* = y* ⊗ x*`, `f†† = f`, `(fg)† = g† f†`, `e_x† = i_{x*}`, `ε̂_f = ι_{f†}`). -/
def zTwoDuals : (grdGray : GrayMonoid (Grd (ZMod 2) (Multiplicative ℤ))).Duals := grdDuals

/-- Test (rank 2): the carrier of `zTwoDuals` has two distinct objects, `1 ≠ 0 = 𝟙`. -/
theorem zTwoDuals_two_objects :
    (obj 1 : Grd (ZMod 2) (Multiplicative ℤ)) ≠
      (grdGray : GrayMonoid (Grd (ZMod 2) (Multiplicative ℤ))).tensorUnit :=
  fun h => absurd (congrArg deg h) (by decide)

/-- The non-unit object `1` of `zTwoDuals` is its own dual (`x* = x⁻¹` for an invertible
object), and it is not the unit. -/
theorem zTwoDuals_dual_one : zTwoDuals.dual (obj 1) = obj 1 :=
  obj_ext (by decide)

/-- `f† = f⁻¹` — the dagger of the 1-cell `1 ∈ ℤ` on the object `1` is `-1 ∈ ℤ`. -/
theorem zTwoDuals_dagger_one :
    zTwoDuals.dagger (hom1 (a := obj 1) (Multiplicative.ofAdd 1)) =
      hom1 (Multiplicative.ofAdd (-1 : ℤ)) :=
  hom_ext (ofAdd_neg (1 : ℤ)).symm

/-- The dagger of `zTwoDuals` is not the identity on 1-cells. -/
theorem zTwoDuals_dagger_ne :
    zTwoDuals.dagger (hom1 (a := obj 1) (Multiplicative.ofAdd 1)) ≠
      hom1 (Multiplicative.ofAdd 1) :=
  fun h => absurd (congrArg val h) (by decide)

end GradedDualsGroup

section Truncation

variable (G : ReflexiveGlobularSet.{0})

/-- The source (`side = false`) or target (`side = true`) of a `(j+1)`-cell. -/
def bdry (side : Bool) {j : ℕ} (a : G.cell (j + 1)) : G.cell j :=
  if side then G.tgt a else G.src a

/-- The iterated source or target map from `k`-cells to `j`-cells, `j ≤ k`. -/
def iterBdry (side : Bool) {j : ℕ} : ∀ {k : ℕ}, j ≤ k → G.cell k → G.cell j :=
  Nat.leRec (motive := fun k _ => G.cell k → G.cell j) id
    (fun _ _ f a => f (bdry G side a))

/-- The empty iterated boundary is the identity. -/
theorem iterBdry_self (side : Bool) (j : ℕ) : iterBdry G side (le_refl j) = id := by
  simp [iterBdry]

/-- Unfolding one step of an iterated boundary. -/
theorem iterBdry_succ (side : Bool) {j m : ℕ} (h : j ≤ m) (h' : j ≤ m + 1)
    (a : G.cell (m + 1)) : iterBdry G side h' a = iterBdry G side h (bdry G side a) := by
  simp only [iterBdry, Nat.leRec_succ _ _ h]

/-- By the globular identities, a composite of two boundary maps depends only on the last. -/
theorem bdry_bdry (side side' : Bool) {j : ℕ} (a : G.cell (j + 2)) :
    bdry G side (bdry G side' a) = bdry G side (bdry G side a) := by
  cases side <;> cases side' <;> simp [bdry, G.src_src, G.tgt_tgt]

/-- A non-empty iterated boundary does not see the side of its first step. -/
theorem iterBdry_bdry (side side' : Bool) {j l : ℕ} (hjl : j < l) (a : G.cell (l + 1)) :
    iterBdry G side hjl.le (bdry G side' a) = iterBdry G side hjl.le (bdry G side a) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [iterBdry_succ G side (Nat.lt_succ_iff.mp hjl), iterBdry_succ G side (Nat.lt_succ_iff.mp hjl),
    bdry_bdry]

/-- Composing iterated boundaries keeps the side of the last one. -/
theorem iterBdry_iterBdry (side side' : Bool) {j k l : ℕ} (hjk : j < k) (hkl : k ≤ l)
    (a : G.cell l) :
    iterBdry G side hjk.le (iterBdry G side' hkl a) = iterBdry G side (hjk.le.trans hkl) a := by
  induction l, hkl using Nat.le_induction with
  | base => rw [iterBdry_self]; rfl
  | succ l hkl ih =>
    rw [iterBdry_succ G side' hkl, ih, iterBdry_bdry G side side' (hjk.trans_le hkl),
      ← iterBdry_succ]

/-- The action of a morphism of the globe category on cells. -/
def truncMap {n : ℕ} :
    {a b : GlobeCategory n} → GlobeCategory.Hom a b → G.cell b.dim → G.cell a.dim
  | _, _, .id _ => id
  | _, _, .face h side => iterBdry G side h.le

/-- `truncMap` is functorial. -/
theorem truncMap_comp {n : ℕ} {a b c : GlobeCategory n} (u : GlobeCategory.Hom a b)
    (v : GlobeCategory.Hom b c) (x : G.cell c.dim) :
    truncMap G (u.comp v) x = truncMap G u (truncMap G v x) := by
  cases u with
  | id => rfl
  | face h side =>
    cases v with
    | id => rfl
    | face h' side' => exact (iterBdry_iterBdry G side side' h h'.le x).symm

/-- The truncation of a reflexive globular set to an `n`-dimensional globular set of the
library (identities forgotten). -/
def truncation (n : ℕ) : GlobularSet n where
  obj k := G.cell k.unop.dim
  map f := TypeCat.ofHom (truncMap G f.unop)
  map_id _ := by ext; rfl
  map_comp f g := by ext x; exact truncMap_comp G g.unop f.unop x

/-- Agreement with the library's `GlobularSet n`: truncating a reflexive globular set below
dimension `n` gives a globular set whose `k`-cells are its `k`-cells and whose source and target
generators `s, t : k → k + 1` of `G_n` act as its source and target maps. -/
theorem truncation_obj_map_src_tgt (n k : ℕ) (hk : k < n) :
    (truncation G n).obj (Opposite.op ⟨k, hk.le⟩) = G.cell k ∧
      (∀ a : G.cell (k + 1), (truncation G n).map (GlobeCategory.src k hk).op a = G.src a) ∧
      ∀ a : G.cell (k + 1), (truncation G n).map (GlobeCategory.tgt k hk).op a = G.tgt a := by
  refine ⟨rfl, fun a => ?_, fun a => ?_⟩ <;>
  · change iterBdry G _ (Nat.le_succ k) a = _
    rw [iterBdry_succ G _ le_rfl, iterBdry_self]
    rfl

end Truncation

section LabelledDuals

/-- The objects of the labelled graded delooping, the elements of `G`. -/
@[ext] structure Obj₂ (G X A : Type) where
  /-- The degree. -/
  deg : G

/-- A 1-cell `a ⟶ b` of the labelled graded delooping, an element of `X` with `a = b`. -/
@[ext] structure Cell₁ (G X A : Type) (a b : G) where
  /-- The value. -/
  val : X
  /-- The endpoints agree. -/
  eq : a = b

/-- A 2-cell `f ⟶ g` of the labelled graded delooping, an element of `A` with `f = g`. -/
@[ext] structure Cell₂ {G X A : Type} {a b : G} (f g : Cell₁ G X A a b) where
  /-- The label. -/
  lab : A
  /-- Source and target agree. -/
  eq : f = g

variable {G X A : Type} [AddCommMonoid G] [CommMonoid X] [AddCommGroup A]

instance {a b : G} : Category (Cell₁ G X A a b) where
  Hom f g := Cell₂ f g
  id _ := ⟨0, rfl⟩
  comp η θ := ⟨η.lab + θ.lab, η.eq.trans θ.eq⟩
  id_comp _ := Cell₂.ext (zero_add _)
  comp_id _ := Cell₂.ext (add_zero _)
  assoc _ _ _ := Cell₂.ext (add_assoc _ _ _)

@[simp] theorem cell₂_lab_id {a b : G} (f : Cell₁ G X A a b) : Cell₂.lab (𝟙 f) = 0 := rfl

@[simp] theorem cell₂_lab_comp {a b : G} {f g h : Cell₁ G X A a b} (η : f ⟶ g) (θ : g ⟶ h) :
    Cell₂.lab (η ≫ θ) = Cell₂.lab η + Cell₂.lab θ := rfl

@[simp] theorem cell₂_lab_eqToHom {a b : G} {f g : Cell₁ G X A a b} (p : f = g) :
    Cell₂.lab (eqToHom p) = 0 := by
  subst p; rfl

/-- Composition of 1-cells of the labelled graded delooping. -/
def comp₁ {a b c : G} (f : Cell₁ G X A a b) (g : Cell₁ G X A b c) : Cell₁ G X A a c :=
  Cell₁.mk (f.val * g.val) (f.eq.trans g.eq)

/-- Left whiskering, keeping the label. -/
def whiskerLeft₁ {a b c : G} (f : Cell₁ G X A a b) {g h : Cell₁ G X A b c} (η : g ⟶ h) :
    comp₁ f g ⟶ comp₁ f h :=
  Cell₂.mk (Cell₂.lab η)
    (Cell₁.ext (congrArg (fun k : Cell₁ G X A b c => f.val * k.val) (Cell₂.eq η)))

/-- Right whiskering, keeping the label. -/
def whiskerRight₁ {a b c : G} {f g : Cell₁ G X A a b} (η : f ⟶ g) (h : Cell₁ G X A b c) :
    comp₁ f h ⟶ comp₁ g h :=
  Cell₂.mk (Cell₂.lab η)
    (Cell₁.ext (congrArg (fun k : Cell₁ G X A a b => k.val * h.val) (Cell₂.eq η)))

@[simp] theorem cell₂_lab_whiskerLeft₁ {a b c : G} (f : Cell₁ G X A a b)
    {g h : Cell₁ G X A b c} (η : g ⟶ h) : Cell₂.lab (whiskerLeft₁ f η) = Cell₂.lab η := rfl

@[simp] theorem cell₂_lab_whiskerRight₁ {a b c : G} {f g : Cell₁ G X A a b} (η : f ⟶ g)
    (h : Cell₁ G X A b c) : Cell₂.lab (whiskerRight₁ η h) = Cell₂.lab η := rfl

instance : Bicategory (Obj₂ G X A) where
  Hom a b := Cell₁ G X A a.deg b.deg
  id _ := Cell₁.mk 1 rfl
  comp f g := comp₁ f g
  whiskerLeft f _ _ η := whiskerLeft₁ f η
  whiskerRight η h := whiskerRight₁ η h
  associator f g h := eqToIso (Cell₁.ext (mul_assoc f.val g.val h.val))
  leftUnitor f := eqToIso (Cell₁.ext (one_mul f.val))
  rightUnitor f := eqToIso (Cell₁.ext (mul_one f.val))
  whiskerLeft_id := by intros; exact Cell₂.ext (by simp)
  whiskerLeft_comp := by intros; exact Cell₂.ext (by simp)
  id_whiskerLeft := by intros; exact Cell₂.ext (by simp)
  comp_whiskerLeft := by intros; exact Cell₂.ext (by simp)
  id_whiskerRight := by intros; exact Cell₂.ext (by simp)
  comp_whiskerRight := by intros; exact Cell₂.ext (by simp)
  whiskerRight_id := by intros; exact Cell₂.ext (by simp)
  whiskerRight_comp := by intros; exact Cell₂.ext (by simp)
  whisker_assoc := by intros; exact Cell₂.ext (by simp)
  whisker_exchange := by intros; exact Cell₂.ext (by simp [add_comm])
  pentagon := by intros; exact Cell₂.ext (by simp)
  triangle := by intros; exact Cell₂.ext (by simp)

instance : Bicategory.Strict (Obj₂ G X A) where
  id_comp f := Cell₁.ext (one_mul f.val)
  comp_id f := Cell₁.ext (mul_one f.val)
  assoc f g h := Cell₁.ext (mul_assoc f.val g.val h.val)
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The value in `X` of a 1-cell of `Obj₂ G X A`. -/
def val₂ {a b : Obj₂ G X A} (f : a ⟶ b) : X := Cell₁.val f

/-- The label in `A` of a 2-cell of `Obj₂ G X A`. -/
def lab₂ {a b : Obj₂ G X A} {f g : a ⟶ b} (η : f ⟶ g) : A := Cell₂.lab η

/-- A 1-cell of `Obj₂ G X A` has equal endpoints. -/
theorem src_eq₂ {a b : Obj₂ G X A} (f : a ⟶ b) : a = b := Obj₂.ext (Cell₁.eq f)

/-- 1-cells of `Obj₂ G X A` with equal values are equal. -/
theorem hom₂_ext {a b : Obj₂ G X A} {f g : a ⟶ b} (h : val₂ f = val₂ g) : f = g := Cell₁.ext h

/-- Parallel 2-cells of `Obj₂ G X A` with equal labels are equal. -/
theorem cell₂_ext {a b : Obj₂ G X A} {f g : a ⟶ b} {η θ : f ⟶ g} (h : lab₂ η = lab₂ θ) :
    η = θ := Cell₂.ext h

/-- A 2-cell of `Obj₂ G X A` lies between equal 1-cells. -/
theorem cell₂_eq {a b : Obj₂ G X A} {f g : a ⟶ b} (η : f ⟶ g) : f = g := Cell₂.eq η

/-- The 1-cell with value `x` along an equality of objects. -/
def homOf₂ {a b : Obj₂ G X A} (h : a = b) (x : X) : a ⟶ b := Cell₁.mk x (congrArg Obj₂.deg h)

/-- The 2-cell with label `x` along an equality of 1-cells. -/
def cellOf₂ {a b : Obj₂ G X A} {f g : a ⟶ b} (h : f = g) (x : A) : f ⟶ g := Cell₂.mk x h

@[simp] theorem val₂_homOf₂ {a b : Obj₂ G X A} (h : a = b) (x : X) : val₂ (homOf₂ h x) = x := rfl

@[simp] theorem lab₂_cellOf₂ {a b : Obj₂ G X A} {f g : a ⟶ b} (h : f = g) (x : A) :
    lab₂ (cellOf₂ h x) = x := rfl

@[simp] theorem val₂_id (a : Obj₂ G X A) : val₂ (𝟙 a) = 1 := rfl

@[simp] theorem val₂_comp {a b c : Obj₂ G X A} (f : a ⟶ b) (g : b ⟶ c) :
    val₂ (f ≫ g) = val₂ f * val₂ g := rfl

@[simp] theorem val₂_eqToHom {a b : Obj₂ G X A} (p : a = b) : val₂ (eqToHom p) = 1 := by
  subst p; rfl

@[simp] theorem lab₂_id {a b : Obj₂ G X A} (f : a ⟶ b) : lab₂ (𝟙 f) = 0 := rfl

@[simp] theorem lab₂_comp {a b : Obj₂ G X A} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    lab₂ (η ≫ θ) = lab₂ η + lab₂ θ := rfl

@[simp] theorem lab₂_eqToHom {a b : Obj₂ G X A} {f g : a ⟶ b} (p : f = g) :
    lab₂ (eqToHom p) = 0 := cell₂_lab_eqToHom p

@[simp] theorem lab₂_whiskerLeft {a b c : Obj₂ G X A} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    lab₂ (f ◁ η) = lab₂ η := rfl

@[simp] theorem lab₂_whiskerRight {a b c : Obj₂ G X A} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    lab₂ (η ▷ h) = lab₂ η := rfl

@[simp] theorem lab₂_associator_hom {a b c d : Obj₂ G X A} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) : lab₂ (α_ f g h).hom = 0 := lab₂_eqToHom (Bicategory.Strict.assoc f g h)

@[simp] theorem lab₂_associator_inv {a b c d : Obj₂ G X A} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) : lab₂ (α_ f g h).inv = 0 := lab₂_eqToHom (Bicategory.Strict.assoc f g h).symm

@[simp] theorem lab₂_leftUnitor_hom {a b : Obj₂ G X A} (f : a ⟶ b) : lab₂ (λ_ f).hom = 0 :=
  lab₂_eqToHom (Bicategory.Strict.id_comp f)

@[simp] theorem lab₂_leftUnitor_inv {a b : Obj₂ G X A} (f : a ⟶ b) : lab₂ (λ_ f).inv = 0 :=
  lab₂_eqToHom (Bicategory.Strict.id_comp f).symm

@[simp] theorem lab₂_rightUnitor_hom {a b : Obj₂ G X A} (f : a ⟶ b) : lab₂ (ρ_ f).hom = 0 :=
  lab₂_eqToHom (Bicategory.Strict.comp_id f)

@[simp] theorem lab₂_rightUnitor_inv {a b : Obj₂ G X A} (f : a ⟶ b) : lab₂ (ρ_ f).inv = 0 :=
  lab₂_eqToHom (Bicategory.Strict.comp_id f).symm

/-- The label of a left zigzag is the sum of the labels of unit and counit. -/
theorem lab₂_leftZigzag {a b : Obj₂ G X A} {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g)
    (ε : g ≫ f ⟶ 𝟙 b) : lab₂ (leftZigzag η ε) = lab₂ η + lab₂ ε := by
  simp [bicategoricalComp]

/-- The label of a right zigzag is the sum of the labels of unit and counit. -/
theorem lab₂_rightZigzag {a b : Obj₂ G X A} {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g)
    (ε : g ≫ f ⟶ 𝟙 b) : lab₂ (rightZigzag η ε) = lab₂ η + lab₂ ε := by
  simp [bicategoricalComp]

/-- The unitor composite `λ ≫ ρ⁻¹` has label `0`. -/
theorem lab₂_leftUnitor_rightUnitor {a b : Obj₂ G X A} (f : a ⟶ b) :
    lab₂ ((λ_ f).hom ≫ (ρ_ f).inv) = 0 := by
  simp

/-- The unitor composite `ρ ≫ λ⁻¹` has label `0`. -/
theorem lab₂_rightUnitor_leftUnitor {a b : Obj₂ G X A} (f : a ⟶ b) :
    lab₂ ((ρ_ f).hom ≫ (λ_ f).inv) = 0 := by
  simp

/-- The functor on hom-categories induced by a map `t` of degrees, keeping values and
labels. -/
def tensorFun₂ (t : G → G) {x y : Obj₂ G X A} :
    (x ⟶ y) ⥤ ((⟨t x.deg⟩ : Obj₂ G X A) ⟶ ⟨t y.deg⟩) where
  obj f := Cell₁.mk (Cell₁.val f) (congrArg t (Cell₁.eq f))
  map η :=
    have h := congrArg val₂ (cell₂_eq η)
    Cell₂.mk (lab₂ η) (Cell₁.ext h)
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem val₂_tensorFun₂_obj (t : G → G) {x y : Obj₂ G X A} (f : x ⟶ y) :
    val₂ ((tensorFun₂ t).obj f) = val₂ f := rfl

@[simp] theorem lab₂_tensorFun₂_map (t : G → G) {x y : Obj₂ G X A} {f g : x ⟶ y}
    (η : f ⟶ g) : lab₂ ((tensorFun₂ t).map η) = lab₂ η := rfl

/-- Functors into hom-categories of `Obj₂ G X A` with equal endpoints, equal values and
equal labels are `HEq`. -/
theorem heq_fun₂ {x y x' y' x'' y'' : Obj₂ G X A} (hx : x' = x'') (hy : y' = y'')
    (F : (x ⟶ y) ⥤ (x' ⟶ y')) (F' : (x ⟶ y) ⥤ (x'' ⟶ y''))
    (hobj : ∀ f, val₂ (F.obj f) = val₂ (F'.obj f))
    (hmap : ∀ {f g : x ⟶ y} (η : f ⟶ g), lab₂ (F.map η) = lab₂ (F'.map η)) : HEq F F' := by
  subst hx hy
  exact heq_of_eq (Functor.ext (fun f => hom₂_ext (hobj f))
    (fun _ _ η => cell₂_ext (by simp [hmap η])))

/-- 2-cells of `Obj₂ G X A` with equal sources, equal values of their 1-cells and equal
labels are `HEq`. -/
theorem heq_cell₂ {a b c d : Obj₂ G X A} {f g : a ⟶ b} {f' g' : c ⟶ d} (η : f ⟶ g)
    (θ : f' ⟶ g') (hac : a = c) (hf : val₂ f = val₂ f') (hg : val₂ g = val₂ g')
    (h : lab₂ η = lab₂ θ) : HEq η θ := by
  subst hac
  obtain rfl : b = d := (src_eq₂ f).symm.trans (src_eq₂ f')
  obtain rfl := hom₂_ext hf
  obtain rfl := hom₂_ext hg
  exact heq_of_eq (cell₂_ext h)

/-- The Gray monoid on `Obj₂ G X A`: `a ⊗ b = a + b`, values and labels kept along
cells, unit `0`; the interchanger is the commutativity of `X`, with label `0`. -/
def grd₂Gray : GrayMonoid (Obj₂ G X A) where
  tensorObj a b := ⟨a.deg + b.deg⟩
  tensorUnit := ⟨0⟩
  tensorObj_assoc _ _ _ := Obj₂.ext (add_assoc _ _ _)
  tensorObj_unit_left _ := Obj₂.ext (zero_add _)
  tensorObj_unit_right _ := Obj₂.ext (add_zero _)
  leftTensor a := tensorFun₂ (a.deg + ·)
  rightTensor b := tensorFun₂ (· + b.deg)
  leftTensor_id _ _ := hom₂_ext rfl
  leftTensor_comp _ _ _ _ _ _ := hom₂_ext rfl
  rightTensor_id _ _ := hom₂_ext rfl
  rightTensor_comp _ _ _ _ _ _ := hom₂_ext rfl
  leftTensor_whiskerLeft := by intros; exact cell₂_ext (by simp)
  leftTensor_whiskerRight := by intros; exact cell₂_ext (by simp)
  rightTensor_whiskerLeft := by intros; exact cell₂_ext (by simp)
  rightTensor_whiskerRight := by intros; exact cell₂_ext (by simp)
  leftTensor_unit _ _ := heq_fun₂ (Obj₂.ext (zero_add _)) (Obj₂.ext (zero_add _)) _ _
    (fun _ => rfl) (fun _ => rfl)
  rightTensor_unit _ _ := heq_fun₂ (Obj₂.ext (add_zero _)) (Obj₂.ext (add_zero _)) _ _
    (fun _ => rfl) (fun _ => rfl)
  leftTensor_tensor _ _ _ _ := heq_fun₂ (Obj₂.ext (add_assoc _ _ _).symm)
    (Obj₂.ext (add_assoc _ _ _).symm) _ _ (fun _ => rfl) (fun _ => rfl)
  rightTensor_tensor _ _ _ _ := heq_fun₂ (Obj₂.ext (add_assoc _ _ _))
    (Obj₂.ext (add_assoc _ _ _)) _ _ (fun _ => rfl) (fun _ => rfl)
  leftTensor_rightTensor _ _ _ _ := heq_fun₂ (Obj₂.ext (add_assoc _ _ _).symm)
    (Obj₂.ext (add_assoc _ _ _).symm) _ _ (fun _ => rfl) (fun _ => rfl)
  interchange _ _ := eqToIso (hom₂_ext (mul_comm _ _))
  interchange_naturality_left := by intros; exact cell₂_ext (by simp)
  interchange_naturality_right := by intros; exact cell₂_ext (by simp)
  interchange_comp_left := by intros; exact cell₂_ext (by simp)
  interchange_comp_right := by intros; exact cell₂_ext (by simp)
  leftTensor_interchange _ _ _ _ _ _ _ :=
    heq_cell₂ _ _ (Obj₂.ext (add_assoc _ _ _).symm) rfl rfl (by simp)
  rightTensor_interchange _ _ _ _ _ _ _ :=
    heq_cell₂ _ _ (Obj₂.ext (add_assoc _ _ _)) rfl rfl (by simp)
  interchange_middle _ _ _ _ _ _ _ :=
    heq_cell₂ _ _ (Obj₂.ext (add_assoc _ _ _)) rfl rfl (by simp)

@[simp] theorem val₂_grd₂Gray_leftTensor (a : Obj₂ G X A) {x y : Obj₂ G X A} (f : x ⟶ y) :
    val₂ ((grd₂Gray.leftTensor a).obj f) = val₂ f := rfl

@[simp] theorem val₂_grd₂Gray_rightTensor (b : Obj₂ G X A) {x y : Obj₂ G X A} (f : x ⟶ y) :
    val₂ ((grd₂Gray.rightTensor b).obj f) = val₂ f := rfl

end LabelledDuals

section LabelledDualsGroup

variable {G X A : Type} [AddCommGroup G] [CommGroup X] [AddCommGroup A]

/-- Model: duals on the labelled graded delooping `Obj₂ G X A` with unit label `u`: `a* = -a`
with `i_a = e_a = 1`, `f† = f⁻¹`, unit `ι_f` of label `u` and counit `ε_f` of label `-u` (the
triangle identities read `u + (-u) = 0`), and `α̂ = -α` on labels. -/
def grd₂Duals (u : A) : (grd₂Gray : GrayMonoid (Obj₂ G X A)).Duals where
  dual a := ⟨-a.deg⟩
  duality a :=
    { coev := homOf₂ (Obj₂.ext (add_neg_cancel a.deg).symm) 1
      ev := homOf₂ (Obj₂.ext (neg_add_cancel a.deg)) 1
      zigzagLeft := eqToIso (hom₂_ext (by simp))
      zigzagRight := eqToIso (hom₂_ext (by simp)) }
  dagger f := homOf₂ (src_eq₂ f).symm (val₂ f)⁻¹
  adj f :=
    { unit := cellOf₂ (hom₂_ext (by simp)) u
      counit := cellOf₂ (hom₂_ext (by simp)) (-u)
      left_triangle := cell₂_ext ((lab₂_leftZigzag _ _).trans
        ((add_neg_cancel u).trans (lab₂_leftUnitor_rightUnitor _).symm))
      right_triangle := cell₂_ext ((lab₂_rightZigzag _ _).trans
        ((add_neg_cancel u).trans (lab₂_rightUnitor_leftUnitor _).symm)) }
  hat α := cellOf₂ (Cell₂.eq α).symm (-lab₂ α)
  hat_comp _ _ := cell₂_ext (by simp [add_comm])
  hat_hat _ := cell₂_ext (by simp)
  dual_dual _ := Obj₂.ext (neg_neg _)
  dual_tensorObj _ _ := Obj₂.ext (neg_add_rev _ _)
  dagger_dagger _ := hom₂_ext (inv_inv _)
  dagger_comp _ _ := hom₂_ext (mul_inv_rev _ _)
  dagger_ev _ := hom₂_ext (by simp)
  hat_counit _ := cell₂_ext
    ((neg_neg u).trans ((congrArg (u + ·) (lab₂_eqToHom _)).trans (add_zero u)).symm)

/-- Model (non-thin): a monoidal 2-category with duals on `Obj₂ (ℤ/2) ℤ ℤ`: two objects `0` (the
unit) and `1` with `1 ⊗ 1 = 0`, `Hom(a, a) = ℤ` (multiplicatively) with `f† = f⁻¹ ≠ f`, and
between equal 1-cells a `ℤ` of 2-cells; the unit `ι_f` and counit `ε_f` of every `f† ⊣ f` carry
the labels `1` and `-1`, so the birth, death and saddle 2-morphisms are not identities, and
`α̂ = -α` is not the identity on 2-cells.
Catalogue: qt-def-monoidal-2-category-with-duals-n-2-k-1-case. -/
def zTwoLabelDuals :
    (grd₂Gray : GrayMonoid (Obj₂ (ZMod 2) (Multiplicative ℤ) ℤ)).Duals :=
  grd₂Duals 1

/-- Test (non-thin): the birth `ι_{e_x}` of `zTwoLabelDuals` at the object `1` is the 2-cell of
label `1`, not an identity 2-cell (identities and `eqToHom`s have label `0`). -/
theorem lab₂_zTwoLabelDuals_birth :
    lab₂ (zTwoLabelDuals.birth (⟨1⟩ : Obj₂ (ZMod 2) (Multiplicative ℤ) ℤ)) = 1 := rfl

/-- The death `ε_{i_x}` of `zTwoLabelDuals` at the object `1` has label `-1`. -/
theorem lab₂_zTwoLabelDuals_death :
    lab₂ (zTwoLabelDuals.death (⟨1⟩ : Obj₂ (ZMod 2) (Multiplicative ℤ) ℤ)) = -1 := rfl

/-- The 2-morphism dual of the birth of `zTwoLabelDuals` is the 2-cell of label `-1`, so
`α̂ ≠ α` on non-identity 2-cells. -/
theorem lab₂_zTwoLabelDuals_hat_birth :
    lab₂ (zTwoLabelDuals.hat
      (zTwoLabelDuals.birth (⟨1⟩ : Obj₂ (ZMod 2) (Multiplicative ℤ) ℤ))) = -1 := rfl

end LabelledDualsGroup

section Involutory

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {π : Pentagonator S}
  {hπ : π.Associahedron} {U : TensorUnit S} {ν : TwoUnitors U}

/-- Agreement (weakly involutory = sylleptic): a braided monoidal bicategory with braiding `B`
extends to a `SyllepticMonoidalBicategory` exactly when there are 2-isomorphisms
`I_{x,y} : B_{x,y} ≅ B_{y,x}⁻¹` (the adjoint inverse `b•_{y,x}`), natural in `x, y` and
compatible with the hexagonators (SM6.i), (SM6.ii).
Catalogue: qt-def-weakly-and-strongly-involutory-braided-monoidal-2-category. -/
theorem syllepticMonoidalBicategory_agreement (T : BraidedMonoidalBicategory S π hπ U ν) :
    (∃ T' : SyllepticMonoidalBicategory S π hπ U ν, T'.toBraidedMonoidalBicategory = T) ↔
      ∃ (I : ∀ x y : M, T.braiding.bApp x y ≅ T.braiding.bInvApp y x)
        (nat : ∀ {x y x' y' : M} (f : x ⟶ x') (g : y ⟶ y'),
          S.tensorHom f g ◁ (I x' y').hom ≫ (T.braiding.bInvNat g f).hom =
            (T.braiding.bNat f g).hom ≫ (I x y).hom ▷ S.tensorHom g f),
        Syllepsis.CompatR ⟨I, nat⟩ T.hexagonators ∧
          Syllepsis.CompatS ⟨I, nat⟩ T.hexagonators := by
  constructor
  · rintro ⟨T', rfl⟩
    exact ⟨T'.syllepsis.app, T'.syllepsis.naturality, T'.compatR, T'.compatS⟩
  · rintro ⟨I, nat, hR, hS⟩
    exact ⟨{ T with syllepsis := ⟨I, nat⟩, compatR := hR, compatS := hS }, rfl⟩

/-- Agreement (strongly involutory = symmetric): a sylleptic monoidal bicategory with involutor
`I` extends to a `SymmetricMonoidalBicategory` exactly when `I_{x,y} = ((I_{y,x})⁻¹)⁻¹_hor`,
i.e. the full-twist trivialisations `I_{x,y}⁻¹` and `I_{y,x}` satisfy the zigzag identity (SM7).
Catalogue: qt-def-weakly-and-strongly-involutory-braided-monoidal-2-category. -/
theorem symmetricMonoidalBicategory_agreement (T : SyllepticMonoidalBicategory S π hπ U ν) :
    (∃ T' : SymmetricMonoidalBicategory S π hπ U ν, T'.toSyllepticMonoidalBicategory = T) ↔
      ∀ x y : M, leftZigzag (T.syllepsis.fullTwistIso x y).inv
        (T.syllepsis.fullTwistIso y x).hom = (λ_ _).hom ≫ (ρ_ _).inv := by
  constructor
  · rintro ⟨T', rfl⟩
    exact T'.symmetric
  · intro h
    exact ⟨⟨T, h⟩, rfl⟩

end Involutory

end CategoryTheory.TangleHypothesisSanity

