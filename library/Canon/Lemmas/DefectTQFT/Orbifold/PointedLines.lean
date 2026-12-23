/-
The category `C_A` of the datum on a line of a pointed category, with its structure.
-/
import Canon.DefectTQFT.Orbifold.CrossingCategory
import Canon.Lemmas.DefectTQFT.Orbifold.PointedDatum
import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.PointedPivotal

/-!
# The category `C_A` of the datum on a line

For the datum on the line `g` of a pointed category with weight `c` and trivial algebra, every
line `h` is an object in exactly one way, with the crossings `1 / (b(g, h) c²)` on the first
sheet and `b(h, g) / c²` on the second.  So the category is that of the lines: it has their
tensor product, braiding `b` and twist `q(h) = b(h, h)`.

## Main definitions

* `DefectTQFT.CrossingCategorySanity.lineObject b g c h`: the object on the line `h`.
* `DefectTQFT.PointedLines.monoidal`, `braided`, `rigid`, `twist`, `lax`: the structure.
* `DefectTQFT.PointedLines.canonical`: it is the structure of the bubble diagrams.
-/

namespace DefectTQFT.CrossingCategorySanity

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat TensorCat.Pointed BraidedCategory
open DefectTQFT.SpecialDatumSanity

attribute [local instance] FrobeniusObj.instTensorUnit Pointed.fact_prime_seven

variable {G : Type u} [AddCommGroup G] {k : Type v} [Field k] (b : Bicharacter G k)

variable (g : G) (c : kˣ)

/-- A scalar as a crossing over the line `T`. -/
def crossing (h : G) (x : kˣ) :
    (⟨h⟩ : Pointed b) ⊗ (pointedDatum b g c).T ⟶ (pointedDatum b g c).T ⊗ (⟨h⟩ : Pointed b) :=
  ofScalar (x : k) (add_comm h g)

/-- A scalar as a crossing back over the line `T`. -/
def crossingBack (h : G) (x : kˣ) :
    (pointedDatum b g c).T ⊗ (⟨h⟩ : Pointed b) ⟶ (⟨h⟩ : Pointed b) ⊗ (pointedDatum b g c).T :=
  ofScalar (x : k) (add_comm g h)

theorem scalar_crossing (h : G) (x : kˣ) : scalar (crossing b g c h x) = (x : k) := rfl

theorem scalar_crossingBack (h : G) (x : kˣ) : scalar (crossingBack b g c h x) = (x : k) := rfl

theorem scalar_datum_one : scalar η[(pointedDatum b g c).A] = (1 : k) := rfl

theorem scalar_datum_mul : scalar μ[(pointedDatum b g c).A] = (1 : k) := rfl

theorem scalar_datum_comul : scalar Δ[(pointedDatum b g c).A] = (1 : k) := scalar_unit_comul b

theorem deg_datum_A : (pointedDatum b g c).A.deg = 0 := rfl

theorem deg_datum_T : (pointedDatum b g c).T.deg = g := rfl

theorem scalar_datum_psi : scalar (pointedDatum b g c).psi.hom = (c : k) := rfl

theorem scalar_datum_psi_inv : scalar (pointedDatum b g c).psi.inv = ((c⁻¹ : kˣ) : k) := rfl

theorem scalar_datum_actLeft : scalar (pointedDatum b g c).bimodule.actLeft = (1 : k) := rfl

theorem scalar_datum_actRight : scalar (pointedDatum b g c).bimodule.actRight = (1 : k) := rfl

theorem scalar_datum_alpha :
    scalar (pointedDatum b g c).alpha = (((b.toFun g g * c ^ 2)⁻¹ : kˣ) : k) := rfl

/-- Both sheets act on the line `T` by the scalar `1`. -/
theorem scalar_datum_actAt (i : Fin 2) : scalar ((pointedDatum b g c).actAt i) = (1 : k) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    simp [SpecialOrbifoldDatum.actAt, SpecialOrbifoldDatum.actFst, SpecialOrbifoldDatum.actSnd,
      actFactorFst, actFactorSnd, scalar_datum_one, scalar_datum_actRight]

/-- A line over the algebra of the datum on both sides. -/
def trivialBimodule (h : G) :
    BimoduleStructure (pointedDatum b g c).A (pointedDatum b g c).A (⟨h⟩ : Pointed b) where
  actLeft := (λ_ (⟨h⟩ : Pointed b)).hom
  actRight := (ρ_ (⟨h⟩ : Pointed b)).hom
  one_actLeft := hom_ext (by show (1 : k) * 1 = _; simp)
  mul_actLeft := hom_ext (by change (1 : k) * 1 = 1 * (1 * 1); simp)
  actRight_one := hom_ext (by show (1 : k) * 1 = _; simp)
  actRight_mul := hom_ext (by change (1 : k) * 1 = 1 * (1 * 1); simp)
  actLeft_actRight := hom_ext (by change (1 : k) * 1 = 1 * (1 * 1); simp)

theorem scalar_trivial_actLeft (h : G) : scalar (trivialBimodule b g c h).actLeft = (1 : k) := rfl

theorem scalar_trivial_actRight (h : G) : scalar (trivialBimodule b g c h).actRight = (1 : k) := rfl

/-- The object on the line `h`. -/
def lineObject (h : G) : (pointedDatum b g c).CrossingObject := by
  refine
    { X := ⟨h⟩
      bimodule := trivialBimodule b g c h
      tau := ![crossing b g c h (b.toFun g h * c ^ 2)⁻¹,
        crossing b g c h (b.toFun h g * (c ^ 2)⁻¹)]
      tauBar := ![crossingBack b g c h (b.toFun g h * (c ^ 2)⁻¹),
        crossingBack b g c h (b.toFun h g * c ^ 2)⁻¹]
      contraction_tau := ?_
      tau_contraction := ?_
      contraction_tauBar := ?_
      tauBar_contraction := ?_
      tau_left := ?_
      tau_right := ?_
      tau_right_other := ?_
      tauBar_left := ?_
      tauBar_right := ?_
      tauBar_right_other := ?_
      tau_tauBar := ?_
      tauBar_tau := ?_
      bend_tau_tauBar := ?_
      bend_tauBar_tau := ?_
      slide_fst := ?_
      slide_snd := ?_
      slide_third := ?_ }
  all_goals first
    | intro i
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    | skip
  all_goals apply hom_ext
  all_goals
    simp only [
      scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_braiding_hom, scalar_braiding_inv,
      scalar_coevaluation, scalar_evaluation, deg_rightDual, _root_.one_mul, _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, Iso.trans_hom,
      Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, monoidalComp, MonoidalCoherence.iso,
      evaluationTwisted, coevaluationTwisted, contraction, actRightBy, scalar_datum_one,
      scalar_datum_comul, actLeftBy, actFirstLeft, actFirstRight, actSecondRight, dualActLeft,
      dualActRight, scalar_datum_actAt, scalar_datum_actLeft, scalar_datum_psi,
      scalar_datum_psi_inv, scalar_datum_alpha, scalar_crossing, scalar_crossingBack, deg_datum_A,
      deg_datum_T, SpecialOrbifoldDatum.weightLeft, SpecialOrbifoldDatum.weightLeftInv,
      SpecialOrbifoldDatum.weightAt, SpecialOrbifoldDatum.weightAtInv,
      SpecialOrbifoldDatum.bendCrossing, SpecialOrbifoldDatum.bendCrossingBar, crossLeftwards,
      decide_true, decide_false, one_ne_zero, scalar_trivial_actLeft, scalar_trivial_actRight,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  all_goals
    simp only [Pointed.quadraticTwist, Bicharacter.quadratic, scalar_autOfUnits_hom_app,
      deg_datum_T, b.neg_right, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val]
    field_simp

theorem deg_lineObject (h : G) : (lineObject b g c h).X.deg = h := rfl

theorem scalar_lineObject_actRight (h : G) :
    scalar (lineObject b g c h).bimodule.actRight = (1 : k) := rfl

theorem scalar_lineObject_tau_zero (h : G) :
    scalar ((lineObject b g c h).tau 0) = (((b.toFun g h * c ^ 2)⁻¹ : kˣ) : k) := rfl

theorem scalar_lineObject_tau_one (h : G) :
    scalar ((lineObject b g c h).tau 1) = ((b.toFun h g * (c ^ 2)⁻¹ : kˣ) : k) := rfl

theorem scalar_lineObject_tauBar_zero (h : G) :
    scalar ((lineObject b g c h).tauBar 0) = ((b.toFun g h * (c ^ 2)⁻¹ : kˣ) : k) := rfl

theorem scalar_lineObject_tauBar_one (h : G) :
    scalar ((lineObject b g c h).tauBar 1) = (((b.toFun h g * c ^ 2)⁻¹ : kˣ) : k) := rfl

end DefectTQFT.CrossingCategorySanity

noncomputable section

namespace DefectTQFT.PointedLines

universe v u

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed BraidedCategory
open DefectTQFT.SpecialDatumSanity DefectTQFT.CrossingCategorySanity

attribute [local instance] FrobeniusObj.instTensorUnit

variable {G : Type u} [AddCommGroup G] {k : Type v} [Field k] {b : Bicharacter G k} {g : G}
  {c : kˣ}

/-- The category of the datum on the line `g`. -/
abbrev Cat (b : Bicharacter G k) (g : G) (c : kˣ) :=
  (pointedDatum b g c).CrossingObject

/-- A line acts on itself by `1` from the left. -/
theorem scalar_actLeft (X : Cat b g c) : scalar X.bimodule.actLeft = (1 : k) := by
  simpa [scalar_datum_one] using congrArg scalar X.bimodule.one_actLeft

/-- A line acts on itself by `1` from the right. -/
theorem scalar_actRight (X : Cat b g c) : scalar X.bimodule.actRight = (1 : k) := by
  simpa [scalar_datum_one] using congrArg scalar X.bimodule.actRight_one

/-- Crossing onto a sheet and back is the inverse of the weights: no crossing is zero. -/
theorem scalar_tau_tauBar (X : Cat b g c) (i : Fin 2) :
    scalar (X.tau i) * scalar (X.tauBar i) * (c : k) ^ 4 = 1 := by
  have e := congrArg scalar (X.tau_tauBar i)
  simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
    scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_inv, scalar_rightUnitor_inv,
    contraction, actLeftBy, actRightBy, SpecialOrbifoldDatum.weightLeftInv,
    SpecialOrbifoldDatum.weightAt, scalar_datum_one, scalar_datum_comul, scalar_datum_actAt,
    scalar_datum_actLeft, scalar_datum_psi, scalar_datum_psi_inv, scalar_actRight,
    _root_.one_mul, _root_.mul_one, Units.val_inv_eq_inv_val] at e
  have hc := c.ne_zero
  field_simp at e
  linear_combination e

/-- The crossings of every object are those of the line of its degree. -/
theorem scalar_tau (X : Cat b g c) (i : Fin 2) :
    scalar (X.tau i) = scalar ((lineObject b g c X.X.deg).tau i) ∧
      scalar (X.tauBar i) = scalar ((lineObject b g c X.X.deg).tauBar i) := by
  have hne : ∀ j, scalar (X.tau j) ≠ 0 := fun j hj => by
    simpa [hj] using scalar_tau_tauBar X j
  have key : ∀ j, scalar (X.tau j) = scalar ((lineObject b g c X.X.deg).tau j) := by
    intro j
    have hc := c.ne_zero
    have hq := (b.toFun g g).ne_zero
    have hp := (b.toFun g X.X.deg).ne_zero
    have hp' := (b.toFun X.X.deg g).ne_zero
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · have e := congrArg scalar X.slide_fst
      simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
        scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_inv, scalar_braiding_inv,
        _root_.one_mul, _root_.mul_one, scalar_datum_one, actLeftBy, scalar_datum_actLeft,
        scalar_datum_psi, scalar_datum_alpha, deg_datum_T,
        SpecialOrbifoldDatum.weightLeft] at e
      rw [scalar_lineObject_tau_zero]
      have hx := hne 0
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at e ⊢
      field_simp at e ⊢
      linear_combination -e
    · have e := congrArg scalar X.slide_third
      simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
        scalar_associator_hom, scalar_associator_inv, scalar_rightUnitor_inv, scalar_braiding_hom,
        _root_.one_mul, _root_.mul_one, scalar_datum_one, actRightBy, scalar_datum_actAt,
        scalar_datum_psi, scalar_datum_alpha, deg_datum_T, SpecialOrbifoldDatum.weightAt] at e
      rw [scalar_lineObject_tau_one]
      have hx := hne 1
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at e ⊢
      field_simp at e ⊢
      linear_combination e
  refine ⟨key i, mul_left_cancel₀ (hne i) ?_⟩
  have e := scalar_tau_tauBar X i
  have e' := scalar_tau_tauBar (lineObject b g c X.X.deg) i
  rw [← key i] at e'
  exact mul_right_cancel₀ (pow_ne_zero 4 c.ne_zero) (e.trans e'.symm)

/-- Objects on the same line are equal. -/
theorem eq_of_deg_eq {X Y : Cat b g c} (h : X.X.deg = Y.X.deg) : X = Y := by
  have h1 := (scalar_actLeft X).trans (scalar_actLeft Y).symm
  have h2 := (scalar_actRight X).trans (scalar_actRight Y).symm
  have h3 : ∀ i, scalar (X.tau i) = scalar (Y.tau i) := fun i => by
    rw [(scalar_tau X i).1, (scalar_tau Y i).1, h]
  have h4 : ∀ i, scalar (X.tauBar i) = scalar (Y.tauBar i) := fun i => by
    rw [(scalar_tau X i).2, (scalar_tau Y i).2, h]
  obtain ⟨⟨x⟩, ⟨l, r, _, _, _, _, _⟩, τ, τ', _⟩ := X
  obtain ⟨⟨y⟩, ⟨l', r', _, _, _, _, _⟩, σ, σ', _⟩ := Y
  obtain rfl : x = y := h
  obtain rfl : l = l' := hom_ext h1
  obtain rfl : r = r' := hom_ext h2
  obtain rfl : τ = σ := funext fun i => hom_ext (h3 i)
  obtain rfl : τ' = σ' := funext fun i => hom_ext (h4 i)
  rfl

/-- Every morphism of lines is one of the category. -/
def mk {X Y : Cat b g c} (f : X.X ⟶ Y.X) : X ⟶ Y :=
  ⟨f, hom_ext (by simp [scalar_actLeft]), hom_ext (by simp [scalar_actRight]), fun i => hom_ext (by
    by_cases h : X.X.deg = Y.X.deg
    · simp [(scalar_tau X i).1, (scalar_tau Y i).1, mul_comm]
      exact Or.inl (by rw [h])
    · simp [scalar_eq_zero f h])⟩

/-- The isomorphism between two objects on one line with the scalar `u`. -/
def isoLine {X Y : Cat b g c} (u : kˣ) (h : X.X.deg = Y.X.deg) : X ≅ Y where
  hom := mk (ofScalar (u : k) h)
  inv := mk (ofScalar ((u⁻¹ : kˣ) : k) h.symm)
  hom_inv_id := Subtype.ext (hom_ext (Units.mul_inv u))
  inv_hom_id := Subtype.ext (hom_ext (Units.inv_mul u))

/-- Equality of morphisms is equality of scalars. -/
theorem ext' {X Y : Cat b g c} {f f' : X ⟶ Y} (h : scalar f.1 = scalar f'.1) : f = f' :=
  Subtype.ext (hom_ext h)

theorem scalar_comp' {X Y Z : Cat b g c} (f : X ⟶ Y) (f' : Y ⟶ Z) :
    scalar (f ≫ f').1 = scalar f.1 * scalar f'.1 := rfl

/-- The lines of the category multiply like those of the pointed category. -/
abbrev monoidalStruct : MonoidalCategoryStruct (Cat b g c) where
  tensorObj X Y := lineObject b g c (X.X.deg + Y.X.deg)
  whiskerLeft X _ _ f := mk (X.X ◁ f.1)
  whiskerRight f Y := mk (f.1 ▷ Y.X)
  tensorHom f f' := mk (f.1 ⊗ₘ f'.1)
  tensorUnit := lineObject b g c 0
  associator _ _ _ := isoLine 1 (add_assoc _ _ _)
  leftUnitor _ := isoLine 1 (zero_add _)
  rightUnitor _ := isoLine 1 (add_zero _)

attribute [local instance] monoidalStruct

theorem scalar_left (X : Cat b g c) {Y Z : Cat b g c} (f : Y ⟶ Z) :
    scalar (X ◁ f).1 = scalar f.1 :=
  scalar_whiskerLeft X.X f.1

theorem scalar_right {Y Z : Cat b g c} (f : Y ⟶ Z) (X : Cat b g c) :
    scalar (f ▷ X).1 = scalar f.1 :=
  scalar_whiskerRight f.1 X.X

theorem scalar_pair {X Y X' Y' : Cat b g c} (f : X ⟶ X') (f' : Y ⟶ Y') :
    scalar (f ⊗ₘ f').1 = scalar f.1 * scalar f'.1 :=
  scalar_tensorHom f.1 f'.1

theorem scalar_assoc (X Y Z : Cat b g c) : scalar (α_ X Y Z).hom.1 = (1 : k) := rfl

theorem scalar_assoc_inv (X Y Z : Cat b g c) : scalar (α_ X Y Z).inv.1 = (1 : k) := by
  show ((1⁻¹ : kˣ) : k) = 1
  rw [inv_one, Units.val_one]

theorem scalar_unitor (X : Cat b g c) :
    scalar (λ_ X).hom.1 = (1 : k) ∧ scalar (ρ_ X).hom.1 = (1 : k) := ⟨rfl, rfl⟩

/-- The monoidal structure. -/
abbrev monoidal : MonoidalCategory (Cat b g c) where
  tensorHom_def f f' := ext' (by simp [scalar_comp', scalar_pair, scalar_left, scalar_right])
  id_tensorHom_id X Y := ext' (_root_.one_mul (1 : k))
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := ext' (by
    simp only [scalar_comp', scalar_pair]
    ring)
  whiskerLeft_id X Y := ext' rfl
  id_whiskerRight X Y := ext' rfl
  associator_naturality f₁ f₂ f₃ := ext' (by
    simp only [scalar_comp', scalar_pair, scalar_assoc]
    ring)
  leftUnitor_naturality f := ext' (by
    simp only [scalar_comp', scalar_left, (scalar_unitor _).1]
    ring)
  rightUnitor_naturality f := ext' (by
    simp only [scalar_comp', scalar_right, (scalar_unitor _).2]
    ring)
  pentagon W X Y Z := ext' (by show (1 : k) * (1 * 1) = 1 * 1; ring)
  triangle X Y := ext' (by show (1 : k) * 1 = 1; ring)

attribute [local instance] monoidal

/-- The braiding of two lines is `b`. -/
abbrev braided : BraidedCategory (Cat b g c) where
  braiding X Y := isoLine (b.toFun X.X.deg Y.X.deg) (add_comm _ _)
  braiding_naturality_right X Y Z f := ext' (by
    rw [scalar_comp', scalar_comp', scalar_left, scalar_right]
    show _ * (b.toFun X.X.deg Z.X.deg : k) = b.toFun X.X.deg Y.X.deg * _
    by_cases h : Y.X.deg = Z.X.deg
    · rw [h, mul_comm]
    · simp [scalar_eq_zero f.1 h])
  braiding_naturality_left {X Y} f Z := ext' (by
    rw [scalar_comp', scalar_comp', scalar_left, scalar_right]
    show _ * (b.toFun Y.X.deg Z.X.deg : k) = b.toFun X.X.deg Z.X.deg * _
    by_cases h : X.X.deg = Y.X.deg
    · rw [h, mul_comm]
    · simp [scalar_eq_zero f.1 h])
  hexagon_forward X Y Z := ext' (by
    show (1 : k) * ((b.toFun X.X.deg (Y.X.deg + Z.X.deg) : k) * 1) =
      b.toFun X.X.deg Y.X.deg * (1 * b.toFun X.X.deg Z.X.deg)
    rw [b.map_add_right, Units.val_mul]
    ring)
  hexagon_reverse X Y Z := ext' (by
    show ((1⁻¹ : kˣ) : k) * ((b.toFun (X.X.deg + Y.X.deg) Z.X.deg : k) * ((1⁻¹ : kˣ) : k)) =
      b.toFun Y.X.deg Z.X.deg * (((1⁻¹ : kˣ) : k) * b.toFun X.X.deg Z.X.deg)
    rw [b.map_add_left, Units.val_mul, inv_one, Units.val_one]
    ring)

attribute [local instance] braided

/-- The dual of a line is the opposite line. -/
abbrev rigid : RightRigidCategory (Cat b g c) where
  rightDual X :=
    { rightDual := lineObject b g c (-X.X.deg)
      exact :=
        { coevaluation' := mk (ofScalar 1 (add_neg_cancel X.X.deg).symm)
          evaluation' := mk (ofScalar 1 (neg_add_cancel X.X.deg))
          coevaluation_evaluation' := ext' (by
            show (1 : k) * (((1⁻¹ : kˣ) : k) * 1) = 1 * ((1⁻¹ : kˣ) : k)
            rw [inv_one, Units.val_one]
            ring)
          evaluation_coevaluation' := ext' (by
            show (1 : k) * (1 * 1) = 1 * ((1⁻¹ : kˣ) : k)
            rw [inv_one, Units.val_one]
            ring) } }

attribute [local instance] rigid

/-- The automorphism of the identity with the scalar `t h` on the line `h`. -/
def autOfUnits (t : G → kˣ) : 𝟭 (Cat b g c) ≅ 𝟭 (Cat b g c) :=
  NatIso.ofComponents (fun X => isoLine (t X.X.deg) rfl) fun {X Y} f => ext' (by
    show scalar f.1 * (t Y.X.deg : k) = t X.X.deg * scalar f.1
    by_cases h : X.X.deg = Y.X.deg
    · rw [h, mul_comm]
    · simp [scalar_eq_zero f.1 h])

variable (b g c) in
/-- The twist: `q(h) = b(h, h)`. -/
def twist : 𝟭 (Cat b g c) ≅ 𝟭 (Cat b g c) :=
  autOfUnits b.quadratic

theorem scalar_twist (X : Cat b g c) :
    scalar ((twist b g c).hom.app X).1 = (b.toFun X.X.deg X.X.deg : k) := rfl

/-- The lax structure of the forgetful functor, all of whose maps are `1`. -/
abbrev lax : (SpecialOrbifoldDatum.CrossingObject.forget (pointedDatum b g c)).LaxMonoidal where
  ε := ofScalar 1 rfl
  μ X Y := ofScalar 1 rfl
  μ_natural_left {X Y} f Z := hom_ext (by
    show scalar f.1 * 1 = 1 * scalar f.1
    ring)
  μ_natural_right {X Y} Z f := hom_ext (by
    show scalar f.1 * 1 = 1 * scalar f.1
    ring)
  associativity X Y Z := hom_ext (by
    show (1 : k) * (1 * 1) = 1 * (1 * 1)
    ring)
  left_unitality X := hom_ext (by
    show (1 : k) = 1 * (1 * 1)
    ring)
  right_unitality X := hom_ext (by
    show (1 : k) = 1 * (1 * 1)
    ring)

attribute [local instance] lax

theorem scalar_unitComparison :
    scalar ((pointedDatum b g c).unitComparison lax) = (1 : k) := by
  simp [SpecialOrbifoldDatum.unitComparison, scalar_actLeft]
  rfl

theorem scalar_caps (X : Cat b g c) :
    scalar X.capLeft = (1 : k) ∧ scalar X.cupLeft = (1 : k) ∧
      scalar X.capRight = scalar (evaluationTwisted (Pointed.quadraticTwist b) X.X) ∧
      scalar X.cupRight =
        scalar (TensorCat.coevaluationTwisted (Pointed.quadraticTwist b) X.X) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [SpecialOrbifoldDatum.CrossingObject.capLeft, SpecialOrbifoldDatum.CrossingObject.cupLeft,
      SpecialOrbifoldDatum.CrossingObject.capRight, SpecialOrbifoldDatum.CrossingObject.cupRight,
      monoidalComp, MonoidalCoherence.iso, actLeftBy, actRightBy, scalar_actLeft, scalar_actRight,
      scalar_datum_one, scalar_datum_comul, scalar_datum_psi, scalar_datum_psi_inv]
  all_goals field_simp

/-- The bubble of two objects is `b`. -/
theorem scalar_bubble (X Y : Cat b g c) :
    scalar (SpecialOrbifoldDatum.CrossingObject.bubbleBraiding X Y) =
      (b.toFun X.X.deg Y.X.deg : k) := by
  rw [SpecialOrbifoldDatum.CrossingObject.bubbleBraiding, Pointed.scalar_smul,
    show (pointedDatum b g c).phi = c⁻¹ from rfl]
  simp only [
    scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
    scalar_associator_hom, scalar_associator_inv, scalar_rightUnitor_hom, scalar_rightUnitor_inv,
    scalar_braiding_hom, scalar_coevaluation, scalar_evaluation, deg_rightDual, _root_.one_mul,
    _root_.mul_one, Iso.symm_hom, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, monoidalComp, MonoidalCoherence.iso, evaluationTwisted, actRightBy,
    scalar_datum_one, scalar_datum_actAt, scalar_datum_psi, deg_datum_T,
    SpecialOrbifoldDatum.weightAt, scalar_actRight, (scalar_tau X _).1, (scalar_tau Y _).1,
    (scalar_tau X _).2, (scalar_tau Y _).2, scalar_lineObject_tau_zero,
    scalar_lineObject_tau_one, scalar_lineObject_tauBar_zero, scalar_lineObject_tauBar_one]
  simp only [Pointed.quadraticTwist, Bicharacter.quadratic, scalar_autOfUnits_hom_app,
    deg_datum_T, b.neg_right,
    Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, smul_eq_mul]
  field_simp

theorem isTensorOver_line (X Y : Cat b g c) :
    X.bimodule.IsTensorOver Y.bimodule (X ⊗ Y).bimodule (lax.μ X Y) where
  condition := hom_ext (by
    show scalar X.bimodule.actRight * 1 = (1 * scalar Y.bimodule.actLeft) * 1
    rw [scalar_actLeft, scalar_actRight]
    ring)
  isCoequalizer := ⟨Limits.Cofork.IsColimit.mk' _ fun s =>
    ⟨ofScalar 1 rfl ≫ s.π, hom_ext (by
      show (1 : k) * (1 * scalar s.π) = scalar s.π
      ring), fun {m} hm => hom_ext (by
      rw [← hm]
      show scalar m = 1 * (1 * scalar m)
      ring)⟩⟩
  left_compat := hom_ext (by
    show (1 : k) * scalar (X ⊗ Y).bimodule.actLeft = 1 * (scalar X.bimodule.actLeft * 1)
    rw [scalar_actLeft, scalar_actLeft]
    ring)
  right_compat := hom_ext (by
    show (1 : k) * scalar (X ⊗ Y).bimodule.actRight = 1 * (scalar Y.bimodule.actRight * 1)
    rw [scalar_actRight, scalar_actRight]
    ring)

/-- The crossings of a pair are those of the line of the sum. -/
theorem scalar_pairTau_eq (X Y : Cat b g c) (i : Fin 2) :
    scalar (SpecialOrbifoldDatum.CrossingObject.pairTau X Y i) =
        scalar ((lineObject b g c (X.X.deg + Y.X.deg)).tau i) ∧
      scalar (SpecialOrbifoldDatum.CrossingObject.pairTauBar X Y i) =
        scalar ((lineObject b g c (X.X.deg + Y.X.deg)).tauBar i) := by
  simp only [SpecialOrbifoldDatum.CrossingObject.pairTau,
    SpecialOrbifoldDatum.CrossingObject.pairTauBar, scalar_comp, scalar_whiskerLeft,
    scalar_whiskerRight, scalar_associator_hom, scalar_associator_inv, scalar_rightUnitor_inv,
    _root_.one_mul, _root_.mul_one, actRightBy, scalar_datum_one, scalar_datum_psi,
    scalar_actRight, (scalar_tau X i).1, (scalar_tau Y i).1, (scalar_tau X i).2,
    (scalar_tau Y i).2]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    simp only [scalar_lineObject_tau_zero, scalar_lineObject_tau_one,
      scalar_lineObject_tauBar_zero, scalar_lineObject_tauBar_one, b.map_add_left, b.map_add_right,
      Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    constructor <;> field_simp

/-- The crossings of the unit are those of the line `0`. -/
theorem scalar_unit_tau (i : Fin 2) :
    scalar ((pointedDatum b g c).unitTau i) = scalar ((lineObject b g c 0).tau i) ∧
      scalar ((pointedDatum b g c).unitTauBar i) = scalar ((lineObject b g c 0).tauBar i) := by
  simp only [SpecialOrbifoldDatum.unitTau, SpecialOrbifoldDatum.unitTauBar, scalar_comp,
    scalar_whiskerLeft, scalar_whiskerRight, scalar_associator_hom, scalar_associator_inv,
    scalar_leftUnitor_inv, scalar_rightUnitor_inv, _root_.one_mul, _root_.mul_one, actRightBy,
    scalar_datum_one, scalar_datum_comul, actLeftBy, scalar_datum_actAt, scalar_datum_actLeft,
    scalar_datum_psi_inv]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    simp only [scalar_lineObject_tau_zero, scalar_lineObject_tau_one,
      scalar_lineObject_tauBar_zero, scalar_lineObject_tauBar_one, bichar_zero_left,
      bichar_zero_right, _root_.one_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    constructor <;> field_simp

theorem scalar_evaluationTwisted (X : Cat b g c) :
    scalar (evaluationTwisted (twist b g c) X).1 =
      scalar (evaluationTwisted (Pointed.quadraticTwist b) X.X) := by
  show (b.toFun X.X.deg X.X.deg : k) * ((b.toFun X.X.deg (-X.X.deg) : k) * 1) =
    (b.toFun X.X.deg X.X.deg : k) * ((b.toFun X.X.deg (-X.X.deg) : k) * 1)
  rfl

theorem scalar_coevaluationTwisted (X : Cat b g c) :
    scalar (TensorCat.coevaluationTwisted (twist b g c) X).1 =
      scalar (TensorCat.coevaluationTwisted (Pointed.quadraticTwist b) X.X) := by
  show (1 : k) * ((b.toFun X.X.deg (-X.X.deg) : k) * (b.toFun X.X.deg X.X.deg : k)) =
    (1 : k) * ((b.toFun X.X.deg (-X.X.deg) : k) * (b.toFun X.X.deg X.X.deg : k))
  rfl

/-- The structure of the lines is that of the bubble diagrams. -/
theorem canonical : (pointedDatum b g c).IsCanonicalStructure (twist b g c) lax where
  isTensorOver X Y := isTensorOver_line X Y
  tau_tensor X Y i := hom_ext (by
    show (1 : k) * scalar ((lineObject b g c (X.X.deg + Y.X.deg)).tau i) =
      scalar (SpecialOrbifoldDatum.CrossingObject.pairTau X Y i) * (1 : k)
    rw [(scalar_pairTau_eq X Y i).1, _root_.one_mul, _root_.mul_one])
  tauBar_tensor X Y i := hom_ext (by
    show (1 : k) * scalar ((lineObject b g c (X.X.deg + Y.X.deg)).tauBar i) =
      scalar (SpecialOrbifoldDatum.CrossingObject.pairTauBar X Y i) * (1 : k)
    rw [(scalar_pairTau_eq X Y i).2, _root_.one_mul, _root_.mul_one])
  unit := ⟨isoOfUnit 1 rfl,
    hom_ext (by show (1 : k) * 1 = 1; ring),
    hom_ext (by show (1 : k) * 1 = 1 * 1; ring),
    hom_ext (by show (1 : k) * 1 = 1 * 1; ring),
    fun i => hom_ext (by
      show (1 : k) * scalar ((lineObject b g c 0).tau i) =
        scalar ((pointedDatum b g c).unitTau i) * (1 : k)
      rw [(scalar_unit_tau i).1, _root_.one_mul, _root_.mul_one]),
    fun i => hom_ext (by
      show (1 : k) * scalar ((lineObject b g c 0).tauBar i) =
        scalar ((pointedDatum b g c).unitTauBar i) * (1 : k)
      rw [(scalar_unit_tau i).2, _root_.one_mul, _root_.mul_one])⟩
  braiding X Y := hom_ext (by
    show (1 : k) * (b.toFun X.X.deg Y.X.deg : k) =
      scalar (SpecialOrbifoldDatum.CrossingObject.bubbleBraiding X Y) * (1 : k)
    rw [scalar_bubble, _root_.one_mul, _root_.mul_one])
  duality X := ⟨isoOfUnit 1 rfl, hom_ext (by
    simp [dualActRight, monoidalComp, MonoidalCoherence.iso, evaluationTwisted,
      TensorCat.coevaluationTwisted, scalar_actRight,
      Pointed.quadraticTwist, Bicharacter.quadratic, b.neg_right]
    erw [scalar_actLeft]
    simp
    rfl), hom_ext (by
    simp [dualActLeft, monoidalComp, MonoidalCoherence.iso, scalar_actLeft, scalar_actRight]),
    hom_ext (by
    show (1 : k) * 1 = 1 * (scalar X.capLeft * scalar ((pointedDatum b g c).unitComparison lax))
    rw [(scalar_caps X).1, scalar_unitComparison]
    ring), hom_ext (by
    show scalar ((pointedDatum b g c).unitComparison lax) * 1 =
      scalar X.cupLeft * (((1⁻¹ : kˣ) : k) * 1)
    rw [(scalar_caps X).2.1, scalar_unitComparison, inv_one, Units.val_one]
    ring), hom_ext (by
    show (1 : k) * scalar (evaluationTwisted (twist b g c) X).1 =
      1 * (scalar X.capRight * scalar ((pointedDatum b g c).unitComparison lax))
    rw [(scalar_caps X).2.2.1, scalar_unitComparison, scalar_evaluationTwisted]
    ring), hom_ext (by
    show scalar ((pointedDatum b g c).unitComparison lax) *
        scalar (TensorCat.coevaluationTwisted (twist b g c) X).1 =
      scalar X.cupRight * (((1⁻¹ : kˣ) : k) * 1)
    rw [(scalar_caps X).2.2.2, scalar_unitComparison, scalar_coevaluationTwisted, inv_one,
      Units.val_one]
    ring)⟩

/-- The twist is a ribbon structure. -/
theorem isRibbon_twist : IsRibbon (twist b g c) := by
  refine ⟨fun X Y => ext' ?_, fun X => ext' ?_⟩
  · show (b.toFun (X.X.deg + Y.X.deg) (X.X.deg + Y.X.deg) : k) =
      b.toFun X.X.deg Y.X.deg * (b.toFun Y.X.deg X.X.deg *
        (b.toFun X.X.deg X.X.deg * b.toFun Y.X.deg Y.X.deg))
    simp only [b.map_add_left, b.map_add_right, Units.val_mul]
    ring
  · simp only [rightAdjointMate, scalar_comp', scalar_left, scalar_right]
    show ((1⁻¹ : kˣ) : k) * (1 * ((b.toFun X.X.deg X.X.deg : k) * (((1⁻¹ : kˣ) : k) * (1 * 1)))) =
      (b.toFun (-X.X.deg) (-X.X.deg) : k)
    simp [b.neg_left, b.neg_right]

/-- The trace of the category is the scalar of the morphism times the dimension of the line,
which is `1`. -/
theorem scalar_ribbonTrace {X : Cat b g c} (f : X ⟶ X) :
    scalar (ribbonTrace (twist b g c) f).1 = scalar f.1 := by
  rw [ribbonTrace_eq_braiding_comp_evaluation]
  simp only [scalar_comp', scalar_right]
  show (1 : k) * ((scalar f.1 * (b.toFun X.X.deg X.X.deg : k)) *
    ((b.toFun X.X.deg (-X.X.deg) : k) * 1)) = _
  rw [b.neg_right]
  simp

/-- Every object is one line. -/
theorem existsUnique_line (X : Cat b g c) : ∃! h : G, Nonempty (X ≅ lineObject b g c h) :=
  ⟨X.X.deg, ⟨isoLine 1 rfl⟩, fun _ ⟨e⟩ =>
    (Pointed.deg_eq_of_iso ((SpecialOrbifoldDatum.CrossingObject.forget _).mapIso e)).symm⟩

/-- Forgetting the crossings is an equivalence. -/
theorem forget_isEquivalence :
    (SpecialOrbifoldDatum.CrossingObject.forget (pointedDatum b g c)).IsEquivalence where
  faithful := ⟨fun e => Subtype.ext e⟩
  full := ⟨fun f => ⟨mk f, rfl⟩⟩
  essSurj := ⟨fun y => ⟨lineObject b g c y.deg, ⟨Iso.refl _⟩⟩⟩

end DefectTQFT.PointedLines
