import Canon.DefectTQFT.Orbifold.CrossingCategory
import Canon.DefectTQFT.Orbifold.SpecialDatum.Sanity
import Canon.Lemmas.DefectTQFT.Orbifold.GroupCrossing
import Canon.Lemmas.DefectTQFT.Orbifold.Simplicity
import Canon.Lemmas.DefectTQFT.Orbifold.PointedLines
import Canon.Lemmas.FurtherTheory.Orbifold.Biadjoint
import Canon.Lemmas.FurtherTheory.Orbifold.ToricComplete
import Canon.Lemmas.TensorCat.PointedPivotal

/-!
# Tests for the category of bimodules with crossings

For the datum on the line `g` of a pointed category with trivial algebra, every line `h` is an
object, with the crossings `τ = 1 / (b(g, h) c²)` on the first sheet and `b(h, g) / c²` on the
second.  For the datum of `ℤ/2`, whose algebra has rank two, the category is the toric code.  The
last sections hold for every datum.
-/

namespace DefectTQFT.CrossingCategorySanity

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat TensorCat.Pointed BraidedCategory
open DefectTQFT.SpecialDatumSanity

attribute [local instance] FrobeniusObj.instTensorUnit Pointed.fact_prime_seven

variable {G : Type u} [AddCommGroup G] {k : Type v} [Field k] (b : Bicharacter G k)

variable (g : G) (c : kˣ)

/-- The crossings of a pair of objects are those of the line of their sum: the weights of the region
between them cancel. -/
theorem scalar_pairTau (X Y : (pointedDatum b g c).CrossingObject) (i : Fin 2) :
    scalar (SpecialOrbifoldDatum.CrossingObject.pairTau X Y i) =
      (![((b.toFun g (X.X.deg + Y.X.deg) * c ^ 2)⁻¹ : kˣ),
        b.toFun (X.X.deg + Y.X.deg) g * (c ^ 2)⁻¹] i : k) := by
  rw [(PointedLines.scalar_pairTau_eq X Y i).1]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rfl
  · simp [scalar_lineObject_tau_one]

/-- The crossings back of a pair of objects are the inverses of these, up to the weights. -/
theorem scalar_pairTauBar (X Y : (pointedDatum b g c).CrossingObject) (i : Fin 2) :
    scalar (SpecialOrbifoldDatum.CrossingObject.pairTauBar X Y i) =
      (![b.toFun g (X.X.deg + Y.X.deg) * (c ^ 2)⁻¹,
        ((b.toFun (X.X.deg + Y.X.deg) g * c ^ 2)⁻¹ : kˣ)] i : k) := by
  rw [(PointedLines.scalar_pairTau_eq X Y i).2]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp [scalar_lineObject_tauBar_zero]
  · rfl

/-- The braiding of the lines `h` and `h'` is the value `b(h, h')`, not its inverse. -/
theorem scalar_bubbleBraiding (h h' : G) :
    scalar (SpecialOrbifoldDatum.CrossingObject.bubbleBraiding (lineObject b g c h)
      (lineObject b g c h')) = (b.toFun h h' : k) := by
  rw [SpecialOrbifoldDatum.CrossingObject.bubbleBraiding, Pointed.scalar_smul,
    show (pointedDatum b g c).phi = c⁻¹ from rfl]
  simp only [
    scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
    scalar_associator_hom, scalar_associator_inv, scalar_rightUnitor_hom, scalar_rightUnitor_inv,
    scalar_braiding_hom, scalar_coevaluation, scalar_evaluation, deg_rightDual, _root_.one_mul,
    _root_.mul_one, Iso.symm_hom, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, monoidalComp, MonoidalCoherence.iso, evaluationTwisted, actRightBy,
    scalar_datum_one, scalar_datum_actAt, scalar_datum_psi, deg_datum_T,
    SpecialOrbifoldDatum.weightAt, scalar_lineObject_actRight, scalar_lineObject_tau_zero,
    scalar_lineObject_tau_one, scalar_lineObject_tauBar_zero, scalar_lineObject_tauBar_one,
    deg_lineObject]
  simp only [Pointed.quadraticTwist, Bicharacter.quadratic, scalar_autOfUnits_hom_app,
    deg_datum_T,
    b.neg_right,
    Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, smul_eq_mul]
  field_simp

/-- The weights inside and outside of the cap cancel on every object. -/
theorem scalar_capLeft (X : (pointedDatum b g c).CrossingObject) :
    scalar X.capLeft = (1 : k) := by
  have hr : scalar X.bimodule.actRight = (1 : k) := by
    simpa [scalar_datum_one] using congrArg scalar X.bimodule.actRight_one
  have hl : scalar X.bimodule.actLeft = (1 : k) := by
    simpa [scalar_datum_one] using congrArg scalar X.bimodule.one_actLeft
  simp [SpecialOrbifoldDatum.CrossingObject.capLeft, monoidalComp, MonoidalCoherence.iso,
    actLeftBy, hr, hl, scalar_datum_one, scalar_datum_comul, scalar_datum_psi, scalar_datum_psi_inv]

/-- The other cap is the evaluation twisted by the braiding of the pointed category. -/
theorem scalar_capRight (X : (pointedDatum b g c).CrossingObject) :
    scalar X.capRight = scalar (evaluationTwisted (Pointed.quadraticTwist b) X.X) := by
  have hr : scalar X.bimodule.actRight = (1 : k) := by
    simpa [scalar_datum_one] using congrArg scalar X.bimodule.actRight_one
  have hl : scalar X.bimodule.actLeft = (1 : k) := by
    simpa [scalar_datum_one] using congrArg scalar X.bimodule.one_actLeft
  simp [SpecialOrbifoldDatum.CrossingObject.capRight, monoidalComp, MonoidalCoherence.iso,
    actRightBy, hr, hl, scalar_datum_one, scalar_datum_comul, scalar_datum_psi,
    scalar_datum_psi_inv]
  field_simp

/-- The weights inside and outside of the cup cancel on every object. -/
theorem scalar_cupLeft (X : (pointedDatum b g c).CrossingObject) :
    scalar X.cupLeft = (1 : k) := by
  have hr : scalar X.bimodule.actRight = (1 : k) := by
    simpa [scalar_datum_one] using congrArg scalar X.bimodule.actRight_one
  have hl : scalar X.bimodule.actLeft = (1 : k) := by
    simpa [scalar_datum_one] using congrArg scalar X.bimodule.one_actLeft
  simp [SpecialOrbifoldDatum.CrossingObject.cupLeft, monoidalComp, MonoidalCoherence.iso,
    actRightBy, hr, hl, scalar_datum_one, scalar_datum_psi, scalar_datum_psi_inv]

/-- The other cup is the coevaluation twisted by the braiding of the pointed category. -/
theorem scalar_cupRight (X : (pointedDatum b g c).CrossingObject) :
    scalar X.cupRight =
      scalar (TensorCat.coevaluationTwisted (Pointed.quadraticTwist b) X.X) := by
  have hr : scalar X.bimodule.actRight = (1 : k) := by
    simpa [scalar_datum_one] using congrArg scalar X.bimodule.actRight_one
  have hl : scalar X.bimodule.actLeft = (1 : k) := by
    simpa [scalar_datum_one] using congrArg scalar X.bimodule.one_actLeft
  simp [SpecialOrbifoldDatum.CrossingObject.cupRight, monoidalComp, MonoidalCoherence.iso,
    actLeftBy, hr, hl, scalar_datum_one, scalar_datum_psi, scalar_datum_psi_inv]
  field_simp

/-- The unit crosses both sheets by `1 / c²`. -/
theorem scalar_unitTau (i : Fin 2) :
    scalar ((pointedDatum b g c).unitTau i) = (((c ^ 2)⁻¹ : kˣ) : k) := by
  rw [(PointedLines.scalar_unit_tau i).1]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp [scalar_lineObject_tau_zero, scalar_lineObject_tau_one, bichar_zero_left,
    bichar_zero_right]

/-- It crosses back by the same scalar. -/
theorem scalar_unitTauBar (i : Fin 2) :
    scalar ((pointedDatum b g c).unitTauBar i) = (((c ^ 2)⁻¹ : kˣ) : k) := by
  rw [(PointedLines.scalar_unit_tau i).2]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp [scalar_lineObject_tauBar_zero, scalar_lineObject_tauBar_one, bichar_zero_left,
    bichar_zero_right]

/-- The datum on a line is simple. -/
theorem isSimple_pointedDatum : (pointedDatum b g c).IsSimple := by
  refine ⟨fun hz => ?_, fun f _ _ _ => ⟨scalar f, hom_ext ?_⟩⟩
  · exact one_ne_zero (α := k) (congrArg scalar (hz.eq_of_src (𝟙 _) 0))
  · show scalar f = scalar f * 1
    rw [_root_.mul_one]

/-- Every object on a line crosses the first sheet by the inverse of `b(g, h) c²`: the scalars of
the example are forced. -/
theorem scalar_tau_zero_mul (X : (pointedDatum b g c).CrossingObject)
    (hX : scalar (X.tau 0) ≠ 0) :
    scalar (X.tau 0) * b.toFun g X.X.deg * (c : k) ^ 2 = 1 := by
  have e := congrArg scalar X.slide_fst
  simp only [
    scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom, scalar_associator_hom,
    scalar_associator_inv, scalar_leftUnitor_inv, scalar_braiding_inv, _root_.one_mul,
    _root_.mul_one, scalar_datum_one, actLeftBy, scalar_datum_actLeft, scalar_datum_psi,
    scalar_datum_alpha, deg_datum_T, SpecialOrbifoldDatum.weightLeft] at e
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at e
  have hq := (b.toFun g g).ne_zero
  have hp := (b.toFun g X.X.deg).ne_zero
  have hc := c.ne_zero
  field_simp at e
  linear_combination -e

/-- Over `ℤ/7`, with `g = 1`, `q = 2` and trivial weight, no object on the line `1` has the first
crossing `2`. -/
theorem not_tau_eq_two (X : (pointedDatum bicharThree 1 1).CrossingObject) (hX : X.X.deg = 1) :
    scalar (X.tau 0) ≠ 2 := by
  intro e
  have e' := scalar_tau_zero_mul bicharThree 1 1 X (by rw [e]; decide)
  rw [e, hX] at e'
  revert e'
  decide

/-- The square root of the dimension is not changed by a datum on a line: `φ⁴ tr ψ⁴ = 1`. -/
theorem sqrtDim_pointedDatum (r : k) : (pointedDatum b g c).sqrtDim r = r := by
  have e : TensorCat.endScalar k (TensorCat.ribbonTrace (Pointed.quadraticTwist b)
      ((pointedDatum b g c).psi.hom ≫ (pointedDatum b g c).psi.hom ≫
        (pointedDatum b g c).psi.hom ≫ (pointedDatum b g c).psi.hom)) = (c : k) ^ 4 := by
    rw [Pointed.endScalar_eq_scalar]
    simp only [ribbonTrace, quantumTraceB, drinfeldMorphism, scalar_comp, scalar_whiskerLeft,
      scalar_whiskerRight,
      scalar_datum_psi, scalar_coevaluation, scalar_evaluation,
      scalar_associator_inv, scalar_leftUnitor_hom,
      scalar_braiding_hom, deg_datum_A,
      deg_rightDual, Pointed.quadraticTwist, Bicharacter.quadratic,
      scalar_autOfUnits_hom_app, neg_zero, bichar_zero_right, Units.val_one,
      _root_.one_mul, _root_.mul_one]
    ring_nf
    show (c : k) ^ 4 * 1 = _
    rw [_root_.mul_one]
  rw [SpecialOrbifoldDatum.sqrtDim, e, show (pointedDatum b g c).phi = c⁻¹ from rfl,
    Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 4 c.ne_zero), div_one]

/-- In a structure of bubble diagrams the map onto the product over `A` is not zero: it is a
coequaliser and a line is not zero. -/
theorem scalar_mu_ne_zero [MonoidalCategory (pointedDatum b g c).CrossingObject]
    [BraidedCategory (pointedDatum b g c).CrossingObject]
    [RightRigidCategory (pointedDatum b g c).CrossingObject]
    (θ' : 𝟭 (pointedDatum b g c).CrossingObject ≅ 𝟭 (pointedDatum b g c).CrossingObject)
    (L : (SpecialOrbifoldDatum.CrossingObject.forget (pointedDatum b g c)).LaxMonoidal)
    (hL : (pointedDatum b g c).IsCanonicalStructure θ' L)
    (X Y : (pointedDatum b g c).CrossingObject) :
    scalar (L.μ X Y) ≠ 0 := by
  let := L
  intro h
  obtain ⟨hu⟩ := (hL.isTensorOver X Y).isCoequalizer
  have e : 𝟙 (X ⊗ Y).X = 0 := Limits.Cofork.IsColimit.hom_ext hu (hom_ext (by
    show scalar (L.μ X Y) * scalar (𝟙 (X ⊗ Y).X) = scalar (L.μ X Y) * _
    rw [h, zero_mul, zero_mul]))
  exact one_ne_zero (α := k) (congrArg scalar e)

/-- For the datum of weight `3` on the unit line over `ℤ/7` every pair of objects braids by `1`:
the weights of the regions and `φ²` cancel. -/
theorem scalar_bubbleBraiding_unit
    (X Y : (pointedDatum bicharOne 0 (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)).CrossingObject) :
    scalar (SpecialOrbifoldDatum.CrossingObject.bubbleBraiding X Y) = (1 : ZMod 7) := by
  let D := pointedDatum bicharOne 0 (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)
  have hη : scalar η[D.A] = (1 : ZMod 7) := rfl
  have hΔ : scalar Δ[D.A] = (1 : ZMod 7) := scalar_unit_comul bicharOne
  have hψ : scalar D.psi.hom = (3 : ZMod 7) := rfl
  have hψ' : scalar D.psi.inv = (5 : ZMod 7) := rfl
  have hl : scalar D.bimodule.actLeft = (1 : ZMod 7) := rfl
  have ha : scalar D.alpha = (4 : ZMod 7) := by decide
  have hT : ∀ i, scalar (D.actAt i) = (1 : ZMod 7) := by decide
  have hr : ∀ Z : D.CrossingObject, scalar Z.bimodule.actRight = (1 : ZMod 7) := fun Z => by
    simpa [hη] using congrArg scalar Z.bimodule.actRight_one
  have hb : ∀ x y : ZMod 3, bicharOne.toFun x y = 1 := fun _ _ => rfl
  have hτ : ∀ (Z : D.CrossingObject) (i : Fin 2),
      scalar (Z.tau i) = (4 : ZMod 7) ∧ scalar (Z.tauBar i) = (4 : ZMod 7) := by
    intro Z i
    have h0 := congrArg scalar Z.slide_fst
    have h1 := congrArg scalar Z.slide_third
    have h2 := congrArg scalar (Z.tau_tauBar i)
    simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_inv, scalar_rightUnitor_inv,
      scalar_braiding_hom, scalar_braiding_inv, hb, Units.val_one, inv_one, contraction, actLeftBy,
      actRightBy, SpecialOrbifoldDatum.weightLeft, SpecialOrbifoldDatum.weightLeftInv,
      SpecialOrbifoldDatum.weightAt, hη, hΔ, hψ, hψ', hl, hT, hr, ha, _root_.mul_one,
      _root_.one_mul] at h0 h1 h2
    generalize scalar (Z.tauBar i) = y at h2 ⊢
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · generalize scalar (Z.tau 0) = x at h0 h2 ⊢
      revert h0 h2 x y; decide
    · generalize scalar (Z.tau 1) = x at h1 h2 ⊢
      revert h1 h2 x y; decide
  rw [SpecialOrbifoldDatum.CrossingObject.bubbleBraiding, Pointed.scalar_smul,
    show (D.phi : (ZMod 7)ˣ) ^ 2 = ⟨4, 2, by decide, by decide⟩ from by decide]
  simp [monoidalComp, MonoidalCoherence.iso, evaluationTwisted, SpecialOrbifoldDatum.weightAt,
    actRightBy, hη, hψ, hr, (hτ X _).1, (hτ Y _).1, (hτ X _).2, (hτ Y _).2,
    hb, Pointed.quadraticTwist, Bicharacter.quadratic, D]
  decide

/-- A morphism of the category between lines is any scalar between equal degrees: `Hom` keeps all
of them, and the forgetful functor, which is faithful, sends them back. -/
theorem exists_hom_line (h : G) (x : k) :
    ∃ f : SpecialOrbifoldDatum.CrossingObject.Hom (lineObject b g c h) (lineObject b g c h),
      scalar ((SpecialOrbifoldDatum.CrossingObject.forget (pointedDatum b g c)).map f) = x := by
  refine ⟨⟨ofScalar x rfl, hom_ext ?_, hom_ext ?_, fun i => hom_ext ?_⟩, rfl⟩
  · simp [scalar_trivial_actLeft, lineObject]
  · simp [scalar_trivial_actRight, lineObject]
  · simp [mul_comm]

/-- The forgetful functor is faithful and forgets the crossings. -/
theorem forget_lineObject (h : G) :
    (SpecialOrbifoldDatum.CrossingObject.forget (pointedDatum b g c)).obj (lineObject b g c h) =
        ⟨h⟩ ∧
      (SpecialOrbifoldDatum.CrossingObject.forget (pointedDatum b g c)).Faithful :=
  ⟨rfl, ⟨fun e => Subtype.ext e⟩⟩

/-- A scalar between different lines is no morphism but zero. -/
theorem hom_eq_zero {h h' : G} (hne : h ≠ h')
    (f : SpecialOrbifoldDatum.CrossingObject.Hom (lineObject b g c h) (lineObject b g c h')) :
    f.1 = 0 :=
  hom_ext (scalar_eq_zero f.1 hne)

section GroupTwo

open SLnSkein RelationModel

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- Over the datum of `ℤ/2`, whose algebra has rank two, both shifted bimodules are objects, with
crossings that tell the two sheets apart. -/
theorem exists_object_two (c : Fin 2) :
    ∃ X : twoDatum.CrossingObject, X.X = twoAlg ∧ HEq X.bimodule (shiftBimodule c) ∧
      HEq X.tau (shiftTau c) ∧ HEq X.tauBar (shiftTauBar c) :=
  ⟨shiftObject c, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- The crossings of the unit are those of the bimodule shifted by `0`. -/
theorem unitTau_two (i : Fin 2) :
    twoDatum.unitTau i = shiftTau 0 i ∧ twoDatum.unitTauBar i = shiftTauBar 0 i := by
  constructor
  all_goals obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals apply eq_of_isRel
  all_goals repeat' (first
    | exact isRel_rel _
    | exact isRel_id _
    | exact isRel_associator_hom _ _ _
    | exact isRel_associator_inv _ _ _
    | exact isRel_leftUnitor_inv _
    | exact isRel_rightUnitor_inv _
    | apply IsRel.comp
    | apply IsRel.whiskerLeft
    | apply IsRel.whiskerRight
    | apply IsRel.tensor)
  all_goals dsimp only [twoDatum]
  all_goals decide +kernel

/-- Multiplication by the function `(1, 2)` is an endomorphism of the bimodule `A`. -/
theorem weight_endomorphism_two :
    twoAlg ◁ (rel fun i : Fin 2 => Multiset.replicate (i.val + 1) i : twoAlg ⟶ twoAlg) ≫
        (shiftBimodule 0).actLeft =
      (shiftBimodule 0).actLeft ≫ rel fun i : Fin 2 => Multiset.replicate (i.val + 1) i := by
  apply eq_of_isRel
  all_goals repeat' (first
    | exact isRel_rel _
    | exact isRel_id _
    | apply IsRel.comp
    | apply IsRel.whiskerLeft)
  all_goals decide +kernel

/-- Multiplication by the function `(1, 2)` does not commute with the crossings, so it is no
morphism of objects, though it is one of bimodules. -/
theorem not_hom_two :
    ¬ ∃ f : SpecialOrbifoldDatum.CrossingObject.Hom (shiftObject 0) (shiftObject 0),
      f.1 = (rel fun i : Fin 2 => Multiset.replicate (i.val + 1) i : twoAlg ⟶ twoAlg) := by
  rintro ⟨⟨f, h⟩, rfl⟩
  have h' := h.2.2 0
  revert h'
  show _ ≠ _
  apply ne_of_isRel
  all_goals repeat' (first
    | exact isRel_rel _
    | exact isRel_id _
    | apply IsRel.comp
    | apply IsRel.whiskerLeft
    | apply IsRel.whiskerRight)
  all_goals dsimp only [shiftObject, twoDatum]
  all_goals decide +kernel

/-- So the forgetful functor is not full: that bimodule endomorphism is no image of it. -/
theorem not_forget_map_two :
    ¬ ∃ f : shiftObject 0 ⟶ shiftObject 0,
      (SpecialOrbifoldDatum.CrossingObject.forget twoDatum).map f =
        (rel fun i : Fin 2 => Multiset.replicate (i.val + 1) i : twoAlg ⟶ twoAlg) := by
  rintro ⟨f, h⟩
  exact not_hom_two ⟨f, h⟩

/-- The indicator endomorphism at `x`. -/
abbrev point (x : Fin 2) : twoAlg ⟶ twoAlg := rel fun i : Fin 2 => if i = x then {i} else 0

/-- Through the first sheet the indicator of `x` keeps the pairs with first entry `x`. -/
theorem right_point (x : Fin 2) :
    IsRel (actRightBy (twoDatum.actAt 0) (point x) : twoLine ⟶ twoLine)
      fun t : Fin 2 × Fin 2 => if t.1 = x then {t} else 0 := by
  simp only [SpecialOrbifoldDatum.actAt, SpecialOrbifoldDatum.actFst, actFactorFst, actRightBy,
    Matrix.cons_val_zero]
  unfold IsRel
  apply eq_of_isRel
  all_goals repeat' (first
    | exact isRel_rel _
    | exact isRel_id _
    | exact isRel_leftUnitor_inv _
    | exact isRel_rightUnitor_inv _
    | apply IsRel.comp
    | apply IsRel.whiskerLeft
    | apply IsRel.whiskerRight)
  all_goals dsimp only [twoDatum]
  all_goals revert x
  all_goals decide +kernel

/-- From the left it keeps the pairs with sum `x`. -/
theorem left_point (x : Fin 2) :
    IsRel (actLeftBy twoDatum.bimodule.actLeft (point x) : twoLine ⟶ twoLine)
      fun t : Fin 2 × Fin 2 => if t.1 + t.2 = x then {t} else 0 := by
  simp only [actLeftBy]
  unfold IsRel
  apply eq_of_isRel
  all_goals repeat' (first
    | exact isRel_rel _
    | exact isRel_id _
    | exact isRel_leftUnitor_inv _
    | exact isRel_rightUnitor_inv _
    | apply IsRel.comp
    | apply IsRel.whiskerLeft
    | apply IsRel.whiskerRight)
  all_goals dsimp only [twoDatum]
  all_goals revert x
  all_goals decide +kernel

/-- The action of an element is linear in it. -/
theorem actBy_add_smul {C : Type 1} [Category.{0} C] [MonoidalCategory C] [Preadditive C]
    [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A M : C} [MonObj A] (a b : ℂ)
    (l : A ⊗ M ⟶ M) (r : M ⊗ A ⟶ M) (p q : A ⟶ A) :
    actRightBy r (a • p + b • q) = a • actRightBy r p + b • actRightBy r q ∧
      actLeftBy l (a • p + b • q) = a • actLeftBy l p + b • actLeftBy l q := by
  simp [actRightBy, actLeftBy, MonoidalPreadditive.whiskerLeft_add,
    MonoidalPreadditive.add_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight]

/-- The datum of `ℤ/2` is simple: an endomorphism of `A` is a function, and it acts on the pair
`(0, 1)` by its value at `1` from the left and at `0` through the first sheet. -/
theorem isSimple_two : twoDatum.IsSimple := by
  refine ⟨fun hz => ?_, fun f hl _ hT => ?_⟩
  · have := congrFun (congrFun (hz.eq_of_src (𝟙 twoAlg : twoAlg ⟶ twoAlg) 0) 0) 0
    rw [RMat.id_apply] at this
    exact one_ne_zero (if_pos rfl ▸ this)
  change twoAlg ⟶ twoAlg at f
  have e : ∀ i j : Fin 2, i ≠ j → f i j = 0 := by
    intro i j hij
    have h := congrFun (congrFun hl (i, i)) j
    change (mulRel (Fin 2) ≫ f : twoAlg ⊗ twoAlg ⟶ twoAlg) (i, i) j =
      ((twoAlg ◁ f) ≫ mulRel (Fin 2) : twoAlg ⊗ twoAlg ⟶ twoAlg) (i, i) j at h
    revert h
    simp only [RMat.comp_apply, RMat.sum_tensorObj, RMat.whiskerLeft_apply, mulRel, rel,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp_all
  have hf : f = f 0 0 • point 0 + f 1 1 • point 1 := by
    ext i j
    rw [RMat.add_apply, RMat.smul_apply, RMat.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [point, rel, e]
  have h := congrFun (congrFun (hT 0) (0, 1)) (0, 1)
  change (actRightBy (twoDatum.actAt 0) f : twoLine ⟶ twoLine) (0, 1) (0, 1) =
    (actLeftBy twoDatum.bimodule.actLeft f : twoLine ⟶ twoLine) (0, 1) (0, 1) at h
  have hr := actBy_add_smul (A := twoAlg) (M := twoLine) (f 0 0) (f 1 1) twoDatum.bimodule.actLeft
    (twoDatum.actAt 0) (point 0) (point 1)
  have h := ((congrFun (congrFun ((congrArg (actRightBy (M := twoLine) (A := twoAlg)
      (twoDatum.actAt 0)) hf).trans hr.1) (0, 1)) (0, 1)).symm.trans h).trans
    (congrFun (congrFun ((congrArg (actLeftBy (M := twoLine) (A := twoAlg)
      twoDatum.bimodule.actLeft) hf).trans hr.2) (0, 1)) (0, 1))
  have h' : f 0 0 = f 1 1 := by
    let R (x : Fin 2) : twoLine ⟶ twoLine := rel fun t : Fin 2 × Fin 2 => if t.1 = x then {t} else 0
    let L (x : Fin 2) : twoLine ⟶ twoLine :=
      rel fun t : Fin 2 × Fin 2 => if t.1 + t.2 = x then {t} else 0
    have h'' : f 0 0 * R 0 (0, 1) (0, 1) + f 1 1 * R 1 (0, 1) (0, 1) =
        f 0 0 * L 0 (0, 1) (0, 1) + f 1 1 * L 1 (0, 1) (0, 1) :=
      let ev (P Q : twoLine ⟶ twoLine) : ℂ := f 0 0 * P (0, 1) (0, 1) + f 1 1 * Q (0, 1) (0, 1)
      ((congrArg₂ ev (right_point 0) (right_point 1)).symm.trans h).trans
        (congrArg₂ ev (left_point 0) (left_point 1))
    simpa [R, L, rel] using h''
  refine ⟨f 0 0, ?_⟩
  change f = f 0 0 • 𝟙 twoAlg
  ext i j
  rw [RMat.smul_apply, RMat.id_apply]
  fin_cases i <;> fin_cases j <;> simp [e, h']

/-- The datum of two points, a direct sum of two trivial data, is not simple. -/
theorem not_isSimple_points : ¬ pointDatum.IsSimple :=
  pointDatum_not_isSimple

/-- On the datum of `ℤ/2` the square root of the dimension doubles: `φ⁴` is `1/4` and the
trace of `ψ⁴ = 1` is the rank `2` of `A`. -/
theorem sqrtDim_two (r : ℂ) : twoDatum.sqrtDim r = 2 * r := by
  have h : (TensorCat.ribbonTrace (Iso.refl (𝟭 HMat))
      (𝟙 twoAlg ≫ 𝟙 twoAlg ≫ 𝟙 twoAlg ≫ 𝟙 twoAlg) : 𝟙_ HMat ⟶ 𝟙_ HMat) =
      (2 : ℂ) • 𝟙 (𝟙_ HMat) := by
    simp only [ribbonTrace, quantumTraceB, drinfeldMorphism]
    apply eq_of_isRel
    all_goals repeat' (first
      | exact isRel_id _
      | exact isRel_associator_inv _ _ _
      | exact isRel_leftUnitor_hom _
      | exact isRel_rightUnitor_inv _
      | exact isRel_braiding_hom _ _
      | exact isRel_coevaluation _
      | exact isRel_evaluation _
      | exact isRel_twist _
      | apply IsRel.comp
      | apply IsRel.whiskerLeft
      | apply IsRel.whiskerRight
      | exact IsRel.smul 2 2 (by norm_num) (isRel_id _))
    all_goals decide +kernel
  have hu : ∀ a : ℂ, a • 𝟙 (𝟙_ HMat) = (2 : ℂ) • 𝟙 (𝟙_ HMat) → a = 2 := fun a ha => by
    have := congrFun (congrFun ha PUnit.unit) PUnit.unit
    simpa [RMat.smul_apply, RMat.id_apply] using this
  have e : TensorCat.endScalar ℂ (TensorCat.ribbonTrace (Iso.refl (𝟭 HMat))
      (𝟙 twoAlg ≫ 𝟙 twoAlg ≫ 𝟙 twoAlg ≫ 𝟙 twoAlg)) = 2 := by
    have hex : ∃! a : ℂ, a • 𝟙 (𝟙_ HMat) = _ := ⟨2, h.symm, fun a ha => hu a (ha.trans h)⟩
    rw [TensorCat.endScalar, dif_pos hex]
    exact hu _ (hex.choose_spec.1.trans h)
  have hp : ((twoPhi ^ 4 : ℂˣ) : ℂ) = 4⁻¹ := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    simp [twoPhi, inv_pow, ← Complex.ofReal_pow]
    norm_num
  change r / (((twoPhi ^ 4 : ℂˣ) : ℂ) * TensorCat.endScalar ℂ (TensorCat.ribbonTrace
    (Iso.refl (𝟭 HMat)) (𝟙 twoAlg ≫ 𝟙 twoAlg ≫ 𝟙 twoAlg ≫ 𝟙 twoAlg))) = 2 * r
  rw [e, hp]
  ring

end GroupTwo

end DefectTQFT.CrossingCategorySanity

section Pointed

open CategoryTheory MonoidalCategory TensorCat

namespace DefectTQFT.CrossingCategorySanity

open DefectTQFT.SpecialDatumSanity TensorCat.Pointed

universe v u

attribute [local instance] FrobeniusObj.instTensorUnit Pointed.fact_prime_seven
  PointedLines.monoidal PointedLines.braided PointedLines.rigid

variable {G : Type u} [AddCommGroup G] {k : Type v} [Field k] (b : Bicharacter G k) (g : G)
  (c : kˣ)

/-- For every bicharacter, line and weight the category of the datum on the line `g` has the
structure of the bubble diagrams: the tensor product of the lines, the braiding `b`, the dual
`-h` and the twist `q(h) = b(h, h)`. -/
theorem isCanonicalStructure_pointedDatum :
    (pointedDatum b g c).IsCanonicalStructure (PointedLines.twist b g c) PointedLines.lax :=
  PointedLines.canonical

/-- That category is spherical: its twist is a ribbon structure. -/
theorem isRibbon_twist : IsRibbon (PointedLines.twist b g c) :=
  PointedLines.isRibbon_twist

/-- So a structure of the bubble diagrams exists on that category. -/
theorem exists_isCanonicalStructure_line :
    ∃ (_ : MonoidalCategory (pointedDatum b g c).CrossingObject)
      (_ : BraidedCategory (pointedDatum b g c).CrossingObject)
      (_ : RightRigidCategory (pointedDatum b g c).CrossingObject)
      (θ' : 𝟭 (pointedDatum b g c).CrossingObject ≅ 𝟭 (pointedDatum b g c).CrossingObject)
      (L : (SpecialOrbifoldDatum.CrossingObject.forget (pointedDatum b g c)).LaxMonoidal),
      (pointedDatum b g c).IsCanonicalStructure θ' L :=
  ⟨_, _, _, _, _, isCanonicalStructure_pointedDatum b g c⟩

/-- Its braiding is not the identity: over `ℤ/7` the line `1` braids with itself by `2`. -/
theorem scalar_braiding_line :
    Pointed.scalar (β_ (lineObject bicharThree 1 1 1) (lineObject bicharThree 1 1 1)).hom.1 = 2 := by
  decide

/-- With the inverse twist it is not the structure of the bubble diagrams: the second evaluation
on the line `1` over `ℤ/7` would be `q⁻¹ b(1, -1) = 2` instead of `q b(1, -1) = 1`. -/
theorem not_isCanonicalStructure_inverseTwist :
    ¬ (pointedDatum bicharThree 1 1).IsCanonicalStructure
      (PointedLines.autOfUnits fun h => (bicharThree.quadratic h)⁻¹) PointedLines.lax := fun h => by
  obtain ⟨d, -, -, h1, -, h2, -⟩ := h.duality (lineObject bicharThree 1 1 1)
  have e1 := congrArg Pointed.scalar h1
  have e2 := congrArg Pointed.scalar h2
  change (1 : ZMod 7) * 1 = Pointed.scalar d.hom *
    (Pointed.scalar (lineObject bicharThree 1 1 1).capLeft *
      Pointed.scalar ((pointedDatum bicharThree 1 1).unitComparison PointedLines.lax)) at e1
  change (1 : ZMod 7) * (4 * (4 * 1)) = Pointed.scalar d.hom *
    (Pointed.scalar (lineObject bicharThree 1 1 1).capRight *
      Pointed.scalar ((pointedDatum bicharThree 1 1).unitComparison PointedLines.lax)) at e2
  rw [(PointedLines.scalar_caps _).1, PointedLines.scalar_unitComparison] at e1
  have hd : Pointed.scalar d.hom = (1 : ZMod 7) := by simpa using e1.symm
  rw [(PointedLines.scalar_caps _).2.2.1, PointedLines.scalar_unitComparison, hd] at e2
  revert e2
  decide

/-- The trace formula `tr(f) = tr_C(ω² f) / tr(ψ⁴)`, with `ω` the two actions of `ψ`. -/
theorem trace_formula_line {X : (pointedDatum b g c).CrossingObject} (f : X ⟶ X) :
    let ω := actLeftBy X.bimodule.actLeft (pointedDatum b g c).psi.hom ≫
      actRightBy X.bimodule.actRight (pointedDatum b g c).psi.hom
    let ψ := (pointedDatum b g c).psi.hom
    Pointed.scalar (ribbonTrace (PointedLines.twist b g c) f).1 =
      Pointed.scalar (ribbonTrace (Pointed.quadraticTwist b) (f.1 ≫ ω ≫ ω)) /
        Pointed.scalar (ribbonTrace (Pointed.quadraticTwist b) (ψ ≫ ψ ≫ ψ ≫ ψ)) := by
  intro ω ψ
  have hc := c.ne_zero
  rw [PointedLines.scalar_ribbonTrace, Pointed.scalar_ribbonTrace, Pointed.scalar_ribbonTrace]
  simp [ω, ψ, actLeftBy, actRightBy, PointedLines.scalar_actLeft, PointedLines.scalar_actRight,
    scalar_datum_one, scalar_datum_psi, deg_datum_A, Pointed.quadraticTwist, Bicharacter.quadratic,
    b.neg_right, bichar_zero_left]

/-- Every object is one line, so the dimension of the category is the number of lines, as each has
dimension `1`; its square root is `D_C / (φ⁴ tr ψ⁴)`. -/
theorem sqrtDim_sq_eq_sum [Fintype G] (r : k) (hr : r ^ 2 = Fintype.card G) :
    (∀ X : (pointedDatum b g c).CrossingObject,
        ∃! h : G, Nonempty (X ≅ lineObject b g c h)) ∧
      (pointedDatum b g c).sqrtDim r ^ 2 =
        ∑ h : G,
          Pointed.scalar (ribbonDim (PointedLines.twist b g c) (lineObject b g c h)).1 ^ 2 := by
  refine ⟨PointedLines.existsUnique_line, ?_⟩
  have e : ∀ h : G,
      Pointed.scalar (ribbonDim (PointedLines.twist b g c) (lineObject b g c h)).1 = 1 :=
    fun h => PointedLines.scalar_ribbonTrace _
  simp [e, sqrtDim_pointedDatum, hr]

/-- Every two objects of the category of the datum on a line braid as their lines do. -/
theorem scalar_bubbleBraiding_eq (X Y : (pointedDatum b g c).CrossingObject) :
    scalar (SpecialOrbifoldDatum.CrossingObject.bubbleBraiding X Y) =
      (b.toFun X.X.deg Y.X.deg : k) := by
  let e (X : (pointedDatum b g c).CrossingObject) : X ≅ lineObject b g c X.X.deg :=
    PointedLines.isoLine 1 rfl
  have he (X : (pointedDatum b g c).CrossingObject) : scalar (e X).hom.1 = (1 : k) := rfl
  have n := congrArg scalar
    (SpecialOrbifoldDatum.CrossingObject.bubbleBraiding_natural (e X).hom (e Y).hom)
  simpa [scalar_tensorHom, scalar_bubbleBraiding, he] using n.symm

/-- For the datum on a line a bimodule carries exactly one pair of crossings, so forgetting them
is an equivalence and has a functor adjoint on both sides, the pipe functor of this datum. -/
theorem forget_pointedDatum_biadjoint :
    (SpecialOrbifoldDatum.CrossingObject.forget (pointedDatum b g c)).IsEquivalence ∧
      ∃ P : Pointed b ⥤ (pointedDatum b g c).CrossingObject,
        Nonempty (P ⊣ SpecialOrbifoldDatum.CrossingObject.forget (pointedDatum b g c)) ∧
          Nonempty (SpecialOrbifoldDatum.CrossingObject.forget (pointedDatum b g c) ⊣ P) := by
  have := PointedLines.forget_isEquivalence (b := b) (g := g) (c := c)
  let E := (SpecialOrbifoldDatum.CrossingObject.forget (pointedDatum b g c)).asEquivalence
  exact ⟨this, E.inverse, ⟨E.symm.toAdjunction⟩, ⟨E.toAdjunction⟩⟩

end DefectTQFT.CrossingCategorySanity

end Pointed

section Toric

open CategoryTheory MonoidalCategory TensorCat

namespace DefectTQFT.CrossingCategorySanity

open SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject FurtherTheory RelationModel SLnSkein

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- Over the datum of `ℤ/2` there are four objects on the algebra, of a flux `c` and a charge `s`,
on which the double bubble is the projector onto the product over the algebra times the sign of
moving the charge of each around the flux of the other. -/
theorem exists_doubleBubble_two : ∃ X : Fin 2 → Fin 2 → twoDatum.CrossingObject, ∀ c s c' s',
    (forget twoDatum).obj (X c s) = twoAlg ∧
      bubbleBraiding (X c s) (X c' s') ≫ bubbleBraiding (X c' s') (X c s) =
        ((-1) ^ (c.val * s'.val + s.val * c'.val) : ℂ) •
          contraction (X c s).bimodule.actRight (X c' s').bimodule.actLeft := by
  refine ⟨chargedObject, fun c s c' s' => ⟨rfl, ?_⟩⟩
  rw [bubbleBraiding_bubbleBraiding_chargedObject, Int.cast_mul, cast_chargeSign, cast_chargeSign,
    ← pow_add, add_comm, _root_.mul_comm s'.val]

/-- Over the datum of `ℤ/2` a charge that crosses over a flux changes the sign of the bubble. -/
theorem bubbleBraiding_charged (c s c' s' : Fin 2) :
    bubbleBraiding (chargedObject c s) (chargedObject c' s') =
      ((-1) ^ (s.val * c'.val) : ℂ) •
        bubbleBraiding (chargedObject c 0) (chargedObject c' 0) := by
  rw [bubbleBraiding_chargedObject, bubbleBraiding_chargedObject, ← cast_chargeSign]
  refine RMat.hom_ext fun i j => ?_
  change _ = (chargeSign s c' : ℂ) * weighted _ i j
  simp only [weighted_apply]
  split_ifs <;> simp [chargeSign]

/-- The category of the datum of `ℤ/2` has the structure of the bubble diagrams, and with it it is
modular. -/
theorem exists_isCanonicalStructure_two : ∃ (_ : MonoidalCategory twoDatum.CrossingObject)
    (_ : BraidedCategory twoDatum.CrossingObject) (_ : RightRigidCategory twoDatum.CrossingObject)
    (θ' : 𝟭 twoDatum.CrossingObject ≅ 𝟭 twoDatum.CrossingObject)
    (L : (forget twoDatum).LaxMonoidal), twoDatum.IsCanonicalStructure θ' L ∧ IsModular ℂ θ' := by
  obtain ⟨M, B, R, θ', L, hL, hm, -⟩ := Orbifold.exists_isCanonicalStructure_isModular
    isModular_hMat isSimple_two (r := 1) (by rw [premodularDim_hMat, one_pow])
  exact ⟨M, B, R, θ', L, hL, hm⟩

/-- The category of the datum of `ℤ/2` is the toric code. In every structure of the bubble diagrams
the simple objects are a flux `c` with a charge `s`, these add, a charge that moves around a flux
changes its sign, and the twist is the sign of the flux with the charge. -/
theorem exists_toricCode [MonoidalCategory twoDatum.CrossingObject]
    [BraidedCategory twoDatum.CrossingObject] [RightRigidCategory twoDatum.CrossingObject]
    {θ' : 𝟭 twoDatum.CrossingObject ≅ 𝟭 twoDatum.CrossingObject}
    {L : (forget twoDatum).LaxMonoidal} (hL : twoDatum.IsCanonicalStructure θ' L) :
    ∃ X : Fin 2 → Fin 2 → twoDatum.CrossingObject,
      (∀ Y : twoDatum.CrossingObject, Simple Y ↔ ∃ c s, Nonempty (Y ≅ X c s)) ∧
      ∀ c s c' s', (Nonempty (X c s ≅ X c' s') ↔ c = c' ∧ s = s') ∧
        Nonempty (X c s ⊗ X c' s' ≅ X (c + c') (s + s')) ∧
        (β_ (X c s) (X c' s')).hom ≫ (β_ (X c' s') (X c s)).hom =
          ((-1) ^ (c.val * s'.val + s.val * c'.val) : ℂ) • 𝟙 _ ∧
        θ'.hom.app (X c s) = ((-1) ^ (c.val * s.val) : ℂ) • 𝟙 (X c s) := by
  refine ⟨chargedObject, simple_iff_exists_iso_chargedObject, fun c s c' s' =>
    ⟨nonempty_iso_chargedObject_iff, nonempty_tensor_chargedObject hL c s c' s', ?_, ?_⟩⟩
  · rw [braiding_braiding_chargedObject hL, Int.cast_mul, cast_chargeSign, cast_chargeSign,
      ← pow_add, add_comm, _root_.mul_comm s'.val]
  · rw [twist_chargedObject hL, cast_chargeSign, _root_.mul_comm s.val]
    rfl

/-- Over the datum of `ℤ/2` the pipe functor is no equivalence: every simple object has a plane of
morphisms to the pipe of the unit. -/
theorem exists_pipeFunctor_two : ∃ P : HMat ⥤ twoDatum.CrossingObject,
    Nonempty (P ⊣ forget twoDatum) ∧ Nonempty (forget twoDatum ⊣ P) ∧
      ∀ X : twoDatum.CrossingObject, Simple X → Module.finrank ℂ (X ⟶ P.obj (𝟙_ HMat)) = 2 := by
  refine ⟨Orbifold.pipeFunctor twoDatum, Orbifold.nonempty_pipe_forget twoDatum,
    ⟨Orbifold.forgetPipeAdjunction twoDatum⟩, fun X hX => ?_⟩
  obtain ⟨c, s, ⟨e⟩⟩ := exists_iso_chargedObject X
  rw [(Linear.homCongr ℂ e (Iso.refl _)).finrank_eq]
  refine (Orbifold.pipeHomEquiv twoDatum (𝟙_ HMat) (chargedObject c s)).finrank_eq.trans ?_
  change Module.finrank ℂ (Matrix (Fin 2) PUnit ℂ) = 2
  simp [Module.finrank_matrix]

end DefectTQFT.CrossingCategorySanity

end Toric

section General

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory TensorCat

namespace DefectTQFT.CrossingCategorySanity

open SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject FurtherTheory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

/-- A product over `A` of two objects of `C_A`: a universal balanced map onto an object that has the
crossings of the pair. -/
structure Product (X Y : D.CrossingObject) where
  /-- The product. -/
  obj : D.CrossingObject
  /-- The map onto the product. -/
  map : X.X ⊗ Y.X ⟶ obj.X
  isTensorOver : X.bimodule.IsTensorOver Y.bimodule obj.bimodule map
  map_tau (i : Fin 2) : map ▷ D.T ≫ obj.tau i = pairTau X Y i ≫ D.T ◁ map

/-- The crossings of a product over `A` determine its crossings back: these are those of the pair. -/
theorem map_tauBar [IsIdempotentComplete C] {X Y : D.CrossingObject} (P : Product X Y)
    (i : Fin 2) : D.T ◁ P.map ≫ P.obj.tauBar i = pairTauBar X Y i ≫ P.map ▷ D.T := by
  have h := P.isTensorOver
  have hb := h.condition
  rw [Category.assoc] at hb
  have e := pairProj_lift X Y P.map hb
    (by rw [actFirstLeft, Category.assoc, h.left_compat])
    (by rw [actSecondRight, Category.assoc, h.right_compat]) P.map_tau
  rw [← e, MonoidalCategory.whiskerLeft_comp, Category.assoc, tauBar_naturality,
    reassoc_of% (pairProj_tauBar X Y i), ← comp_whiskerRight]

/-- The diagram of the braiding of two objects is a map between their products over `A`: it gives
exactly one isomorphism of `C_A` between any two such products. -/
theorem existsUnique_braiding {X Y : D.CrossingObject} (P : Product X Y) (Q : Product Y X) :
    ∃! e : P.obj ≅ Q.obj, P.map ≫ (forget D).map e.hom = bubbleBraiding X Y ≫ Q.map :=
  Orbifold.existsUnique_braiding P.isTensorOver Q.isTensorOver P.map_tau Q.map_tau

/-- The diagram of the braiding is natural in both objects. -/
theorem bubbleBraiding_naturality {X X' Y Y' : D.CrossingObject} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((forget D).map f ⊗ₘ (forget D).map g) ≫ bubbleBraiding X' Y' =
      bubbleBraiding X Y ≫ ((forget D).map g ⊗ₘ (forget D).map f) :=
  bubbleBraiding_natural f g

/-- The diagram of the braiding is invertible on the products over `A`. -/
theorem exists_inverse_bubbleBraiding (X Y : D.CrossingObject) :
    ∃ b : Y.X ⊗ X.X ⟶ X.X ⊗ Y.X,
      bubbleBraiding X Y ≫ b = contraction X.bimodule.actRight Y.bimodule.actLeft ∧
        b ≫ bubbleBraiding X Y = contraction Y.bimodule.actRight X.bimodule.actLeft :=
  ⟨bubbleBraidingInv X Y, bubbleBraiding_inv X Y, bubbleBraidingInv_bubbleBraiding X Y⟩

/-- In a braided fusion category the forgetful functor has a functor adjoint on both sides, the pipe
functor. -/
theorem exists_pipeFunctor [IsAlgClosed k] [IsFusion k C] (D : SpecialOrbifoldDatum k θ) :
    ∃ P : C ⥤ D.CrossingObject, Nonempty (P ⊣ forget D) ∧ Nonempty (forget D ⊣ P) := by
  have := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k (C := C)
  exact ⟨Orbifold.pipeFunctor D, Orbifold.nonempty_pipe_forget D,
    ⟨Orbifold.forgetPipeAdjunction D⟩⟩

/-- The endomorphism `ω` of an object: the actions of `ψ` from both sides. -/
def omega (X : D.CrossingObject) : X.X ⟶ X.X :=
  actLeftBy X.bimodule.actLeft D.psi.hom ≫ actRightBy X.bimodule.actRight D.psi.hom

/-- The fourth power of `ψ`. -/
def psiFour (D : SpecialOrbifoldDatum k θ) : D.A ⟶ D.A :=
  D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom

/-- The trace of `ψ⁴` of a simple datum is not zero. -/
theorem trace_psiFour_ne_zero [IsAlgClosed k] [IsFusion k C] (hD : D.IsSimple) :
    endScalar k (ribbonTrace θ (psiFour D)) ≠ 0 :=
  hD.endScalar_psi_ne_zero

section Canonical

variable [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (forget D).LaxMonoidal}

/-- A datum is simple exactly when the unit of its category has one-dimensional endomorphisms. -/
theorem isSimple_iff_finrank_end_unit (hL : D.IsCanonicalStructure θ' L) :
    D.IsSimple ↔ Module.finrank k (𝟙_ D.CrossingObject ⟶ 𝟙_ D.CrossingObject) = 1 :=
  Orbifold.isSimple_iff_finrank_unit hL

/-- The trace formula of a simple datum: `tr(f) = tr_C(ω² f) / tr_C(ψ⁴)`. -/
theorem trace_formula [IsAlgClosed k] [IsFusion k C] (hL : D.IsCanonicalStructure θ' L)
    (hD : D.IsSimple) {X : D.CrossingObject} (f : X ⟶ X) :
    endScalar k (ribbonTrace θ' f) =
      endScalar k (ribbonTrace θ ((forget D).map f ≫ omega X ≫ omega X)) /
        endScalar k (ribbonTrace θ (psiFour D)) :=
  Orbifold.endScalar_ribbonTrace_eq_div hL hD f

/-- Every product over `A` of two objects is their product in a structure of the bubble diagrams. -/
theorem exists_tensor_iso (hL : D.IsCanonicalStructure θ' L) {X Y : D.CrossingObject}
    (P : Product X Y) : ∃ e : X ⊗ Y ≅ P.obj, L.μ X Y ≫ (forget D).map e.hom = P.map :=
  Orbifold.exists_tensor_iso hL P.isTensorOver P.map_tau

/-- The product, the braiding and the duals of a structure of the bubble diagrams determine its
twist. -/
theorem twist_unique {θ'' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
    (h : D.IsCanonicalStructure θ' L) (h' : D.IsCanonicalStructure θ'' L) : θ' = θ'' :=
  Orbifold.twist_unique h h'

end Canonical

end DefectTQFT.CrossingCategorySanity

end General

section Modular

open CategoryTheory MonoidalCategory TensorCat

namespace DefectTQFT.CrossingCategorySanity

open SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject FurtherTheory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type v} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

/-- The category of every simple datum in a braided fusion category has the structure of the bubble
diagrams. -/
theorem exists_isCanonicalStructure [IsFusion k C] (hD : D.IsSimple) :
    ∃ (_ : MonoidalCategory D.CrossingObject) (_ : BraidedCategory D.CrossingObject)
      (_ : RightRigidCategory D.CrossingObject) (θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject)
      (L : (forget D).LaxMonoidal), D.IsCanonicalStructure θ' L :=
  Orbifold.exists_isCanonicalStructure hD

/-- In a modular category it is modular again, and the square of `D_C / (φ⁴ tr ψ⁴)` is its
dimension. -/
theorem exists_isCanonicalStructure_isModular [CharZero k] (hC : IsModular k θ)
    (hD : D.IsSimple) {r : k} (hr : r ^ 2 = premodularDim k θ) :
    ∃ (_ : MonoidalCategory D.CrossingObject) (_ : BraidedCategory D.CrossingObject)
      (_ : RightRigidCategory D.CrossingObject) (θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject)
      (L : (forget D).LaxMonoidal), D.IsCanonicalStructure θ' L ∧ IsModular k θ' ∧
        D.sqrtDim r ^ 2 = premodularDim k θ' :=
  Orbifold.exists_isCanonicalStructure_isModular hC hD hr

end DefectTQFT.CrossingCategorySanity

end Modular
