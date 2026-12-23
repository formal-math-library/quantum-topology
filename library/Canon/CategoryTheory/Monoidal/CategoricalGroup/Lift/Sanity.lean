/-
Tests for lifts of a homomorphism into a categorical group.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Lift
import Canon.Lemmas.CategoricalGroup.CarryCocycle
import Canon.Lemmas.CategoricalGroup.LiftTheorems
import Canon.Lemmas.CategoricalGroup.Lifts
import Canon.Lemmas.CategoricalGroup.ObstructionClass
import Canon.Lemmas.TensorCat.Picard.InversionLift

/-!
# Tests for lifts into a categorical group

* The trivial homomorphism has a lift, and the identification of `ℤ/3` with the classes of the
  categorical group of the standard 3-cocycle has none.
* A lift makes the obstruction class vanish.
* In the categorical group of `ℤ/3` and `ℤ/3` with trivial associator the trivial homomorphism
  of `ℤ/3` has inequivalent lifts.
* In the same model the twist by the class of `⌊(a + b) / 3⌋` multiplies the tensorators by this
  cocycle.
* A twist by a class exists and is unique up to isomorphism, the twist by zero is the lift
  itself, twists add up, and every lift is the twist of any other by exactly one class.
* Conversely, a homomorphism with obstruction class zero has a lift; in the model with trivial
  associator the identification of `ℤ/3` with the classes has one, and so has that of the
  permutations of three letters.
* For the categorical group of braided autoequivalences a lift is a choice of an autoequivalence
  in each class with natural isomorphisms for composites, coherent for triples.
* On the non-degenerate lines of `ℤ/3` inversion by the group of order two lifts, and the trivial
  action of `ℤ/3` has two inequivalent lifts.
-/

noncomputable section

namespace CategoryTheory.LiftSanity

open MonoidalCategory groupCohomology IsCategoricalGroup TensorCat.DeltaCategory GrCategoryModel

attribute [local instance] commGroupAutUnit groupSkeleton

section General

universe u

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [IsCategoricalGroup C]
variable {G : Type u} [Group G]

/-- The constant family at the unit has trivial discrepancy. -/
theorem discrepancy_const (g h k : G) :
    discrepancy (x := fun _ : G => 𝟙_ C) (fun _ _ => λ_ (𝟙_ C)) g h k = 1 := by
  refine discrepancy_eq _ (rfl : g * h = g * h) (rfl : h * k = h * k)
    (rfl : g * h * k = g * h * k) (mul_assoc g h k).symm ?_
  simp only [compTo, eqToHom_refl, Category.comp_id, unitAct_one]
  monoidal

/-- The constant monoidal functor at the unit. -/
def constLift : Lift (1 : G →* Skeleton C) :=
  ⟨monoidalFunctorOf (x := fun _ : G => 𝟙_ C) (fun _ _ => λ_ (𝟙_ C)) discrepancy_const,
    fun _ => rfl⟩

/-- The trivial homomorphism has a lift. -/
theorem nonempty_lift_one : Nonempty (Lift (1 : G →* Skeleton C)) :=
  ⟨constLift⟩

/-- A lift takes `g` to the class `c g`. -/
theorem toSkeleton_obj {c : G →* Skeleton C} (F : Lift c) (g : G) :
    toSkeleton (F.1.obj ⟨g⟩) = c g :=
  F.2 g

/-- A homomorphism with a lift has no obstruction. -/
theorem obstructionClass_eq_zero_of_lift {c : G →* Skeleton C} (F : Lift c) :
    obstructionClass c = 0 :=
  (obstructionClass_eq_zero_iff c (functorFamily F.1) F.2).2
    ⟨1, fun g h k => by rw [discrepancy_functorFamily]; simp⟩

/-- A class of lifts is the class of a lift. -/
theorem mk_surjective (c : G →* Skeleton C) :
    Function.Surjective (LiftClass.mk : Lift c → LiftClass c) :=
  fun q => _root_.Quotient.exists_rep q

/-- Twisting by zero does not change the class. -/
theorem isTwist_zero_iff {c : G →* Skeleton C} (F F' : Lift c) :
    Lift.IsTwist 0 F F' ↔ LiftClass.mk F = LiftClass.mk F' := by
  rw [isTwist_iff, twistByClass_zero]

/-- The twist by a class exists. -/
theorem exists_isTwist {c : G →* Skeleton C}
    (x : groupCohomology (Rep.res c (unitAutModule C)) 2) (F : Lift c) :
    ∃ F', Lift.IsTwist x F F' := by
  obtain ⟨F', h⟩ := mk_surjective c (twistByClass x (LiftClass.mk F))
  exact ⟨F', (isTwist_iff x F F').2 h.symm⟩

/-- Twists by the same class are isomorphic. -/
theorem isTwist_unique {c : G →* Skeleton C}
    {x : groupCohomology (Rep.res c (unitAutModule C)) 2} {F F' F'' : Lift c}
    (h : Lift.IsTwist x F F') (h' : Lift.IsTwist x F F'') : Nonempty (F'.1 ≅ F''.1) :=
  LiftClass.mk_eq_mk_iff.1 (((isTwist_iff x F F').1 h).symm.trans ((isTwist_iff x F F'').1 h'))

/-- Twists add up. -/
theorem isTwist_add {c : G →* Skeleton C}
    {x y : groupCohomology (Rep.res c (unitAutModule C)) 2} {F F' F'' : Lift c}
    (h : Lift.IsTwist y F F') (h' : Lift.IsTwist x F' F'') : Lift.IsTwist (x + y) F F'' :=
  (isTwist_iff _ F F'').2
    (by rw [twistByClass_add, (isTwist_iff y F F').1 h, (isTwist_iff x F' F'').1 h'])

/-- Every lift is the twist of any other by exactly one class. -/
theorem existsUnique_isTwist {c : G →* Skeleton C} (F F' : Lift c) :
    ∃! x, Lift.IsTwist x F F' := by
  obtain ⟨x, hx⟩ := (twistByClass_bijective (LiftClass.mk F)).2 (LiftClass.mk F')
  exact ⟨x, (isTwist_iff x F F').2 hx, fun y hy =>
    (twistByClass_bijective (LiftClass.mk F)).1 (((isTwist_iff y F F').1 hy).trans hx.symm)⟩

/-- The twist by the class of a cocycle multiplies the tensorators by that cocycle. -/
theorem isTwist_twistLift {c : G →* Skeleton C} (z : cocycles₂ (liftCoeff c)) (F : Lift c) :
    Lift.IsTwist (H2π (liftCoeff c) z) F (twistLift z F) :=
  (isTwist_iff _ _ _).2 (twistByClass_H2π z _)

/-- A homomorphism with no obstruction has a lift, and only such a homomorphism has one. -/
theorem nonempty_lift_iff (c : G →* Skeleton C) : Nonempty (Lift c) ↔ obstructionClass c = 0 :=
  nonempty_lift_iff_obstructionClass_eq_zero c

end General

section Models

/-- The identification of `ℤ/3` with the classes of the categorical group of the standard
cocycle has no lift. -/
theorem isEmpty_lift_carry :
    IsEmpty (Lift (degreeClass (1 : C3 →* MulAut C3) carryCocycle)) :=
  ⟨fun F => not_coboundary_discrepancy F.2 (functorFamily F.1) 1 (Or.inl rfl) 1
    fun g h l => by rw [discrepancy_functorFamily]; simp⟩

/-- The categorical group of `ℤ/3` and `ℤ/3` with trivial associator. -/
abbrev Plain := GrCategory (1 : C3 →* MulAut C3) (1 : C3 × C3 × C3 → C3)

/-- The 2-cocycle `(a, b) ↦ ⌊(a + b) / 3⌋` with values in the automorphisms of the unit. -/
def carryTwo : C3 × C3 → Aut (𝟙_ Plain) := fun p =>
  autScalar 1 1 (Multiplicative.ofAdd (((p.1.toAdd.val + p.2.toAdd.val) / 3 : ℕ) : ZMod 3))

/-- The objects of the constant lift act trivially. -/
theorem conj_constLift (g : C3) :
    conj ((constLift (C := Plain) (G := C3)).1.obj ⟨g⟩) = 1 := by
  rw [← conjHom_toSkeleton, toSkeleton_obj constLift g, MonoidHom.one_apply, map_one]

/-- The scalar of an automorphism of the unit. -/
def scalarHom : Aut (𝟙_ Plain) →* C3 where
  toFun a := scalar a.hom
  map_one' := rfl
  map_mul' a b := mul_comm (scalar b.hom) (scalar a.hom)

/-- The scalar of the 2-cocycle. -/
theorem scalarHom_carryTwo (g h : C3) :
    scalarHom (carryTwo (g, h)) =
      Multiplicative.ofAdd (((g.toAdd.val + h.toAdd.val) / 3 : ℕ) : ZMod 3) :=
  rfl

/-- It is a cocycle for the trivial action. -/
theorem isTwistedCocycle_carryTwo :
    IsTwistedCocycle
      (fun g : C3 => (constLift (C := Plain) (G := C3)).1.obj ⟨g⟩) carryTwo := by
  intro g h k
  have hs : ∀ a b c d : C3, a * b = c * d →
      autScalar (1 : C3 →* MulAut C3) 1 a * autScalar 1 1 b =
        (autScalar 1 1 c * autScalar 1 1 d : Aut (𝟙_ Plain)) := fun a b c d e =>
    Iso.ext (hom_ext ((mul_comm b a).trans (e.trans (mul_comm c d))))
  rw [conj_constLift, MulAut.one_apply]
  exact hs _ _ _ _ (by revert g h k; decide)

/-- The twist of the constant lift by it. -/
def carryLift : Lift (1 : C3 →* Skeleton Plain) :=
  ⟨twist constLift.1 carryTwo isTwistedCocycle_carryTwo, fun _ => rfl⟩

/-- The class representative `carryTwo` as a cocycle with values in the coefficients of the lifts
of the trivial homomorphism. -/
def carryTwoCocycle : cocycles₂ (liftCoeff (1 : C3 →* Skeleton Plain)) :=
  ⟨fun p => Additive.ofMul (carryTwo p), (mem_cocycles₂_iff _).2 fun g h j => by
    have hz := congrArg Additive.ofMul (isTwistedCocycle_carryTwo g h j).symm
    simp only [Lift.conj_obj] at hz
    exact hz⟩

/-- **A twist by a class multiplies the tensorators by that class, not by its inverse.**  Two
lifts of the trivial homomorphism whose tensorators have the scalars `1` and `⌊(a + b) / 3⌋`
differ by the class of that cocycle. -/
theorem isTwist_of_scalar (F F' : Lift (1 : C3 →* Skeleton Plain))
    (hF : ∀ g h, scalar (functorFamily F.1 g h).hom = 1)
    (hF' : ∀ g h, scalar (functorFamily F'.1 g h).hom =
      Multiplicative.ofAdd (((g.toAdd.val + h.toAdd.val) / 3 : ℕ) : ZMod 3)) :
    Lift.IsTwist (H2π (liftCoeff (1 : C3 →* Skeleton Plain)) carryTwoCocycle) F F' := by
  have ha : ∀ g, (F.1.obj ⟨g⟩).as = (F'.1.obj ⟨g⟩).as := fun g =>
    as_eq_of_hom (toSkeleton_eq_toSkeleton_iff.1 ((F.2 g).trans (F'.2 g).symm)).some.hom
  refine ⟨(isoCocycles₂ _).inv carryTwoCocycle, rfl, fun g => unitIsoOfEq 1 1 (ha g),
    fun g h => hom_ext ?_⟩
  rw [iCocycles_isoCocycles₂_inv]
  change scalar (functorFamily F.1 g h).hom *
      (scalar (unitAct (carryTwo (g, h)) (F.1.obj ⟨g * h⟩)).hom * 1) =
    (1 : C3) * 1 * scalar (functorFamily F'.1 g h).hom
  rw [hF, hF', scalar_unitAct, one_mul, mul_one, one_mul, one_mul]
  rfl

/-- The twisted lift `carryLift` is the twist of the constant one by the class of `carryTwo`. -/
theorem isTwist_carryLift :
    Lift.IsTwist (H2π (liftCoeff (1 : C3 →* Skeleton Plain)) carryTwoCocycle) constLift carryLift :=
  isTwist_of_scalar _ _ (fun _ _ => rfl) fun g h => by
    change (1 : C3) * scalar (unitAct (carryTwo (g, h)) _).hom = _
    rw [one_mul, scalar_unitAct]
    rfl

/-- **The trivial homomorphism has two lifts that are not isomorphic**, one being the twist of
the other by a class that is not zero. -/
theorem exists_two_lifts :
    ∃ (F F' : Lift (1 : C3 →* Skeleton Plain)) (x : _),
      x ≠ 0 ∧ Lift.IsTwist x F F' ∧ LiftClass.mk F ≠ LiftClass.mk F' := by
  have hne : LiftClass.mk (constLift (C := Plain) (G := C3)) ≠ LiftClass.mk carryLift := by
    intro h
    obtain ⟨i⟩ := LiftClass.mk_eq_mk_iff.1 h
    obtain ⟨a, ha⟩ := (twist_iso_twist_iff _ isTwistedCocycle_carryTwo (.one _)).1
      ⟨i.symm ≪≫ (twistOne _).symm⟩
    let b : C3 → C3 := fun g => scalarHom (a g)
    have e : ∀ g h : C3, b h / b (g * h) * b g =
        Multiplicative.ofAdd (((g.toAdd.val + h.toAdd.val) / 3 : ℕ) : ZMod 3) := fun g h => by
      have e₀ := congrArg scalarHom (ha g h)
      rw [conj_constLift, MulAut.one_apply, Pi.one_apply, div_one] at e₀
      rw [← scalarHom_carryTwo, ← e₀, map_mul, map_div]
    let one : C3 := Multiplicative.ofAdd 1
    let two : C3 := Multiplicative.ofAdd 2
    have e₂ : one * one = two := by decide
    have e₃ : one * two = 1 := by decide
    have h₀ := e one 1
    have h₁ := e one one
    have h₂ := e one two
    rw [mul_one] at h₀
    rw [e₂] at h₁
    rw [e₃] at h₂
    have hall : (b 1 / b one * b one) * (b one / b two * b one) * (b two / b 1 * b one) =
        one := by
      rw [h₀, h₁, h₂]
      decide
    have hl : (b 1 / b one * b one) * (b one / b two * b one) * (b two / b 1 * b one) =
        b one ^ 3 := by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel
    have h3 : b one ^ 3 = 1 := by
      generalize b one = t
      revert t
      decide
    exact absurd ((h3.symm.trans hl.symm).trans hall) (by decide)
  obtain ⟨x, hx, -⟩ := existsUnique_isTwist constLift carryLift
  refine ⟨constLift, carryLift, x, fun h0 => hne ?_, hx, hne⟩
  exact (isTwist_zero_iff _ _).1 (h0 ▸ hx)

/-- With trivial associator the identification of `ℤ/3` with the classes has a lift: a lift need
not be trivial on classes. -/
theorem nonempty_lift_degreeClass_plain :
    Nonempty (Lift (degreeClass (1 : C3 →* MulAut C3) (1 : C3 × C3 × C3 → C3))) :=
  ⟨⟨monoidalFunctorOf (degreeFamily (1 : C3 →* MulAut C3) (1 : C3 × C3 × C3 → C3))
      fun g h k => (discrepancy_degreeFamily _ _ g h k).trans (Iso.ext (hom_ext rfl)),
    fun _ => rfl⟩⟩

/-- The trivial 3-cocycle of the permutations of three letters with values in `ℤ/3`. -/
instance fact_one_perm :
    Fact (@IsMulActionCocycle₃ (Equiv.Perm (Fin 3)) C3 _ _
      (MulAction.compHom C3 (1 : Equiv.Perm (Fin 3) →* MulAut C3)).toSMul 1) :=
  (isMulCocycle₃OnProd_iff.2 fun a b c d => by simp).fact_isMulActionCocycle₃

/-- The same for a non-commutative group: with trivial associator the identification of the
permutations of three letters with the classes has a lift. -/
theorem nonempty_lift_degreeClass_perm :
    Nonempty (Lift (degreeClass (1 : Equiv.Perm (Fin 3) →* MulAut C3) 1)) :=
  ⟨⟨monoidalFunctorOf (degreeFamily (1 : Equiv.Perm (Fin 3) →* MulAut C3) 1)
      fun g h k => (discrepancy_degreeFamily _ _ g h k).trans (Iso.ext (hom_ext rfl)),
    fun _ => rfl⟩⟩

end Models

section BraidedAutoequivalences

universe v u w

variable {k : Type w} [Semiring k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [BraidedCategory D] [Preadditive D] [Linear k D] {G : Type (max u v)} [Group G]

/-- The component at `b` of a morphism of braided autoequivalences. -/
abbrev component {P Q : BraidedAutGroupoid k D} (f : P ⟶ Q) (b : D) :
    P.of.obj.toFunctor.obj b ⟶ Q.of.obj.toFunctor.obj b :=
  f.iso.hom.hom.hom.app b

/-- **A lift into the categorical group of braided autoequivalences is a categorical action**: a
braided autoequivalence `x g` in the class `ρ g` for each `g` and monoidal natural isomorphisms
`κ g h : x g ∘ x h ≅ x (g h)` with `κ (g h) k ∘ κ g h = κ g (h k) ∘ x g (κ h k)` on every
object. -/
theorem nonempty_lift_iff_categoricalAction (ρ : G →* Skeleton (BraidedAutGroupoid k D)) :
    Nonempty (Lift ρ) ↔
      ∃ (x : G → BraidedAutGroupoid k D) (κ : ∀ g h, x g ⊗ x h ≅ x (g * h)),
        (∀ g, toSkeleton (x g) = ρ g) ∧
          ∀ (g h j : G) (b : D),
            component (κ g h).hom ((x j).of.obj.toFunctor.obj b) ≫ component (κ (g * h) j).hom b =
              (x g).of.obj.toFunctor.map (component (κ h j).hom b) ≫
                component (κ g (h * j)).hom b ≫
                  component (eqToHom (congrArg x (mul_assoc g h j).symm)) b := by
  constructor
  · rintro ⟨F⟩
    refine ⟨fun g => F.1.obj ⟨g⟩, functorFamily F.1, F.2, fun g h j b => ?_⟩
    have e := congrArg (fun t => component t b) (discrepancy_spec (φ := functorFamily F.1)
      (rfl : g * h = g * h) (rfl : h * j = h * j) (rfl : g * h * j = g * h * j)
      (mul_assoc g h j).symm)
    rw [discrepancy_functorFamily, unitAct_one] at e
    simp only [compTo, eqToHom_refl, Category.comp_id] at e
    exact e.symm.trans (Category.id_comp _)
  · rintro ⟨x, κ, hx, hκ⟩
    refine ⟨⟨monoidalFunctorOf κ fun g h j => discrepancy_eq κ (rfl : g * h = g * h)
      (rfl : h * j = h * j) (rfl : g * h * j = g * h * j) (mul_assoc g h j).symm ?_, hx⟩⟩
    simp only [compTo, eqToHom_refl, Category.comp_id, unitAct_one]
    exact BraidedEquivalenceGroupoid.hom_ext fun b => (Category.id_comp _).trans (hκ g h j b).symm

end BraidedAutoequivalences

section Lines

open TensorCat TensorCat.InversionExample

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple

/-- The categorical group of braided autoequivalences of the lines of `ℤ/3`. -/
abbrev LinesAut := BraidedAutGroupoid ℂ lines.carrier

/-- **A symmetry of a modular category that is not trivial and lifts**: the group of order two
acts on the lines of `ℤ/3` through inversion. -/
theorem exists_lift_inversion :
    ∃ ρ : Two →* Skeleton LinesAut,
      ρ Two.gen = toSkeleton inversionAut ∧ ρ Two.gen ≠ 1 ∧ Nonempty (Lift ρ) := by
  obtain ⟨-, -, Φ, -, -⟩ := exists_units_mulEquiv_aut_unit (k := ℂ) lines_hasTrivialMugerCenter
  have hA : ∀ a : Additive (Aut (𝟙_ LinesAut)), 3 • a = 0 := fun a => by
    refine Additive.toMul.injective ?_
    rw [toMul_nsmul, toMul_zero, ← Φ.apply_symm_apply (Additive.toMul a), ← map_pow,
      units_pow_three, map_one]
  let s : Skeleton LinesAut := toSkeleton inversionAut
  let ρ : Two →* Skeleton LinesAut :=
    { toFun := fun g => if g = 1 then 1 else s
      map_one' := if_pos rfl
      map_mul' := by
        have h2 : ∀ g : Two, g = 1 ∨ g = Two.gen := by decide
        have hne : Two.gen ≠ 1 := by decide
        have hsq : Two.gen * Two.gen = 1 := by decide
        intro g h
        rcases h2 g with rfl | rfl <;> rcases h2 h with rfl | rfl <;>
          simp [hne, hsq, s, inversionAut_mul_self] }
  have hs : ρ Two.gen = s :=
    (if_neg (show Two.gen ≠ 1 by decide) : (if Two.gen = 1 then 1 else s) = s)
  exact ⟨ρ, hs, fun h => inversionAut_ne_one ((hs.symm.trans h).trans Skeleton.one_eq),
    (nonempty_lift_iff ρ).2 (groupCohomology.three_eq_zero_of_coprime hA (by decide) _)⟩

/-- The group of order three, in the universe of the lines. -/
abbrev Three : Type 1 := Multiplicative (ULift.{1} (ZMod 3))

/-- The element `n ↦ a ^ n` of the exponent `⌊(g + h) / 3⌋`. -/
def carryExp (g h : Three) : ℕ := (g.toAdd.down.val + h.toAdd.down.val) / 3

/-- The exponents form a cocycle. -/
theorem carryExp_cocycle : ∀ g h j : Three,
    carryExp h j + carryExp g (h * j) = carryExp (g * h) j + carryExp g h := by
  decide

/-- **A symmetry of a modular category with inequivalent lifts**: the trivial action of `ℤ/3` on
the lines of `ℤ/3`. -/
theorem exists_two_lifts_lines :
    ∃ F F' : Lift (1 : Three →* Skeleton LinesAut), LiftClass.mk F ≠ LiftClass.mk F' := by
  obtain ⟨-, -, Φ, -, -⟩ := exists_units_mulEquiv_aut_unit (k := ℂ) lines_hasTrivialMugerCenter
  have hpow : ∀ a : Aut (𝟙_ LinesAut), a ^ 3 = 1 := fun a => by
    rw [← Φ.apply_symm_apply a, ← map_pow, units_pow_three, map_one]
  let sk : Multiplicative (ZMod 3) → Skeleton lines.carrier := fun p =>
    toSkeleton (VecG.single ℂ lineCocycle p : lines.carrier)
  have hsk : ∀ p q, sk p * sk q = sk (p * q) := fun p q => by
    change toSkeleton (VecG.single ℂ lineCocycle p : lines.carrier) *
        toSkeleton (VecG.single ℂ lineCocycle q) = _
    rw [← Skeleton.toSkeleton_tensorObj]
    exact congr_toSkeleton_of_iso
      (VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) (fun _ => 1))
  have hone : sk 1 = 1 := Skeleton.one_eq.symm
  let u : (Skeleton lines.carrier)ˣ :=
    ⟨sk (Multiplicative.ofAdd 1), sk (Multiplicative.ofAdd 2),
      (hsk _ _).trans ((congrArg sk (by decide)).trans hone),
      (hsk _ _).trans ((congrArg sk (by decide)).trans hone)⟩
  have hu : u ≠ 1 := fun h => by
    obtain ⟨e⟩ := _root_.Quotient.exact
      ((congrArg Units.val h).trans hone.symm :
        sk (Multiplicative.ofAdd 1) = sk 1)
    obtain ⟨i, hi⟩ := VecG.exists_deg_eq_of_iso
      (e : VecG.single ℂ lineCocycle (Multiplicative.ofAdd 1) ≅ VecG.single ℂ lineCocycle 1)
      PUnit.unit
    exact absurd (show (Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) = 1 from hi) (by decide)
  let a : Aut (𝟙_ LinesAut) := Φ u
  have ha : a ≠ 1 := fun h => hu (Φ.injective (h.trans (map_one Φ).symm))
  let F : Lift (1 : Three →* Skeleton LinesAut) := constLift
  have hconj : ∀ g, conj (F.1.obj ⟨g⟩) = 1 := fun g => by
    rw [← conjHom_toSkeleton, toSkeleton_obj F g, MonoidHom.one_apply, map_one]
  let β : Three × Three → Aut (𝟙_ LinesAut) := fun p => a ^ carryExp p.1 p.2
  have hβ : IsTwistedCocycle (fun g => F.1.obj ⟨g⟩) β := fun g h j => by
    rw [hconj, MulAut.one_apply]
    exact (pow_add a _ _).symm.trans ((congrArg (a ^ ·) (carryExp_cocycle g h j)).trans
      (pow_add a _ _))
  let F' : Lift (1 : Three →* Skeleton LinesAut) := ⟨twist F.1 β hβ, F.2⟩
  refine ⟨F, F', fun h => ha ?_⟩
  obtain ⟨i⟩ := LiftClass.mk_eq_mk_iff.1 h
  obtain ⟨b, hb⟩ := (twist_iso_twist_iff _ hβ (.one _)).1 ⟨i.symm ≪≫ (twistOne _).symm⟩
  have e : ∀ g h : Three, b h / b (g * h) * b g = a ^ carryExp g h := fun g h => by
    have e₀ := hb g h
    rw [hconj, MulAut.one_apply, Pi.one_apply, div_one] at e₀
    exact e₀.trans rfl
  let one : Three := Multiplicative.ofAdd ⟨1⟩
  let two : Three := Multiplicative.ofAdd ⟨2⟩
  have h₀ := e one 1
  have h₁ := e one one
  have h₂ := e one two
  rw [mul_one] at h₀
  rw [show one * one = two by decide] at h₁
  rw [show one * two = 1 by decide] at h₂
  have hall : (b 1 / b one * b one) * (b one / b two * b one) * (b two / b 1 * b one) =
      a ^ (carryExp one 1 + carryExp one one + carryExp one two) := by
    rw [h₀, h₁, h₂, pow_add, pow_add]
  have hl : (b 1 / b one * b one) * (b one / b two * b one) * (b two / b 1 * b one) =
      b one ^ 3 := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  rw [hl, hpow, show carryExp one 1 + carryExp one one + carryExp one two = 1 by decide,
    pow_one] at hall
  exact hall.symm

end Lines

end CategoryTheory.LiftSanity

end
