/-
Tests for the Sinh class and the obstruction class.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Sinh
import Canon.Lemmas.CategoricalGroup.CarryCocycle
import Canon.Lemmas.CategoricalGroup.LiftTheorems
import Canon.Lemmas.CategoricalGroup.ObstructionClass
import Canon.Lemmas.CategoricalGroup.TrivialUnitAutomorphisms
import Canon.Lemmas.GroupCohomology.CardNSMulThree
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.InvertibleAut
import Canon.Lemmas.TensorCat.Picard.InversionExample
import Canon.Lemmas.TensorCat.Picard.InversionLift

/-!
# Tests for the Sinh class

* In the categorical group `C_Γ^ω(A)` with associator `ω` the obstruction class of a homomorphism
  `c` is the class of `ω ∘ c`, with this sign.
* The class of the standard 3-cocycle of `ℤ/3` with values in `ℤ/3` is not zero and not its own
  inverse; with associator `1` every obstruction vanishes.
* The discrete categorical group of a group, whose associator is the identity, has class zero and
  no obstructions.
* A non-zero class forbids every monoidal functor from the group that induces the homomorphism;
  the standard cocycle of `ℤ/3` gives such a homomorphism.
* For a non-degenerate braided fusion category `C` and `ρ : G → Aut^br(C)`, the coefficients are
  the invertible objects of `C` with `g` acting by `ρ g`; on the lines of `ℤ/3` inversion gives a
  `ρ` that acts without fixing every coefficient, and its class is zero. The class of `ρ` vanishes
  exactly when a monoidal functor from `G` induces `ρ`; such functors form a torsor under `H²`.
* Every choice of representatives and isomorphisms gives the same class, and the obstruction class
  is natural in the group and vanishes for the trivial homomorphism.
-/

noncomputable section

namespace CategoryTheory.SinhSanity

open MonoidalCategory groupCohomology IsCategoricalGroup TensorCat.DeltaCategory GrCategoryModel

attribute [local instance] commGroupAutUnit groupSkeleton

section General

universe u

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [IsCategoricalGroup C]

/-- The obstruction class of the identity is the Sinh class. -/
theorem obstructionClass_id : obstructionClass (MonoidHom.id (Skeleton C)) = sinhClass C :=
  congrArg (fun f => f (sinhClass C))
    (groupCohomology.map_id (B := unitAutModule C) (n := 3))

/-- Every system of representatives with isomorphisms between products gives the Sinh class. -/
theorem sinhClass_eq {x : Skeleton C → C} (hx : ∀ g, toSkeleton (x g) = g)
    (φ : ∀ g h, x g ⊗ x h ≅ x (g * h)) :
    sinhClass C = π (unitAutModule C) 3
      (cocyclesMk (familyCochain (c := MonoidHom.id (Skeleton C)) φ)
        (d_familyCochain (MonoidHom.id (Skeleton C)) φ hx)) :=
  obstructionClass_id.symm.trans (obstructionClass_eq (MonoidHom.id (Skeleton C)) φ hx)

/-- The class is pinned by the associativity constraint itself: choose representatives and
isomorphisms between their products, and let `a g h k` be any automorphism of the unit whose left
action turns the composite through `(g * h) * k` into the composite through the associator and
`g * (h * k)`. Then `a` is a cocycle and the Sinh class is its class. -/
theorem sinhClass_eq_of_associator {x : Skeleton C → C} (hx : ∀ g, toSkeleton (x g) = g)
    (φ : ∀ g h, x g ⊗ x h ≅ x (g * h)) (a : Skeleton C → Skeleton C → Skeleton C → Aut (𝟙_ C))
    (ha : ∀ g h k, (α_ (x g) (x h) (x k)).hom ≫ x g ◁ (φ h k).hom ≫ (φ g (h * k)).hom ≫
        eqToHom (congrArg x (mul_assoc g h k).symm) =
      (φ g h).hom ▷ x k ≫ (φ (g * h) k).hom ≫
        (λ_ (x (g * h * k))).inv ≫ (a g h k).hom ▷ x (g * h * k) ≫ (λ_ (x (g * h * k))).hom) :
    ∃ h₀ : inhomogeneousCochains.d (unitAutModule C) 3
        (fun v => Additive.ofMul (a (v 0) (v 1) (v 2))) = 0,
      sinhClass C = π (unitAutModule C) 3
        (cocyclesMk (fun v => Additive.ofMul (a (v 0) (v 1) (v 2))) h₀) := by
  have e : (fun v : Fin 3 → Skeleton C => Additive.ofMul (a (v 0) (v 1) (v 2))) =
      familyCochain (c := MonoidHom.id (Skeleton C)) φ := by
    funext v
    refine congrArg Additive.ofMul (discrepancy_eq φ (rfl : v 0 * v 1 = _) (rfl : v 1 * v 2 = _)
      (rfl : v 0 * v 1 * v 2 = _) (mul_assoc (v 0) (v 1) (v 2)).symm ?_).symm
    simpa [compTo, unitAct_hom] using ha (v 0) (v 1) (v 2)
  refine ⟨(congrArg (inhomogeneousCochains.d (unitAutModule C) 3).hom e).trans
    (d_familyCochain (MonoidHom.id (Skeleton C)) φ hx), ?_⟩
  rw [sinhClass_eq hx φ]
  congr 2
  exact e.symm

/-- The trivial homomorphism has no obstruction. -/
theorem obstructionClass_one {G : Type u} [Group G] :
    obstructionClass (1 : G →* Skeleton C) = 0 := by
  refine (obstructionClass_eq_zero_iff (1 : G →* Skeleton C) (x := fun _ => 𝟙_ C)
    (fun _ _ => λ_ (𝟙_ C)) fun _ => rfl).2 ⟨1, fun g h k => ?_⟩
  have hd : discrepancy (fun (_ _ : G) => λ_ (𝟙_ C)) g h k = 1 := by
    refine discrepancy_eq _ (rfl : g * h = g * h) (rfl : h * k = h * k)
      (rfl : g * h * k = g * h * k) (mul_assoc g h k).symm ?_
    simp only [compTo, eqToHom_refl, Category.comp_id, unitAct_one]
    monoidal
  rw [hd]
  simp

/-- The obstruction class is natural in the group. -/
theorem obstructionClass_comp {G H : Type u} [Group G] [Group H] (c : H →* Skeleton C)
    (f : G →* H) :
    obstructionClass (c.comp f) =
      groupCohomology.map f (𝟙 (Rep.res f (Rep.res c (unitAutModule C)))) 3
        (obstructionClass c) := by
  change (groupCohomology.map (c.comp f) (𝟙 _) 3) (sinhClass C) =
    (groupCohomology.map c (𝟙 _) 3 ≫ groupCohomology.map f (𝟙 _) 3) (sinhClass C)
  rw [← groupCohomology.map_comp]
  rfl

end General

section Discrete

universe u

variable (G : Type u) [Group G]

instance isCategoricalGroup_discrete : IsCategoricalGroup (Discrete G) where
  isUnit_skeleton x := by
    induction x using Quotient.inductionOn with | _ X => ?_
    obtain ⟨g⟩ := X
    refine ⟨⟨toSkeleton ⟨g⟩, toSkeleton ⟨g⁻¹⟩, ?_, ?_⟩, rfl⟩
    · exact (Skeleton.toSkeleton_tensorObj (⟨g⟩ : Discrete G) ⟨g⁻¹⟩).symm.trans
        (congrArg (fun a => toSkeleton (⟨a⟩ : Discrete G)) (mul_inv_cancel g))
    · exact (Skeleton.toSkeleton_tensorObj (⟨g⁻¹⟩ : Discrete G) ⟨g⟩).symm.trans
        (congrArg (fun a => toSkeleton (⟨a⟩ : Discrete G)) (inv_mul_cancel g))

/-- **The Sinh class of the discrete categorical group of a group is zero.** -/
theorem sinhClass_discrete_group : sinhClass (Discrete G) = 0 :=
  sinhClass_discrete G

/-- No homomorphism into a discrete categorical group has an obstruction. -/
theorem obstructionClass_discrete {H : Type u} [Group H] (c : H →* Skeleton (Discrete G)) :
    obstructionClass c = 0 := by
  have := subsingleton_unitAutModule_discrete G
  exact obstructionClass_eq_zero_of_subsingleton c

end Discrete

section GrCategory

variable {Γ A : Type} [Group Γ] [CommGroup A] (ρ : Γ →* MulAut A) (ω : Γ × Γ × Γ → A)
  [Fact (letI := MulAction.compHom A ρ; IsMulActionCocycle₃ ω)]

/-- The associator along a homomorphism, as a cochain with values in the unit automorphisms. -/
def associatorCochain {G : Type} [Group G] (f : G →* Γ) :
    (Fin 3 → G) → Rep.res ((degreeClass ρ ω).comp f) (unitAutModule (GrCategory ρ ω)) :=
  fun g => Additive.ofMul (autScalar ρ ω (ω (f (g 0), f (g 1), f (g 2))))

/-- The family of the standard objects along a homomorphism. -/
def homFamily {G : Type} [Group G] (f : G →* Γ) (g h : G) :
    obj ρ ω (f g) ⊗ obj ρ ω (f h) ≅ obj ρ ω (f (g * h)) :=
  unitIsoOfEq ρ ω (map_mul f g h).symm

/-- The discrepancy of the standard family along a homomorphism is the associator along it. -/
theorem familyCochain_homFamily {G : Type} [Group G] (f : G →* Γ) :
    familyCochain (c := (degreeClass ρ ω).comp f) (homFamily ρ ω f) =
      associatorCochain ρ ω f := by
  funext v
  refine congrArg Additive.ofMul (discrepancy_eq _ (rfl : v 0 * v 1 = _) (rfl : v 1 * v 2 = _)
    (rfl : v 0 * v 1 * v 2 = _) (mul_assoc (v 0) (v 1) (v 2)).symm (hom_ext ?_))
  have hR : ∀ {a b m : G} (p : a * b = m),
      scalar (compTo (homFamily ρ ω f) p) = 1 := by
    intro a b m p
    subst p
    exact one_mul 1
  change ω (f (v 0), f (v 1), f (v 2)) *
      (ρ (f (v 0)) (scalar (compTo (homFamily ρ ω f) (rfl : v 1 * v 2 = _))) *
        scalar (compTo (homFamily ρ ω f) (mul_assoc (v 0) (v 1) (v 2)).symm)) =
    scalar (compTo (homFamily ρ ω f) (rfl : v 0 * v 1 = _)) *
      (scalar (compTo (homFamily ρ ω f) (rfl : v 0 * v 1 * v 2 = _)) *
        scalar (unitAct (autScalar ρ ω (ω (f (v 0), f (v 1), f (v 2))))
          (obj ρ ω (f (v 0 * v 1 * v 2)))).hom)
  rw [hR, hR, hR, hR, scalar_unitAct, map_one, mul_one, mul_one, one_mul, one_mul]
  rfl

/-- **The obstruction class in `C_Γ^ω(A)` is the class of the pullback of `ω`.** -/
theorem obstructionClass_grCategory {G : Type} [Group G] (f : G →* Γ) :
    ∃ h : inhomogeneousCochains.d _ 3 (associatorCochain ρ ω f) = 0,
      obstructionClass ((degreeClass ρ ω).comp f) =
        π _ 3 (cocyclesMk (associatorCochain ρ ω f) h) := by
  have hx : ∀ g : G, toSkeleton (obj ρ ω (f g)) = (degreeClass ρ ω).comp f g :=
    fun _ => rfl
  have e := familyCochain_homFamily ρ ω f
  refine ⟨e ▸ d_familyCochain _ (homFamily ρ ω f) hx, ?_⟩
  rw [obstructionClass_eq _ (homFamily ρ ω f) hx]
  congr 2

end GrCategory

section Cyclic

/-- The identification of `ℤ/3` with the classes of objects. -/
abbrev carryClass : C3 →* Skeleton Carry :=
  (degreeClass (1 : C3 →* MulAut C3) carryCocycle).comp (MonoidHom.id C3)

/-- **The Sinh class of the standard cocycle is not zero.** -/
theorem obstructionClass_carry_ne_zero : obstructionClass carryClass ≠ 0 := by
  intro h
  obtain ⟨β, hβ⟩ := (obstructionClass_eq_zero_iff carryClass
    (homFamily 1 carryCocycle (MonoidHom.id C3)) fun _ => rfl).1 h
  refine not_coboundary_carry 1 (Or.inl rfl) (fun p => scalar (β p).hom) fun g h l => ?_
  have e₁ : discrepancy (homFamily 1 carryCocycle (MonoidHom.id C3)) g h l =
      autScalar 1 carryCocycle (carryCocycle (g, h, l)) :=
    Additive.ofMul.injective
      (congrFun (familyCochain_homFamily 1 carryCocycle (MonoidHom.id C3)) ![g, h, l])
  have e := congrArg (fun a : Aut (𝟙_ Carry) => scalar a.hom) (e₁.symm.trans (hβ g h l))
  have hc := scalar_conj (1 : C3 →* MulAut C3) carryCocycle (obj 1 carryCocycle g) (β (h, l))
  rw [pow_one]
  refine e.trans ?_
  simp only [div_eq_mul_inv]
  change scalar (β (g, h)).inv * (scalar (β (g, h * l)).hom *
      (scalar (β (g * h, l)).inv * scalar (conj (obj 1 carryCocycle g) (β (h, l))).hom)) = _
  have hi : ∀ a : Aut (𝟙_ Carry), scalar a.inv = (scalar a.hom)⁻¹ := fun a =>
    eq_inv_of_mul_eq_one_left (congrArg scalar a.inv_hom_id)
  rw [hc, hi, hi]
  change _ * (_ * (_ * scalar (β (h, l)).hom)) = _
  simp only [mul_comm]

/-- The Sinh class of the categorical group of the standard cocycle is not zero. -/
theorem sinhClass_carry_ne_zero : sinhClass Carry ≠ 0 := fun h =>
  obstructionClass_carry_ne_zero (by rw [obstructionClass, h, map_zero])

/-- **The class of the standard cocycle is not its own inverse.** -/
theorem sinhClass_carry_ne_neg : sinhClass Carry ≠ -sinhClass Carry := by
  intro h
  have h3 : (3 : ℕ) • sinhClass Carry = 0 := by
    rw [sinhClass, ← map_nsmul]
    refine Eq.trans (congrArg _ ?_) (map_zero _)
    apply (ModuleCat.mono_iff_injective (iCocycles (unitAutModule Carry) 3)).1 inferInstance
    rw [map_nsmul, map_zero, iCocycles_mk]
    funext v
    refine Additive.toMul.injective ?_
    change (Additive.toMul (discrepancyCochain skeletonTensorIso v) : Aut (𝟙_ Carry)) ^ 3 = 1
    have hs : ∀ a : Aut (𝟙_ Carry), a ^ 3 = 1 := fun a => Iso.ext (hom_ext (by
      let s : Aut (𝟙_ Carry) →* C3 :=
        { toFun := fun a => scalar a.hom
          map_one' := rfl
          map_mul' := fun a b => mul_comm (scalar b.hom) (scalar a.hom) }
      have h₃ : ∀ t : C3, t ^ 3 = 1 := by decide
      exact (map_pow s a 3).trans (h₃ _)))
    exact hs _
  refine sinhClass_carry_ne_zero ?_
  have h2 : sinhClass Carry + sinhClass Carry = 0 := eq_neg_iff_add_eq_zero.1 h
  rwa [show (3 : ℕ) • sinhClass Carry = sinhClass Carry + (sinhClass Carry + sinhClass Carry) by
    abel, h2, add_zero] at h3

/-- In the categorical group of the standard cocycle conjugation is trivial. -/
theorem scalar_conj_carry (a : Aut (𝟙_ Carry)) :
    scalar (conj (obj 1 carryCocycle (Multiplicative.ofAdd 1)) a).hom = scalar a.hom :=
  scalar_conj _ _ _ a

/-- With the trivial associator every obstruction vanishes. -/
theorem obstructionClass_trivialAssociator :
    obstructionClass ((degreeClass (1 : C3 →* MulAut C3) (1 : C3 × C3 × C3 → C3)).comp
      (MonoidHom.id C3)) = 0 := by
  refine (obstructionClass_eq_zero_iff _ (homFamily 1 (1 : C3 × C3 × C3 → C3) (MonoidHom.id C3))
    fun _ => rfl).2 ⟨1, fun g h l => ?_⟩
  have e := congrFun (familyCochain_homFamily (1 : C3 →* MulAut C3) (1 : C3 × C3 × C3 → C3)
    (MonoidHom.id C3)) ![g, h, l]
  refine (Additive.ofMul.injective e).trans ?_
  simp
  exact Iso.ext (hom_ext rfl)

end Cyclic

section Lifting

universe u

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [IsCategoricalGroup C]
  {G : Type u} [Group G]

/-- A monoidal functor from the group inducing `c` on classes kills the obstruction. -/
theorem obstructionClass_eq_zero_of_monoidalFunctor {c : G →* Skeleton C}
    (F : MonoidalFunctor (Discrete G) C) (hF : ∀ g : G, toSkeleton (F.obj ⟨g⟩) = c g) :
    obstructionClass c = 0 :=
  (nonempty_lift_iff_obstructionClass_eq_zero c).1 ⟨⟨F, hF⟩⟩

/-- **A non-zero class forbids any monoidal lift.** -/
theorem not_exists_monoidalFunctor_of_ne_zero {c : G →* Skeleton C} (h : obstructionClass c ≠ 0) :
    ¬ ∃ F : MonoidalFunctor (Discrete G) C, ∀ g : G, toSkeleton (F.obj ⟨g⟩) = c g :=
  fun ⟨F, hF⟩ => h (obstructionClass_eq_zero_of_monoidalFunctor F hF)

/-- When the class vanishes some monoidal functor from the group induces the homomorphism. -/
theorem exists_monoidalFunctor_of_eq_zero {c : G →* Skeleton C} (h : obstructionClass c = 0) :
    ∃ F : MonoidalFunctor (Discrete G) C, ∀ g : G, toSkeleton (F.obj ⟨g⟩) = c g :=
  let ⟨F⟩ := (nonempty_lift_iff_obstructionClass_eq_zero c).2 h
  ⟨F.1, F.2⟩

/-- The classes of `ℤ/3` in the categorical group of the standard cocycle are induced by no
monoidal functor from `ℤ/3`. -/
theorem not_exists_monoidalFunctor_carry :
    ¬ ∃ F : MonoidalFunctor (Discrete C3) Carry, ∀ g : C3, toSkeleton (F.obj ⟨g⟩) = carryClass g :=
  not_exists_monoidalFunctor_of_ne_zero obstructionClass_carry_ne_zero

end Lifting

section Modular

open TensorCat

/-- **The coefficients for a modular category.** For a non-degenerate braided fusion category
`C` and `ρ : G → Aut^br(C)` the coefficients of the obstruction are the invertible objects of
`C`, and `g` sends the class of `a` to that of its image under an autoequivalence in `ρ g`. -/
theorem exists_coefficients_addEquiv (C : FinTensorCat.{0, 0, 1} ℂ) [BraidedCategory C.carrier]
    [IsFusion ℂ C.carrier] (hC : HasTrivialMugerCenter C.carrier) {G : Type 1} [Group G]
    (ρ : G →* Skeleton (BraidedAutGroupoid ℂ C.carrier)) :
    ∃ Φ : Additive (Skeleton C.carrier)ˣ ≃+
        Rep.res ρ (unitAutModule (BraidedAutGroupoid ℂ C.carrier)),
      ∀ (g : G) (F : BraidedAutGroupoid ℂ C.carrier), toSkeleton F = ρ g →
        ∀ (a b : (Skeleton C.carrier)ˣ) (x : C.carrier), toSkeleton x = a →
          toSkeleton (F.of.obj.toFunctor.obj x) = b →
            (Rep.res ρ (unitAutModule (BraidedAutGroupoid ℂ C.carrier))).ρ g
              (Φ (Additive.ofMul a)) = Φ (Additive.ofMul b) := by
  obtain ⟨-, -, Φ, -, hΦ⟩ := exists_units_mulEquiv_aut_unit (k := ℂ) hC
  refine ⟨MulEquiv.toAdditive Φ, fun g F hF a b x hxa hxb => ?_⟩
  change Additive.ofMul (conjHom (ρ g) (Φ a)) = Additive.ofMul (Φ b)
  rw [← hF, hΦ F a b x hxa hxb]

/-- **The obstruction for a modular category.** For a non-degenerate braided fusion category `C`
and `ρ : G → Aut^br(C)` the class lies in the third cohomology of `G` with coefficients in the
invertible objects of `C`. It vanishes exactly when a monoidal functor from `G` to the braided
autoequivalences of `C` induces `ρ`, and then these functors up to isomorphism form a torsor under
the second cohomology. -/
theorem obstructionClass_braidedAut (C : FinTensorCat.{0, 0, 1} ℂ) [BraidedCategory C.carrier]
    [IsFusion ℂ C.carrier] (hC : HasTrivialMugerCenter C.carrier) {G : Type 1} [Group G]
    (ρ : G →* Skeleton (BraidedAutGroupoid ℂ C.carrier)) :
    Nonempty (Additive (Skeleton C.carrier)ˣ ≃+
      Rep.res ρ (unitAutModule (BraidedAutGroupoid ℂ C.carrier))) ∧
    (obstructionClass ρ = 0 ↔
      ∃ F : MonoidalFunctor (Discrete G) (BraidedAutGroupoid ℂ C.carrier),
        ∀ g : G, toSkeleton (F.obj ⟨g⟩) = ρ g) ∧
    (obstructionClass ρ = 0 →
      ∃ T : AddTorsor
          (groupCohomology (Rep.res ρ (unitAutModule (BraidedAutGroupoid ℂ C.carrier))) 2)
          (LiftClass ρ),
        ∀ (x : groupCohomology (Rep.res ρ (unitAutModule (BraidedAutGroupoid ℂ C.carrier))) 2)
          (F F' : Lift ρ), T.vadd x (LiftClass.mk F) = LiftClass.mk F' ↔ Lift.IsTwist x F F') :=
  ⟨(exists_coefficients_addEquiv C hC ρ).nonempty,
    ⟨exists_monoidalFunctor_of_eq_zero,
      fun ⟨F, hF⟩ => obstructionClass_eq_zero_of_monoidalFunctor F hF⟩,
    exists_addTorsor_isTwist ρ⟩

open InversionExample

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple

/-- Inversion of the lines of `ℤ/3`, as a homomorphism from the group of order two. -/
def inversionClass : Two →* Skeleton (BraidedAutGroupoid ℂ lines.carrier) where
  toFun g := if g = 1 then 1 else toSkeleton inversionAut
  map_one' := if_pos rfl
  map_mul' := by
    have h2 : ∀ g : Two, g = 1 ∨ g = Two.gen := by decide
    have hne : Two.gen ≠ 1 := by decide
    have hsq : Two.gen * Two.gen = 1 := by decide
    intro g h
    rcases h2 g with rfl | rfl <;> rcases h2 h with rfl | rfl <;>
      simp [hne, hsq, inversionAut_mul_self]

/-- It sends the generator to inversion, which is not the identity. -/
theorem inversionClass_gen :
    inversionClass Two.gen = toSkeleton inversionAut ∧ inversionClass Two.gen ≠ 1 := by
  have h : inversionClass Two.gen = toSkeleton inversionAut :=
    (if_neg (show Two.gen ≠ 1 by decide) :
      (if Two.gen = 1 then 1 else toSkeleton inversionAut) = toSkeleton inversionAut)
  exact ⟨h, fun e => inversionAut_ne_one ((h.symm.trans e).trans Skeleton.one_eq)⟩

/-- **A value in a modular category.** The obstruction of inversion is zero, though inversion is
not the trivial homomorphism: the coefficients have order three and the group order two. -/
theorem obstructionClass_inversion : obstructionClass inversionClass = 0 := by
  obtain ⟨-, -, Φ, -, -⟩ := exists_units_mulEquiv_aut_unit (k := ℂ) lines_hasTrivialMugerCenter
  have hA : ∀ a : Additive (Aut (𝟙_ (BraidedAutGroupoid ℂ lines.carrier))), 3 • a = 0 := fun a => by
    refine Additive.toMul.injective ?_
    rw [toMul_nsmul, toMul_zero, ← Φ.apply_symm_apply (Additive.toMul a), ← map_pow,
      units_pow_three, map_one]
  exact groupCohomology.three_eq_zero_of_coprime hA (by decide) _

/-- Inversion is induced by a monoidal functor from the group of order two. -/
theorem exists_monoidalFunctor_inversion :
    ∃ F : MonoidalFunctor (Discrete Two) (BraidedAutGroupoid ℂ lines.carrier),
      ∀ g : Two, toSkeleton (F.obj ⟨g⟩) = inversionClass g :=
  exists_monoidalFunctor_of_eq_zero obstructionClass_inversion

/-- The group acts on the coefficients of that class through inversion, so not trivially. -/
theorem exists_coefficient_moved :
    ∃ a : Rep.res inversionClass (unitAutModule (BraidedAutGroupoid ℂ lines.carrier)),
      (Rep.res inversionClass (unitAutModule (BraidedAutGroupoid ℂ lines.carrier))).ρ Two.gen a
        ≠ a := by
  obtain ⟨Φ, hΦ⟩ := exists_coefficients_addEquiv lines lines_hasTrivialMugerCenter inversionClass
  let x : Multiplicative (ZMod 3) → lines.carrier := fun p => VecG.single ℂ lineCocycle p
  have hs : ∀ p q : Multiplicative (ZMod 3),
      toSkeleton (x p) * toSkeleton (x q) = toSkeleton (x (p * q)) := fun p q => by
    rw [← Skeleton.toSkeleton_tensorObj]
    exact congr_toSkeleton_of_iso
      (VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) (fun _ => 1))
  have hx : ∀ p, IsUnit (toSkeleton (x p)) := fun p => by
    refine ⟨⟨toSkeleton (x p), toSkeleton (x p⁻¹), ?_, ?_⟩, rfl⟩
    · rw [hs, mul_inv_cancel]; rfl
    · rw [hs, inv_mul_cancel]; rfl
  let p : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  refine ⟨Φ (Additive.ofMul (hx p).unit), fun e => ?_⟩
  have hi : toSkeleton (inversionAut.of.obj.toFunctor.obj (x p)) = toSkeleton (x p⁻¹) := rfl
  rw [hΦ Two.gen inversionAut inversionClass_gen.1.symm (hx p).unit (hx p⁻¹).unit (x p) rfl hi]
    at e
  obtain ⟨j⟩ := _root_.Quotient.exact (congrArg Units.val (Additive.ofMul.injective (Φ.injective e)))
  obtain ⟨i', hj⟩ := VecG.exists_deg_eq_of_iso j PUnit.unit
  exact absurd (show p⁻¹ = p from hj) (by decide)

end Modular

end CategoryTheory.SinhSanity

end
