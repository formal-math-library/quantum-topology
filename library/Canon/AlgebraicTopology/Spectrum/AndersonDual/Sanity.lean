import Canon.AlgebraicTopology.Spectrum.AndersonDual

universe v u

open CategoryTheory Limits MonoidalCategory Opposite

namespace CategoryTheory.Pretriangulated.AndersonDualSanity

section Helper

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The character `π₀(X ∧ Y) → J` of a map `f : Y ⟶ I_J X`, typed as a homomorphism. -/
def chi {X D : C} {J : Type v} [AddCommGroup J] (h : (characterFunctor X J).RepresentableBy D)
    {Y : C} (f : Y ⟶ D) : (𝟙_ C ⟶ X ⊗ Y) →+ J :=
  h.homEquiv f

/-- `F(X, D)` represents `Y ↦ Hom(π₀(X ∧ Y), J)` when `D` represents
`Y ↦ Hom(π₀(S ∧ Y), J)`, through `[Y, F(X, D)] = [X ∧ Y, D]` and `S ∧ (X ∧ Y) ≅ X ∧ Y`. -/
noncomputable def ihomRepresentableBy [MonoidalClosed C] {D : C} {J : Type v} [AddCommGroup J]
    (h : (characterFunctor (𝟙_ C) J).RepresentableBy D) (X : C) :
    (characterFunctor X J).RepresentableBy ((ihom X).obj D) where
  homEquiv {Y} :=
    { toFun := fun g =>
        (chi h (MonoidalClosed.uncurry g)).comp (Preadditive.rightComp (𝟙_ C) (λ_ (X ⊗ Y)).inv)
      invFun := fun (χ : (𝟙_ C ⟶ X ⊗ Y) →+ J) => MonoidalClosed.curry
        (h.homEquiv.symm (χ.comp (Preadditive.rightComp (𝟙_ C) (λ_ (X ⊗ Y)).hom)))
      left_inv := fun g => by
        have hc : ∀ x : (𝟙_ C ⟶ 𝟙_ C ⊗ (X ⊗ Y)) →+ J, h.homEquiv.symm x =
            MonoidalClosed.uncurry g ↔ x = chi h (MonoidalClosed.uncurry g) :=
          fun x => h.homEquiv.symm_apply_eq
        change MonoidalClosed.curry (h.homEquiv.symm (((chi h (MonoidalClosed.uncurry g)).comp
          (Preadditive.rightComp (𝟙_ C) (λ_ (X ⊗ Y)).inv)).comp
            (Preadditive.rightComp (𝟙_ C) (λ_ (X ⊗ Y)).hom))) = g
        rw [MonoidalClosed.curry_eq_iff, hc]
        refine AddMonoidHom.ext fun b => ?_
        change chi h (MonoidalClosed.uncurry g) ((b ≫ (λ_ (X ⊗ Y)).hom) ≫ (λ_ (X ⊗ Y)).inv) =
          chi h (MonoidalClosed.uncurry g) b
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      right_inv := fun (χ : (𝟙_ C ⟶ X ⊗ Y) →+ J) => by
        have hc : ∀ x : (𝟙_ C ⟶ 𝟙_ C ⊗ (X ⊗ Y)) →+ J, chi h (h.homEquiv.symm x) = x :=
          fun x => h.homEquiv.apply_symm_apply x
        change (chi h (MonoidalClosed.uncurry (MonoidalClosed.curry (h.homEquiv.symm
          (χ.comp (Preadditive.rightComp (𝟙_ C) (λ_ (X ⊗ Y)).hom)))))).comp
            (Preadditive.rightComp (𝟙_ C) (λ_ (X ⊗ Y)).inv) = χ
        rw [MonoidalClosed.uncurry_curry, hc]
        refine AddMonoidHom.ext fun a => ?_
        change χ ((a ≫ (λ_ (X ⊗ Y)).inv) ≫ (λ_ (X ⊗ Y)).hom) = χ a
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] }
  homEquiv_comp {Y Y'} f g := by
    have hn : chi h (X ◁ f ≫ MonoidalClosed.uncurry g) =
        (chi h (MonoidalClosed.uncurry g)).comp (Preadditive.rightComp (𝟙_ C) (𝟙_ C ◁ X ◁ f)) :=
      h.homEquiv_comp _ _
    refine AddMonoidHom.ext fun a => ?_
    change chi h (MonoidalClosed.uncurry (f ≫ g)) (a ≫ (λ_ (X ⊗ Y)).inv) =
      chi h (MonoidalClosed.uncurry g) ((a ≫ X ◁ f) ≫ (λ_ (X ⊗ Y')).inv)
    rw [MonoidalClosed.uncurry_natural_left, hn]
    change chi h (MonoidalClosed.uncurry g) ((a ≫ (λ_ (X ⊗ Y)).inv) ≫ 𝟙_ C ◁ X ◁ f) = _
    rw [Category.assoc, Category.assoc, leftUnitor_inv_naturality]

/-- The function object `F(X, D)` into a representing object `D = I_J S` of
`Y ↦ Hom(π₀(S ∧ Y), J)` represents `Y ↦ Hom(π₀(X ∧ Y), J)`; so `I_J X = F(X, I_J S)`.
Catalogue: ht-def-anderson-dual. -/
theorem nonempty_representableBy_ihom [MonoidalClosed C] {D : C} {J : Type v} [AddCommGroup J]
    (h : (characterFunctor (𝟙_ C) J).RepresentableBy D) (X : C) :
    Nonempty ((characterFunctor X J).RepresentableBy ((ihom X).obj D)) :=
  ⟨ihomRepresentableBy h X⟩

end Helper

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalClosed C] [SymmetricCategory C]

omit [SymmetricCategory C] in
/-- A map `u : Y ⟶ I_ℚ X = F(X, Hℚ)` lifts through `I_ℤ X → I_ℚ X` if and only if its character
`π₀(X ∧ Y) → ℚ` takes integer values. This is the `Hom(−, ℤ)` end of the Anderson exact sequence.
Catalogue: ht-def-anderson-dual. -/
theorem exists_lift_andersonDual_iff {IQ IQZ X Y : C}
    (hQ : (characterFunctor (𝟙_ C) (ULift.{v} ℚ)).RepresentableBy IQ)
    (hQZ : (characterFunctor (𝟙_ C)
      (ULift.{v} (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).RepresentableBy IQZ)
    (u : Y ⟶ (ihom X).obj IQ) :
    (∃ w : Y ⟶ andersonDual hQ hQZ X,
        w ≫ (ihom X).map (andersonDualTriangle hQ hQZ).mor₁ = u) ↔
      ∀ a, ∃ k : ℤ, (k : ℚ) = (chi (ihomRepresentableBy hQ X) u a).down := by
  have hT : andersonDualTriangle hQ hQZ ∈ distTriang C :=
    (distinguished_cocone_triangle₁
      (characterDualMap ratToRatModInt hQ hQZ)).choose_spec.choose_spec.choose_spec
  have unit : ∀ {Z : C} (v : Z ⟶ IQ),
      (∃ w : Z ⟶ (andersonDualTriangle hQ hQZ).obj₁, w ≫ (andersonDualTriangle hQ hQZ).mor₁ = v)
        ↔ ∀ b, ∃ k : ℤ, (k : ℚ) = (chi hQ v b).down := by
    intro Z v
    have h1 : chi hQ v = (chi hQ (𝟙 IQ)).comp (Preadditive.rightComp (𝟙_ C) (𝟙_ C ◁ v)) := by
      have := hQ.homEquiv_comp v (𝟙 IQ)
      rw [Category.comp_id] at this
      exact this
    have h2 : chi hQZ (v ≫ characterDualMap ratToRatModInt hQ hQZ) =
        (chi hQZ (characterDualMap ratToRatModInt hQ hQZ)).comp
          (Preadditive.rightComp (𝟙_ C) (𝟙_ C ◁ v)) :=
      hQZ.homEquiv_comp _ _
    have h3 : chi hQZ (characterDualMap ratToRatModInt hQ hQZ) =
        ratToRatModInt.comp (chi hQ (𝟙 IQ)) :=
      hQZ.homEquiv.apply_symm_apply _
    have hcomp : chi hQZ (v ≫ characterDualMap ratToRatModInt hQ hQZ) =
        ratToRatModInt.comp (chi hQ v) := by
      rw [h2, h3, h1]
      exact AddMonoidHom.comp_assoc _ _ _
    have hzero : chi hQZ (0 : Z ⟶ IQZ) = 0 := by
      have h4 : chi hQZ (0 : Z ⟶ IQZ) =
          (chi hQZ (𝟙 IQZ)).comp (Preadditive.rightComp (𝟙_ C) (𝟙_ C ◁ (0 : Z ⟶ IQZ))) := by
        have := hQZ.homEquiv_comp (0 : Z ⟶ IQZ) (𝟙 IQZ)
        rw [Category.comp_id] at this
        exact this
      rw [h4, MonoidalPreadditive.whiskerLeft_zero]
      refine AddMonoidHom.ext fun a => ?_
      simp only [Preadditive.rightComp, comp_zero, AddMonoidHom.coe_comp, AddMonoidHom.mk'_apply,
        Function.comp_apply, map_zero, AddMonoidHom.zero_apply]
    have hred : ∀ x : ULift.{v} ℚ, ratToRatModInt x = 0 ↔ ∃ k : ℤ, (k : ℚ) = x.down := by
      intro x
      have e : ratToRatModInt x = 0 ↔ ((x.down : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) = 0 :=
        ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩
      rw [e, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      simp only [zsmul_eq_mul, mul_one]
    have key : v ≫ (andersonDualTriangle hQ hQZ).mor₂ = 0 ↔
        ∀ b, ∃ k : ℤ, (k : ℚ) = (chi hQ v b).down := by
      change v ≫ characterDualMap ratToRatModInt hQ hQZ = 0 ↔ _
      constructor
      · intro h b
        have h5 : ratToRatModInt.comp (chi hQ v) = 0 :=
          hcomp.symm.trans ((congrArg (chi hQZ) h).trans hzero)
        exact (hred _).1 (DFunLike.congr_fun h5 b)
      · intro h
        apply hQZ.homEquiv.injective
        change chi hQZ (v ≫ characterDualMap ratToRatModInt hQ hQZ) = chi hQZ 0
        rw [hcomp, hzero]
        exact AddMonoidHom.ext fun b => (hred _).2 (h b)
    refine Iff.trans ?_ key
    constructor
    · rintro ⟨w, rfl⟩
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun g : (andersonDualTriangle hQ hQZ).obj₁ ⟶
          (andersonDualTriangle hQ hQZ).obj₃ => w ≫ g) (comp_distTriang_mor_zero₁₂ _ hT)).trans
            comp_zero)
    · intro h
      obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _ hT v h
      exact ⟨w, hw.symm⟩
  have lift : (∃ w : Y ⟶ andersonDual hQ hQZ X,
        w ≫ (ihom X).map (andersonDualTriangle hQ hQZ).mor₁ = u) ↔
      ∃ w : X ⊗ Y ⟶ (andersonDualTriangle hQ hQZ).obj₁,
        w ≫ (andersonDualTriangle hQ hQZ).mor₁ = MonoidalClosed.uncurry u := by
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨MonoidalClosed.uncurry w, (MonoidalClosed.uncurry_natural_right _ _).symm⟩
    · rintro ⟨w, hw⟩
      exact ⟨MonoidalClosed.curry w, (MonoidalClosed.curry_natural_right w _).symm.trans
        ((congrArg MonoidalClosed.curry hw).trans (MonoidalClosed.curry_uncurry u))⟩
  rw [lift, unit]
  constructor
  · intro h a
    exact h _
  · intro h b
    obtain ⟨k, hk⟩ := h (b ≫ (λ_ (X ⊗ Y)).hom)
    refine ⟨k, hk.trans ?_⟩
    change (chi hQ (MonoidalClosed.uncurry u) ((b ≫ (λ_ (X ⊗ Y)).hom) ≫
      (λ_ (X ⊗ Y)).inv)).down = _
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [SymmetricCategory C] in
/-- Every `ℤ`-valued character `φ : π₀(X ∧ Y) → ℤ` is the character of a map `Y ⟶ I_ℤ X`,
read through `I_ℤ X → I_ℚ X`. So `[Y, I_ℤ X] → Hom(π₀(X ∧ Y), ℤ)` is onto, the right-hand
surjection of the Anderson exact sequence.
Catalogue: ht-def-anderson-dual. -/
theorem exists_andersonDual_of_intCharacter {IQ IQZ X Y : C}
    (hQ : (characterFunctor (𝟙_ C) (ULift.{v} ℚ)).RepresentableBy IQ)
    (hQZ : (characterFunctor (𝟙_ C)
      (ULift.{v} (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).RepresentableBy IQZ)
    (φ : (𝟙_ C ⟶ X ⊗ Y) →+ ℤ) :
    ∃ w : Y ⟶ andersonDual hQ hQZ X, ∀ a,
      (chi (ihomRepresentableBy hQ X)
        (w ≫ (ihom X).map (andersonDualTriangle hQ hQZ).mor₁) a).down = (φ a : ℚ) := by
  let hX := ihomRepresentableBy hQ X
  let ψ : (𝟙_ C ⟶ X ⊗ Y) →+ ULift.{v} ℚ :=
    AddEquiv.ulift.symm.toAddMonoidHom.comp ((Int.castAddHom ℚ).comp φ)
  have hψ : ∀ a, (ψ a).down = (φ a : ℚ) := fun a => rfl
  have hs : chi hX (hX.homEquiv.symm ψ) = ψ := hX.homEquiv.apply_symm_apply ψ
  obtain ⟨w, hw⟩ := (exists_lift_andersonDual_iff hQ hQZ (hX.homEquiv.symm ψ)).2 fun a =>
    ⟨φ a, (hψ a).symm.trans
      (congrArg (fun f : (𝟙_ C ⟶ X ⊗ Y) →+ ULift.{v} ℚ => (f a).down) hs.symm)⟩
  refine ⟨w, fun a => ?_⟩
  exact (congrArg (fun f : (𝟙_ C ⟶ X ⊗ Y) →+ ULift.{v} ℚ => (f a).down)
    ((congrArg (chi hX) hw).trans hs)).trans (hψ a)

omit [SymmetricCategory C] in
/-- Degenerate case: the Anderson dual of a zero object is zero, since maps `Y ⟶ I_ℤ 0` are maps
`0 ∧ Y ⟶ I_ℤ S` and `0 ∧ Y = 0` (the smash product is additive).
Catalogue: ht-def-anderson-dual. -/
theorem isZero_andersonDual_of_isZero {IQ IQZ X : C}
    (hQ : (characterFunctor (𝟙_ C) (ULift.{v} ℚ)).RepresentableBy IQ)
    (hQZ : (characterFunctor (𝟙_ C)
      (ULift.{v} (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).RepresentableBy IQZ)
    (hX : IsZero X) : IsZero (andersonDual hQ hQZ X) := by
  have hXD : ∀ D : C, IsZero (X ⊗ D) := fun D => by
    rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, hX.eq_of_src (𝟙 X) 0,
      MonoidalPreadditive.zero_whiskerRight]
  rw [IsZero.iff_id_eq_zero]
  apply MonoidalClosed.uncurry_injective
  exact (hXD _).eq_of_src _ _

omit [MonoidalClosed C] [SymmetricCategory C] in
/-- Test, the source's example `π₀ I_ℤ S = ℤ` in hypothesis form. If `π₋₁ S = 0`, so that the
`Ext` term of the Anderson exact sequence vanishes, and `π₀ S ≅ ℤ`, then `π₀ I_ℤ S ≅ ℤ`. Here
`π_n Z = (S ⟶ S ⊗ Z⟦-n⟧)` read as in `characterFunctor`. This tests the kernel end of the
sequence: a spurious summand of `I_ℤ S` mapping to zero in `Hℚ` would break it.
See more: Bruner–Rognes, *The Adams spectral sequence for topological modular forms*, §10.4,
unnumbered (prose and displayed homotopy fiber sequence).
Catalogue: ht-def-anderson-dual. -/
theorem nonempty_addEquiv_int_andersonDualSphere {IQ IQZ : C}
    (hQ : (characterFunctor (𝟙_ C) (ULift.{v} ℚ)).RepresentableBy IQ)
    (hQZ : (characterFunctor (𝟙_ C)
      (ULift.{v} (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).RepresentableBy IQZ)
    (hneg : Subsingleton (𝟙_ C ⟶ 𝟙_ C ⊗ (𝟙_ C)⟦(1 : ℤ)⟧))
    (e : (𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) ≃+ ℤ) :
    Nonempty ((𝟙_ C ⟶ andersonDualSphere hQ hQZ) ≃+ ℤ) := by
  have hT : andersonDualTriangle hQ hQZ ∈ distTriang C :=
    (distinguished_cocone_triangle₁
      (characterDualMap ratToRatModInt hQ hQZ)).choose_spec.choose_spec.choose_spec
  let m : (andersonDualTriangle hQ hQZ).obj₁ ⟶ IQ := (andersonDualTriangle hQ hQZ).mor₁
  have h1 : ∀ {Z : C} (v : Z ⟶ IQ),
      chi hQ v = (chi hQ (𝟙 IQ)).comp (Preadditive.rightComp (𝟙_ C) (𝟙_ C ◁ v)) := by
    intro Z v
    have := hQ.homEquiv_comp v (𝟙 IQ)
    rw [Category.comp_id] at this
    exact this
  have hzero : ∀ {Z : C}, chi hQZ (0 : Z ⟶ IQZ) = 0 := by
    intro Z
    have h4 : chi hQZ (0 : Z ⟶ IQZ) =
        (chi hQZ (𝟙 IQZ)).comp (Preadditive.rightComp (𝟙_ C) (𝟙_ C ◁ (0 : Z ⟶ IQZ))) := by
      have := hQZ.homEquiv_comp (0 : Z ⟶ IQZ) (𝟙 IQZ)
      rw [Category.comp_id] at this
      exact this
    rw [h4, MonoidalPreadditive.whiskerLeft_zero]
    refine AddMonoidHom.ext fun a => ?_
    simp only [Preadditive.rightComp, comp_zero, AddMonoidHom.coe_comp, AddMonoidHom.mk'_apply,
      Function.comp_apply, map_zero, AddMonoidHom.zero_apply]
  have hadd : ∀ v w : 𝟙_ C ⟶ IQ, chi hQ (v + w) = chi hQ v + chi hQ w := by
    intro v w
    rw [h1, h1 v, h1 w]
    refine AddMonoidHom.ext fun a => ?_
    simp only [Preadditive.rightComp, MonoidalPreadditive.whiskerLeft_add, id_whiskerLeft,
      Preadditive.comp_add, AddMonoidHom.coe_comp, AddMonoidHom.mk'_apply, Function.comp_apply,
      map_add, AddMonoidHom.add_apply]
  have hred : ∀ x : ULift.{v} ℚ, ratToRatModInt x = 0 ↔ ∃ k : ℤ, (k : ℚ) = x.down := by
    intro x
    have e : ratToRatModInt x = 0 ↔ ((x.down : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) = 0 :=
      ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩
    rw [e, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    simp only [zsmul_eq_mul, mul_one]
  have lift : ∀ v : 𝟙_ C ⟶ IQ,
      (∃ w : 𝟙_ C ⟶ (andersonDualTriangle hQ hQZ).obj₁,
          w ≫ m = v) ↔
        ∀ b, ∃ k : ℤ, (k : ℚ) = (chi hQ v b).down := by
    intro v
    have h2 : chi hQZ (v ≫ characterDualMap ratToRatModInt hQ hQZ) =
        (chi hQZ (characterDualMap ratToRatModInt hQ hQZ)).comp
          (Preadditive.rightComp (𝟙_ C) (𝟙_ C ◁ v)) :=
      hQZ.homEquiv_comp _ _
    have h3 : chi hQZ (characterDualMap ratToRatModInt hQ hQZ) =
        ratToRatModInt.comp (chi hQ (𝟙 IQ)) :=
      hQZ.homEquiv.apply_symm_apply _
    have hcomp : chi hQZ (v ≫ characterDualMap ratToRatModInt hQ hQZ) =
        ratToRatModInt.comp (chi hQ v) := by
      rw [h2, h3, h1 v]
      exact AddMonoidHom.comp_assoc _ _ _
    have key : v ≫ (andersonDualTriangle hQ hQZ).mor₂ = 0 ↔
        ∀ b, ∃ k : ℤ, (k : ℚ) = (chi hQ v b).down := by
      change v ≫ characterDualMap ratToRatModInt hQ hQZ = 0 ↔ _
      constructor
      · intro h b
        have h5 : ratToRatModInt.comp (chi hQ v) = 0 :=
          hcomp.symm.trans ((congrArg (chi hQZ) h).trans hzero)
        exact (hred _).1 (DFunLike.congr_fun h5 b)
      · intro h
        apply hQZ.homEquiv.injective
        change chi hQZ (v ≫ characterDualMap ratToRatModInt hQ hQZ) = chi hQZ 0
        rw [hcomp, hzero]
        exact AddMonoidHom.ext fun b => (hred _).2 (h b)
    refine Iff.trans ?_ key
    constructor
    · rintro ⟨w, rfl⟩
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun g : (andersonDualTriangle hQ hQZ).obj₁ ⟶
          (andersonDualTriangle hQ hQZ).obj₃ => w ≫ g) (comp_distTriang_mor_zero₁₂ _ hT)).trans
            comp_zero)
    · intro h
      obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _ hT v h
      exact ⟨w, hw.symm⟩
  have hsub : ∀ h : 𝟙_ C ⟶ IQZ⟦(-1 : ℤ)⟧, h = 0 := by
    intro h
    have hs : ∀ f g : (𝟙_ C)⟦(1 : ℤ)⟧ ⟶ IQZ, f = g := fun f g => hQZ.homEquiv.injective
      (AddMonoidHom.ext fun a => by
        change chi hQZ f a = chi hQZ g a
        rw [Subsingleton.elim a 0, map_zero, map_zero])
    apply (shiftFunctor C (1 : ℤ)).map_injective
    rw [Functor.map_zero, ← cancel_mono
      ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by norm_num)).hom.app IQZ)]
    exact hs _ _
  have hinj : ∀ g : 𝟙_ C ⟶ (andersonDualTriangle hQ hQZ).obj₁,
      g ≫ m = 0 → g = 0 := by
    intro g hg
    obtain ⟨h, rfl⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) g hg
    rw [hsub h]
    exact zero_comp
  let u : 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C := e.symm 1
  have hu : ∀ a, a = e a • u := fun a => by
    rw [← map_zsmul, smul_eq_mul, mul_one, AddEquiv.symm_apply_apply]
  have hchi0 : chi hQ (0 : 𝟙_ C ⟶ IQ) = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  let Ψ : (𝟙_ C ⟶ (andersonDualTriangle hQ hQZ).obj₁) →+ ℚ :=
    AddMonoidHom.mk' (fun g => (chi hQ (g ≫ m) u).down)
      fun g g' => by
        have hm : (g + g') ≫ m = g ≫ m + g' ≫ m := Preadditive.add_comp _ _ _ _ _ _
        change (chi hQ ((g + g') ≫ m) u).down = _
        rw [hm, hadd]
        rfl
  have hΨinj : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).2 fun g hg => hinj g (hQ.homEquiv.injective ?_)
    change chi hQ (g ≫ m) = chi hQ 0
    rw [hchi0]
    refine AddMonoidHom.ext fun a => ?_
    rw [hu a, map_zsmul]
    exact congrArg ULift.up ((congrArg (e a • ·) hg).trans (smul_zero _))
  have hrange : Ψ.range = (Int.castAddHom ℚ).range := by
    ext q
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨k, hk⟩ := (lift (g ≫ m)).1 ⟨g, rfl⟩ u
      exact ⟨k, hk⟩
    · rintro ⟨k, rfl⟩
      let χ : (𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) →+ ULift.{v} ℚ := AddEquiv.ulift.symm.toAddMonoidHom.comp
        ((Int.castAddHom ℚ).comp ((AddMonoidHom.mulLeft k).comp e.toAddMonoidHom))
      have hχ : chi hQ (hQ.homEquiv.symm χ) = χ := hQ.homEquiv.apply_symm_apply χ
      obtain ⟨w, hw⟩ := (lift (hQ.homEquiv.symm χ)).2 fun b => ⟨k * e b, by
        rw [hχ]
        rfl⟩
      refine ⟨w, ?_⟩
      change (chi hQ (w ≫ m) u).down = _
      rw [hw, hχ]
      change ((k * e (e.symm 1) : ℤ) : ℚ) = _
      rw [AddEquiv.apply_symm_apply, mul_one]
      rfl
  exact ⟨(AddMonoidHom.ofInjective hΨinj).trans ((AddEquiv.addSubgroupCongr hrange).trans
    (AddMonoidHom.ofInjective (Int.cast_injective (α := ℚ))).symm)⟩

omit [MonoidalClosed C] [SymmetricCategory C] in
/-- Under the same hypotheses `π₀ I_ℤ S ≅ ℤ` is not isomorphic to `π₀ I = Hom(π₀ S, ℚ/ℤ)`,
which is torsion, so `I_ℤ S` is not the Brown–Comenetz object `I`.
See more: Bruner–Rognes, *The Adams spectral sequence for topological modular forms*, §10.4,
unnumbered (prose and displayed homotopy fiber sequence).
Catalogue: ht-def-anderson-dual. -/
theorem isEmpty_addEquiv_andersonDualSphere_brownComenetz {IQ IQZ : C}
    (hQ : (characterFunctor (𝟙_ C) (ULift.{v} ℚ)).RepresentableBy IQ)
    (hQZ : (characterFunctor (𝟙_ C)
      (ULift.{v} (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).RepresentableBy IQZ)
    (hneg : Subsingleton (𝟙_ C ⟶ 𝟙_ C ⊗ (𝟙_ C)⟦(1 : ℤ)⟧))
    (e : (𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) ≃+ ℤ) :
    IsEmpty ((𝟙_ C ⟶ andersonDualSphere hQ hQZ) ≃+ (𝟙_ C ⟶ IQZ)) := by
  obtain ⟨φ⟩ := nonempty_addEquiv_int_andersonDualSphere hQ hQZ hneg e
  refine ⟨fun f => ?_⟩
  have h1 : ∀ x : 𝟙_ C ⟶ IQZ,
      chi hQZ x = (chi hQZ (𝟙 IQZ)).comp (Preadditive.rightComp (𝟙_ C) (𝟙_ C ◁ x)) := by
    intro x
    have := hQZ.homEquiv_comp x (𝟙 IQZ)
    rw [Category.comp_id] at this
    exact this
  let c : (𝟙_ C ⟶ IQZ) →+
      ((𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) →+ ULift.{v} (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) :=
    AddMonoidHom.mk' (chi hQZ) fun x y => by
      rw [h1, h1 x, h1 y]
      refine AddMonoidHom.ext fun a => ?_
      simp only [Preadditive.rightComp, MonoidalPreadditive.whiskerLeft_add, id_whiskerLeft,
        Preadditive.comp_add, AddMonoidHom.coe_comp, AddMonoidHom.mk'_apply, Function.comp_apply,
        map_add, AddMonoidHom.add_apply]
  have hc : Function.Injective c := hQZ.homEquiv.injective
  let u : 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C := e.symm 1
  have hu : ∀ a, a = e a • u := fun a => by
    rw [← map_zsmul, smul_eq_mul, mul_one, AddEquiv.symm_apply_apply]
  let y := f (φ.symm 1)
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (c y u).down
  have hy : r.den • y = 0 := by
    apply hc
    rw [map_nsmul, map_zero]
    refine AddMonoidHom.ext fun a => ?_
    rw [AddMonoidHom.nsmul_apply, AddMonoidHom.zero_apply, hu a, map_zsmul, smul_comm]
    refine (congrArg (e a • ·) ?_).trans (smul_zero _)
    apply ULift.ext
    change r.den • (c y u).down = 0
    rw [← hr, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨r.num, by rw [nsmul_eq_mul, zsmul_eq_mul, mul_one, Rat.den_mul_eq_num]⟩
  have h0 : (r.den : ℤ) = 0 := by
    have := congrArg φ (f.injective ((map_nsmul f _ _).trans (hy.trans (map_zero f).symm)))
    rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply, nsmul_eq_mul, mul_one] at this
    exact this
  exact r.den_nz (by exact_mod_cast h0)

omit [MonoidalPreadditive C] in
/-- The triangle identity of the double-duality map: `I_ℤ(ρ_X) ∘ ρ_{I_ℤ X} = 𝟙 (I_ℤ X)`, so
`andersonDualFunctor` is adjoint to its own opposite on the right, with unit `ρ`.
Catalogue: ht-def-anderson-dual. -/
theorem andersonDoubleDual_triangle {IQ IQZ : C}
    (hQ : (characterFunctor (𝟙_ C) (ULift.{v} ℚ)).RepresentableBy IQ)
    (hQZ : (characterFunctor (𝟙_ C)
      (ULift.{v} (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).RepresentableBy IQZ) (X : C) :
    (andersonDoubleDual hQ hQZ).app (andersonDual hQ hQZ X) ≫
      (andersonDualFunctor hQ hQZ).map ((andersonDoubleDual hQ hQZ).app X).op =
        𝟙 (andersonDual hQ hQZ X) := by
  change MonoidalClosed.curry ((β_ ((ihom ((ihom X).obj (andersonDualSphere hQ hQZ))).obj
      (andersonDualSphere hQ hQZ)) ((ihom X).obj (andersonDualSphere hQ hQZ))).hom ≫
      (ihom.ev _).app (andersonDualSphere hQ hQZ)) ≫
    (MonoidalClosed.pre (MonoidalClosed.curry ((β_ ((ihom X).obj (andersonDualSphere hQ hQZ))
      X).hom ≫ (ihom.ev X).app (andersonDualSphere hQ hQZ)))).app (andersonDualSphere hQ hQZ) =
      𝟙 _
  apply MonoidalClosed.uncurry_injective
  simp only [Functor.id_obj, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry,
    BraidedCategory.braiding_naturality_left_assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
    SymmetricCategory.symmetry_assoc, MonoidalClosed.uncurry_id_eq_ev]

omit [MonoidalPreadditive C] in
/-- Pin, not a characterisation: the double-duality map `ρ : X ⟶ I_ℤ(I_ℤ X)` is adjoint to the
pairing `I_ℤ X ∧ X ≅ X ∧ I_ℤ X → I_ℤ S`, braiding followed by evaluation. It unfolds the definition
and records its text; `andersonDoubleDual_triangle` is the property test.
Catalogue: ht-def-anderson-dual. -/
theorem uncurry_andersonDoubleDual_app {IQ IQZ : C}
    (hQ : (characterFunctor (𝟙_ C) (ULift.{v} ℚ)).RepresentableBy IQ)
    (hQZ : (characterFunctor (𝟙_ C)
      (ULift.{v} (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).RepresentableBy IQZ) (X : C) :
    MonoidalClosed.uncurry ((andersonDoubleDual hQ hQZ).app X) =
      (β_ (andersonDual hQ hQZ X) X).hom ≫ (ihom.ev X).app (andersonDualSphere hQ hQZ) :=
  MonoidalClosed.uncurry_curry _

end CategoryTheory.Pretriangulated.AndersonDualSanity
