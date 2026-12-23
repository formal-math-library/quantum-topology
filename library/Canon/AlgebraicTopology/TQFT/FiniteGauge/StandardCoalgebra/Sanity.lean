import Canon.AlgebraicTopology.TQFT.FiniteGauge.StandardCoalgebra
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Coalgebra.Sanity
import Canon.AlgebraicTopology.TQFT.FiniteGauge.LevelLineBundle.Sanity
import Canon.Lemmas.FiniteGauge.CircleCoalgebra
import Canon.Lemmas.FiniteGauge.StandardCoalgebra

/-!
# Tests for the standard coalgebra of the circle

The tests are on `DijkgraafWitten.standardCoalgebra Γ ω hω`, the pair of structure maps on the
space of sections of the circle line bundle of a cocycle `ω`: the values of the coproduct, of
the counit and of the antiinvolution with the phases of the cocycle, the laws of a unitary
coalgebra with antiinvolution, the agreement with the listed space of sections
`DijkgraafWitten.CircleCoalgebra`, the zero cocycle, which gives the coalgebra of the theory
without twist, and the cocycle `abc/2` on `ℤ/2`, where the coproduct and the antiinvolution get
a sign.
-/

noncomputable section

namespace StandardCoalgebraSanity

open CategoryTheory DijkgraafWitten
open scoped TensorProduct

/-- The morphisms of `ConjGroupoid Γ` are read in its structure of groupoid, as the
multiplicative line bundles over it read them. -/
local instance instCategoryConjGroupoid (Γ : Type) [Group Γ] : Category (ConjGroupoid Γ) :=
  Groupoid.toCategory

section Cocycle

variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] (ω : Γ → Γ → Γ → AddCircle (1 : ℝ))
  (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)

/-- Characterisation (the coproduct at a composable pair, through the isometry): the component
of `Δa` at `(T₁, T₂)` is the value of `a` at the composite, read in `L_{T₁} ⊗ L_{T₂}` through
the gluing isometry of the lines. -/
theorem comul_component (a : (circleLineBundle ω hω).L2Sections) {X Y Z : ConjGroupoid Γ}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    TensorProduct.map
        (PiLp.projₗ 2 (fun T : Σ X Y : ConjGroupoid Γ, X ⟶ Y =>
          (circleLineBundle ω hω).line T.2.2) (⟨X, Y, f⟩ : Σ X Y : ConjGroupoid Γ, X ⟶ Y))
        (PiLp.projₗ 2 (fun T : Σ X Y : ConjGroupoid Γ, X ⟶ Y =>
          (circleLineBundle ω hω).line T.2.2) (⟨Y, Z, g⟩ : Σ X Y : ConjGroupoid Γ, X ⟶ Y))
        ((standardCoalgebra Γ ω hω).1.comul a) =
      ((circleLineBundle ω hω).mul rfl).symm (a ⟨X, Z, f ≫ g⟩) := by
  change TensorProduct.map _ _ (TensorProduct.map _ _
    ((circleLineBundle ω hω).comulTotal (WithLp.ofLp a))) = _
  rw [TensorProduct.map_map]
  exact (circleLineBundle ω hω).map_proj_comulTotal rfl (WithLp.ofLp a)

/-- Characterisation (the coproduct with the phase of the cocycle): the component of `Δa` at the
composable classes `T₁ = ⟨x, g₁⟩`, `T₂ = ⟨g₁xg₁⁻¹, g₂⟩` is `e^{-2πiτ} a(T₁ ∘ T₂)`, where
`τ = ω(g₂, g₁xg₁⁻¹, g₁) - ω(g₂g₁x(g₂g₁)⁻¹, g₂, g₁) - ω(g₂, g₁, x)` is the transgression of the
cocycle. -/
theorem comul_component_cocycle (a : (circleLineBundle ω hω).L2Sections)
    {X Y Z : ConjGroupoid Γ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    TensorProduct.lid ℂ ℂ (TensorProduct.map
        (PiLp.projₗ 2 (fun T : Σ X Y : ConjGroupoid Γ, X ⟶ Y =>
          (circleLineBundle ω hω).line T.2.2) (⟨X, Y, f⟩ : Σ X Y : ConjGroupoid Γ, X ⟶ Y))
        (PiLp.projₗ 2 (fun T : Σ X Y : ConjGroupoid Γ, X ⟶ Y =>
          (circleLineBundle ω hω).line T.2.2) (⟨Y, Z, g⟩ : Σ X Y : ConjGroupoid Γ, X ⟶ Y))
        ((standardCoalgebra Γ ω hω).1.comul a)) =
      ((AddCircle.toCircle (loopTransgression ω X.back (ConjAct.ofConjAct g.val)
        (ConjAct.ofConjAct f.val)) : Circle) : ℂ)⁻¹ * @id ℂ (a ⟨X, Z, f ≫ g⟩) := by
  refine (congrArg (TensorProduct.lid ℂ ℂ) (comul_component ω hω a f g)).trans ?_
  change TensorProduct.lid ℂ ℂ (((TensorProduct.lid ℂ ℂ).trans (LinearEquiv.smulOfUnit
    (Circle.toUnits (AddCircle.toCircle (loopTransgression ω X.back (ConjAct.ofConjAct g.val)
      (ConjAct.ofConjAct f.val)))))).symm (@id ℂ (a ⟨X, Z, f ≫ g⟩))) = _
  rw [LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply]
  change (((Circle.toUnits (AddCircle.toCircle (loopTransgression ω X.back
    (ConjAct.ofConjAct g.val) (ConjAct.ofConjAct f.val))))⁻¹ : ℂˣ) : ℂ) * _ = _
  rw [Units.val_inv_eq_inv_val]
  rfl

/-- Characterisation (the coproduct at a pair which cannot be glued): the component of `Δa` at
two classes which are not composable is zero. -/
theorem comul_component_of_ne (a : (circleLineBundle ω hω).L2Sections)
    (T₁ T₂ : Σ X Y : ConjGroupoid Γ, X ⟶ Y) (h : T₁.2.1 ≠ T₂.1) :
    TensorProduct.map
        (PiLp.projₗ 2 (fun T : Σ X Y : ConjGroupoid Γ, X ⟶ Y =>
          (circleLineBundle ω hω).line T.2.2) T₁)
        (PiLp.projₗ 2 (fun T : Σ X Y : ConjGroupoid Γ, X ⟶ Y =>
          (circleLineBundle ω hω).line T.2.2) T₂)
        ((standardCoalgebra Γ ω hω).1.comul a) = 0 := by
  change TensorProduct.map _ _ (TensorProduct.map _ _
    ((circleLineBundle ω hω).comulTotal (WithLp.ofLp a))) = _
  rw [TensorProduct.map_map]
  exact (circleLineBundle ω hω).map_proj_comulTotal_of_ne T₁ T₂ h (WithLp.ofLp a)

/-- Characterisation (the counit, through the trivialisations): `ε(a)` is the sum over the
objects `x` of the coordinate of `a(1_x)` on the unit vector of the line over the identity. -/
theorem counit_apply (a : (circleLineBundle ω hω).L2Sections) :
    (standardCoalgebra Γ ω hω).1.counit a =
      ∑ X : ConjGroupoid Γ, inner ℂ ((circleLineBundle ω hω).unit X) (a ⟨X, X, 𝟙 X⟩) :=
  (circleLineBundle ω hω).counit_apply (WithLp.ofLp a)

/-- Characterisation (the counit with the phase of the cocycle): `ε(a)` is the sum over `x` of
`e^{2πiτ} a⟨x, e⟩`, where `τ` is the transgression of the cocycle at `⟨x, e⟩` taken twice, the
coordinate of `a⟨x, e⟩` on the unit vector `e^{-2πiτ}`. -/
theorem counit_cocycle (a : (circleLineBundle ω hω).L2Sections) :
    (standardCoalgebra Γ ω hω).1.counit a =
      ∑ X : ConjGroupoid Γ, ((AddCircle.toCircle (loopTransgression ω X.back 1 1) : Circle) : ℂ) *
        @id ℂ (a ⟨X, X, 𝟙 X⟩) := by
  refine (counit_apply ω hω a).trans (Finset.sum_congr rfl fun X _ => ?_)
  change inner ℂ (((AddCircle.toCircle (-loopTransgression ω X.back 1 1) : Circle) : ℂ))
    (@id ℂ (a ⟨X, X, 𝟙 X⟩)) = _
  rw [RCLike.inner_apply, ← Circle.coe_inv_eq_conj, ← AddCircle.toCircle_neg, neg_neg, mul_comm]

/-- Value (the counit of a normalised cocycle): when `ω` vanishes as soon as its middle argument
is `1`, the trivialisations are the unit vectors `1`, and `ε(a)` is the plain sum of the values
of `a` at the identity classes. -/
theorem counit_of_normalized (hω₁ : ∀ p r, ω p 1 r = 0)
    (a : (circleLineBundle ω hω).L2Sections) :
    (standardCoalgebra Γ ω hω).1.counit a = ∑ X : ConjGroupoid Γ, @id ℂ (a ⟨X, X, 𝟙 X⟩) := by
  refine (counit_apply ω hω a).trans (Finset.sum_congr rfl fun X _ => ?_)
  change inner ℂ (@id ℂ ((circleLineBundle ω hω).unit X)) (@id ℂ (a ⟨X, X, 𝟙 X⟩)) = _
  rw [LevelLineBundleSanity.circleLineBundle_unit ω hω hω₁, RCLike.inner_apply, map_one, mul_one]

/-- Characterisation (the antiinvolution, through the isometry and the trivialisation): `ā(T)`
is the vector of `L_T` with `⟪ā(T), v⟫ = ⟪1, v · a(T⁻¹)⟫`, the product being read in the line
over the identity of the source. -/
theorem inner_bar (a : (circleLineBundle ω hω).L2Sections) {X Y : ConjGroupoid Γ} (f : X ⟶ Y)
    (v : (circleLineBundle ω hω).line f) :
    inner ℂ ((standardCoalgebra Γ ω hω).2 a ⟨X, Y, f⟩) v =
      inner ℂ ((circleLineBundle ω hω).unit X)
        ((circleLineBundle ω hω).mul (Groupoid.comp_inv f) (v ⊗ₜ a ⟨Y, X, Groupoid.inv f⟩)) :=
  (circleLineBundle ω hω).inner_lineConj f _ v

/-- Characterisation (no choice of side): the product in the other order, read in the line over
the identity of the target, gives the same vector `ā(T)`. -/
theorem inner_bar' (a : (circleLineBundle ω hω).L2Sections) {X Y : ConjGroupoid Γ} (f : X ⟶ Y)
    (v : (circleLineBundle ω hω).line f) :
    inner ℂ ((standardCoalgebra Γ ω hω).2 a ⟨X, Y, f⟩) v =
      inner ℂ ((circleLineBundle ω hω).unit Y)
        ((circleLineBundle ω hω).mul (Groupoid.inv_comp f) (a ⟨Y, X, Groupoid.inv f⟩ ⊗ₜ v)) :=
  ((circleLineBundle ω hω).isConj_lineConj f _).inner_eq' _ v

/-- Characterisation (the antiinvolution with the phases of the cocycle): at a class
`T = ⟨x, g⟩` the value of `ā` is the complex conjugate of `e^{2πi(τ₁ + τ)} a(T⁻¹)`, where `τ`
is the transgression of the cocycle at `T` followed by `T⁻¹` and `τ₁` the one at `⟨x, e⟩` taken
twice. -/
theorem bar_cocycle (a : (circleLineBundle ω hω).L2Sections) {X Y : ConjGroupoid Γ}
    (f : X ⟶ Y) :
    @id ℂ ((standardCoalgebra Γ ω hω).2 a ⟨X, Y, f⟩) =
      star (((AddCircle.toCircle (loopTransgression ω X.back 1 1 + loopTransgression ω X.back
          (ConjAct.ofConjAct (Groupoid.inv f).val) (ConjAct.ofConjAct f.val)) : Circle) : ℂ) *
        @id ℂ (a ⟨Y, X, Groupoid.inv f⟩)) := by
  have h := inner_bar ω hω a f (1 : ℂ)
  change inner ℂ (@id ℂ ((standardCoalgebra Γ ω hω).2 a ⟨X, Y, f⟩)) (1 : ℂ) =
    inner ℂ (((AddCircle.toCircle (-loopTransgression ω X.back 1 1) : Circle) : ℂ))
      (((AddCircle.toCircle (loopTransgression ω X.back
        (ConjAct.ofConjAct (Groupoid.inv f).val) (ConjAct.ofConjAct f.val)) : Circle) : ℂ) *
          ((1 : ℂ) * @id ℂ (a ⟨Y, X, Groupoid.inv f⟩))) at h
  rw [RCLike.inner_apply, RCLike.inner_apply, one_mul, one_mul, ← Circle.coe_inv_eq_conj,
    ← AddCircle.toCircle_neg, neg_neg] at h
  have h' := congrArg (starRingEnd ℂ) h
  rw [Complex.conj_conj] at h'
  rw [h', Complex.star_def, AddCircle.toCircle_add, Circle.coe_mul]
  congr 1
  ring

/-- Value (the antiinvolution of a normalised cocycle): when `ω` vanishes as soon as its middle
argument is `1`, the value of `ā` at `T = ⟨x, g⟩` is the complex conjugate of `e^{2πiτ} a(T⁻¹)`,
where `τ` is the transgression of the cocycle at `T` followed by `T⁻¹`. -/
theorem bar_of_normalized (hω₁ : ∀ p r, ω p 1 r = 0) (a : (circleLineBundle ω hω).L2Sections)
    {X Y : ConjGroupoid Γ} (f : X ⟶ Y) :
    @id ℂ ((standardCoalgebra Γ ω hω).2 a ⟨X, Y, f⟩) =
      star (((AddCircle.toCircle (loopTransgression ω X.back
          (ConjAct.ofConjAct (Groupoid.inv f).val) (ConjAct.ofConjAct f.val)) : Circle) : ℂ) *
        @id ℂ (a ⟨Y, X, Groupoid.inv f⟩)) := by
  have h := inner_bar ω hω a f (1 : ℂ)
  change inner ℂ (@id ℂ ((standardCoalgebra Γ ω hω).2 a ⟨X, Y, f⟩)) (1 : ℂ) =
    inner ℂ (@id ℂ ((circleLineBundle ω hω).unit X))
      (((AddCircle.toCircle (loopTransgression ω X.back
        (ConjAct.ofConjAct (Groupoid.inv f).val) (ConjAct.ofConjAct f.val)) : Circle) : ℂ) *
          ((1 : ℂ) * @id ℂ (a ⟨Y, X, Groupoid.inv f⟩))) at h
  rw [LevelLineBundleSanity.circleLineBundle_unit ω hω hω₁, RCLike.inner_apply,
    RCLike.inner_apply, map_one, mul_one, one_mul, one_mul] at h
  rw [← h, Complex.star_def, Complex.conj_conj]

/-- Characterisation (the identification of lines is isometric): the value of `ā` at a class has
the norm of the value of `a` at the inverse class. -/
theorem norm_bar_apply (a : (circleLineBundle ω hω).L2Sections) {X Y : ConjGroupoid Γ}
    (f : X ⟶ Y) :
    ‖(standardCoalgebra Γ ω hω).2 a ⟨X, Y, f⟩‖ = ‖a ⟨Y, X, Groupoid.inv f⟩‖ :=
  ((circleLineBundle ω hω).isConj_lineConj f _).norm_eq

/-- Characterisation (every class has mass one): the antiinvolution preserves the norm of `A`,
whose square is the plain sum `∑_T ‖a(T)‖²` over the classes. -/
theorem norm_bar_sq (a : (circleLineBundle ω hω).L2Sections) :
    ‖(standardCoalgebra Γ ω hω).2 a‖ ^ 2 =
      ∑ T : Σ X Y : ConjGroupoid Γ, X ⟶ Y, ‖a T‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hinv : Function.Involutive (fun T : Σ X Y : ConjGroupoid Γ, X ⟶ Y =>
      (⟨T.2.1, T.1, Groupoid.inv T.2.2⟩ : Σ X Y : ConjGroupoid Γ, X ⟶ Y)) := by
    rintro ⟨X, Y, f⟩
    simp only [Groupoid.inv_eq_inv, IsIso.inv_inv]
  refine Fintype.sum_bijective _ hinv.bijective _ _ fun T => ?_
  obtain ⟨X, Y, f⟩ := T
  exact congrArg (· ^ 2) (norm_bar_apply ω hω a f)

/-- Characterisation (antilinear): the antiinvolution is conjugate-linear, so it is not the
identity of `A` and not linear: `bar (i a) = -i bar a`. -/
theorem bar_I_smul (a : (circleLineBundle ω hω).L2Sections) :
    (standardCoalgebra Γ ω hω).2 (Complex.I • a) =
      -(Complex.I • (standardCoalgebra Γ ω hω).2 a) := by
  rw [LinearMap.map_smulₛₗ, Complex.conj_I, neg_smul]

/-- Characterisation (involution): `bar (bar a) = a`. -/
theorem bar_bar (a : (circleLineBundle ω hω).L2Sections) :
    (standardCoalgebra Γ ω hω).2 ((standardCoalgebra Γ ω hω).2 a) = a :=
  standardBar_standardBar Γ (circleLineBundle ω hω) a

/-- Characterisation (antiinvolution of the coalgebra): the coproduct of `ā` is the coproduct of
`a` with its two factors exchanged and conjugated, `Δā = (¯ ⊗ ¯)(τ Δa)`. -/
theorem comul_bar (a : (circleLineBundle ω hω).L2Sections) :
    (standardCoalgebra Γ ω hω).1.comul ((standardCoalgebra Γ ω hω).2 a) =
      TensorProduct.map ((standardCoalgebra Γ ω hω).2) ((standardCoalgebra Γ ω hω).2)
        (TensorProduct.comm ℂ _ _ ((standardCoalgebra Γ ω hω).1.comul a)) := by
  have h : ∀ t : (circleLineBundle ω hω).Sections ⊗[ℂ] (circleLineBundle ω hω).Sections,
      TensorProduct.map ((standardCoalgebra Γ ω hω).2) ((standardCoalgebra Γ ω hω).2)
        (TensorProduct.comm ℂ _ _ (TensorProduct.map
          (WithLp.linearEquiv 2 ℂ (circleLineBundle ω hω).Sections).symm.toLinearMap
          (WithLp.linearEquiv 2 ℂ (circleLineBundle ω hω).Sections).symm.toLinearMap t)) =
      TensorProduct.map
        (WithLp.linearEquiv 2 ℂ (circleLineBundle ω hω).Sections).symm.toLinearMap
        (WithLp.linearEquiv 2 ℂ (circleLineBundle ω hω).Sections).symm.toLinearMap
        (TensorProduct.map (circleLineBundle ω hω).conj (circleLineBundle ω hω).conj
          (TensorProduct.comm ℂ _ _ t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y => rfl
  change TensorProduct.map _ _ ((circleLineBundle ω hω).comulTotal
      ((circleLineBundle ω hω).conj (WithLp.ofLp a))) =
    TensorProduct.map ((standardCoalgebra Γ ω hω).2) ((standardCoalgebra Γ ω hω).2)
      (TensorProduct.comm ℂ _ _ (TensorProduct.map _ _
        ((circleLineBundle ω hω).comulTotal (WithLp.ofLp a))))
  rw [h, (circleLineBundle ω hω).comulTotal_conj]

/-- Characterisation (counit and antiinvolution): `ε(ā)` is the complex conjugate of `ε(a)`. -/
theorem counit_bar (a : (circleLineBundle ω hω).L2Sections) :
    (standardCoalgebra Γ ω hω).1.counit ((standardCoalgebra Γ ω hω).2 a) =
      starRingEnd ℂ ((standardCoalgebra Γ ω hω).1.counit a) :=
  (circleLineBundle ω hω).counit_conj (WithLp.ofLp a)

/-- Characterisation (the source's claim, coalgebra): the coproduct is coassociative and the
counit is a counit for it on both sides. -/
theorem coalgebra_laws :
    (TensorProduct.assoc ℂ (circleLineBundle ω hω).L2Sections (circleLineBundle ω hω).L2Sections
        (circleLineBundle ω hω).L2Sections).toLinearMap ∘ₗ
        ((standardCoalgebra Γ ω hω).1.comul).rTensor (circleLineBundle ω hω).L2Sections ∘ₗ
          (standardCoalgebra Γ ω hω).1.comul =
      ((standardCoalgebra Γ ω hω).1.comul).lTensor (circleLineBundle ω hω).L2Sections ∘ₗ
        (standardCoalgebra Γ ω hω).1.comul ∧
    ((standardCoalgebra Γ ω hω).1.counit).rTensor (circleLineBundle ω hω).L2Sections ∘ₗ
        (standardCoalgebra Γ ω hω).1.comul =
      TensorProduct.mk ℂ ℂ (circleLineBundle ω hω).L2Sections 1 ∧
    ((standardCoalgebra Γ ω hω).1.counit).lTensor (circleLineBundle ω hω).L2Sections ∘ₗ
        (standardCoalgebra Γ ω hω).1.comul =
      (TensorProduct.mk ℂ (circleLineBundle ω hω).L2Sections ℂ).flip 1 :=
  ⟨standardComul_coassoc Γ (circleLineBundle ω hω),
    rTensor_standardCounit_comp_standardComul Γ (circleLineBundle ω hω),
    lTensor_standardCounit_comp_standardComul Γ (circleLineBundle ω hω)⟩

/-- Characterisation (the source's claim, unitarity): for the inner products of `A` and of
`A ⊗ A`, `(Δa, b ⊗ c) = (a ⊗ c̄, Δb)` and `(Δa, b ⊗ c) = (b̄ ⊗ a, Δc)`. -/
theorem inner_comul (a b c : (circleLineBundle ω hω).L2Sections) :
    inner ℂ ((standardCoalgebra Γ ω hω).1.comul a) (b ⊗ₜ[ℂ] c) =
        inner ℂ (a ⊗ₜ[ℂ] (standardCoalgebra Γ ω hω).2 c)
          ((standardCoalgebra Γ ω hω).1.comul b) ∧
      inner ℂ ((standardCoalgebra Γ ω hω).1.comul a) (b ⊗ₜ[ℂ] c) =
        inner ℂ ((standardCoalgebra Γ ω hω).2 b ⊗ₜ[ℂ] a)
          ((standardCoalgebra Γ ω hω).1.comul c) :=
  ⟨inner_standardComul_left Γ (circleLineBundle ω hω) a b c,
    inner_standardComul_right Γ (circleLineBundle ω hω) a b c⟩

/-- Characterisation (the source's claim, assembled): the standard coalgebra of a cocycle is a
unitary coalgebra with antiinvolution.  There is a coalgebra whose coproduct and counit are
those of the first component, and over it a unitary structure whose antiinvolution is the
second component. -/
theorem exists_unitaryStructure :
    ∃ (c : Coalgebra ℂ (circleLineBundle ω hω).L2Sections)
      (U : @Coalgebra.UnitaryStructure (circleLineBundle ω hω).L2Sections _ _ c),
      c.toCoalgebraStruct = (standardCoalgebra Γ ω hω).1 ∧
        U.bar = (standardCoalgebra Γ ω hω).2 :=
  ⟨standardCoalgebra.coalgebra Γ ω hω, standardCoalgebra.unitaryStructure Γ ω hω, rfl, rfl⟩

/-- Test (the counit sees the identity classes only): a section supported at a class which is
not an identity has counit zero. -/
theorem counit_single_of_ne (T : Σ X Y : ConjGroupoid Γ, X ⟶ Y)
    (hT : ∀ X : ConjGroupoid Γ, T ≠ ⟨X, X, 𝟙 X⟩) (v : (circleLineBundle ω hω).line T.2.2) :
    (standardCoalgebra Γ ω hω).1.counit (PiLp.single 2 T v) = 0 := by
  rw [counit_apply]
  refine Finset.sum_eq_zero fun X _ => ?_
  rw [PiLp.single_eq_of_ne 2 (Ne.symm (hT X)), inner_zero_right]

/-- Test (the trivialisation is the unit vector): the section which is the unit vector at the
identity class of `x` and zero elsewhere has counit one. -/
theorem counit_single_unit (X : ConjGroupoid Γ) :
    (standardCoalgebra Γ ω hω).1.counit
      (PiLp.single 2 (⟨X, X, 𝟙 X⟩ : Σ X Y : ConjGroupoid Γ, X ⟶ Y)
        ((circleLineBundle ω hω).unit X)) = 1 := by
  rw [counit_apply, Finset.sum_eq_single X]
  · rw [PiLp.single_eq_same 2, (circleLineBundle ω hω).inner_unit_unit]
  · intro Y _ hY
    have h : (⟨Y, Y, 𝟙 Y⟩ : Σ X Y : ConjGroupoid Γ, X ⟶ Y) ≠ ⟨X, X, 𝟙 X⟩ := fun h =>
      hY (congrArg Sigma.fst h)
    rw [PiLp.single_eq_of_ne 2 h, inner_zero_right]
  · exact fun h => absurd (Finset.mem_univ _) h

end Cocycle

section Examples

open LevelLineBundleSanity

/-- Example (the cocycle `abc/2` on `ℤ/2`, the double semion): the component of `Δa` at the
class `⟨g, g⟩` of the generator, taken twice, is minus the value of `a` at the glued class; the
transgression of the cocycle there is `-1/2`. -/
theorem comul_semion (a : (circleLineBundle semionLevel.ω semionLevel.cocycle).L2Sections) :
    TensorProduct.lid ℂ ℂ (TensorProduct.map
        (PiLp.projₗ 2 _ (⟨_, _, loop g2 g2⟩ :
          Σ X Y : ConjGroupoid (Multiplicative (ZMod 2)), X ⟶ Y))
        (PiLp.projₗ 2 _ (⟨_, _, loop g2 g2⟩ :
          Σ X Y : ConjGroupoid (Multiplicative (ZMod 2)), X ⟶ Y))
        ((standardCoalgebra _ semionLevel.ω semionLevel.cocycle).1.comul a)) =
      -@id ℂ (a ⟨_, _, loop g2 g2 ≫ loop g2 g2⟩) := by
  refine (comul_component_cocycle semionLevel.ω semionLevel.cocycle a (loop g2 g2)
    (loop g2 g2)).trans ?_
  change ((AddCircle.toCircle (semionLevel.transgression g2 g2 g2) : Circle) : ℂ)⁻¹ * _ = _
  rw [semion_transgression, toCircle_neg_half, inv_neg, inv_one, neg_one_mul]

/-- Example (the double semion, the antiinvolution): at the class `⟨g, g⟩` of the generator
the value of `ā` is minus the complex conjugate of the value of `a` at the inverse class, where
the theory without twist gives plus. -/
theorem bar_semion (a : (circleLineBundle semionLevel.ω semionLevel.cocycle).L2Sections) :
    @id ℂ ((standardCoalgebra _ semionLevel.ω semionLevel.cocycle).2 a ⟨_, _, loop g2 g2⟩) =
      -star (@id ℂ (a ⟨_, _, Groupoid.inv (loop g2 g2)⟩)) := by
  refine (bar_of_normalized semionLevel.ω semionLevel.cocycle semionLevel.one_mid a
    (loop g2 g2)).trans ?_
  have e : ConjAct.ofConjAct (Groupoid.inv (loop g2 g2)).val = g2 := by
    change g2⁻¹ = g2
    decide
  change star (((AddCircle.toCircle (loopTransgression semionLevel.ω g2
    (ConjAct.ofConjAct (Groupoid.inv (loop g2 g2)).val) g2) : Circle) : ℂ) * _) = _
  rw [e]
  change star (((AddCircle.toCircle (semionLevel.transgression g2 g2 g2) : Circle) : ℂ) * _) = _
  rw [semion_transgression, toCircle_neg_half, neg_one_mul, star_neg]

/-- Non-example (the twist is seen): the coproduct and counit of the cocycle `abc/2` on `ℤ/2`
are not those of the zero cocycle, which are the ones of the theory without twist, although the
two spaces of sections are the same space: the coproducts differ on the constant section `1`. -/
theorem standardCoalgebra_semion_ne_zero :
    (standardCoalgebra _ semionLevel.ω semionLevel.cocycle).1 ≠
      (standardCoalgebra _ (zeroLevel _).ω (zeroLevel _).cocycle).1 := by
  intro h
  have h0 : (standardCoalgebra _ semionLevel.ω semionLevel.cocycle).1.comul
        (WithLp.toLp 2 fun _ => (1 : ℂ)) =
      (standardCoalgebra _ (zeroLevel _).ω (zeroLevel _).cocycle).1.comul
        (WithLp.toLp 2 fun _ => (1 : ℂ)) :=
    congrArg (fun c : CoalgebraStruct ℂ
      (circleLineBundle semionLevel.ω semionLevel.cocycle).L2Sections =>
        c.comul (WithLp.toLp 2 fun _ => (1 : ℂ))) h
  have h1 := comul_semion (WithLp.toLp 2 fun _ => (1 : ℂ))
  have h2 := comul_component_cocycle (zeroLevel _).ω (zeroLevel _).cocycle
    (WithLp.toLp 2 fun _ => (1 : ℂ)) (loop g2 g2) (loop g2 g2)
  rw [show loopTransgression (zeroLevel (Multiplicative (ZMod 2))).ω (pt g2).back
      (ConjAct.ofConjAct (loop g2 g2).val) (ConjAct.ofConjAct (loop g2 g2).val) = 0 from by
    simp only [loopTransgression, zeroLevel, sub_self], AddCircle.toCircle_zero, Circle.coe_one,
    inv_one, one_mul] at h2
  rw [h0] at h1
  have h3 : (1 : ℂ) = -1 := h2.symm.trans h1
  norm_num at h3

/-- Characterisation (the representative of the class is harmless, coproduct): when the cocycle
`ω` is changed by the coboundary of a function `β` of two group elements, rescaling the value
of a section at each holonomy pair by the phase `cochainPhase β` carries the coproduct of `ω`
to the coproduct of `ω + δβ`: the component of `Δa'` at a composable pair is the component of
`Δa` rescaled at both classes. -/
theorem comul_component_of_cohomologous {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (ω ω' : Γ → Γ → Γ → AddCircle (1 : ℝ))
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)
    (hω' : ∀ p q r s, ω' q r s - ω' (p * q) r s + ω' p (q * r) s - ω' p q (r * s) + ω' p q r = 0)
    (β : Γ → Γ → AddCircle (1 : ℝ))
    (h : ∀ p q r, ω' p q r = ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q))
    (a : (circleLineBundle ω hω).L2Sections) (a' : (circleLineBundle ω' hω').L2Sections)
    (ha : ∀ T : Σ X Y : ConjGroupoid Γ, X ⟶ Y,
      @id ℂ (a' T) = cochainPhase β T.2.2 * @id ℂ (a T))
    {X Y Z : ConjGroupoid Γ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    TensorProduct.lid ℂ ℂ (TensorProduct.map
        (PiLp.projₗ 2 (fun T : Σ X Y : ConjGroupoid Γ, X ⟶ Y =>
          (circleLineBundle ω' hω').line T.2.2) (⟨X, Y, f⟩ : Σ X Y : ConjGroupoid Γ, X ⟶ Y))
        (PiLp.projₗ 2 (fun T : Σ X Y : ConjGroupoid Γ, X ⟶ Y =>
          (circleLineBundle ω' hω').line T.2.2) (⟨Y, Z, g⟩ : Σ X Y : ConjGroupoid Γ, X ⟶ Y))
        ((standardCoalgebra Γ ω' hω').1.comul a')) =
      cochainPhase β f * cochainPhase β g * TensorProduct.lid ℂ ℂ (TensorProduct.map
        (PiLp.projₗ 2 (fun T : Σ X Y : ConjGroupoid Γ, X ⟶ Y =>
          (circleLineBundle ω hω).line T.2.2) (⟨X, Y, f⟩ : Σ X Y : ConjGroupoid Γ, X ⟶ Y))
        (PiLp.projₗ 2 (fun T : Σ X Y : ConjGroupoid Γ, X ⟶ Y =>
          (circleLineBundle ω hω).line T.2.2) (⟨Y, Z, g⟩ : Σ X Y : ConjGroupoid Γ, X ⟶ Y))
        ((standardCoalgebra Γ ω hω).1.comul a)) := by
  have hK : ((AddCircle.toCircle (loopTransgression ω' X.back (ConjAct.ofConjAct g.val)
        (ConjAct.ofConjAct f.val)) : Circle) : ℂ) *
        ((cochainPhase β f * 1) * (cochainPhase β g * 1)) =
      cochainPhase β (f ≫ g) * (((AddCircle.toCircle (loopTransgression ω X.back
        (ConjAct.ofConjAct g.val) (ConjAct.ofConjAct f.val)) : Circle) : ℂ) * ((1 : ℂ) * 1)) :=
    circleLineBundle_mul_of_cohomologous ω ω' hω hω' β h f g 1 1
  rw [comul_component_cocycle, comul_component_cocycle, ha]
  have hE := Circle.coe_ne_zero (AddCircle.toCircle (loopTransgression ω X.back
    (ConjAct.ofConjAct g.val) (ConjAct.ofConjAct f.val)))
  have hE' := Circle.coe_ne_zero (AddCircle.toCircle (loopTransgression ω' X.back
    (ConjAct.ofConjAct g.val) (ConjAct.ofConjAct f.val)))
  field_simp
  linear_combination (-@id ℂ (a ⟨X, Z, f ≫ g⟩)) * hK

/-- Characterisation (the representative of the class is harmless, counit): under the same
rescaling of the sections the counit of `ω + δβ` is the counit of `ω`. -/
theorem counit_of_cohomologous {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (ω ω' : Γ → Γ → Γ → AddCircle (1 : ℝ))
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)
    (hω' : ∀ p q r s, ω' q r s - ω' (p * q) r s + ω' p (q * r) s - ω' p q (r * s) + ω' p q r = 0)
    (β : Γ → Γ → AddCircle (1 : ℝ))
    (h : ∀ p q r, ω' p q r = ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q))
    (a : (circleLineBundle ω hω).L2Sections) (a' : (circleLineBundle ω' hω').L2Sections)
    (ha : ∀ T : Σ X Y : ConjGroupoid Γ, X ⟶ Y,
      @id ℂ (a' T) = cochainPhase β T.2.2 * @id ℂ (a T)) :
    (standardCoalgebra Γ ω' hω').1.counit a' = (standardCoalgebra Γ ω hω).1.counit a := by
  rw [counit_apply, counit_apply]
  refine Finset.sum_congr rfl fun X _ => ?_
  change inner ℂ (@id ℂ ((circleLineBundle ω' hω').unit X)) (@id ℂ (a' ⟨X, X, 𝟙 X⟩)) =
    inner ℂ (@id ℂ ((circleLineBundle ω hω).unit X)) (@id ℂ (a ⟨X, X, 𝟙 X⟩))
  obtain ⟨c, hc, hu, hv⟩ : ∃ c : ℂ, c * starRingEnd ℂ c = 1 ∧
      @id ℂ ((circleLineBundle ω' hω').unit X) = c * @id ℂ ((circleLineBundle ω hω).unit X) ∧
      @id ℂ (a' ⟨X, X, 𝟙 X⟩) = c * @id ℂ (a ⟨X, X, 𝟙 X⟩) := by
    refine ⟨cochainPhase β (𝟙 X), ?_, circleLineBundle_unit_of_cohomologous ω ω' hω hω' β h X,
      ha ⟨X, X, 𝟙 X⟩⟩
    unfold cochainPhase
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  rw [hu, hv, RCLike.inner_apply, RCLike.inner_apply, map_mul]
  linear_combination (@id ℂ (a ⟨X, X, 𝟙 X⟩) *
    starRingEnd ℂ (@id ℂ ((circleLineBundle ω hω).unit X))) * hc

/-- Characterisation (the representative of the class is harmless, antiinvolution): under the
same rescaling of the sections the antiinvolution of `ω + δβ` is the antiinvolution of `ω`:
the value of `ā'` at a class is the value of `ā` there, rescaled by the phase of that class. -/
theorem bar_of_cohomologous {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (ω ω' : Γ → Γ → Γ → AddCircle (1 : ℝ))
    (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)
    (hω' : ∀ p q r s, ω' q r s - ω' (p * q) r s + ω' p (q * r) s - ω' p q (r * s) + ω' p q r = 0)
    (β : Γ → Γ → AddCircle (1 : ℝ))
    (h : ∀ p q r, ω' p q r = ω p q r + (β q r - β (p * q) r + β p (q * r) - β p q))
    (a : (circleLineBundle ω hω).L2Sections) (a' : (circleLineBundle ω' hω').L2Sections)
    (ha : ∀ T : Σ X Y : ConjGroupoid Γ, X ⟶ Y,
      @id ℂ (a' T) = cochainPhase β T.2.2 * @id ℂ (a T))
    {X Y : ConjGroupoid Γ} (f : X ⟶ Y) :
    @id ℂ ((standardCoalgebra Γ ω' hω').2 a' ⟨X, Y, f⟩) =
      cochainPhase β f * @id ℂ ((standardCoalgebra Γ ω hω).2 a ⟨X, Y, f⟩) := by
  have alg : ∀ u u' v v' e e' φ ψ Φ A : ℂ, e' * ((φ * 1) * (ψ * 1)) = Φ * (e * (1 * 1)) →
      v' = Φ * v → u' * v' = 1 → u * v = 1 → φ * starRingEnd ℂ φ = 1 →
      starRingEnd ℂ (u' * e' * (ψ * A)) = φ * starRingEnd ℂ (u * e * A) := by
    intro u u' v v' e e' φ ψ Φ A hK hU h1 h2 hc
    have K0 : u' * e' * φ * ψ = u * e := by
      linear_combination u' * hK - u' * Φ * e * h2 + u * e * h1 - u * e * u' * hU
    have K0c := congrArg (starRingEnd ℂ) K0
    simp only [map_mul] at K0c ⊢
    linear_combination (-(starRingEnd ℂ u' * starRingEnd ℂ e' * starRingEnd ℂ ψ *
      starRingEnd ℂ A)) * hc + φ * starRingEnd ℂ A * K0c
  have hK : ((AddCircle.toCircle (loopTransgression ω' X.back
        (ConjAct.ofConjAct (Groupoid.inv f).val) (ConjAct.ofConjAct f.val)) : Circle) : ℂ) *
        ((cochainPhase β f * 1) * (cochainPhase β (Groupoid.inv f) * 1)) =
      cochainPhase β (𝟙 X) * (((AddCircle.toCircle (loopTransgression ω X.back
        (ConjAct.ofConjAct (Groupoid.inv f).val) (ConjAct.ofConjAct f.val)) : Circle) : ℂ) *
          ((1 : ℂ) * 1)) := by
    have hΦ : cochainPhase β (f ≫ Groupoid.inv f) = cochainPhase β (𝟙 X) :=
      congrArg (fun g : X ⟶ X => cochainPhase β g) (Groupoid.comp_inv f)
    exact (circleLineBundle_mul_of_cohomologous ω ω' hω hω' β h f (Groupoid.inv f) 1 1).trans
      (congrArg (fun c : ℂ => c * _) hΦ)
  have hU : ((AddCircle.toCircle (-loopTransgression ω' X.back 1 1) : Circle) : ℂ) =
      cochainPhase β (𝟙 X) *
        ((AddCircle.toCircle (-loopTransgression ω X.back 1 1) : Circle) : ℂ) :=
    circleLineBundle_unit_of_cohomologous ω ω' hω hω' β h X
  have h1 : ∀ t : AddCircle (1 : ℝ), ((AddCircle.toCircle t : Circle) : ℂ) *
      ((AddCircle.toCircle (-t) : Circle) : ℂ) = 1 := fun t => by
    rw [← Circle.coe_mul, ← AddCircle.toCircle_add, add_neg_cancel, AddCircle.toCircle_zero,
      Circle.coe_one]
  have hc : cochainPhase β f * starRingEnd ℂ (cochainPhase β f) = 1 := by
    unfold cochainPhase
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  rw [bar_cocycle ω' hω' a' f, bar_cocycle ω hω a f, ha, AddCircle.toCircle_add,
    AddCircle.toCircle_add, Circle.coe_mul, Circle.coe_mul, Complex.star_def]
  exact alg _ _ _ _ _ _ _ _ _ _ hK hU (h1 _) (h1 _) hc

/-- Degenerate (the zero cocycle): the circle line bundle of the zero cocycle is the trivial
line bundle, every line `ℂ` glued by the product, with the unit vectors `1`. -/
theorem circleLineBundle_zero (Γ : Type) [Group Γ] :
    circleLineBundle (zeroLevel Γ).ω (zeroLevel Γ).cocycle =
      CoalgebraSanity.trivialLineBundle (ConjGroupoid Γ) := by
  have h0 : ∀ x g₂ g₁ : Γ, loopTransgression (zeroLevel Γ).ω x g₂ g₁ = 0 := fun _ _ _ => by
    simp only [loopTransgression, zeroLevel, sub_self]
  unfold circleLineBundle CoalgebraSanity.trivialLineBundle
  congr 1
  · funext x y z f g h e
    refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun a b => ?_)
    change ((AddCircle.toCircle (loopTransgression (zeroLevel Γ).ω x.back
      (ConjAct.ofConjAct g.val) (ConjAct.ofConjAct f.val)) : Circle) : ℂ) * (a * b) = a * b
    rw [h0, AddCircle.toCircle_zero, Circle.coe_one, one_mul]
  · funext x
    rw [h0, neg_zero, AddCircle.toCircle_zero, Circle.coe_one]

end Examples

end StandardCoalgebraSanity

end
