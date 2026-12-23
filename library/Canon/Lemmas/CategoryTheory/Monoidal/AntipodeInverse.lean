/-
The antipode of a Hopf object with a normalised pair of integrals is invertible.
-/
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Conv

/-!
# A normalised pair of integrals makes the antipode invertible

Let `H` be a Hopf object in a braided monoidal category, `ℓ` a form with `a₁ ℓ(a₂) = ℓ(a) 1` and
`Λ` an element with `Λ a = ε(a) Λ` and `ℓ(Λ) = 1`.  Then the antipode is invertible, with inverse
`a ↦ Λ₁ ℓ(Λ₂ a)`.

## Main results

* `CategoryTheory.AntipodeInverse.isIso_antipode`: the antipode is an isomorphism.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe v u

namespace CategoryTheory.AntipodeInverse

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The convolution product of two maps. -/
def conv {X W : C} [ComonObj X] [MonObj W] (f g : X ⟶ W) : X ⟶ W := Δ ≫ (f ⊗ₘ g) ≫ μ

omit [BraidedCategory C] in
/-- The convolution product is associative. -/
theorem conv_assoc {X W : C} [ComonObj X] [MonObj W] (f g h : X ⟶ W) :
    conv (conv f g) h = conv f (conv g h) := by
  have e : ∀ a b : Conv X W, @conv C _ _ X W _ _ a b = a * b := fun a b => by
    change Δ ≫ (_ ⊗ₘ _) ≫ μ = _
    rw [Conv.mul_eq]
    exact congrArg (Δ ≫ ·) ((congrArg (· ≫ μ) (tensorHom_def (C := C) a b)).trans
      (Category.assoc _ _ _))
  exact (e _ _).trans
    ((congrArg (fun t : Conv X W => @HMul.hMul (Conv X W) (Conv X W) (Conv X W) _ t h)
      (e f g)).trans ((mul_assoc (G := Conv X W) f g h).trans
        ((congrArg (fun t : Conv X W => @HMul.hMul (Conv X W) (Conv X W) (Conv X W) _ f t)
          (e g h)).symm.trans (e _ _).symm)))

omit [BraidedCategory C] in
/-- The convolution unit is a left unit. -/
theorem counit_conv {X W : C} [ComonObj X] [MonObj W] (f : X ⟶ W) : conv (ε ≫ η) f = f := by
  simp [conv, tensorHom_def, ← whisker_exchange_assoc]

/-- Left multiplication by a point of a monoid object. -/
def leftAct {X W : C} [MonObj W] (L : 𝟙_ C ⟶ W) (f : X ⟶ W) : X ⟶ W :=
  (λ_ X).inv ≫ (L ⊗ₘ f) ≫ μ

omit [BraidedCategory C] in
/-- Left multiplication by a point passes to the first factor of a convolution product. -/
theorem leftAct_conv {X W : C} [ComonObj X] [MonObj W] (f g : X ⟶ W) (L : 𝟙_ C ⟶ W) :
    leftAct L (conv f g) = conv (leftAct L f) g := by
  have h1 : (L ⊗ₘ (Δ ≫ (f ⊗ₘ g) ≫ μ)) = 𝟙_ C ◁ Δ ≫ (L ⊗ₘ (f ⊗ₘ g)) ≫ W ◁ μ[W] := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  have h2 : ((λ_ X).inv ≫ (L ⊗ₘ f) ≫ μ ⊗ₘ g) =
      (λ_ X).inv ▷ X ≫ ((L ⊗ₘ f) ⊗ₘ g) ≫ μ[W] ▷ W := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [leftAct, conv, h1, conv, leftAct, h2]
  simp only [Category.assoc]
  rw [MonObj.mul_assoc, associator_naturality_assoc, ← leftUnitor_inv_naturality_assoc]
  simp

omit [BraidedCategory C] in
/-- Left multiplication by a point commutes with a change of the source. -/
theorem leftAct_comp {X Y W : C} [MonObj W] (h : X ⟶ Y) (f : Y ⟶ W) (L : 𝟙_ C ⟶ W) :
    leftAct L (h ≫ f) = h ≫ leftAct L f := by
  simp [leftAct, tensorHom_def']

omit [BraidedCategory C] in
/-- Convolution by a constant map on the left is left multiplication by its point. -/
theorem conv_counit_left {X W : C} [ComonObj X] [MonObj W] (g : X ⟶ W) (L : 𝟙_ C ⟶ W) :
    conv (ε ≫ L) g = leftAct L g := by
  have h : ((ε[X] ≫ L) ⊗ₘ g) = ε[X] ▷ X ≫ (L ⊗ₘ g) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [conv, leftAct, h, Category.assoc, ComonObj.counit_comul_assoc]

omit [BraidedCategory C] in
/-- The convolution unit is a right unit. -/
theorem conv_counit {X W : C} [ComonObj X] [MonObj W] (f : X ⟶ W) : conv f (ε ≫ η) = f := by
  simp [conv, tensorHom_def', whisker_exchange_assoc]

variable (H : C) [HopfObj H]

/-- The map `a ↦ a ⊗ 1`. -/
def inFst : H ⟶ H ⊗ H := (ρ_ H).inv ≫ H ◁ η

/-- The map `a ↦ 1 ⊗ a`. -/
def inSnd : H ⟶ H ⊗ H := (λ_ H).inv ≫ η ▷ H

/-- `(a ⊗ 1)(1 ⊗ b) = a ⊗ b`. -/
theorem inFst_inSnd : (inFst H ⊗ₘ inSnd H) ≫ μ[H ⊗ H] = 𝟙 (H ⊗ H) := by
  have e1 : (inFst H ⊗ₘ inSnd H) =
      ((ρ_ H).inv ⊗ₘ (λ_ H).inv) ≫ ((𝟙 H ⊗ₘ η[H]) ⊗ₘ (η[H] ⊗ₘ 𝟙 H)) := by
    simp [inFst, inSnd]
  rw [e1, MonObj.tensorObj.mul_def, Category.assoc, tensorμ_natural_assoc,
    tensorHom_comp_tensorHom, id_tensorHom, tensorHom_id, MonObj.mul_one, MonObj.one_mul]
  simp only [tensorμ, braiding_tensorUnit_left]
  monoidal

/-- The coproduct is the convolution product of the two inclusions. -/
theorem comul_eq_conv : (Δ[H] : H ⟶ H ⊗ H) = conv (inFst H) (inSnd H) := by
  rw [conv, inFst_inSnd, Category.comp_id]

/-- The form-weighted value `(f ⊗ ℓ) ∘ Δ` of a map out of a comonoid object. -/
def coact {W Y : C} [ComonObj W] (f : W ⟶ Y) (ℓ : W ⟶ 𝟙_ C) : W ⟶ Y :=
  Δ ≫ (f ⊗ₘ ℓ) ≫ (ρ_ Y).hom

omit [BraidedCategory C] in
/-- A form-weighted value passes to the second factor of a convolution product. -/
theorem coact_conv {W Y : C} [ComonObj W] [MonObj Y] (f g : W ⟶ Y) (ℓ : W ⟶ 𝟙_ C) :
    coact (conv f g) ℓ = conv f (coact g ℓ) := by
  have h1 : ((Δ ≫ (f ⊗ₘ g) ≫ μ) ⊗ₘ ℓ) =
      Δ[W] ▷ W ≫ ((f ⊗ₘ g) ⊗ₘ ℓ) ≫ μ[Y] ▷ 𝟙_ C := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  have h2 : (f ⊗ₘ (Δ ≫ (g ⊗ₘ ℓ) ≫ (ρ_ Y).hom)) =
      W ◁ Δ[W] ≫ (f ⊗ₘ (g ⊗ₘ ℓ)) ≫ Y ◁ (ρ_ Y).hom := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [coact, conv, h1, conv, coact, h2]
  simp only [Category.assoc]
  rw [rightUnitor_naturality, ComonObj.comul_assoc_assoc,
    ← associator_naturality_assoc, rightUnitor_tensor_hom]
  simp

omit [BraidedCategory C] in
/-- Convolution with a form times the unit is the form-weighted value. -/
theorem conv_comp_unit {W Y : C} [ComonObj W] [MonObj Y] (f : W ⟶ Y) (ℓ : W ⟶ 𝟙_ C) :
    conv f (ℓ ≫ η) = coact f ℓ := by
  have h : (f ⊗ₘ (ℓ ≫ η[Y])) = (f ⊗ₘ ℓ) ≫ Y ◁ η[Y] := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [conv, coact, h, Category.assoc, MonObj.mul_one]

/-- The map `a ⊗ b ↦ a ε(b)`. -/
def outFst : H ⊗ H ⟶ H := H ◁ ε ≫ (ρ_ H).hom

/-- The map `a ⊗ b ↦ ε(a) b`. -/
def outSnd : H ⊗ H ⟶ H := ε ▷ H ≫ (λ_ H).hom

/-- The two projections of the tensor square rebuild it from its coproduct. -/
theorem outFst_outSnd : Δ[H ⊗ H] ≫ (outFst H ⊗ₘ outSnd H) = 𝟙 (H ⊗ H) := by
  have e1 : (outFst H ⊗ₘ outSnd H) =
      ((𝟙 H ⊗ₘ ε[H]) ⊗ₘ (ε[H] ⊗ₘ 𝟙 H)) ≫ ((ρ_ H).hom ⊗ₘ (λ_ H).hom) := by
    simp [outFst, outSnd]
  rw [Comon.tensorObj_comul, e1, Category.assoc, ← tensorμ_natural_assoc,
    tensorHom_comp_tensorHom_assoc, id_tensorHom, tensorHom_id, ComonObj.comul_counit,
    ComonObj.counit_comul]
  simp only [tensorμ, braiding_tensorUnit_right]
  monoidal

/-- The first projection commutes with the coproducts. -/
theorem outFst_outFst : Δ[H ⊗ H] ≫ (outFst H ⊗ₘ outFst H) = outFst H ≫ Δ[H] := by
  have e1 : (outFst H ⊗ₘ outFst H) =
      ((𝟙 H ⊗ₘ ε[H]) ⊗ₘ (𝟙 H ⊗ₘ ε[H])) ≫ ((ρ_ H).hom ⊗ₘ (ρ_ H).hom) := by
    simp [outFst]
  have e2 : Δ[H] ≫ (ε[H] ⊗ₘ ε[H]) = ε ≫ (λ_ (𝟙_ C)).inv := by
    rw [tensorHom_def, ComonObj.counit_comul_assoc, ← leftUnitor_inv_naturality]
  rw [Comon.tensorObj_comul, e1, Category.assoc, ← tensorμ_natural_assoc,
    tensorHom_comp_tensorHom_assoc, id_tensorHom_id, Category.comp_id, e2, tensorHom_def',
    outFst, Category.assoc]
  simp only [tensorμ, braiding_tensorUnit_right, MonoidalCategory.whiskerLeft_comp]
  monoidal

/-- `𝒮 a₁ (a₂ b) = ε(a) b`. -/
theorem conv_antipode_mul : conv (outFst H ≫ 𝒮[H]) μ[H] = outSnd H := by
  have h : μ[H] = conv (outFst H) (outSnd H) := by
    rw [conv, ← Category.assoc, outFst_outSnd, Category.id_comp]
  have hε : outFst H ≫ ε[H] = ε[H ⊗ H] := by
    rw [outFst, Category.assoc, Comon.tensorObj_counit, tensorHom_def',
      ← rightUnitor_naturality, unitors_equal, Category.assoc]
  conv_lhs => rw [h, ← conv_assoc]
  have : conv (outFst H ≫ 𝒮[H]) (outFst H) = ε ≫ η := by
    have e : (outFst H ≫ 𝒮[H] ⊗ₘ outFst H) = (outFst H ⊗ₘ outFst H) ≫ 𝒮[H] ▷ H := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    rw [AntipodeInverse.conv, e, Category.assoc, ← Category.assoc, outFst_outFst, Category.assoc,
      HopfObj.antipode_left, ← Category.assoc, hε]
  rw [this, counit_conv]

/-- A left integral composed with the product absorbs the product. -/
theorem coact_mul (ℓ : H ⟶ 𝟙_ C) (hℓ : Δ ≫ H ◁ ℓ ≫ (ρ_ H).hom = ℓ ≫ η) :
    coact μ[H] (μ ≫ ℓ) = μ ≫ ℓ ≫ η := by
  have e : (μ[H] ⊗ₘ (μ[H] ≫ ℓ)) = (μ[H] ⊗ₘ μ[H]) ≫ H ◁ ℓ := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [coact, e, Comon.tensorObj_comul, Category.assoc, Category.assoc,
    ← BimonObj.mul_comul_assoc, hℓ]

/-- A form-weighted first projection applies the form to the second part of the first factor and
the second factor. -/
theorem coact_outFst (ℓ : H ⊗ H ⟶ 𝟙_ C) :
    coact (outFst H) ℓ = Δ[H] ▷ H ≫ (α_ H H H).hom ≫ H ◁ ℓ ≫ (ρ_ H).hom := by
  have e1 : (outFst H ⊗ₘ ℓ) =
      ((𝟙 H ⊗ₘ ε[H]) ⊗ₘ (𝟙 H ⊗ₘ 𝟙 H)) ≫ ((ρ_ H).hom ⊗ₘ ℓ) := by
    rw [id_tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, id_tensorHom, outFst]
  rw [coact, e1, Comon.tensorObj_comul, Category.assoc, Category.assoc,
    ← tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc, id_tensorHom_id, Category.comp_id,
    tensorHom_id, ComonObj.counit_comul]
  simp [tensorμ, tensorHom_def, braiding_tensorUnit_right]
  monoidal

/-- A form-weighted second projection at a point `R` is the slice by the form at `R`. -/
theorem coact_outSnd (R : 𝟙_ C ⟶ H) (ℓ : H ⊗ H ⟶ 𝟙_ C) :
    (λ_ H).inv ≫ R ▷ H ≫ coact (outSnd H) ℓ =
      Δ ≫ H ◁ ((λ_ H).inv ≫ R ▷ H ≫ ℓ) ≫ (ρ_ H).hom := by
  have e1 : (outSnd H ⊗ₘ ℓ) =
      ((ε[H] ⊗ₘ 𝟙 H) ⊗ₘ (𝟙 H ⊗ₘ 𝟙 H)) ≫ ((λ_ H).hom ⊗ₘ ℓ) := by
    rw [id_tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, tensorHom_id, outSnd]
  have e2 : R ≫ (λ_ H).inv = (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ R) := by
    rw [id_tensorHom, leftUnitor_inv_naturality]
  rw [coact, e1, Comon.tensorObj_comul, Category.assoc, Category.assoc,
    ← tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_id, id_tensorHom_id,
    Category.comp_id, ComonObj.counit_comul, ← tensorHom_id R H,
    tensorHom_comp_tensorHom_assoc, e2, Category.id_comp]
  have e3 : ((λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ R) ⊗ₘ Δ[H]) =
      ((λ_ (𝟙_ C)).inv ⊗ₘ Δ[H]) ≫ ((𝟙 (𝟙_ C) ⊗ₘ R) ⊗ₘ (𝟙 H ⊗ₘ 𝟙 H)) := by
    rw [tensorHom_comp_tensorHom, id_tensorHom_id, Category.comp_id]
  rw [e3, Category.assoc, tensorμ_natural_assoc]
  simp [tensorμ, tensorHom_def, braiding_tensorUnit_left]


/-- `(1 ⊗ a)(1 ⊗ b) = 1 ⊗ ab`. -/
theorem inSnd_inSnd : (inSnd H ⊗ₘ inSnd H) ≫ μ[H ⊗ H] = μ[H] ≫ inSnd H := by
  have e1 : (inSnd H ⊗ₘ inSnd H) =
      ((λ_ H).inv ⊗ₘ (λ_ H).inv) ≫ ((η[H] ⊗ₘ 𝟙 H) ⊗ₘ (η[H] ⊗ₘ 𝟙 H)) := by
    simp [inSnd]
  have e2 : (η[H] ⊗ₘ η[H]) ≫ μ = (λ_ (𝟙_ C)).hom ≫ η := by
    rw [tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality]
  rw [e1, MonObj.tensorObj.mul_def, Category.assoc, tensorμ_natural_assoc,
    tensorHom_comp_tensorHom, e2]
  simp [inSnd, tensorμ, tensorHom_def', braiding_tensorUnit_right]
  monoidal

/-- The map `a ↦ 1 ⊗ a` takes the unit to the unit. -/
theorem one_inSnd : η[H] ≫ inSnd H = η[H ⊗ H] := by
  rw [inSnd, MonObj.tensorObj.one_def, leftUnitor_inv_naturality_assoc, tensorHom_def']

/-- `Δ a₁ (1 ⊗ 𝒮 a₂) = a ⊗ 1`. -/
theorem conv_comul_antipode : conv Δ[H] (𝒮[H] ≫ inSnd H) = inFst H := by
  have : conv (inSnd H) (𝒮[H] ≫ inSnd H) = ε ≫ η := by
    have e : (inSnd H ⊗ₘ 𝒮[H] ≫ inSnd H) = H ◁ 𝒮[H] ≫ (inSnd H ⊗ₘ inSnd H) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rw [conv, e, Category.assoc, inSnd_inSnd, HopfObj.antipode_right_assoc, one_inSnd]
  rw [comul_eq_conv, conv_assoc, this, conv_counit]

/-- The coproduct of a right cointegral absorbs coproducts by the counit. -/
theorem leftAct_comul (L : 𝟙_ C ⟶ H) (hL : (λ_ H).inv ≫ L ▷ H ≫ μ = ε ≫ L) :
    leftAct (L ≫ Δ[H]) Δ[H] = ε ≫ L ≫ Δ[H] := by
  have e : ((L ≫ Δ[H]) ⊗ₘ Δ[H]) = (L ▷ H) ≫ (Δ[H] ⊗ₘ Δ[H]) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [leftAct, e, MonObj.tensorObj.mul_def, Category.assoc, ← BimonObj.mul_comul,
    ← Category.assoc, ← Category.assoc, Category.assoc (λ_ H).inv, hL, Category.assoc]

/-- The slice by a form on the second factor of `L (a ⊗ 1)` is that of `L` times `a`. -/
theorem leftAct_inFst (L : 𝟙_ C ⟶ H ⊗ H) (ℓ : H ⟶ 𝟙_ C) :
    leftAct L (inFst H) ≫ H ◁ ℓ ≫ (ρ_ H).hom =
      (λ_ H).inv ≫ (L ≫ H ◁ ℓ ≫ (ρ_ H).hom) ▷ H ≫ μ := by
  have e : (𝟙 (H ⊗ H) ⊗ₘ inFst H) ≫ μ[H ⊗ H] ≫ H ◁ ℓ ≫ (ρ_ H).hom =
      (H ◁ ℓ ≫ (ρ_ H).hom) ▷ H ≫ μ := by
    have e1 : (𝟙 (H ⊗ H) ⊗ₘ inFst H) =
        (𝟙 (H ⊗ H) ⊗ₘ (ρ_ H).inv) ≫ ((𝟙 H ⊗ₘ 𝟙 H) ⊗ₘ (𝟙 H ⊗ₘ η[H])) := by
      rw [inFst]
      simp only [← id_tensorHom, id_tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have e2 : ((𝟙 H ⊗ₘ η[H]) ≫ μ) ≫ ℓ = (ℓ ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ (𝟙_ C)).hom := by
      rw [id_tensorHom, MonObj.mul_one, tensorHom_id, rightUnitor_naturality]
    rw [e1, MonObj.tensorObj.mul_def, Category.assoc, Category.assoc, tensorμ_natural_assoc,
      ← id_tensorHom H ℓ, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, e2,
      Category.comp_id, ← tensorHom_comp_tensorHom_assoc, ← tensorμ_natural_assoc]
    simp [tensorμ, tensorHom_def, braiding_tensorUnit_left]
    monoidal
  rw [leftAct, Category.assoc, Category.assoc]
  have e3 : (L ⊗ₘ inFst H) = L ▷ H ≫ (𝟙 (H ⊗ H) ⊗ₘ inFst H) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [e3, Category.assoc, e]
  simp

variable {H}

/-- For a form `ℓ` with `a₁ ℓ(a₂) = ℓ(a) 1` and an element `L` with `L a = ε(a) L` and `ℓ(L) = 1`,
the map `a ↦ L₁ ℓ(L₂ a)` followed by the antipode is the identity. -/
theorem slice_antipode {ℓ : H ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ H}
    (hℓ : Δ ≫ H ◁ ℓ ≫ (ρ_ H).hom = ℓ ≫ η) (hL : (λ_ H).inv ≫ L ▷ H ≫ μ = ε ≫ L)
    (hn : L ≫ ℓ = 𝟙 (𝟙_ C)) :
    ((λ_ H).inv ≫ L ▷ H ≫ Δ[H] ▷ H ≫ (α_ H H H).hom ≫ H ◁ (μ ≫ ℓ) ≫ (ρ_ H).hom) ≫ 𝒮 = 𝟙 H := by
  have h := coact_conv (outFst H ≫ 𝒮[H]) μ[H] (μ ≫ ℓ)
  rw [conv_antipode_mul, coact_mul H _ hℓ, ← Category.assoc μ[H], conv_comp_unit] at h
  have h' : coact (outFst H ≫ 𝒮[H]) (μ ≫ ℓ) = coact (outFst H) (μ ≫ ℓ) ≫ 𝒮[H] := by
    have e : (outFst H ≫ 𝒮[H] ⊗ₘ (μ ≫ ℓ)) = (outFst H ⊗ₘ (μ ≫ ℓ)) ≫ 𝒮[H] ▷ 𝟙_ C := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    rw [coact, coact, e]
    simp only [Category.assoc, rightUnitor_naturality]
  rw [← coact_outFst, Category.assoc, Category.assoc, ← h', ← h, coact_outSnd]
  have hR : (λ_ H).inv ≫ L ▷ H ≫ μ ≫ ℓ = ε := by
    rw [← Category.assoc _ μ, ← Category.assoc _ (_ ≫ μ), hL, Category.assoc, hn,
      Category.comp_id]
  rw [hR, ComonObj.comul_counit_assoc, Iso.inv_hom_id]

/-- A Hopf object with a form `ℓ` with `a₁ ℓ(a₂) = ℓ(a) 1` and an element `L` with `L a = ε(a) L`
and `ℓ(L) = 1` has an invertible antipode. -/
theorem isIso_antipode {ℓ : H ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ H}
    (hℓ : Δ ≫ H ◁ ℓ ≫ (ρ_ H).hom = ℓ ≫ η) (hL : (λ_ H).inv ≫ L ▷ H ≫ μ = ε ≫ L)
    (hn : L ≫ ℓ = 𝟙 (𝟙_ C)) : IsIso (𝒮 : H ⟶ H) := by
  have h₁ : 𝒮 ≫ leftAct (L ≫ Δ) (inSnd H) ≫ H ◁ ℓ ≫ (ρ_ H).hom = 𝟙 H := by
    have h := leftAct_conv Δ[H] (𝒮[H] ≫ inSnd H) (L ≫ Δ)
    rw [conv_comul_antipode, leftAct_comul H L hL, conv_counit_left, leftAct_comp] at h
    rw [← Category.assoc, ← h, leftAct_inFst, Category.assoc, hℓ, ← Category.assoc L, hn,
      Category.id_comp, MonObj.one_mul, Iso.inv_hom_id]
  have : IsSplitMono (𝒮 : H ⟶ H) := IsSplitMono.mk' ⟨_, h₁⟩
  have : IsSplitEpi (𝒮 : H ⟶ H) := IsSplitEpi.mk' ⟨_, slice_antipode hℓ hL hn⟩
  exact isIso_of_mono_of_isSplitEpi _

end CategoryTheory.AntipodeInverse
