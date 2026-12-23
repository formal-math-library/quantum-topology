import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Monoidal.Linear

universe w v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace BalancedCategory

/-- The printed definition of a twist: a natural family of isomorphisms `θ_A : A ≅ A` with
`θ_{A ⊗ B} = (θ_A ⊗ θ_B) ∘ c_{B,A} ∘ c_{A,B}` and `θ_I = id_I`.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category, §3.1,
unnumbered (recollection before Lemma 3.4). -/
structure IsPrintedTwist [BraidedCategory C] (θ : ∀ X : C, X ≅ X) : Prop where
  /-- The twist is natural. -/
  naturality : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (θ Y).hom = (θ X).hom ≫ f
  /-- The balance equation `θ_{A ⊗ B} = (θ_A ⊗ θ_B) ∘ c_{B,A} ∘ c_{A,B}`. -/
  tensor : ∀ X Y : C, (θ (X ⊗ Y)).hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((θ X).hom ⊗ₘ (θ Y).hom)
  /-- The twist of the unit is the identity. -/
  unit : (θ (𝟙_ C)).hom = 𝟙 (𝟙_ C)

variable [BraidedCategory C]

/-- The twist of a balanced category satisfies the printed definition, `θ_I = id_I` included. -/
theorem isPrintedTwist_twist [BalancedCategory C] : IsPrintedTwist (twist : ∀ X : C, X ≅ X) :=
  ⟨twist_naturality, twist_tensor, twist_unit⟩

/-- A family `θ` satisfies the printed definition of a twist iff it is the twist of a balanced
structure on `C`. -/
theorem isPrintedTwist_iff (θ : ∀ X : C, X ≅ X) :
    IsPrintedTwist θ ↔ ∃ B : BalancedCategory C, B.twist = θ := by
  constructor
  · intro h
    exact ⟨⟨θ, h.naturality, h.tensor, h.unit⟩, rfl⟩
  · rintro ⟨B, rfl⟩
    exact isPrintedTwist_twist

end BalancedCategory

namespace RibbonCategory

variable [BraidedCategory C]

/-- The right mate `Y ⟶ Y` of `f : X ⟶ X` taken with an exact pairing of `X` and `Y`. -/
def pairingMate {X Y : C} (p : ExactPairing X Y) (f : X ⟶ X) : Y ⟶ Y :=
  @rightAdjointMate C _ _ X X { rightDual := Y, exact := p } { rightDual := Y, exact := p } f

/-- The left mate `Y ⟶ Y` of `f : X ⟶ X` taken with an exact pairing of `Y` and `X`. -/
def leftPairingMate {X Y : C} (p : ExactPairing Y X) (f : X ⟶ X) : Y ⟶ Y :=
  @leftAdjointMate C _ _ X X { leftDual := Y, exact := p } { leftDual := Y, exact := p } f

omit [BraidedCategory C] in
/-- Along an exact pairing `(X, Y)`, an endomorphism `g` of `Y` is determined by `η ≫ X ◁ g`. -/
theorem coevaluation_whiskerLeft_injective {X Y : C} [ExactPairing X Y] {g g' : Y ⟶ Y}
    (h : η_ X Y ≫ X ◁ g = η_ X Y ≫ X ◁ g') : g = g' := by
  have := congrArg (tensorLeftHomEquiv (𝟙_ C) X Y Y).symm h
  simp only [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
    Iso.cancel_iso_hom_left] at this
  exact this

omit [BraidedCategory C] in
/-- Along an exact pairing `(Y, X)`, an endomorphism `g` of `Y` is determined by `η ≫ g ▷ X`. -/
theorem coevaluation_whiskerRight_injective {X Y : C} [ExactPairing Y X] {g g' : Y ⟶ Y}
    (h : η_ Y X ≫ g ▷ X = η_ Y X ≫ g' ▷ X) : g = g' := by
  have := congrArg (tensorRightHomEquiv (𝟙_ C) Y X Y).symm h
  simp only [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,
    Iso.cancel_iso_hom_left] at this
  exact this

omit [BraidedCategory C] in
/-- An endomorphism `g` of `Y` is the right mate of `f` along the pairing `(X, Y)` iff
`η ≫ f ▷ Y = η ≫ X ◁ g`. -/
theorem eq_pairingMate_iff {X Y : C} (p : ExactPairing X Y) (f : X ⟶ X) (g : Y ⟶ Y) :
    g = pairingMate p f ↔ η_ X Y ≫ f ▷ Y = η_ X Y ≫ X ◁ g := by
  have key : η_ X Y ≫ X ◁ pairingMate p f = η_ X Y ≫ f ▷ Y :=
    @coevaluation_comp_rightAdjointMate C _ _ X X { rightDual := Y, exact := p }
      { rightDual := Y, exact := p } f
  constructor
  · rintro rfl
    exact key.symm
  · intro h
    exact coevaluation_whiskerLeft_injective (h.symm.trans key.symm)

omit [BraidedCategory C] in
/-- An endomorphism `g` of `Y` is the left mate of `f` along the pairing `(Y, X)` iff
`η ≫ g ▷ X = η ≫ Y ◁ f`. -/
theorem eq_leftPairingMate_iff {X Y : C} (p : ExactPairing Y X) (f : X ⟶ X) (g : Y ⟶ Y) :
    g = leftPairingMate p f ↔ η_ Y X ≫ g ▷ X = η_ Y X ≫ Y ◁ f := by
  have key : η_ Y X ≫ leftPairingMate p f ▷ X = η_ Y X ≫ Y ◁ f :=
    @coevaluation_comp_leftAdjointMate C _ _ X X { leftDual := Y, exact := p }
      { leftDual := Y, exact := p } f
  constructor
  · rintro rfl
    exact key
  · intro h
    exact coevaluation_whiskerRight_injective (h.trans key.symm)

/-- The printed ribbon condition (28) at one exact pairing `(A, A*)`: the twist `θ_A` on the one
strand of the coevaluation equals the twist `θ_{A*}` on the other,
`η ≫ θ_A ▷ A* = η ≫ A ◁ θ_{A*}`. -/
def PrintedRibbonAt [BalancedCategory C] (X Y : C) [ExactPairing X Y] : Prop :=
  η_ X Y ≫ (BalancedCategory.twist X).hom ▷ Y = η_ X Y ≫ X ◁ (BalancedCategory.twist Y).hom

/-- The printed definition of the ribbon condition, for every choice of duals: for every exact
pairing of `X` and `Y`, the condition `PrintedRibbonAt X Y` holds. See also footnote 10 of the
source.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
Definition 3.8. -/
def IsPrintedRibbon [BalancedCategory C] : Prop :=
  ∀ (X Y : C) [ExactPairing X Y], PrintedRibbonAt X Y

theorem twist_rightDual_iff_printedRibbonAt [BalancedCategory C] [RightRigidCategory C] (X : C) :
    (BalancedCategory.twist Xᘁ).hom = (BalancedCategory.twist X).homᘁ ↔ PrintedRibbonAt X Xᘁ :=
  eq_pairingMate_iff (inferInstance : ExactPairing X Xᘁ) _ _

/-- The condition (28) is independent of the exact pairing: it moves from one right dual of `X` to
another along the comparison isomorphism of duals. -/
theorem printedRibbonAt_transport [BalancedCategory C] {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) (h : @PrintedRibbonAt C _ _ _ _ X Y₁ p₁) :
    @PrintedRibbonAt C _ _ _ _ X Y₂ p₂ := by
  let e : Y₁ ⟶ Y₂ := @rightAdjointMate C _ _ X X { rightDual := Y₂, exact := p₂ }
    { rightDual := Y₁, exact := p₁ } (𝟙 X)
  have he : @ExactPairing.coevaluation C _ _ X Y₁ p₁ ≫ X ◁ e =
      @ExactPairing.coevaluation C _ _ X Y₂ p₂ := by
    have := @coevaluation_comp_rightAdjointMate C _ _ X X { rightDual := Y₂, exact := p₂ }
      { rightDual := Y₁, exact := p₁ } (𝟙 X)
    simpa using this
  unfold PrintedRibbonAt at h ⊢
  rw [← he, Category.assoc, Category.assoc, whisker_exchange, ← Category.assoc, h,
    Category.assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp, BalancedCategory.twist_naturality]

/-- The ribbon condition for the chosen right duals holds iff the condition (28) holds for every
exact pairing. -/
theorem forall_twist_rightDual_iff_isPrintedRibbon [BalancedCategory C] [RightRigidCategory C] :
    (∀ X : C, (BalancedCategory.twist Xᘁ).hom = (BalancedCategory.twist X).homᘁ) ↔
      IsPrintedRibbon (C := C) := by
  constructor
  · intro h X Y p
    exact printedRibbonAt_transport _ p ((twist_rightDual_iff_printedRibbonAt X).1 (h X))
  · intro h X
    exact (twist_rightDual_iff_printedRibbonAt X).2 (h X Xᘁ)

/-- The ribbon condition for the chosen right duals holds iff it holds for every exact pairing
`(X, Y)`: `θ_Y` is the mate of `θ_X` along that pairing (independence of the choice of duals). -/
theorem forall_twist_rightDual_iff_forall_pairingMate [BalancedCategory C]
    [RightRigidCategory C] :
    (∀ X : C, (BalancedCategory.twist Xᘁ).hom = (BalancedCategory.twist X).homᘁ) ↔
      ∀ (X Y : C) (p : ExactPairing X Y),
        (BalancedCategory.twist Y).hom = pairingMate p (BalancedCategory.twist X).hom := by
  rw [forall_twist_rightDual_iff_isPrintedRibbon]
  constructor
  · intro h X Y p
    exact (eq_pairingMate_iff p _ _).2 (h X Y)
  · intro h X Y p
    exact (eq_pairingMate_iff p _ _).1 (h X Y p)

/-- A balanced structure extends to a ribbon structure over the chosen right duals iff its twist
satisfies the printed condition (28) for every choice of duals. -/
theorem exists_ribbon_iff_isPrintedRibbon [RightRigidCategory C] (B : BalancedCategory C) :
    (∃ R : RibbonCategory C, R.toBalancedCategory = B) ↔ IsPrintedRibbon (C := C) := by
  rw [← forall_twist_rightDual_iff_isPrintedRibbon]
  constructor
  · rintro ⟨R, rfl⟩
    exact R.twist_rightDual
  · intro h
    exact ⟨{ B with twist_rightDual := h }, rfl⟩

/-- In a ribbon category the condition (28) holds for every exact pairing `(X, Y)`. -/
theorem isPrintedRibbon [RightRigidCategory C] [RibbonCategory C] : IsPrintedRibbon (C := C) :=
  forall_twist_rightDual_iff_isPrintedRibbon.1 twist_rightDual

/-- In a ribbon category `θ_Y` is the mate of `θ_X` along every exact pairing `(X, Y)`, not only
along the chosen right duals. -/
theorem twist_eq_pairingMate [RightRigidCategory C] [RibbonCategory C] {X Y : C}
    (p : ExactPairing X Y) :
    (BalancedCategory.twist Y).hom = pairingMate p (BalancedCategory.twist X).hom :=
  forall_twist_rightDual_iff_forall_pairingMate.1 twist_rightDual X Y p

/-- The condition (28) passes to the swapped pairing given by the braiding. -/
theorem printedRibbonAt_swap [BalancedCategory C] {X Y : C} [ExactPairing Y X]
    (h : @PrintedRibbonAt C _ _ _ _ X Y (BraidedCategory.exactPairing_swap Y X)) :
    PrintedRibbonAt Y X := by
  unfold PrintedRibbonAt at h ⊢
  change (η_ Y X ≫ (β_ X Y).inv) ≫ _ = (η_ Y X ≫ (β_ X Y).inv) ≫ _ at h
  rw [← cancel_mono (β_ X Y).inv]
  simp only [Category.assoc, BraidedCategory.braiding_inv_naturality_left,
    BraidedCategory.braiding_inv_naturality_right]
  simpa only [Category.assoc] using h.symm

/-- The left-dual form of the ribbon condition: along every exact pairing `(Y, X)`, `θ_Y` is the
left mate of `θ_X`. -/
theorem twist_eq_leftPairingMate [RightRigidCategory C] [RibbonCategory C] {X Y : C}
    (p : ExactPairing Y X) :
    (BalancedCategory.twist Y).hom = leftPairingMate p (BalancedCategory.twist X).hom := by
  let := p
  let := BraidedCategory.exactPairing_swap Y X
  exact (eq_leftPairingMate_iff p _ _).2 (printedRibbonAt_swap (isPrintedRibbon X Y))

/-- The left-dual form `θ_{ᘁX} = ᘁ(θ_X)` for the left duals `ᘁX = Xᘁ` obtained from the braiding. -/
theorem twist_leftDual [RightRigidCategory C] [RibbonCategory C] (X : C) :
    letI : HasLeftDual X := BraidedCategory.hasLeftDualOfHasRightDual
    (BalancedCategory.twist (ᘁX)).hom = ᘁ(BalancedCategory.twist X).hom :=
  twist_eq_leftPairingMate _

/-- A braided category with right duals has left duals too, so it is rigid in the source's
sense. -/
theorem nonempty_rigidCategory [RightRigidCategory C] : Nonempty (RigidCategory C) :=
  ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩

end RibbonCategory

namespace MonoidalCategory

variable (k : Type w) [Field k]

/-- The printed squared norm `‖x‖ = Tr(a) · Tr(*(a⁻¹))` for a given isomorphism `a : **x ≅ x`,
with the traces and the dual `*(a⁻¹)` computed from the chosen left duals. Each trace is a
morphism `𝟙 ⟶ 𝟙`, read as a scalar in `k` through `IsAbsolutelySimple.scalar`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.6.2. -/
noncomputable def printedSquaredNorm [LeftRigidCategory C] [Preadditive C] [Linear k C]
    [IsAbsolutelySimple k (𝟙_ C)] (x : C) (a : (ᘁ(ᘁx)) ≅ x) : k :=
  IsAbsolutelySimple.scalar k (η_ (ᘁ(ᘁx)) (ᘁx) ≫ a.hom ▷ (ᘁx) ≫ ε_ (ᘁx) x) *
    IsAbsolutelySimple.scalar k
      (η_ (ᘁ(ᘁ(ᘁx))) (ᘁ(ᘁx)) ≫ (ᘁa.inv) ▷ (ᘁ(ᘁx)) ≫ ε_ (ᘁ(ᘁx)) (ᘁx))

variable {k}

/-- The scalar of an endomorphism maps back to it under `algebraMap`. -/
theorem algebraMap_scalar {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] {X : D}
    [IsAbsolutelySimple k X] (f : X ⟶ X) :
    algebraMap k (End X) (IsAbsolutelySimple.scalar k f) = f :=
  Classical.choose_spec (IsAbsolutelySimple.surjective_algebraMap (k := k) (X := X) f)

/-- `algebraMap k (End X)` is injective for an absolutely simple `X`. -/
theorem algebraMap_injective {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] {X : D}
    [IsAbsolutelySimple k X] : Function.Injective (algebraMap k (End X)) := by
  have : Nontrivial (End X) := ⟨⟨𝟙 X, 0, id_nonzero X⟩⟩
  exact (algebraMap k (End X)).injective

/-- The scalar of `c • f` is `c` times the scalar of `f`. -/
theorem scalar_smul {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] {X : D}
    [IsAbsolutelySimple k X] (c : k) (f : X ⟶ X) :
    IsAbsolutelySimple.scalar k (c • f) = c * IsAbsolutelySimple.scalar k f := by
  apply algebraMap_injective (k := k) (X := X)
  rw [map_mul, algebraMap_scalar, algebraMap_scalar, Algebra.algebraMap_eq_smul_one]
  rw [smul_mul_assoc, one_mul]

/-- An endomorphism of an absolutely simple object is `scalar • 𝟙`. -/
theorem eq_scalar_smul_id {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] {X : D}
    [IsAbsolutelySimple k X] (f : X ⟶ X) : f = IsAbsolutelySimple.scalar k f • 𝟙 X := by
  conv_lhs => rw [← algebraMap_scalar (k := k) f]
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

variable [LeftRigidCategory C] [Preadditive C] [Linear k C] [IsAbsolutelySimple k (𝟙_ C)]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- In the printed regime (`x` absolutely simple, tensor product `k`-bilinear) the printed squared
norm does not depend on the isomorphism `a : ᘁᘁx ≅ x`. -/
theorem printedSquaredNorm_eq (x : C) [IsAbsolutelySimple k x] (a b : (ᘁ(ᘁx)) ≅ x) :
    printedSquaredNorm k x a = printedSquaredNorm k x b := by
  set c := IsAbsolutelySimple.scalar k (a.inv ≫ b.hom) with hc
  set d := IsAbsolutelySimple.scalar k (b.inv ≫ a.hom) with hd
  have hb : b.hom = c • a.hom := by
    have := eq_scalar_smul_id (k := k) (a.inv ≫ b.hom)
    rw [← hc] at this
    calc b.hom = a.hom ≫ (a.inv ≫ b.hom) := by simp
      _ = c • a.hom := by rw [this, Linear.comp_smul, Category.comp_id]
  have hb' : b.inv = d • a.inv := by
    have := eq_scalar_smul_id (k := k) (b.inv ≫ a.hom)
    rw [← hd] at this
    calc b.inv = (b.inv ≫ a.hom) ≫ a.inv := by simp
      _ = d • a.inv := by rw [this, Linear.smul_comp, Category.id_comp]
  have hcd : c * d = 1 := by
    apply algebraMap_injective (k := k) (X := x)
    rw [map_mul, hc, hd, algebraMap_scalar, algebraMap_scalar, map_one, End.mul_def]
    simp
  unfold printedSquaredNorm
  rw [hb, hb']
  have hm : (ᘁ(d • a.inv)) = d • (ᘁa.inv) := by
    simp [leftAdjointMate]
  rw [hm]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp, scalar_smul]
  rw [mul_mul_mul_comm c, hcd, one_mul]

theorem printedSquaredNorm_eq_squaredNorm (x : C) [IsAbsolutelySimple k x] (a : (ᘁ(ᘁx)) ≅ x) :
    printedSquaredNorm k x a = squaredNorm k x ⟨a⟩ :=
  printedSquaredNorm_eq x a _

theorem squaredNorm_eq_printedSquaredNorm (x : C) [IsAbsolutelySimple k x]
    (h : Nonempty ((ᘁ(ᘁx)) ≅ x)) (a : (ᘁ(ᘁx)) ≅ x) :
    squaredNorm k x h = printedSquaredNorm k x a :=
  printedSquaredNorm_eq x _ a

variable (k) in
/-- The printed squared norm `Tr(a) · Tr(*(a⁻¹))` computed from any chosen evaluation and
coevaluation maps: `p₁` witnesses `Y₁` as a left dual of `x`, `p₂` witnesses `Y₂` as a left dual
of `Y₁`, `p₃` witnesses `Y₃` as a left dual of `Y₂`, and `a : Y₂ ≅ x`. -/
noncomputable def squaredNormAlong {x Y₁ Y₂ Y₃ : C} (p₁ : ExactPairing Y₁ x)
    (p₂ : ExactPairing Y₂ Y₁) (p₃ : ExactPairing Y₃ Y₂) (a : Y₂ ≅ x) : k :=
  IsAbsolutelySimple.scalar k
      (@ExactPairing.coevaluation C _ _ Y₂ Y₁ p₂ ≫ a.hom ▷ Y₁ ≫
        @ExactPairing.evaluation C _ _ Y₁ x p₁) *
    IsAbsolutelySimple.scalar k
      (@ExactPairing.coevaluation C _ _ Y₃ Y₂ p₃ ≫
        (@leftAdjointMate C _ _ x Y₂ { leftDual := Y₁, exact := p₁ }
          { leftDual := Y₃, exact := p₃ } a.inv) ▷ Y₂ ≫
        @ExactPairing.evaluation C _ _ Y₂ Y₁ p₂)

/-- The trace `η ≫ f ▷ Y₁ ≫ ε : 𝟙 ⟶ 𝟙` of `f : Y₂ ⟶ x` along the pairings `(Y₁, x)` and
`(Y₂, Y₁)`. -/
def pairingTrace {x Y₁ Y₂ : C} (p₁ : ExactPairing Y₁ x) (p₂ : ExactPairing Y₂ Y₁) (f : Y₂ ⟶ x) :
    𝟙_ C ⟶ 𝟙_ C :=
  @ExactPairing.coevaluation C _ _ Y₂ Y₁ p₂ ≫ f ▷ Y₁ ≫ @ExactPairing.evaluation C _ _ Y₁ x p₁

/-- The trace `η ≫ Y₁ ◁ g ≫ ε : 𝟙 ⟶ 𝟙` of `g : x ⟶ Y₂` along the pairings `(Y₁, x)` and
`(Y₂, Y₁)`; it is the trace of the left mate `*g`. -/
def pairingCotrace {x Y₁ Y₂ : C} (p₁ : ExactPairing Y₁ x) (p₂ : ExactPairing Y₂ Y₁)
    (g : x ⟶ Y₂) : 𝟙_ C ⟶ 𝟙_ C :=
  @ExactPairing.coevaluation C _ _ Y₁ x p₁ ≫ Y₁ ◁ g ≫ @ExactPairing.evaluation C _ _ Y₂ Y₁ p₂

omit [LeftRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The trace of the left mate `*(a⁻¹)` does not need the third pairing. -/
theorem squaredNormAlong_eq {x Y₁ Y₂ Y₃ : C} (p₁ : ExactPairing Y₁ x)
    (p₂ : ExactPairing Y₂ Y₁) (p₃ : ExactPairing Y₃ Y₂) (a : Y₂ ≅ x) :
    squaredNormAlong k p₁ p₂ p₃ a =
      IsAbsolutelySimple.scalar k (pairingTrace p₁ p₂ a.hom) *
        IsAbsolutelySimple.scalar k (pairingCotrace p₁ p₂ a.inv) := by
  unfold squaredNormAlong pairingTrace pairingCotrace
  congr 2
  exact @coevaluation_comp_leftAdjointMate_assoc C _ _ x Y₂ { leftDual := Y₁, exact := p₁ }
    { leftDual := Y₃, exact := p₃ } a.inv _ (@ExactPairing.evaluation C _ _ Y₂ Y₁ p₂)

omit [LeftRigidCategory C] in
/-- In the printed regime the product of the two traces does not depend on the isomorphism. -/
theorem pairingTrace_mul_eq {x Y₁ Y₂ : C} [IsAbsolutelySimple k x] (p₁ : ExactPairing Y₁ x)
    (p₂ : ExactPairing Y₂ Y₁) (a b : Y₂ ≅ x) :
    IsAbsolutelySimple.scalar k (pairingTrace p₁ p₂ a.hom) *
        IsAbsolutelySimple.scalar k (pairingCotrace p₁ p₂ a.inv) =
      IsAbsolutelySimple.scalar k (pairingTrace p₁ p₂ b.hom) *
        IsAbsolutelySimple.scalar k (pairingCotrace p₁ p₂ b.inv) := by
  set c := IsAbsolutelySimple.scalar k (a.inv ≫ b.hom) with hc
  set d := IsAbsolutelySimple.scalar k (b.inv ≫ a.hom) with hd
  have hb : b.hom = c • a.hom := by
    have := eq_scalar_smul_id (k := k) (a.inv ≫ b.hom)
    rw [← hc] at this
    calc b.hom = a.hom ≫ (a.inv ≫ b.hom) := by simp
      _ = c • a.hom := by rw [this, Linear.comp_smul, Category.comp_id]
  have hb' : b.inv = d • a.inv := by
    have := eq_scalar_smul_id (k := k) (b.inv ≫ a.hom)
    rw [← hd] at this
    calc b.inv = (b.inv ≫ a.hom) ≫ a.inv := by simp
      _ = d • a.inv := by rw [this, Linear.smul_comp, Category.id_comp]
  have hcd : c * d = 1 := by
    apply algebraMap_injective (k := k) (X := x)
    rw [map_mul, hc, hd, algebraMap_scalar, algebraMap_scalar, map_one, End.mul_def]
    simp
  rw [hb, hb']
  unfold pairingTrace pairingCotrace
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    Linear.smul_comp, scalar_smul]
  rw [mul_mul_mul_comm c, hcd, one_mul]

omit [LeftRigidCategory C] [Preadditive C] [Linear k C] [IsAbsolutelySimple k (𝟙_ C)]
  [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The traces move from one choice of pairings to another along the comparison isomorphism
`e : Y₂ ≅ Z₂` of the second duals. -/
theorem exists_pairingTrace_transport {x Y₁ Y₂ Z₁ Z₂ : C} (p₁ : ExactPairing Y₁ x)
    (p₂ : ExactPairing Y₂ Y₁) (q₁ : ExactPairing Z₁ x) (q₂ : ExactPairing Z₂ Z₁) :
    ∃ e : Y₂ ≅ Z₂, (∀ g : Z₂ ⟶ x, pairingTrace p₁ p₂ (e.hom ≫ g) = pairingTrace q₁ q₂ g) ∧
      ∀ g : x ⟶ Y₂, pairingCotrace p₁ p₂ g = pairingCotrace q₁ q₂ (g ≫ e.hom) := by
  let f₁ : Y₁ ≅ Z₁ := leftDualIso p₁ q₁
  let f₂ : Y₂ ⟶ Z₂ := @leftAdjointMate C _ _ Z₁ Y₁ { leftDual := Z₂, exact := q₂ }
    { leftDual := Y₂, exact := p₂ } f₁.inv
  let g₂ : Z₂ ⟶ Y₂ := @leftAdjointMate C _ _ Y₁ Z₁ { leftDual := Y₂, exact := p₂ }
    { leftDual := Z₂, exact := q₂ } f₁.hom
  have hfg : f₂ ≫ g₂ = 𝟙 Y₂ := by
    have := @comp_leftAdjointMate C _ _ Y₁ Z₁ Y₁ { leftDual := Y₂, exact := p₂ }
      { leftDual := Z₂, exact := q₂ } { leftDual := Y₂, exact := p₂ } f₁.hom f₁.inv
    rw [f₁.hom_inv_id, @leftAdjointMate_id] at this
    exact this.symm
  have hgf : g₂ ≫ f₂ = 𝟙 Z₂ := by
    have := @comp_leftAdjointMate C _ _ Z₁ Y₁ Z₁ { leftDual := Z₂, exact := q₂ }
      { leftDual := Y₂, exact := p₂ } { leftDual := Z₂, exact := q₂ } f₁.inv f₁.hom
    rw [f₁.inv_hom_id, @leftAdjointMate_id] at this
    exact this.symm
  have r1 : x ◁ f₁.hom ≫ @ExactPairing.evaluation C _ _ Z₁ x q₁ =
      @ExactPairing.evaluation C _ _ Y₁ x p₁ := by
    have := @leftAdjointMate_comp_evaluation C _ _ x x { leftDual := Z₁, exact := q₁ }
      { leftDual := Y₁, exact := p₁ } (𝟙 x)
    rw [id_whiskerRight, Category.id_comp] at this
    exact this
  have r1' : @ExactPairing.coevaluation C _ _ Y₁ x p₁ ≫ f₁.hom ▷ x =
      @ExactPairing.coevaluation C _ _ Z₁ x q₁ := by
    have := @coevaluation_comp_leftAdjointMate C _ _ x x { leftDual := Z₁, exact := q₁ }
      { leftDual := Y₁, exact := p₁ } (𝟙 x)
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id] at this
    exact this
  have r2 : Z₁ ◁ f₂ ≫ @ExactPairing.evaluation C _ _ Z₂ Z₁ q₂ =
      f₁.inv ▷ Y₂ ≫ @ExactPairing.evaluation C _ _ Y₂ Y₁ p₂ :=
    @leftAdjointMate_comp_evaluation C _ _ Z₁ Y₁ { leftDual := Z₂, exact := q₂ }
      { leftDual := Y₂, exact := p₂ } f₁.inv
  have r2' : @ExactPairing.coevaluation C _ _ Y₂ Y₁ p₂ ≫ f₂ ▷ Y₁ =
      @ExactPairing.coevaluation C _ _ Z₂ Z₁ q₂ ≫ Z₂ ◁ f₁.inv :=
    @coevaluation_comp_leftAdjointMate C _ _ Z₁ Y₁ { leftDual := Z₂, exact := q₂ }
      { leftDual := Y₂, exact := p₂ } f₁.inv
  refine ⟨⟨f₂, g₂, hfg, hgf⟩, fun g => ?_, fun g => ?_⟩
  · dsimp only
    unfold pairingTrace
    rw [← r1]
    simp only [comp_whiskerRight, Category.assoc]
    rw [reassoc_of% r2', whisker_exchange_assoc]
    simp
  · dsimp only
    unfold pairingCotrace
    rw [← r1']
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [r2, ← whisker_exchange_assoc]
    simp

omit [LeftRigidCategory C] in
/-- In the printed regime the printed squared norm is independent of the evaluation and
coevaluation maps and of the isomorphism: any two choices give the same value. -/
theorem squaredNormAlong_eq_squaredNormAlong {x Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ : C} [IsAbsolutelySimple k x]
    (p₁ : ExactPairing Y₁ x) (p₂ : ExactPairing Y₂ Y₁) (p₃ : ExactPairing Y₃ Y₂) (a : Y₂ ≅ x)
    (q₁ : ExactPairing Z₁ x) (q₂ : ExactPairing Z₂ Z₁) (q₃ : ExactPairing Z₃ Z₂) (b : Z₂ ≅ x) :
    squaredNormAlong k p₁ p₂ p₃ a = squaredNormAlong k q₁ q₂ q₃ b := by
  obtain ⟨e, hT, hS⟩ := exists_pairingTrace_transport p₁ p₂ q₁ q₂
  rw [squaredNormAlong_eq, squaredNormAlong_eq, ← pairingTrace_mul_eq q₁ q₂ (e.symm ≪≫ a) b]
  have ha : a.hom = e.hom ≫ (e.symm ≪≫ a).hom := by simp
  rw [ha, hT, hS]
  simp

theorem squaredNorm_eq_squaredNormAlong (x : C) [IsAbsolutelySimple k x]
    (h : Nonempty ((ᘁ(ᘁx)) ≅ x)) {Y₁ Y₂ Y₃ : C} (p₁ : ExactPairing Y₁ x)
    (p₂ : ExactPairing Y₂ Y₁) (p₃ : ExactPairing Y₃ Y₂) (a : Y₂ ≅ x) :
    squaredNorm k x h = squaredNormAlong k p₁ p₂ p₃ a :=
  squaredNormAlong_eq_squaredNormAlong (HasLeftDual.exact (Y := x))
    (HasLeftDual.exact (Y := ᘁx)) (HasLeftDual.exact (Y := ᘁ(ᘁx))) h.some p₁ p₂ p₃ a

end MonoidalCategory

end CategoryTheory
