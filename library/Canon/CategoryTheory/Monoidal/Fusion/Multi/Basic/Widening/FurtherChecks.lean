import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic

universe w v u

namespace CategoryTheory

open MonoidalCategory

namespace MultiBasicFurtherChecks

section Duals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- In a rigid category an isomorphism `ᘁᘁx ≅ x` exists exactly when one `x ≅ xᘁᘁ` does: the
fallback of `componentGlobalDim` (no `ᘁᘁV ≅ V`) is the printed one (no `V ≅ V**`).
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
theorem nonempty_leftDual_leftDual_iso_iff [RigidCategory C] (x : C) :
    Nonempty ((ᘁ(ᘁx)) ≅ x) ↔ Nonempty (x ≅ (xᘁ)ᘁ) := by
  constructor
  · rintro ⟨a⟩
    let σ : xᘁ ≅ ᘁx :=
      rightDualIso (inferInstance : ExactPairing x (xᘁ)) (exactPairingCongrLeft a.symm)
    exact ⟨(rightDualIso (inferInstance : ExactPairing (xᘁ) ((xᘁ)ᘁ))
      (exactPairingCongrLeft σ)).symm⟩
  · rintro ⟨g⟩
    let σ : (ᘁx : C) ≅ xᘁ :=
      leftDualIso (inferInstance : ExactPairing (ᘁx) x) (exactPairingCongrRight g)
    exact ⟨leftDualIso (inferInstance : ExactPairing (ᘁ(ᘁx)) (ᘁx)) (exactPairingCongrRight σ)⟩

end Duals

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]

/-- The scalar at `p` is the unique `d` with `p ≫ t = d • p`, when there is one.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
theorem unitComponentScalar_eq {p t : 𝟙_ C ⟶ 𝟙_ C} {d : k} (hd : p ≫ t = d • p)
    (hu : ∀ e : k, p ≫ t = e • p → e = d) : unitComponentScalar k p t = d := by
  have h : ∃! e : k, p ≫ t = e • p := ⟨d, hd, hu⟩
  rw [unitComponentScalar, dif_pos h]
  exact hu _ h.exists.choose_spec

/-- The scalar at `p` is the fallback `0` when there is no unique scalar.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
theorem unitComponentScalar_eq_zero {p t : 𝟙_ C ⟶ 𝟙_ C} (h : ¬ ∃! e : k, p ≫ t = e • p) :
    unitComponentScalar k p t = 0 := by
  rw [unitComponentScalar, dif_neg h]

/-- The scalar at `p` is homogeneous: `c • t` has scalar `c` times that of `t`, for every `p`
(fallback included).
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
theorem unitComponentScalar_smul_eq_mul (p t : 𝟙_ C ⟶ 𝟙_ C) (c : k) :
    unitComponentScalar k p (c • t) = c * unitComponentScalar k p t := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, zero_mul]
    by_cases h : ∃! e : k, p ≫ (0 : 𝟙_ C ⟶ 𝟙_ C) = e • p
    · obtain ⟨d, _, hu⟩ := h
      exact unitComponentScalar_eq k (d := 0) (by simp)
        (fun e he => (hu e he).trans (hu 0 (by simp)).symm)
    · exact unitComponentScalar_eq_zero k h
  · by_cases h : ∃! e : k, p ≫ t = e • p
    · obtain ⟨d, hd, hu⟩ := h
      rw [unitComponentScalar_eq k hd hu]
      refine unitComponentScalar_eq k (d := c * d) ?_ ?_
      · rw [Linear.comp_smul, hd, smul_smul]
      · intro e he
        have : p ≫ t = (c⁻¹ * e) • p := by
          rw [← smul_smul, ← he, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [← hu _ this, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    · rw [unitComponentScalar_eq_zero k h, mul_zero]
      apply unitComponentScalar_eq_zero k
      rintro ⟨e, he, hu⟩
      apply h
      refine ⟨c⁻¹ * e, ?_, fun d hd => ?_⟩
      · show p ≫ t = (c⁻¹ * e) • p
        rw [← smul_smul, ← he, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
      · have hd' : p ≫ t = d • p := hd
        have : p ≫ (c • t) = (c * d) • p := by rw [Linear.comp_smul, hd', smul_smul]
        rw [← hu _ this, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- For `x` with `End x = k`, an object `Y` that is both a right dual (`P : ExactPairing x Y`)
and a left dual (`Q : ExactPairing Y x`) of `x` gives the product of the scalar at `p` of
`η_P ≫ ε_Q` and the scalar at `q` of `η_Q ≫ ε_P`; it does not depend on the pairing `P`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
theorem normOfPairings_congr_left {x Y : C} (hx : ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x)
    (p q : 𝟙_ C ⟶ 𝟙_ C) (P₁ P₂ : ExactPairing x Y) (Q : ExactPairing Y x) :
    unitComponentScalar k p
        (@ExactPairing.coevaluation C _ _ x Y P₁ ≫ @ExactPairing.evaluation C _ _ Y x Q) *
      unitComponentScalar k q
        (@ExactPairing.coevaluation C _ _ Y x Q ≫ @ExactPairing.evaluation C _ _ x Y P₁) =
    unitComponentScalar k p
        (@ExactPairing.coevaluation C _ _ x Y P₂ ≫ @ExactPairing.evaluation C _ _ Y x Q) *
      unitComponentScalar k q
        (@ExactPairing.coevaluation C _ _ Y x Q ≫ @ExactPairing.evaluation C _ _ x Y P₂) := by
  obtain ⟨c, hc⟩ := hx (@leftAdjointMate C _ _ Y Y (@HasLeftDual.mk C _ _ Y x P₁)
    (@HasLeftDual.mk C _ _ Y x P₂) (𝟙 Y))
  have hη : @ExactPairing.coevaluation C _ _ x Y P₁ =
      c • @ExactPairing.coevaluation C _ _ x Y P₂ := by
    have e : @ExactPairing.coevaluation C _ _ x Y P₂ ≫ (c • 𝟙 x) ▷ Y =
        @ExactPairing.coevaluation C _ _ x Y P₁ := by
      rw [← hc]
      have := @coevaluation_comp_leftAdjointMate C _ _ Y Y (@HasLeftDual.mk C _ _ Y x P₁)
        (@HasLeftDual.mk C _ _ Y x P₂) (𝟙 Y)
      rw [whiskerLeft_id, Category.comp_id] at this
      exact this
    rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul,
      Category.comp_id] at e
    exact e.symm
  have hε : @ExactPairing.evaluation C _ _ x Y P₂ =
      c • @ExactPairing.evaluation C _ _ x Y P₁ := by
    have e : Y ◁ (c • 𝟙 x) ≫ @ExactPairing.evaluation C _ _ x Y P₁ =
        @ExactPairing.evaluation C _ _ x Y P₂ := by
      rw [← hc]
      have := @leftAdjointMate_comp_evaluation C _ _ Y Y (@HasLeftDual.mk C _ _ Y x P₁)
        (@HasLeftDual.mk C _ _ Y x P₂) (𝟙 Y)
      rw [id_whiskerRight, Category.id_comp] at this
      exact this
    rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp,
      Category.id_comp] at e
    exact e.symm
  rw [hη, hε, Linear.smul_comp, Linear.comp_smul, unitComponentScalar_smul_eq_mul,
    unitComponentScalar_smul_eq_mul]
  ring

/-- For `x` with `End x = k`, the same product does not depend on the pairing `Q` either.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
theorem normOfPairings_congr_right {x Y : C} (hx : ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x)
    (p q : 𝟙_ C ⟶ 𝟙_ C) (P : ExactPairing x Y) (Q₁ Q₂ : ExactPairing Y x) :
    unitComponentScalar k p
        (@ExactPairing.coevaluation C _ _ x Y P ≫ @ExactPairing.evaluation C _ _ Y x Q₁) *
      unitComponentScalar k q
        (@ExactPairing.coevaluation C _ _ Y x Q₁ ≫ @ExactPairing.evaluation C _ _ x Y P) =
    unitComponentScalar k p
        (@ExactPairing.coevaluation C _ _ x Y P ≫ @ExactPairing.evaluation C _ _ Y x Q₂) *
      unitComponentScalar k q
        (@ExactPairing.coevaluation C _ _ Y x Q₂ ≫ @ExactPairing.evaluation C _ _ x Y P) := by
  obtain ⟨c, hc⟩ := hx (@rightAdjointMate C _ _ Y Y (@HasRightDual.mk C _ _ Y x Q₁)
    (@HasRightDual.mk C _ _ Y x Q₂) (𝟙 Y))
  have hη : @ExactPairing.coevaluation C _ _ Y x Q₁ =
      c • @ExactPairing.coevaluation C _ _ Y x Q₂ := by
    have e : @ExactPairing.coevaluation C _ _ Y x Q₂ ≫ Y ◁ (c • 𝟙 x) =
        @ExactPairing.coevaluation C _ _ Y x Q₁ := by
      rw [← hc]
      have := @coevaluation_comp_rightAdjointMate C _ _ Y Y (@HasRightDual.mk C _ _ Y x Q₁)
        (@HasRightDual.mk C _ _ Y x Q₂) (𝟙 Y)
      rw [id_whiskerRight, Category.comp_id] at this
      exact this
    rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.comp_smul,
      Category.comp_id] at e
    exact e.symm
  have hε : @ExactPairing.evaluation C _ _ Y x Q₂ =
      c • @ExactPairing.evaluation C _ _ Y x Q₁ := by
    have e : (c • 𝟙 x) ▷ Y ≫ @ExactPairing.evaluation C _ _ Y x Q₁ =
        @ExactPairing.evaluation C _ _ Y x Q₂ := by
      rw [← hc]
      have := @rightAdjointMate_comp_evaluation C _ _ Y Y (@HasRightDual.mk C _ _ Y x Q₁)
        (@HasRightDual.mk C _ _ Y x Q₂) (𝟙 Y)
      rw [whiskerLeft_id, Category.id_comp] at this
      exact this
    rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Category.id_comp] at e
    exact e.symm
  rw [hη, hε, Linear.smul_comp, Linear.comp_smul, unitComponentScalar_smul_eq_mul,
    unitComponentScalar_smul_eq_mul]
  ring

/-- The left-dual squared norm `componentSquaredNorm` equals the printed right-dual formula: for
`x` with `End x = k`, any `h : ᘁᘁx ≅ x` and any `g : x ≅ xᘁᘁ`, it is the scalar at `p` of
`Tr_x(g) = η_ x xᘁ ≫ g ▷ xᘁ ≫ ε_ xᘁ xᘁᘁ` times the scalar at `q` of the trace on `xᘁ` of the right
mate of `g⁻¹`. No semisimplicity and no condition on `p`, `q` is needed.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
theorem componentSquaredNorm_eq_rightDualFormula [RigidCategory C] (p q : 𝟙_ C ⟶ 𝟙_ C) (x : C)
    (hx : ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x) (h : Nonempty ((ᘁ(ᘁx)) ≅ x)) (g : x ≅ (xᘁ)ᘁ) :
    componentSquaredNorm k p q x h =
      unitComponentScalar k p (η_ x (xᘁ) ≫ g.hom ▷ (xᘁ) ≫ ε_ (xᘁ) ((xᘁ)ᘁ)) *
        unitComponentScalar k q
          (η_ (xᘁ) ((xᘁ)ᘁ) ≫ rightAdjointMate g.inv ▷ ((xᘁ)ᘁ) ≫ ε_ ((xᘁ)ᘁ) (((xᘁ)ᘁ)ᘁ)) := by
  let Q₁ : ExactPairing (xᘁ) x := exactPairingCongrRight g
  let σ : xᘁ ≅ ᘁx := leftDualIso Q₁ inferInstance
  have key := (normOfPairings_congr_left k hx p q (inferInstance : ExactPairing x (xᘁ))
    (exactPairingCongr h.some.symm σ) Q₁).trans
    (normOfPairings_congr_right k hx p q (exactPairingCongr h.some.symm σ) Q₁
      (exactPairingCongrLeft σ))
  rw [componentSquaredNorm, coevaluation_comp_leftAdjointMate_assoc,
    rightAdjointMate_comp_evaluation]
  refine Eq.trans ?_ (key.symm.trans ?_)
  · congr 2
    · change _ = ((η_ (ᘁ(ᘁx)) (ᘁx) ≫ (ᘁ(ᘁx)) ◁ σ.inv) ≫ h.some.hom ▷ (xᘁ)) ≫
        x ◁ σ.hom ≫ ε_ (ᘁx) x
      rw [Category.assoc, Category.assoc, ← whisker_exchange_assoc, whiskerLeft_inv_hom_assoc]
    · change _ = (η_ (ᘁx) x ≫ σ.inv ▷ x) ≫ (xᘁ) ◁ h.some.inv ≫ σ.hom ▷ (ᘁ(ᘁx)) ≫
        ε_ (ᘁ(ᘁx)) (ᘁx)
      rw [Category.assoc, ← whisker_exchange_assoc, inv_hom_whiskerRight_assoc]
  · congr 2
    exact Category.assoc _ _ _

/-- Primitivity, simplicity and membership
of `C_{pq}` are not used by the proof; `End x = k` is.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
theorem componentSquaredNormOfPrimitive_eq_rightDualFormula [RigidCategory C]
    (p q : 𝟙_ C ⟶ 𝟙_ C)
    (hp : p ≠ 0 ∧ p ≫ p = p ∧ ∀ e : 𝟙_ C ⟶ 𝟙_ C, e ≫ e = e → p ≫ e = p ∨ p ≫ e = 0)
    (hq : q ≠ 0 ∧ q ≫ q = q ∧ ∀ e : 𝟙_ C ⟶ 𝟙_ C, e ≫ e = e → q ≫ e = q ∨ q ≫ e = 0)
    (x : C) (_hs : Simple x) (hpq : TensorCat.componentSubcategory p q x)
    (hx : ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x) (h : Nonempty ((ᘁ(ᘁx)) ≅ x)) (g : x ≅ (xᘁ)ᘁ) :
    componentSquaredNormOfPrimitive k p q hp hq x hpq h =
      unitComponentScalar k p (η_ x (xᘁ) ≫ g.hom ▷ (xᘁ) ≫ ε_ (xᘁ) ((xᘁ)ᘁ)) *
        unitComponentScalar k q
          (η_ (xᘁ) ((xᘁ)ᘁ) ≫ rightAdjointMate g.inv ▷ ((xᘁ)ᘁ) ≫ ε_ ((xᘁ)ᘁ) (((xᘁ)ᘁ)ᘁ)) :=
  componentSquaredNorm_eq_rightDualFormula k p q x hx h g

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Transporting a pair of pairings `x ↔ Y` along isomorphisms `x ≅ x'`, `Y ≅ Y'` leaves
`η ≫ ε` unchanged.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
theorem coevaluation_comp_evaluation_congr {x x' Y Y' : C} (e : x ≅ x') (τ : Y ≅ Y')
    [ExactPairing x' Y'] [ExactPairing Y' x'] :
    @ExactPairing.coevaluation C _ _ x Y (exactPairingCongr e τ) ≫
        @ExactPairing.evaluation C _ _ Y x (exactPairingCongr τ e) =
      η_ x' Y' ≫ ε_ Y' x' := by
  change ((η_ x' Y' ≫ x' ◁ τ.inv) ≫ e.inv ▷ Y) ≫ x ◁ τ.hom ≫ e.hom ▷ Y' ≫ ε_ Y' x' = _
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The same for the pairing the other way round, `η ≫ ε` on `Y ⊗ x`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
theorem coevaluation_comp_evaluation_congr' {x x' Y Y' : C} (e : x ≅ x') (τ : Y ≅ Y')
    [ExactPairing x' Y'] [ExactPairing Y' x'] :
    @ExactPairing.coevaluation C _ _ Y x (exactPairingCongr τ e) ≫
        @ExactPairing.evaluation C _ _ x Y (exactPairingCongr e τ) =
      η_ Y' x' ≫ ε_ x' Y' := by
  change ((η_ Y' x' ≫ Y' ◁ e.inv) ≫ τ.inv ▷ x) ≫ Y ◁ e.hom ≫ τ.hom ▷ x' ≫ ε_ x' Y' = _
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc]

/-- For `x` with `End x = k`, `componentSquaredNorm` is the product of scalars read off any left
pairing `Q : ExactPairing xᘁ x` against the right dual `xᘁ`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
theorem componentSquaredNorm_eq_normOfPairings [RigidCategory C] (p q : 𝟙_ C ⟶ 𝟙_ C) (x : C)
    (hx : ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x) (h : Nonempty ((ᘁ(ᘁx)) ≅ x))
    (Q : ExactPairing (xᘁ) x) :
    componentSquaredNorm k p q x h =
      unitComponentScalar k p (η_ x (xᘁ) ≫ @ExactPairing.evaluation C _ _ (xᘁ) x Q) *
        unitComponentScalar k q (@ExactPairing.coevaluation C _ _ (xᘁ) x Q ≫ ε_ x (xᘁ)) := by
  obtain ⟨g⟩ := (nonempty_leftDual_leftDual_iso_iff x).mp h
  rw [componentSquaredNorm_eq_rightDualFormula k p q x hx h g, rightAdjointMate_comp_evaluation]
  refine Eq.trans ?_ (normOfPairings_congr_right k hx p q _ (exactPairingCongrRight g) Q)
  congr 2
  exact (Category.assoc _ _ _).symm

/-- Independence of the representative: for `x ≅ x'` with `End x = k`, the component squared
norms of `x` and `x'` agree, whatever isomorphisms `ᘁᘁx ≅ x`, `ᘁᘁx' ≅ x'` are chosen.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
theorem componentSquaredNorm_congr_iso [RigidCategory C] (p q : 𝟙_ C ⟶ 𝟙_ C) {x x' : C}
    (e : x ≅ x') (hx : ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x) (h : Nonempty ((ᘁ(ᘁx)) ≅ x))
    (h' : Nonempty ((ᘁ(ᘁx')) ≅ x')) :
    componentSquaredNorm k p q x h = componentSquaredNorm k p q x' h' := by
  have hx' : ∀ f : x' ⟶ x', ∃ c : k, f = c • 𝟙 x' := fun f => by
    obtain ⟨c, hc⟩ := hx (e.hom ≫ f ≫ e.inv)
    refine ⟨c, ?_⟩
    have hf : f = e.inv ≫ (e.hom ≫ f ≫ e.inv) ≫ e.hom := by simp
    rw [hf, hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, e.inv_hom_id]
  obtain ⟨g'⟩ := (nonempty_leftDual_leftDual_iso_iff x').mp h'
  let Q' : ExactPairing (x'ᘁ) x' := exactPairingCongrRight g'
  let τ : xᘁ ≅ x'ᘁ := rightDualIso (inferInstance : ExactPairing x (xᘁ)) (exactPairingCongrLeft e)
  refine (componentSquaredNorm_eq_normOfPairings k p q x hx h
    (@exactPairingCongr C _ _ (xᘁ) (x'ᘁ) x x' Q' τ e)).trans
    ((normOfPairings_congr_left k hx p q _ (exactPairingCongr e τ) _).trans
      (Eq.trans ?_ (componentSquaredNorm_eq_normOfPairings k p q x' hx' h' Q').symm))
  congr 2
  · exact coevaluation_comp_evaluation_congr e τ
  · exact coevaluation_comp_evaluation_congr' e τ

/-- `|V|² = |V*|²`: for `x` with `End x = k` and `End xᘁ = k`, the component squared norm of `x`
(scalars read at `p`, then `q`) equals that of its right dual `xᘁ` (read at `q`, then `p`), for
any choices of the isomorphisms `ᘁᘁx ≅ x` and `ᘁᘁxᘁ ≅ xᘁ`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
theorem componentSquaredNorm_rightDual [RigidCategory C] (p q : 𝟙_ C ⟶ 𝟙_ C) (x : C)
    (hx : ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x) (hx₁ : ∀ f : xᘁ ⟶ xᘁ, ∃ c : k, f = c • 𝟙 (xᘁ))
    (h : Nonempty ((ᘁ(ᘁx)) ≅ x)) :
    ∀ h₁, componentSquaredNorm k q p (xᘁ) h₁ = componentSquaredNorm k p q x h := by
  intro h₁
  obtain ⟨g⟩ := (nonempty_leftDual_leftDual_iso_iff x).mp h
  rw [componentSquaredNorm_eq_normOfPairings k q p (xᘁ) hx₁ h₁ (exactPairingCongrLeft g.symm),
    componentSquaredNorm_eq_normOfPairings k p q x hx h (exactPairingCongrRight g), mul_comm]
  congr 2
  all_goals first
    | (change η_ (xᘁ) ((xᘁ)ᘁ) ≫ (xᘁ) ◁ g.inv ≫ ε_ x (xᘁ) =
          (η_ (xᘁ) ((xᘁ)ᘁ) ≫ (xᘁ) ◁ g.inv) ≫ ε_ x (xᘁ)
       rw [Category.assoc])
    | (change (η_ x (xᘁ) ≫ g.hom ▷ (xᘁ)) ≫ ε_ (xᘁ) ((xᘁ)ᘁ) =
          η_ x (xᘁ) ≫ g.hom ▷ (xᘁ) ≫ ε_ (xᘁ) ((xᘁ)ᘁ)
       rw [Category.assoc])

open Classical in
/-- `componentGlobalDim k p q` is the printed `dim C_{pq} = Σ_{V ∈ Irr C_{pq}} |V|²` with the
printed right-dual `|V|² = Tr_V(g) Tr_{V*}((g⁻¹)*)`, `g : V ≅ V**` (a simple with no such `g`
adding `0`), when every simple `V` has `End V = k`. Each summand does not depend on the
representative `V.1.out`: `componentSquaredNorm_congr_iso`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.4, unnumbered, p. 7.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
theorem componentGlobalDim_eq_sum_rightDualFormula [RigidCategory C] (p q : 𝟙_ C ⟶ 𝟙_ C)
    (hC : ∀ V : C, Simple V → ∀ f : V ⟶ V, ∃ c : k, f = c • 𝟙 V) :
    componentGlobalDim k p q =
      ∑ᶠ (V : SimpleClass C) (_ : TensorCat.componentSubcategory p q V.1.out),
        if h : Nonempty (V.1.out ≅ (V.1.outᘁ)ᘁ) then
          unitComponentScalar k p
              (η_ V.1.out (V.1.outᘁ) ≫ h.some.hom ▷ (V.1.outᘁ) ≫ ε_ (V.1.outᘁ) ((V.1.outᘁ)ᘁ)) *
            unitComponentScalar k q
              (η_ (V.1.outᘁ) ((V.1.outᘁ)ᘁ) ≫ rightAdjointMate h.some.inv ▷ ((V.1.outᘁ)ᘁ) ≫
                ε_ ((V.1.outᘁ)ᘁ) (((V.1.outᘁ)ᘁ)ᘁ))
        else 0 := by
  rw [componentGlobalDim]
  refine finsum_congr fun V => finsum_congr fun _ => ?_
  by_cases h₁ : Nonempty ((ᘁ(ᘁV.1.out)) ≅ V.1.out)
  · have h₂ := (nonempty_leftDual_leftDual_iso_iff V.1.out).mp h₁
    rw [dif_pos h₁, dif_pos h₂]
    exact componentSquaredNorm_eq_rightDualFormula k p q _ (hC _ V.2) h₁ h₂.some
  · have h₂ : ¬ Nonempty (V.1.out ≅ (V.1.outᘁ)ᘁ) :=
      fun h => h₁ ((nonempty_leftDual_leftDual_iso_iff V.1.out).mpr h)
    rw [dif_neg h₁, dif_neg h₂]

end MultiBasicFurtherChecks

end CategoryTheory
