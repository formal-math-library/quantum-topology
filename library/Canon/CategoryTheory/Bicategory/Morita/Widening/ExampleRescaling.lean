import Canon.CategoryTheory.Bicategory.Morita.Widening.ExampleColumnsRows

namespace CategoryTheory.MoritaRescaling

open CategoryTheory MonoidalCategory Limits MonObj
open scoped TensorProduct

attribute [local instance] Bimod.monBicategory

open CategoryTheory.MoritaColumnsRows CategoryTheory.MoritaSanity

/-- The scalar `c` on a bimodule `P` between two `ℂ`-algebras, a map of bimodules: it commutes
with both actions since `ℂ` is central.
See more: Hesse–Schweigert–Valentino, *Frobenius algebras and homotopy fixed points*, Definition 2.2.
Catalogue: qt-def-morphism-of-morita-contexts. -/
noncomputable def scalar {X Y : Mon (ModuleCat.{0} ℂ)} (P : Bimod X Y) (c : ℂ) : P ⟶ P where
  hom := c • 𝟙 P.X
  left_act_hom := by
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  right_act_hom := by
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight,
      Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

/-- The scalar map `c` sends `p` to `c p`.
See more: Hesse–Schweigert–Valentino, *Frobenius algebras and homotopy fixed points*, Definition 2.2.
Catalogue: qt-def-morphism-of-morita-contexts. -/
theorem scalar_apply {X Y : Mon (ModuleCat.{0} ℂ)} (P : Bimod X Y) (c : ℂ) (p : P.X) :
    (scalar P c).hom.hom p = c • p :=
  rfl

/-- For `a b = 1`, the scalar `a` on `P` followed by the scalar `b` on `Q` is the identity of the
relative tensor product `P ⊗_Y Q`: on a representative, `[a p ⊗ b q] = (a b) [p ⊗ q]`.
See more: Hesse–Schweigert–Valentino, *Frobenius algebras and homotopy fixed points*, Definition 2.2.
Catalogue: qt-def-morphism-of-morita-contexts. -/
theorem scalar_whisker {X Y Z : Mon (ModuleCat.{0} ℂ)} (P : Bimod X Y) (Q : Bimod Y Z)
    (a b : ℂ) (h : a * b = 1) :
    Bimod.whiskerRight (scalar P a) Q ≫ Bimod.whiskerLeft P (scalar Q b) = 𝟙 _ := by
  apply Bimod.hom_ext
  apply coequalizer.hom_ext
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro p q
  change (Bimod.whiskerLeft P (scalar Q b)).hom.hom ((Bimod.whiskerRight (scalar P a) Q).hom.hom
      (MoritaContext.tπ P Q (p ⊗ₜ q))) = MoritaContext.tπ P Q (p ⊗ₜ q)
  rw [whiskerRight_tπ, whiskerLeft_tπ, scalar_apply, scalar_apply, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', smul_smul, mul_comm b a, h, one_smul]

/-- The rescaling automorphism `(f, g) = (c · id_M, c⁻¹ · id_N)`, `c ≠ 0`, of the column–row
Morita context between `M₂(ℂ)` and `ℂ`: a morphism of Morita contexts, both squares of (2.4)
holding because `c c⁻¹ = 1`.
See more: Hesse–Schweigert–Valentino, *Frobenius algebras and homotopy fixed points*, Definition 2.2.
Catalogue: qt-def-morphism-of-morita-contexts. -/
noncomputable def rescaleHom (c : ℂ) (hc : c ≠ 0) :
    columnsRowsContext.Hom columnsRowsContext where
  f := scalar columnsRowsContext.M c
  g := scalar columnsRowsContext.N c⁻¹
  unit_comp :=
    (congrArg (fun t => columnsRowsContext.adj.unit ≫ t)
      (scalar_whisker columnsRowsContext.M columnsRowsContext.N c c⁻¹
        (mul_inv_cancel₀ hc))).trans (Category.comp_id _)
  comp_counit :=
    (congrArg (fun t => t ≫ columnsRowsContext.adj.counit)
      (scalar_whisker columnsRowsContext.N columnsRowsContext.M c⁻¹ c
        (inv_mul_cancel₀ hc))).trans (Category.id_comp _)

/-- Non-degeneracy, values: at `c = 2` the component `f` doubles the row vector `e₀ = (1, 0)` and
the component `g` halves the column vector `e₀`: `f e₀ = (2, 0)`, `g e₀ = (1/2, 0)`.
See more: Hesse–Schweigert–Valentino, *Frobenius algebras and homotopy fixed points*, Definition 2.2.
Catalogue: qt-def-morphism-of-morita-contexts. -/
theorem rescaleHom_two_apply :
    (rescaleHom 2 two_ne_zero).f.hom.hom (Pi.single 0 1 : Fin 2 → ℂ) = ![2, 0] ∧
      (rescaleHom 2 two_ne_zero).g.hom.hom (Pi.single 0 1 : Fin 2 → ℂ) = ![1 / 2, 0] := by
  constructor
  · change (2 : ℂ) • (Pi.single 0 1 : Fin 2 → ℂ) = ![2, 0]
    funext i
    fin_cases i <;> simp
  · change (2 : ℂ)⁻¹ • (Pi.single 0 1 : Fin 2 → ℂ) = ![1 / 2, 0]
    funext i
    fin_cases i <;> simp

/-- Non-degeneracy: at `c = 2` neither component of the rescaling morphism is an identity, so it is
not the identity morphism `(𝟙, 𝟙)` of the column–row Morita context.
See more: Hesse–Schweigert–Valentino, *Frobenius algebras and homotopy fixed points*, Definition 2.2.
Catalogue: qt-def-morphism-of-morita-contexts. -/
theorem rescaleHom_two_ne_id :
    (rescaleHom 2 two_ne_zero).f ≠ 𝟙 columnsRowsContext.M ∧
      (rescaleHom 2 two_ne_zero).g ≠ 𝟙 columnsRowsContext.N := by
  constructor
  · intro h
    have h1 := congrArg (fun φ : columnsRowsContext.M ⟶ columnsRowsContext.M =>
      φ.hom.hom (Pi.single 0 1 : Fin 2 → ℂ) 0) h
    change ((2 : ℂ) • (Pi.single 0 1 : Fin 2 → ℂ)) 0 = (Pi.single 0 1 : Fin 2 → ℂ) 0 at h1
    norm_num at h1
  · intro h
    have h1 := congrArg (fun φ : columnsRowsContext.N ⟶ columnsRowsContext.N =>
      φ.hom.hom (Pi.single 0 1 : Fin 2 → ℂ) 0) h
    change ((2 : ℂ)⁻¹ • (Pi.single 0 1 : Fin 2 → ℂ)) 0 = (Pi.single 0 1 : Fin 2 → ℂ) 0 at h1
    norm_num at h1

/-- Near miss: no morphism of the column–row Morita context to itself has components
`(f, g) = (2 · id_M, id_N)`: the unit square would force `f ⊗ g = 1` on `M ⊗_{M₂(ℂ)} N ≅ ℂ`, but
`f ⊗ g` doubles the class of `e₀ ⊗ e₀`, whose pairing is `1`.
See more: Hesse–Schweigert–Valentino, *Frobenius algebras and homotopy fixed points*, Definition 2.2.
Catalogue: qt-def-morphism-of-morita-contexts. -/
theorem not_exists_hom_two_one :
    ¬ ∃ h : columnsRowsContext.Hom columnsRowsContext,
      h.f = scalar columnsRowsContext.M 2 ∧ h.g = 𝟙 columnsRowsContext.N := by
  rintro ⟨h, hf, hg⟩
  have hu := h.unit_comp
  rw [hf, hg] at hu
  have hw : Bicategory.whiskerRight (scalar columnsRowsContext.M 2) columnsRowsContext.N ≫
      Bicategory.whiskerLeft columnsRowsContext.M (𝟙 columnsRowsContext.N) = 𝟙 _ :=
    (cancel_epi columnsRowsContext.adj.unit).1 (hu.trans (Category.comp_id _).symm)
  have h1 := congrArg (fun φ : (columnsRowsContext.M ≫ columnsRowsContext.N) ⟶
      (columnsRowsContext.M ≫ columnsRowsContext.N) =>
    unitX.hom (φ.hom.hom (MoritaContext.tπ rowBimod colBimod e00))) hw
  change unitX.hom ((Bimod.whiskerLeft rowBimod (𝟙 colBimod)).hom.hom
      ((Bimod.whiskerRight (scalar rowBimod 2) colBimod).hom.hom
        (MoritaContext.tπ rowBimod colBimod e00))) =
    unitX.hom (MoritaContext.tπ rowBimod colBimod e00) at h1
  have key : ∀ (r : rowBimod.X) (v : colBimod.X),
      (Bimod.whiskerLeft rowBimod (𝟙 colBimod)).hom.hom
        ((Bimod.whiskerRight (scalar rowBimod 2) colBimod).hom.hom
          (MoritaContext.tπ rowBimod colBimod (r ⊗ₜ v))) =
        (2 : ℂ) • MoritaContext.tπ rowBimod colBimod (r ⊗ₜ v) := by
    intro r v
    rw [whiskerRight_tπ, whiskerLeft_tπ, scalar_apply, ← TensorProduct.smul_tmul', map_smul]
    try rfl
  have h2 := key (Pi.single 0 1 : Fin 2 → ℂ) (Pi.single 0 1 : Fin 2 → ℂ)
  have h3 : unitX.hom ((2 : ℂ) • MoritaContext.tπ rowBimod colBimod e00) =
      unitX.hom (MoritaContext.tπ rowBimod colBimod e00) :=
    (congrArg unitX.hom h2).symm.trans h1
  have h4 : (2 : ℂ) • unitX.hom (MoritaContext.tπ rowBimod colBimod e00) =
      unitX.hom (MoritaContext.tπ rowBimod colBimod e00) :=
    (map_smul _ _ _).symm.trans h3
  have h5 : (2 : ℂ) • pairing e00 = pairing e00 :=
    (congrArg (fun z : ℂ => (2 : ℂ) • z) (unitX_tπ e00)).symm.trans (h4.trans (unitX_tπ e00))
  rw [pairing_e00] at h5
  norm_num at h5

section Transport

variable {B : Type*} [Bicategory B] {a b : B}

/-- The left zigzag `(η ▷ f) ≫ α ≫ (f ◁ ε)` of a unit and a counit, with the associator written
out.
See more: Hesse–Schweigert–Valentino, *Frobenius algebras and homotopy fixed points*, Definition 2.1.
Catalogue: qt-def-morita-context. -/
theorem leftZigzag_eq {f : a ⟶ b} {g : b ⟶ a} (un : 𝟙 a ⟶ f ≫ g) (co : g ≫ f ⟶ 𝟙 b) :
    Bicategory.leftZigzag un co = Bicategory.whiskerRight un f ≫
      (Bicategory.associator f g f).hom ≫ Bicategory.whiskerLeft f co := by
  simp only [Bicategory.leftZigzag]
  bicategory

/-- Moving the left adjoint along an isomorphism `φ : f ≅ f'` keeps the left triangle identity:
the unit `η ≫ (φ ▷ g)` and the counit `(g ◁ φ⁻¹) ≫ ε` again satisfy it.
See more: Hesse–Schweigert–Valentino, *Frobenius algebras and homotopy fixed points*, Definition 2.1.
Catalogue: qt-def-morita-context. -/
theorem leftZigzag_transport {f f' : a ⟶ b} {g : b ⟶ a} (un : 𝟙 a ⟶ f ≫ g)
    (co : g ≫ f ⟶ 𝟙 b) (φ : f ≅ f')
    (h : Bicategory.leftZigzag un co =
      (Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv) :
    Bicategory.leftZigzag (un ≫ Bicategory.whiskerRight φ.hom g)
        (Bicategory.whiskerLeft g φ.inv ≫ co) =
      (Bicategory.leftUnitor f').hom ≫ (Bicategory.rightUnitor f').inv := by
  rw [leftZigzag_eq] at h
  rw [leftZigzag_eq, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
    ← Category.assoc (Bicategory.whiskerRight (Bicategory.whiskerRight φ.hom g) f'),
    Bicategory.associator_naturality_left, Category.assoc,
    ← Category.assoc (Bicategory.whiskerRight φ.hom (g ≫ f')),
    ← Bicategory.whisker_exchange, Category.assoc, ← Bicategory.whisker_exchange,
    ← Category.assoc (Bicategory.associator f g f').hom,
    ← Bicategory.associator_naturality_right]
  simp only [Category.assoc]
  rw [← Category.assoc (Bicategory.whiskerRight un f'), ← Bicategory.whisker_exchange]
  have h' := congrArg (fun t => t ≫ Bicategory.whiskerRight φ.hom (𝟙 b)) h
  simp only [Category.assoc] at h' ⊢
  rw [h', Bicategory.leftUnitor_naturality_assoc, ← Bicategory.rightUnitor_inv_naturality,
    Iso.inv_hom_id_assoc]

end Transport

/-- The scalar `c ≠ 0` on the row vectors, as an automorphism of the bimodule `M`.
See more: Hesse–Schweigert–Valentino, *Frobenius algebras and homotopy fixed points*, Definition 2.2.
Catalogue: qt-def-morphism-of-morita-contexts. -/
noncomputable def rowScalarIso (c : ℂ) (hc : c ≠ 0) : rowHom ≅ rowHom where
  hom := scalar rowBimod c
  inv := scalar rowBimod c⁻¹
  hom_inv_id := by
    apply Bimod.hom_ext
    change (c • 𝟙 rowBimod.X) ≫ (c⁻¹ • 𝟙 rowBimod.X) = 𝟙 rowBimod.X
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, mul_inv_cancel₀ hc,
      one_smul]
  inv_hom_id := by
    apply Bimod.hom_ext
    change (c⁻¹ • 𝟙 rowBimod.X) ≫ (c • 𝟙 rowBimod.X) = 𝟙 rowBimod.X
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, inv_mul_cancel₀ hc,
      one_smul]

/-- The adjoint equivalence `ℂ ≃ M₂(ℂ)` of `Alg₂` with rows and columns as before, unit `c η`
and counit `c⁻¹ ε` (`η` the inverse of the pairing, `ε` the outer product).
See more: Hesse–Schweigert–Valentino, *Frobenius algebras and homotopy fixed points*, Definition 2.1.
Catalogue: qt-def-morita-context. -/
noncomputable def rescaledEquivalence (c : ℂ) (hc : c ≠ 0) :
    Bicategory.Equivalence cMon matMon where
  hom := rowHom
  inv := colHom
  unit := unitIso₂ ≪≫ Bicategory.whiskerRightIso (rowScalarIso c hc) colHom
  counit := Bicategory.whiskerLeftIso colHom (rowScalarIso c hc).symm ≪≫ counitIso₂
  left_triangle := Iso.ext (leftZigzag_transport unitIso₂.hom counitIso₂.hom
    (rowScalarIso c hc) columnsRows_left_triangle)

/-- The rescaled Morita context between `M₂(ℂ)` and `ℂ`, `c ≠ 0`: rows `M`, columns `N`, unit
`c η : ℂ → M ⊗_{M₂(ℂ)} N`, counit `c⁻¹ ε : N ⊗_ℂ M → M₂(ℂ)`, so its counit `ε_c` has
`ε_c [v ⊗ r] = c⁻¹ v r`.
See more: Hesse–Schweigert–Valentino, *Frobenius algebras and homotopy fixed points*, Definition 2.1.
Catalogue: qt-def-morita-context. -/
noncomputable def rescaledContext (c : ℂ) (hc : c ≠ 0) : MoritaContext matMon cMon where
  M := rowBimod
  N := colBimod
  adj := ⟨(rescaledEquivalence c hc).unit.hom, (rescaledEquivalence c hc).counit.hom,
    (rescaledEquivalence c hc).left_triangle_hom, (rescaledEquivalence c hc).right_triangle_hom⟩
  isIso_unit := Iso.isIso_hom _
  isIso_counit := Iso.isIso_hom _

/-- The counit of the rescaled context on a representative: `ε_c [v ⊗ r] = c⁻¹ (v r)`, the outer
product divided by `c`.
See more: Hesse–Schweigert–Valentino, *Frobenius algebras and homotopy fixed points*, Definition 2.1.
Catalogue: qt-def-morita-context. -/
theorem rescaledContext_counit_tπ (c : ℂ) (hc : c ≠ 0) (v : colBimod.X) (r : rowBimod.X) :
    (rescaledContext c hc).adj.counit.hom.hom (MoritaContext.tπ colBimod rowBimod (v ⊗ₜ r)) =
      c⁻¹ • Matrix.vecMulVec (show Fin 2 → ℂ from v) (show Fin 2 → ℂ from r) := by
  change counitX.hom ((Bimod.whiskerLeft colBimod (scalar rowBimod c⁻¹)).hom.hom
    (MoritaContext.tπ colBimod rowBimod (v ⊗ₜ r))) = _
  rw [whiskerLeft_tπ, counitX_tπ, scalar_apply]
  change Matrix.vecMulVec (show Fin 2 → ℂ from v) (c⁻¹ • (show Fin 2 → ℂ from r)) = _
  funext i j
  simp [Matrix.vecMulVec, mul_left_comm]
  exact Or.inl rfl

/-- Non-degeneracy: the rescaled context at `c = 2` differs from the column–row context in its
counit: at `v = r = e₀` the counit gives `E₀₀ / 2`, whose `(0, 0)` entry is `1/2`, where the
column–row context gives `E₀₀`, whose `(0, 0)` entry is `1`.
See more: Hesse–Schweigert–Valentino, *Frobenius algebras and homotopy fixed points*, Definition 2.1.
Catalogue: qt-def-morita-context. -/
theorem rescaledContext_two_counit_ne :
    (rescaledContext 2 two_ne_zero).adj.counit.hom.hom (MoritaContext.tπ colBimod rowBimod
        ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ (Pi.single 0 1 : Fin 2 → ℂ))) 0 0 = 1 / 2 ∧
      columnsRowsContext.adj.counit.hom.hom (MoritaContext.tπ colBimod rowBimod
        ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ (Pi.single 0 1 : Fin 2 → ℂ))) 0 0 = 1 := by
  constructor
  · refine (congrFun (congrFun (rescaledContext_counit_tπ 2 two_ne_zero
      (Pi.single 0 1 : Fin 2 → ℂ) (Pi.single 0 1 : Fin 2 → ℂ)) 0) 0).trans ?_
    simp [Matrix.vecMulVec]
  · refine (congrFun (congrFun (columnsRowsContext_counit_tπ
      (Pi.single 0 1 : Fin 2 → ℂ) (Pi.single 0 1 : Fin 2 → ℂ)) 0) 0).trans ?_
    simp [Matrix.vecMulVec]

/-- A morphism between two different Morita contexts: `(f, g) = (c · id_M, id_N)` from the
column–row context to the rescaled context with unit `c η` and counit `c⁻¹ ε`; both squares of
(2.4) hold (`η (f ⊗ g) = c η`, `(g ⊗ f) c⁻¹ ε = ε`).
See more: Hesse–Schweigert–Valentino, *Frobenius algebras and homotopy fixed points*, Definition 2.2.
Catalogue: qt-def-morphism-of-morita-contexts. -/
noncomputable def toRescaledHom (c : ℂ) (hc : c ≠ 0) :
    columnsRowsContext.Hom (rescaledContext c hc) where
  f := (rowScalarIso c hc).hom
  g := 𝟙 colHom
  unit_comp := by
    change unitIso₂.hom ≫ (Bicategory.whiskerRight (rowScalarIso c hc).hom colHom ≫
        Bicategory.whiskerLeft rowHom (𝟙 colHom)) =
      unitIso₂.hom ≫ Bicategory.whiskerRight (rowScalarIso c hc).hom colHom
    rw [Bicategory.whiskerLeft_id, Category.comp_id]
  comp_counit := by
    change (Bicategory.whiskerRight (𝟙 colHom) rowHom ≫
        Bicategory.whiskerLeft colHom (rowScalarIso c hc).hom) ≫
        (Bicategory.whiskerLeft colHom (rowScalarIso c hc).inv ≫ counitIso₂.hom) =
      counitIso₂.hom
    rw [Bicategory.id_whiskerRight, Category.id_comp, ← Category.assoc,
      ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.id_comp]

end CategoryTheory.MoritaRescaling
