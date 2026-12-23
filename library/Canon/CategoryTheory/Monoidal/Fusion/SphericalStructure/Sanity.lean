import Canon.CategoryTheory.Monoidal.Fusion.SphericalStructure
import Canon.CategoryTheory.Monoidal.Fusion.Morita
import Canon.Lemmas.CategoryTheory.LnCategory
import Canon.Lemmas.TensorCat.VecTrace
import Canon.TensorCat.Pivotal

noncomputable section

namespace CategoryTheory.MonoidalCategory.DoubleDualIso

/-- For a pivotal structure, `Tr₊` and `Tr₋` are the right and the left trace of the pivotal
category it defines.
Catalogue: qt-def-non-spherical-traces-tr-tr-and-dimensions-d. -/
theorem trace_toDoubleDualIso_eq_pivotalTrace {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] (φ : PivotalStructure C) {X : C} (f : X ⟶ X) :
    letI : PivotalCategoryB C := ⟨φ.iso, φ.naturality, φ.tensor⟩
    φ.toDoubleDualIso.tracePlus f = PivotalCategoryB.rightTrace f ∧
      φ.toDoubleDualIso.traceMinus f = PivotalCategoryB.leftTrace f :=
  ⟨rfl, rfl⟩

/-- The traces of a pivotal category are `Tr₊` and `Tr₋` of its double-dual isomorphism.
Catalogue: qt-def-non-spherical-traces-tr-tr-and-dimensions-d. -/
theorem trace_eq_pivotalCategoryTrace {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] {X : C} (f : X ⟶ X) :
    let ψ : DoubleDualIso C :=
      ⟨PivotalCategoryB.pivotalIso, PivotalCategoryB.pivotalIso_naturality⟩
    ψ.tracePlus f = PivotalCategoryB.rightTrace f ∧
      ψ.traceMinus f = PivotalCategoryB.leftTrace f :=
  ⟨rfl, rfl⟩

end CategoryTheory.MonoidalCategory.DoubleDualIso

namespace CategoryTheory.SphericalStructureSanity

open MonoidalCategory MonoidalCategory.DoubleDualIso

variable {k : Type} [Field k] {G : Type} [Group G]

/-- The natural (not necessarily tensor) isomorphism `ψ_g = χ(g)` of a function `χ`. -/
def psi (χ : G → kˣ) : DoubleDualIso (Ln k G) where
  iso X := isoOfEq (by exact (inv_inv X.as).symm) (χ X.as)
  naturality {X Y} f := by
    apply hom_ext
    simp only [v_comp, v_isoOfEq_hom, v_rightAdjointMate]
    by_cases h : X.as = Y.as
    · rw [h]; ring
    · rw [v_eq_zero f h]; ring

/-- The pivotal structure `ψ_g = χ(g)` of a character `χ`. -/
def piv (χ : G →* kˣ) : PivotalStructure (Ln k G) where
  iso := (psi χ).iso
  naturality := (psi χ).naturality
  tensor X Y := by
    apply hom_ext
    simp [psi, rightDualTensorIso, rightDualIso, rightAdjointMate,
      ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation, monoidalComp]

variable (χ : G → kˣ) {X Y : Ln k G}

lemma v_tracePlus (f : X ⟶ X) : v ((psi χ).tracePlus f) = v f * χ X.as := by
  simp [tracePlus, psi]

lemma v_traceMinus (f : X ⟶ X) : v ((psi χ).traceMinus f) = ↑(χ X.as)⁻¹ * v f := by
  simp [traceMinus, psi]

lemma piv_toDoubleDualIso (χ : G →* kˣ) : (piv χ).toDoubleDualIso = psi χ := rfl

/-- The object of degree `2` in `Ln ℚ ℚˣ`. -/
def two : Ln ℚ ℚˣ := ⟨Units.mk0 2 two_ne_zero⟩

/-- The constant family `ψ_g = 2`, natural but not a tensor isomorphism. -/
def c2 : ℚˣ → ℚˣ := fun _ => Units.mk0 2 two_ne_zero

/-- The embedding `ℚ → ℝ` of the subfield `⊤ ⊆ ℚ`. -/
def ϕQ : (⊤ : Subfield ℚ) →+* ℝ := (Rat.castHom ℝ).comp (⊤ : Subfield ℚ).subtype

/-- The canonical choice `ψ_g = 1 : g ≅ g**` on `Ln ℚ ℤˣ`, the skeletal full monoidal subcategory
of the simple objects `±1` of `Vec_{ℤ/2}` (`End(𝟙) = ℚ`; no zero object or direct sums, so not
itself abelian or fusion): the pivotal structure `δ = id` of DGNO Example 2.26 restricted to the
simples, forgetting its tensor law. -/
def psiVecZ2 : DoubleDualIso (Ln ℚ ℤˣ) := (piv (1 : ℤˣ →* ℚˣ)).toDoubleDualIso

/-- `DoubleDualIso C` is exactly a natural isomorphism `𝟭 C ≅ rightDoubleDual C` with the
library's double-dual functor (`Fusion.Morita`); both round trips hold definitionally. -/
def doubleDualIsoEquivIso {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] :
    DoubleDualIso C ≃ (𝟭 C ≅ rightDoubleDual C) where
  toFun ψ := NatIso.ofComponents ψ.iso fun f => ψ.naturality f
  invFun η := ⟨η.app, fun f => η.hom.naturality f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `ψ` need not be a tensor isomorphism: the constant family `ψ_g = 2` on `Ln ℚ ℚˣ` is a
`DoubleDualIso` with `ψ_𝟙 = 2` (a tensor isomorphism has `ψ_𝟙 = ψ_𝟙 ⊗ ψ_𝟙`, so `ψ_𝟙 = 1`, here). -/
theorem exists_doubleDualIso_unit_two :
    ∃ ψ : DoubleDualIso (Ln ℚ ℚˣ), v (ψ.iso (𝟙_ _)).hom = 2 :=
  ⟨⟨(psi c2).iso, (psi c2).naturality⟩, rfl⟩

/-- For the non-pivotal `ψ = 2`, the two traces of `id_2` differ (`2 ≠ 1/2`). -/
theorem tracePlus_ne_traceMinus : (psi c2).tracePlus (𝟙 two) ≠ (psi c2).traceMinus (𝟙 two) := by
  intro h
  have h' := congrArg v h
  rw [v_tracePlus, v_traceMinus] at h'
  simp [c2] at h'
  norm_num at h'

/-- `Tr₊(f) = ev'_X ∘ (f ⊗ id) ∘ coev_X`: `Tr₊` is the right trace of the twisted pairing. -/
theorem tracePlus_eq_twistedEv {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] (ψ : DoubleDualIso C) {X : C} (f : X ⟶ X) :
    ψ.tracePlus f = η_ X Xᘁ ≫ f ▷ Xᘁ ≫ ψ.twistedEv X := by
  simp [tracePlus, twistedEv]

/-- `Tr₋(f) = ev_X ∘ (id ⊗ f) ∘ coev'_X`: `Tr₋` is the left trace of the twisted pairing. -/
theorem traceMinus_eq_twistedCoev {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] (ψ : DoubleDualIso C) {X : C} (f : X ⟶ X) :
    ψ.traceMinus f = ψ.twistedCoev X ≫ Xᘁ ◁ f ≫ ε_ X Xᘁ := by
  simp [traceMinus, twistedCoev]

/-- `d₊(X) d₋(X) = 1` for every invertible `X` and every `ψ` (Müger's squared norm). -/
theorem dimPlus_mul_dimMinus (X : Ln k G) :
    v ((psi χ).dimPlus X) * v ((psi χ).dimMinus X) = 1 := by
  rw [dimPlus, dimMinus, v_tracePlus, v_traceMinus, v_id, one_mul, mul_one, ← Units.val_mul,
    mul_inv_cancel, Units.val_one]

/-- For the non-tensor `ψ = 2`, `d₊(𝟙) = 2`: the unit need not have dimension `1`. -/
theorem dimPlus_unit_c2 : v ((psi c2).dimPlus (𝟙_ (Ln ℚ ℚˣ))) = 2 := by
  simp [dimPlus, v_tracePlus, c2]

/-- For a pivotal structure, `d₊` is the library's `PivotalStructure.dim`. -/
theorem dimPlus_toDoubleDualIso {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] (φ : PivotalStructure C) (X : C) :
    φ.toDoubleDualIso.dimPlus X = φ.dim X := by
  simp [dimPlus, tracePlus, PivotalStructure.dim, PivotalStructure.toDoubleDualIso]

/-- `id_X ⊗ Tr₊(f) = f χ(Y)` in `Ln k G` (the `Y`-strand is closed through `ψ_Y`). -/
theorem partialTracePlus_eq (f : X ⊗ Y ⟶ X ⊗ Y) :
    v ((psi χ).partialTracePlus f) = v f * χ Y.as := by
  simp [partialTracePlus, psi]

/-- `Tr₋ ⊗ id_Y(f) = χ(X)⁻¹ f` in `Ln k G` (the `X`-strand is closed through `ψ_X⁻¹`). -/
theorem partialTraceMinus_eq (f : X ⊗ Y ⟶ X ⊗ Y) :
    v ((psi χ).partialTraceMinus f) = ↑(χ X.as)⁻¹ * v f := by
  simp [partialTraceMinus, psi]

/-- `Tr₊(Tr₋ ⊗ id_Y)(f) = Tr₋(id_X ⊗ Tr₊)(f)` in `Ln k G`. -/
theorem tracePlus_partialTraceMinus (f : X ⊗ Y ⟶ X ⊗ Y) :
    (psi χ).tracePlus ((psi χ).partialTraceMinus f) =
      (psi χ).traceMinus ((psi χ).partialTracePlus f) := by
  apply hom_ext
  rw [v_tracePlus, v_traceMinus, partialTracePlus_eq, partialTraceMinus_eq]
  ring

/-- `(X*, X, ev', coev')` is an exact pairing: first zigzag identity. -/
theorem twisted_zigzag_left {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] (ψ : DoubleDualIso C) (X : C) :
    X ◁ ψ.twistedCoev X ≫ (α_ X Xᘁ X).inv ≫ ψ.twistedEv X ▷ X = (ρ_ X).hom ≫ (λ_ X).inv :=
  (exactPairingCongrRight (ψ.iso X)).coevaluation_evaluation'

/-- `(X*, X, ev', coev')` is an exact pairing: second zigzag identity. -/
theorem twisted_zigzag_right {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] (ψ : DoubleDualIso C) (X : C) :
    ψ.twistedCoev X ▷ Xᘁ ≫ (α_ Xᘁ X Xᘁ).hom ≫ Xᘁ ◁ ψ.twistedEv X =
      (λ_ Xᘁ).hom ≫ (ρ_ Xᘁ).inv :=
  (exactPairingCongrRight (ψ.iso X)).evaluation_coevaluation'

/-- In `Ln k G`, `ev'_X = χ(X)` and `coev'_X = χ(X)⁻¹`. -/
theorem twisted_eq (X : Ln k G) :
    v ((psi χ).twistedEv X) = χ X.as ∧ v ((psi χ).twistedCoev X) = ↑(χ X.as)⁻¹ := by
  constructor <;> simp [twistedEv, twistedCoev, psi]

/-- Test (DGNO Example 2.26): on the pointed category `Ln ℚ ℚˣ` the pivotal structure `δ = id`
is a positive spherical structure, with `d(X) = 1`. -/
theorem isPositiveSpherical_trivial : (piv (1 : ℚˣ →* ℚˣ)).IsPositiveSpherical ϕQ where
  dimPlus_eq_dimMinus X := by
    apply hom_ext
    rw [piv_toDoubleDualIso, dimPlus, dimMinus, v_tracePlus, v_traceMinus]
    simp
  pos X _ := ⟨1, hom_ext (by rw [piv_toDoubleDualIso, dimPlus, v_tracePlus]; simp),
    by simp [ϕQ]⟩

/-- The sign character `ℤˣ → ℚˣ`. -/
def sgn : ℤˣ →* ℚˣ := Units.map (Int.castRingHom ℚ).toMonoidHom

/-- The sign pivotal structure `ψ_{±1} = ±1` on `Ln ℚ ℤˣ` is spherical but not positive:
`d(-1) = -1` at the simple object `-1`. -/
theorem sign_spherical_not_positive :
    (∀ X : Ln ℚ ℤˣ, (piv sgn).toDoubleDualIso.dimPlus X = (piv sgn).toDoubleDualIso.dimMinus X) ∧
      ¬ (piv sgn).IsPositiveSpherical ϕQ := by
  refine ⟨fun X => ?_, fun h => ?_⟩
  · have hi : (sgn X.as)⁻¹ = sgn X.as :=
      inv_eq_of_mul_eq_one_right (by rw [← map_mul, Int.units_mul_self, map_one])
    apply hom_ext
    rw [piv_toDoubleDualIso, dimPlus, dimMinus, v_tracePlus, v_traceMinus, hi, v_id, one_mul,
      mul_one]
  · obtain ⟨c, hc, hpos⟩ := h.pos ⟨-1⟩ (simple_ln _)
    have hv := congrArg v hc
    rw [piv_toDoubleDualIso, dimPlus, v_tracePlus] at hv
    simp [sgn] at hv
    have hϕ : ϕQ c = ((c : ℚ) : ℝ) := rfl
    rw [hϕ, ← hv] at hpos
    norm_num at hpos

/-- DGNO Example 2.26 on `Ln ℚ ℤˣ`, the skeletal full monoidal subcategory on the simple objects
`±1` of `Vec_{ℤ/2}` (no zero object or direct sums, so not itself abelian or fusion): the pivotal
structure `δ = id` is a `ϕ`-positive spherical structure for `ϕ : ℚ → ℝ`, with `d(±1) = 1`. -/
theorem isPositiveSpherical_vecZ2 : (piv (1 : ℤˣ →* ℚˣ)).IsPositiveSpherical ϕQ where
  dimPlus_eq_dimMinus X := by
    apply hom_ext
    rw [piv_toDoubleDualIso, dimPlus, dimMinus, v_tracePlus, v_traceMinus]
    simp
  pos X _ := ⟨1, hom_ext (by rw [piv_toDoubleDualIso, dimPlus, v_tracePlus]; simp),
    by simp [ϕQ]⟩

/-- The character `n ↦ 2ⁿ` of `Multiplicative ℤ`. -/
def pow2 : Multiplicative ℤ →* ℚˣ := zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)

/-- The pivotal structure `ψ_n = 2ⁿ` on `Ln ℚ (Multiplicative ℤ)` has `d₊(X) > 0` for every `X`
but is not spherical, hence not a positive spherical structure. -/
theorem pow2_dimPlus_pos_not_positive :
    (∀ X : Ln ℚ (Multiplicative ℤ), 0 < v ((piv pow2).toDoubleDualIso.dimPlus X)) ∧
      ¬ (piv pow2).IsPositiveSpherical ϕQ := by
  refine ⟨fun X => ?_, fun h => ?_⟩
  · rw [piv_toDoubleDualIso, dimPlus, v_tracePlus]
    simp [pow2]
    exact zpow_pos (by norm_num) _
  · have hv := congrArg v (h.dimPlus_eq_dimMinus ⟨Multiplicative.ofAdd 1⟩)
    rw [piv_toDoubleDualIso, dimPlus, dimMinus, v_tracePlus, v_traceMinus] at hv
    simp [pow2] at hv
    norm_num at hv

end CategoryTheory.SphericalStructureSanity

namespace CategoryTheory.SphericalStructureSanity

open MonoidalCategory MonoidalCategory.DoubleDualIso

/-- For every `ψ` on `FGModuleCat ℚ`, both partial traces of the zero endomorphism of `𝟙 ⊗ 𝟙`
vanish (the traced strand is closed around `f`, so the partial traces are linear in `f`); rules
out a partial trace that closes the identity instead of `f` (for the canonical `ψ`,
`d±(𝟙) = 1 ≠ 0`).
Catalogue: qt-def-partial-traces-id-x-tr-f-and-tr-id-y-f. -/
theorem partialTrace_fgModuleCat_zero :
    ∀ ψ : DoubleDualIso (FGModuleCat.{0} ℚ),
      ψ.partialTracePlus (0 : 𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ _ ⟶ 𝟙_ _ ⊗ 𝟙_ _) = 0 ∧
      ψ.partialTraceMinus (0 : 𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ _ ⟶ 𝟙_ _ ⊗ 𝟙_ _) = 0 := by
  intro ψ
  constructor <;> simp [partialTracePlus, partialTraceMinus]

/-- For every `ψ` on `FGModuleCat ℚ`, at `V = ℚ²` the twisted pairing closes to the dimensions:
`ev'_V ∘ coev_V = d₊(V)` and `ev_V ∘ coev'_V = d₋(V)`; rules out a twisted (co)evaluation
rescaled by a dimension (for the canonical `ψ`, `d±(ℚ²) = 2`, so the rescaled loop is `4`).
Catalogue: qt-def-twisted-evaluation-and-coevaluation-maps. -/
theorem twisted_trace_fgModuleCat_fin_two :
    ∀ ψ : DoubleDualIso (FGModuleCat.{0} ℚ),
      η_ (FGModuleCat.of ℚ (Fin 2 → ℚ)) _ ≫ ψ.twistedEv (FGModuleCat.of ℚ (Fin 2 → ℚ)) =
        ψ.dimPlus (FGModuleCat.of ℚ (Fin 2 → ℚ)) ∧
      ψ.twistedCoev (FGModuleCat.of ℚ (Fin 2 → ℚ)) ≫ ε_ (FGModuleCat.of ℚ (Fin 2 → ℚ)) _ =
        ψ.dimMinus (FGModuleCat.of ℚ (Fin 2 → ℚ)) := by
  intro ψ
  constructor <;> simp [twistedEv, twistedCoev, dimPlus, dimMinus, tracePlus, traceMinus]

/-- The partial trace closes the second factor only: `(id_X ⊗ Tr₊)(g ⊗ h) = Tr₊(h) g`, with the
unit isomorphism of `X` written out, for every `ψ` on every right rigid monoidal category. -/
theorem partialTracePlus_tensorHom {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] (ψ : DoubleDualIso C) {X Y : C} (g : X ⟶ X) (h : Y ⟶ Y) :
    ψ.partialTracePlus (g ⊗ₘ h) = (ρ_ X).inv ≫ (g ⊗ₘ ψ.tracePlus h) ≫ (ρ_ X).hom := by
  simp only [partialTracePlus, tracePlus, MonoidalCategory.tensorHom_def]
  simp only [comp_whiskerRight, whisker_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← whiskerRight_tensor_assoc, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- The partial trace closes the first factor only: `(Tr₋ ⊗ id_Y)(g ⊗ h) = Tr₋(g) h`, with the
unit isomorphism of `Y` written out, for every `ψ` on every right rigid monoidal category. -/
theorem partialTraceMinus_tensorHom {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] (ψ : DoubleDualIso C) {X Y : C} (g : X ⟶ X) (h : Y ⟶ Y) :
    ψ.partialTraceMinus (g ⊗ₘ h) = (λ_ Y).inv ≫ (ψ.traceMinus g ⊗ₘ h) ≫ (λ_ Y).hom := by
  simp only [partialTraceMinus, traceMinus, MonoidalCategory.tensorHom_def]
  simp only [comp_whiskerRight, whisker_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id_assoc, whisker_exchange_assoc, leftUnitor_naturality,
    associator_inv_naturality_right_assoc]

/-- The identity of the source, `Tr₋((id_X ⊗ Tr₊)(f)) = Tr₊((Tr₋ ⊗ id_Y)(f))`, for every `ψ` on
every right rigid monoidal category and every `f : X ⊗ Y → X ⊗ Y`: the two strands of `f` are
closed on opposite sides, so they may be closed in either order. -/
theorem traceMinus_partialTracePlus {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] (ψ : DoubleDualIso C) {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    ψ.traceMinus (ψ.partialTracePlus f) = ψ.tracePlus (ψ.partialTraceMinus f) := by
  have key : ∀ {X' Y' A B : C} (c₁ : 𝟙_ C ⟶ X' ⊗ A) (c₂ : 𝟙_ C ⟶ Y ⊗ Y') (g : A ⊗ Y ⟶ X ⊗ B)
      (e₁ : X' ⊗ X ⟶ 𝟙_ C) (e₂ : B ⊗ Y' ⟶ 𝟙_ C),
      c₁ ≫ X' ◁ ((ρ_ A).inv ≫ A ◁ c₂ ≫ (α_ A Y Y').inv ≫ g ▷ Y' ≫ (α_ X B Y').hom ≫ X ◁ e₂ ≫
          (ρ_ X).hom) ≫ e₁ =
        c₂ ≫ ((λ_ Y).inv ≫ c₁ ▷ Y ≫ (α_ X' A Y).hom ≫ X' ◁ g ≫ (α_ X' X B).inv ≫ e₁ ▷ B ≫
          (λ_ B).hom) ▷ Y' ≫ e₂ := by
    intro X' Y' A B c₁ c₂ g e₁ e₂
    calc _ = 𝟙 _ ⊗≫ (c₁ ▷ 𝟙_ C ≫ (X' ⊗ A) ◁ c₂) ⊗≫ X' ◁ g ▷ Y' ⊗≫
          ((X' ⊗ X) ◁ e₂ ≫ e₁ ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ c₂ ≫ c₁ ▷ (Y ⊗ Y')) ⊗≫ X' ◁ g ▷ Y' ⊗≫
          (e₁ ▷ (B ⊗ Y') ≫ 𝟙_ C ◁ e₂) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange c₁ c₂, whisker_exchange e₁ e₂]
      _ = _ := by monoidal
  have h := key (η_ Xᘁ (Xᘁ)ᘁ ≫ Xᘁ ◁ (ψ.iso X).inv) (η_ Y Yᘁ) f (ε_ X Xᘁ)
    ((ψ.iso Y).hom ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ)
  simp only [partialTracePlus, partialTraceMinus, tracePlus, traceMinus]
  simp only [comp_whiskerRight, whisker_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id_assoc] at h ⊢
  exact h

/-- For every `ψ` on `FGModuleCat ℚ`, closing the strand `V = ℚ²` of the identity next to the unit
object gives the dimensions: `(id_𝟙 ⊗ Tr₊)(id_{𝟙 ⊗ V}) = d₊(V)` and
`(Tr₋ ⊗ id_𝟙)(id_{V ⊗ 𝟙}) = d₋(V)`; rules out a partial trace that counts the closed strand
twice (for the canonical `ψ`, `d±(ℚ²) = 2`, and the loop counted twice gives `4`).
Catalogue: qt-def-partial-traces-id-x-tr-f-and-tr-id-y-f. -/
theorem partialTrace_fgModuleCat_fin_two :
    ∀ ψ : DoubleDualIso (FGModuleCat.{0} ℚ),
      ψ.partialTracePlus (𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ FGModuleCat.of ℚ (Fin 2 → ℚ))) =
        ψ.dimPlus (FGModuleCat.of ℚ (Fin 2 → ℚ)) ∧
      ψ.partialTraceMinus (𝟙 (FGModuleCat.of ℚ (Fin 2 → ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ))) =
        ψ.dimMinus (FGModuleCat.of ℚ (Fin 2 → ℚ)) := by
  intro ψ
  constructor
  · simp only [partialTracePlus, dimPlus, tracePlus, Category.id_comp]
    monoidal
  · simp only [partialTraceMinus, dimMinus, traceMinus, Category.comp_id]
    monoidal

end CategoryTheory.SphericalStructureSanity

namespace CategoryTheory.SphericalStructureSanity

open MonoidalCategory MonoidalCategory.DoubleDualIso

/-- Forgetting the tensor law loses no data: a pivotal structure is determined by the `ψ` it
gives. -/
theorem toDoubleDualIso_injective {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] :
    Function.Injective (PivotalStructure.toDoubleDualIso (C := C)) := by
  rintro ⟨i, _, _⟩ ⟨j, _, _⟩ h
  have hi : i = j := congrArg DoubleDualIso.iso h
  subst hi
  rfl

/-- On `Ln ℚ ℚˣ`, the `ψ` of a pivotal structure is `1` at the unit: `ψ_𝟙 = ψ_{𝟙 ⊗ 𝟙} = ψ_𝟙 ⊗ ψ_𝟙`
(naturality along the unitor, then the tensor law), and `ψ_𝟙` is invertible. -/
theorem toDoubleDualIso_unit (φ : PivotalStructure (Ln ℚ ℚˣ)) :
    v (φ.toDoubleDualIso.iso (𝟙_ _)).hom = 1 := by
  have ht := congrArg v (φ.tensor (𝟙_ _) (𝟙_ _))
  have hn := congrArg v (φ.naturality (λ_ (𝟙_ (Ln ℚ ℚˣ))).hom)
  have hu : v (φ.iso (𝟙_ (Ln ℚ ℚˣ))).hom * v (φ.iso (𝟙_ (Ln ℚ ℚˣ))).inv = 1 :=
    congrArg v (φ.iso (𝟙_ (Ln ℚ ℚˣ))).hom_inv_id
  simp [rightDualTensorIso, rightDualIso, rightAdjointMate, ExactPairing.tensor_coevaluation,
    ExactPairing.tensor_evaluation, monoidalComp] at ht hn
  have hl : v (λ_ (𝟙_ (Ln ℚ ℚˣ))).inv = 1 := v_leftUnitor_inv _
  rw [← hn] at ht
  have h2 : v (φ.iso (𝟙_ (Ln ℚ ℚˣ))).hom * 1 =
      v (φ.iso (𝟙_ (Ln ℚ ℚˣ))).hom * v (φ.iso (𝟙_ (Ln ℚ ℚˣ))).hom := hl ▸ ht
  have h0 : v (φ.iso (𝟙_ (Ln ℚ ℚˣ))).hom ≠ 0 := left_ne_zero_of_mul_eq_one hu
  exact (mul_left_cancel₀ h0 h2).symm

/-- The forgetful map is not onto: on `Ln ℚ ℚˣ` some choice of `ψ` (the constant `ψ = 2`) comes
from no pivotal structure, so `Tr±` and `d±` are defined for strictly more `ψ`. -/
theorem toDoubleDualIso_not_surjective :
    ¬ Function.Surjective (PivotalStructure.toDoubleDualIso (C := Ln ℚ ℚˣ)) := by
  intro hs
  obtain ⟨φ, hφ⟩ := hs (psi c2)
  have h1 := toDoubleDualIso_unit φ
  rw [hφ] at h1
  have h2 : v ((psi c2).iso (𝟙_ (Ln ℚ ℚˣ))).hom = 2 := rfl
  rw [h2] at h1
  norm_num at h1

end CategoryTheory.SphericalStructureSanity

namespace CategoryTheory.SphericalStructureSanity

open MonoidalCategory MonoidalCategory.DoubleDualIso TensorCat

/-- Naturality at work, on finite-dimensional rational vector spaces (objects with
non-invertible maps between them): every `ψ` is one nonzero scalar multiple of the evaluation
isomorphisms `V ≅ V**`, since naturality along the maps `ℚ → V` carries the scalar of the unit
object to every `V`. A family of isomorphisms rescaled by a scalar depending on `V` fails. -/
theorem fgModuleCat_iso_eq_smul (ψ : DoubleDualIso (FGModuleCat.{0} ℚ)) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ V : FGModuleCat.{0} ℚ,
      (ψ.iso V).hom = c • (fgModuleCatDoubleDualIso ℚ V).hom := by
  have h := fgModuleCat_natural_doubleDualIso_eq_smul ℚ ψ.iso ψ.naturality
  refine ⟨_, ?_, h⟩
  intro hc
  have h0 : (ψ.iso (𝟙_ (FGModuleCat.{0} ℚ))).hom = 0 := by
    rw [h, hc]
    exact zero_smul ℚ _
  have h1 := (ψ.iso (𝟙_ (FGModuleCat.{0} ℚ))).hom_inv_id
  rw [h0, Limits.zero_comp] at h1
  have h2 := congrArg (fun g : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ) =>
    g.hom.hom (1 : ℚ)) h1
  exact one_ne_zero (α := ℚ) h2.symm

/-- The traces of every `ψ` on finite-dimensional rational vector spaces are multiples of the
trace of linear algebra, by inverse scalars: `Tr₊(f) = c · tr f` and `Tr₋(f) = c⁻¹ · tr f`. -/
theorem fgModuleCat_tracePlus_traceMinus (ψ : DoubleDualIso (FGModuleCat.{0} ℚ)) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ (V : FGModuleCat.{0} ℚ) (f : V ⟶ V),
      ψ.tracePlus f = (c * LinearMap.trace ℚ V f.hom.hom) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ∧
      ψ.traceMinus f = (c⁻¹ * LinearMap.trace ℚ V f.hom.hom) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  obtain ⟨c, hc, h⟩ := fgModuleCat_iso_eq_smul ψ
  refine ⟨c, hc, fun V f => ⟨?_, ?_⟩⟩
  · rw [tracePlus, h, Linear.comp_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, fgModuleCat_loop_right, smul_smul]
  · have hinv : (ψ.iso V).inv = c⁻¹ • (fgModuleCatDoubleDualIso ℚ V).inv := by
      apply Iso.inv_ext
      rw [h, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        Iso.hom_inv_id]
    rw [traceMinus, hinv, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, fgModuleCat_loop_left, smul_smul]

/-- For every `ψ` on finite-dimensional rational vector spaces the dimension of the plane is
twice that of the line, `d₊(ℚ²) = 2 d₊(ℚ)`: the dimensions are additive because `ψ` is natural
(for isomorphisms rescaled by `1` on lines and by `2` on planes the left side is `4`). -/
theorem fgModuleCat_dimPlus_fin_two (ψ : DoubleDualIso (FGModuleCat.{0} ℚ)) :
    ψ.dimPlus (FGModuleCat.of ℚ (Fin 2 → ℚ)) =
      (2 : ℚ) • ψ.dimPlus (𝟙_ (FGModuleCat.{0} ℚ)) := by
  obtain ⟨c, hc, h⟩ := fgModuleCat_tracePlus_traceMinus ψ
  rw [dimPlus, dimPlus, (h _ _).1, (h _ _).1, smul_smul]
  congr 1
  have h1 : (𝟙 (FGModuleCat.of ℚ (Fin 2 → ℚ)) :
      FGModuleCat.of ℚ (Fin 2 → ℚ) ⟶ FGModuleCat.of ℚ (Fin 2 → ℚ)).hom.hom = LinearMap.id := rfl
  have h2 : (𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) :
      𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ)).hom.hom = LinearMap.id := rfl
  rw [h1, h2, LinearMap.trace_id, LinearMap.trace_id]
  have e1 : Module.finrank ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)) = 2 := Module.finrank_fin_fun ℚ
  have e2 : Module.finrank ℚ (𝟙_ (FGModuleCat.{0} ℚ)) = 1 := Module.finrank_self ℚ
  rw [e1, e2]
  push_cast
  ring

end CategoryTheory.SphericalStructureSanity
