import Canon.AlgebraicTopology.Spectrum.SModule.RingSpectrum
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Canon.AlgebraicTopology.Spectrum.SModule.Localization
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.ZMod.Basic

universe v u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.RingSpectrum.Sanity

/-- Commutative, not associative: `1·1 = 1`, `2·2 = 2`, `1·2 = 2·1 = 0`. -/
def cnaMul : Fin 3 × Fin 3 → Fin 3
  | (0, y) => y
  | (x, 0) => x
  | (1, 1) => 1
  | (2, 2) => 2
  | _ => 0

/-- Associative, not commutative: a left-zero semigroup on `{1, 2}` with the unit `0` adjoined. -/
def lzMul : Fin 3 × Fin 3 → Fin 3
  | (0, y) => y
  | (x, _) => x

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- `R` itself, with `η = 1_R` and `φ = λ_R : R ∧_R R → R`, is an `R`-ring spectrum. -/
theorem exists_unit_ringSpectrum :
    ∃ (A : RingSpectrum C) (e : A.carrier ≅ 𝟙_ C),
      A.unit ≫ e.hom = 𝟙 _ ∧ A.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ (λ_ (𝟙_ C)).hom :=
  ⟨⟨𝟙_ C, 𝟙 _, (λ_ _).hom, by simp, by simp [unitors_equal]⟩, Iso.refl _, by simp, by simp⟩

/-- An `R`-ring spectrum is associative exactly when its unit and product are those of a monoid
object (Mathlib's `MonObj`) on the same `R`-module. -/
theorem isAssociative_iff_monObj (A : RingSpectrum C) :
    A.IsAssociative ↔ ∃ M : MonObj A.carrier, M.one = A.unit ∧ M.mul = A.mul := by
  constructor
  · intro h
    exact ⟨{ one := A.unit
             mul := A.mul
             one_mul := A.unit_mul
             mul_one := A.mul_unit
             mul_assoc := h }, rfl, rfl⟩
  · rintro ⟨M, -, h⟩
    unfold IsAssociative
    rw [← h]
    exact @MonObj.mul_assoc C _ _ A.carrier M

/-- `R` with `η = 1_R` and `φ = λ_R` is a commutative `R`-ring spectrum. -/
theorem exists_unit_commutative [BraidedCategory C] :
    ∃ (A : RingSpectrum C) (e : A.carrier ≅ 𝟙_ C), A.IsCommutative ∧ A.unit ≫ e.hom = 𝟙 _ :=
  ⟨⟨𝟙_ C, 𝟙 _, (λ_ _).hom, by simp, by simp [unitors_equal]⟩, Iso.refl _,
    ⟨by unfold IsAssociative; monoidal_coherence,
      (braiding_leftUnitor _).trans unitors_equal.symm⟩, by simp⟩

/-- Every `R`-ring spectrum `A` is a module over itself, with action its product. -/
theorem exists_self_mod (A : RingSpectrum C) :
    ∃ (M : A.Mod) (e : M.carrier ≅ A.carrier), M.act ≫ e.hom = A.carrier ◁ e.hom ≫ A.mul :=
  ⟨⟨A.carrier, A.mul, A.unit_mul, fun h => h⟩, Iso.refl _, by simp⟩

/-- Degenerate case: a terminal object `T` (in `𝒟_R`, the zero object) is an `R`-ring spectrum. -/
theorem exists_terminal_ringSpectrum (T : C) (hT : IsTerminal T) :
    ∃ A : RingSpectrum C, A.carrier = T :=
  ⟨⟨T, hT.from _, hT.from _, hT.hom_ext _ _, hT.hom_ext _ _⟩, rfl⟩

/-- Degenerate case: the terminal (zero) `R`-ring spectrum is associative. -/
theorem exists_terminal_isAssociative (T : C) (hT : IsTerminal T) :
    ∃ A : RingSpectrum C, A.carrier = T ∧ A.IsAssociative :=
  ⟨⟨T, hT.from _, hT.from _, hT.hom_ext _ _, hT.hom_ext _ _⟩, rfl, hT.hom_ext _ _⟩

/-- Degenerate case: over any `R`-ring spectrum `A`, a terminal object `T` (the zero module) is an
`A`-module. -/
theorem exists_terminal_mod (A : RingSpectrum C) (T : C) (hT : IsTerminal T) :
    ∃ M : A.Mod, M.carrier = T :=
  ⟨⟨T, hT.from _, hT.hom_ext _ _, fun _ => hT.hom_ext _ _⟩, rfl⟩

end General

/-- In `Type`, the unit of an `R`-ring spectrum is a two-sided identity for its product. -/
theorem types_unit_mul_mul_unit (A : RingSpectrum (Type u)) (x : A.carrier) :
    A.mul (A.unit PUnit.unit, x) = x ∧ A.mul (x, A.unit PUnit.unit) = x :=
  ⟨types_congr_hom A.unit_mul (PUnit.unit, x), types_congr_hom A.mul_unit (x, PUnit.unit)⟩

/-- In `Type`, associativity is `(xy)z = x(yz)` for all elements. -/
theorem types_isAssociative_iff (A : RingSpectrum (Type u)) :
    A.IsAssociative ↔ ∀ x y z : A.carrier, A.mul (A.mul (x, y), z) = A.mul (x, A.mul (y, z)) := by
  constructor
  · intro h x y z
    exact types_congr_hom h ((x, y), z)
  · intro h
    exact ConcreteCategory.hom_ext _ _ fun p => h p.1.1 p.1.2 p.2

/-- There is a non-associative `R`-ring spectrum: `Fin 3` with `cnaMul`. -/
theorem exists_not_isAssociative : ∃ A : RingSpectrum Type, ¬ A.IsAssociative := by
  refine ⟨⟨Fin 3, TypeCat.ofHom fun _ => 0, TypeCat.ofHom cnaMul,
    ConcreteCategory.hom_ext _ _ fun p => ?_, ConcreteCategory.hom_ext _ _ fun p => ?_⟩, ?_⟩
  · obtain ⟨u, x⟩ := p
    change cnaMul (0, x) = x
    revert x; decide
  · obtain ⟨x, u⟩ := p
    change cnaMul (x, 0) = x
    revert x; decide
  · intro h
    have := (types_isAssociative_iff _).1 h 1 2 2
    exact absurd this (by decide)

/-- A product can be homotopy commutative without the `R`-ring spectrum being commutative:
`Fin 3` with `cnaMul` satisfies `φ ∘ τ = φ` but is not associative. -/
theorem exists_braid_comm_not_isCommutative :
    ∃ A : RingSpectrum Type, (β_ A.carrier A.carrier).hom ≫ A.mul = A.mul ∧ ¬ A.IsCommutative := by
  refine ⟨⟨Fin 3, TypeCat.ofHom fun _ => 0, TypeCat.ofHom cnaMul,
    ConcreteCategory.hom_ext _ _ fun p => ?_, ConcreteCategory.hom_ext _ _ fun p => ?_⟩,
    ConcreteCategory.hom_ext _ _ fun p => ?_, ?_⟩
  · obtain ⟨u, x⟩ := p
    change cnaMul (0, x) = x
    revert x; decide
  · obtain ⟨x, u⟩ := p
    change cnaMul (x, 0) = x
    revert x; decide
  · obtain ⟨x, y⟩ := p
    change cnaMul (y, x) = cnaMul (x, y)
    revert x y; decide
  · intro h
    have := (types_isAssociative_iff _).1 h.1 1 2 2
    exact absurd this (by decide)

/-- An associative `R`-ring spectrum need not be commutative: `Fin 3` with `lzMul`. -/
theorem exists_isAssociative_not_isCommutative :
    ∃ A : RingSpectrum Type, A.IsAssociative ∧ ¬ A.IsCommutative := by
  refine ⟨⟨Fin 3, TypeCat.ofHom fun _ => 0, TypeCat.ofHom lzMul,
    ConcreteCategory.hom_ext _ _ fun p => ?_, ConcreteCategory.hom_ext _ _ fun p => ?_⟩, ?_, ?_⟩
  · obtain ⟨u, x⟩ := p
    change lzMul (0, x) = x
    revert x; decide
  · obtain ⟨x, u⟩ := p
    change lzMul (x, 0) = x
    revert x; decide
  · refine (types_isAssociative_iff _).2 fun x y z => ?_
    change lzMul (lzMul (x, y), z) = lzMul (x, lzMul (y, z))
    revert x y z; decide
  · intro h
    have := types_congr_hom h.2 ((1, 2) : Fin 3 × Fin 3)
    exact absurd this (by decide)

/-- In `Type`, the unit of an associative `A` acts trivially and the action is associative. -/
theorem types_mod_act (A : RingSpectrum (Type u)) (M : A.Mod) (m : M.carrier) :
    M.act (A.unit PUnit.unit, m) = m ∧
      (A.IsAssociative → ∀ a b : A.carrier, M.act (A.mul (a, b), m) = M.act (a, M.act (b, m))) :=
  ⟨types_congr_hom M.unit_act (PUnit.unit, m),
    fun h a b => types_congr_hom (M.mul_act h) ((a, b), m)⟩

/-- Over a non-associative `A` the action need not be associative: `Fin 3` with `cnaMul` acting
on itself. -/
theorem exists_mod_not_assoc :
    ∃ (A : RingSpectrum Type) (M : A.Mod) (a b : A.carrier) (m : M.carrier),
      M.act (A.mul (a, b), m) ≠ M.act (a, M.act (b, m)) := by
  refine ⟨⟨Fin 3, TypeCat.ofHom fun _ => 0, TypeCat.ofHom cnaMul,
    ConcreteCategory.hom_ext _ _ fun p => ?_, ConcreteCategory.hom_ext _ _ fun p => ?_⟩,
    ⟨Fin 3, TypeCat.ofHom cnaMul, ConcreteCategory.hom_ext _ _ fun p => ?_, fun h => h⟩,
    (1 : Fin 3), (2 : Fin 3), (2 : Fin 3), ?_⟩
  · obtain ⟨u, x⟩ := p
    change cnaMul (0, x) = x
    revert x; decide
  · obtain ⟨x, u⟩ := p
    change cnaMul (x, 0) = x
    revert x; decide
  · obtain ⟨u, x⟩ := p
    change cnaMul (0, x) = x
    revert x; decide
  · change cnaMul (cnaMul (1, 2), 2) ≠ cnaMul (1, cnaMul (2, 2))
    decide

noncomputable section

/-- The unit `ℤ → ℤ/2`. -/
def zmodTwoUnitPrep : 𝟙_ (ModuleCat ℤ) ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom (Algebra.linearMap ℤ (ZMod 2))

/-- The product `ℤ/2 ⊗[ℤ] ℤ/2 → ℤ/2`. -/
def zmodTwoMulPrep :
    ModuleCat.of ℤ (ZMod 2) ⊗ ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom (LinearMap.mul' ℤ (ZMod 2))

theorem zmodTwoUnitPrep_apply (n : ℤ) : zmodTwoUnitPrep.hom n = (n : ZMod 2) := by
  change algebraMap ℤ (ZMod 2) n = _
  exact map_intCast _ n

theorem zmodTwoMulPrep_tmul (a b : ZMod 2) : zmodTwoMulPrep.hom (a ⊗ₜ[ℤ] b) = a * b :=
  LinearMap.mul'_apply

/-- The action `ℤ/2 ⊗[ℤ] (ℤ/2)² → (ℤ/2)²`, `a ⊗ v ↦ a • v`. -/
def freeTwoActPrep :
    ModuleCat.of ℤ (ZMod 2) ⊗ ModuleCat.of ℤ (Fin 2 → ZMod 2) ⟶
      ModuleCat.of ℤ (Fin 2 → ZMod 2) :=
  ModuleCat.ofHom <| TensorProduct.lift
    ((LinearMap.lsmul (ZMod 2) (Fin 2 → ZMod 2)).restrictScalars₁₂ ℤ ℤ)

theorem freeTwoActPrep_tmul (a : ZMod 2) (v : Fin 2 → ZMod 2) :
    freeTwoActPrep.hom (a ⊗ₜ[ℤ] v) = a • v :=
  TensorProduct.lift.tmul _ _

/-- The `ℤ`-ring spectrum `ℤ/2` in `ModuleCat ℤ` (the heart of `𝒟_ℤ`): unit `ℤ → ℤ/2`, product
the multiplication of `ℤ/2`. Stand-in for `H𝔽₂` as an `Hℤ`-ring spectrum (EKMM Def. V.2.1).
Catalogue: ht-def-r-ring-spectrum-monoid-object-in-the-derived-category-of-r-m. -/
def zmodTwo_prepWitness : RingSpectrum (ModuleCat ℤ) where
  carrier := ModuleCat.of ℤ (ZMod 2)
  unit := zmodTwoUnitPrep
  mul := zmodTwoMulPrep
  unit_mul := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro (n : ℤ) (a : ZMod 2)
    change zmodTwoMulPrep.hom (zmodTwoUnitPrep.hom n ⊗ₜ[ℤ] a) = n • a
    rw [zmodTwoMulPrep_tmul, zmodTwoUnitPrep_apply, zsmul_eq_mul]
  mul_unit := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro (a : ZMod 2) (n : ℤ)
    change zmodTwoMulPrep.hom (a ⊗ₜ[ℤ] zmodTwoUnitPrep.hom n) = n • a
    rw [zmodTwoMulPrep_tmul, zmodTwoUnitPrep_apply, zsmul_eq_mul, mul_comm]

/-- `zmodTwo_prepWitness` is not the zero object: its unit sends `1` to `1 ≠ 0`. -/
theorem zmodTwo_prepWitness_unit_ne_zero :
    (zmodTwo_prepWitness.unit.hom (1 : ℤ) : ZMod 2) ≠ 0 := by
  change zmodTwoUnitPrep.hom 1 ≠ 0
  rw [zmodTwoUnitPrep_apply]
  exact one_ne_zero

/-- `zmodTwo_prepWitness` is an associative `ℤ`-ring spectrum. -/
theorem zmodTwo_prepWitness_isAssociative : zmodTwo_prepWitness.IsAssociative := by
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro (a : ZMod 2) (b : ZMod 2) (c : ZMod 2)
  change zmodTwoMulPrep.hom (zmodTwoMulPrep.hom (a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] c) =
    zmodTwoMulPrep.hom (a ⊗ₜ[ℤ] zmodTwoMulPrep.hom (b ⊗ₜ[ℤ] c))
  rw [zmodTwoMulPrep_tmul, zmodTwoMulPrep_tmul, zmodTwoMulPrep_tmul, zmodTwoMulPrep_tmul,
    mul_assoc]

/-- The free module `(ℤ/2)²` of rank two over the `ℤ`-ring spectrum `zmodTwo_prepWitness`,
acting by scalar multiplication (EKMM §V.2, p. 95).
Catalogue: ht-def-module-spectrum-over-a-ring-spectrum-homotopical-derived-cat. -/
def zmodTwoFreeTwo_prepWitness : zmodTwo_prepWitness.Mod where
  carrier := ModuleCat.of ℤ (Fin 2 → ZMod 2)
  act := freeTwoActPrep
  unit_act := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro (n : ℤ) (v : Fin 2 → ZMod 2)
    change freeTwoActPrep.hom (zmodTwoUnitPrep.hom n ⊗ₜ[ℤ] v) = n • v
    rw [freeTwoActPrep_tmul, zmodTwoUnitPrep_apply, Int.cast_smul_eq_zsmul]
  mul_act _ := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃'
    intro (a : ZMod 2) (b : ZMod 2) (v : Fin 2 → ZMod 2)
    change freeTwoActPrep.hom (zmodTwoMulPrep.hom (a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] v) =
      freeTwoActPrep.hom (a ⊗ₜ[ℤ] freeTwoActPrep.hom (b ⊗ₜ[ℤ] v))
    rw [zmodTwoMulPrep_tmul, freeTwoActPrep_tmul, freeTwoActPrep_tmul, freeTwoActPrep_tmul,
      mul_smul]

/-- The action of `zmodTwoFreeTwo_prepWitness` is not the zero map: `1 • (1, 1) = (1, 1) ≠ 0`. -/
theorem zmodTwoFreeTwo_prepWitness_act_ne_zero :
    zmodTwoFreeTwo_prepWitness.act.hom
      ((1 : ZMod 2) ⊗ₜ[ℤ] (fun _ => 1 : Fin 2 → ZMod 2)) ≠ 0 := by
  change freeTwoActPrep.hom ((1 : ZMod 2) ⊗ₜ[ℤ] (fun _ => 1 : Fin 2 → ZMod 2)) ≠ 0
  rw [freeTwoActPrep_tmul, one_smul]
  intro h
  exact one_ne_zero (congrFun h 0)

end

section Agreement

open Pretriangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- Agreement (Bruner–Rognes Def. 10.1, EKMM p. 3): `M/x` is the homotopy cofibre of
multiplication by `x ∈ π_n(R)`, `x ∧ 1 : Σⁿ M = S^n_R ∧_R M → R ∧_R M ≅ M`. It is the cofibre of
that map, which sits in a distinguished triangle `Σⁿ M → M → M/x → Σⁿ⁺¹ M`, and any third vertex
of a distinguished triangle on that map is isomorphic to it.
Catalogue: ht-def-quotient-m-x-of-a-module-spectrum-by-a-homotopy-element-cofi. -/
theorem cofiber_agreement {n : ℤ} (x : unitSphere C n ⟶ 𝟙_ C) (M : C) :
    quotientBy x M = Pretriangulated.cofiber (x ▷ M ≫ (λ_ M).hom) ∧
      (∃ δ : Pretriangulated.cofiber (x ▷ M ≫ (λ_ M).hom) ⟶ (unitSphere C n ⊗ M)⟦(1 : ℤ)⟧,
        Triangle.mk (x ▷ M ≫ (λ_ M).hom) (cofiberπ (x ▷ M ≫ (λ_ M).hom)) δ ∈ distTriang C) ∧
      ∀ (Z : C) (g : M ⟶ Z) (h : Z ⟶ (unitSphere C n ⊗ M)⟦(1 : ℤ)⟧),
        Triangle.mk (x ▷ M ≫ (λ_ M).hom) g h ∈ distTriang C → Nonempty (Z ≅ quotientBy x M) := by
  have hT :=
    (distinguished_cocone_triangle (x ▷ M ≫ (λ_ M).hom)).choose_spec.choose_spec.choose_spec
  refine ⟨rfl, ⟨_, hT⟩, fun Z g h hZ => ?_⟩
  exact ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ hZ hT (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm))⟩

/-- Agreement (Bruner–Rognes Def. 10.1, EKMM p. 3 and Def. V.1.12): for the constant sequence
`X = (x, x, …)`, `x ∈ π_n(R)`, `M[x⁻¹] = homotopyLocalization X M` is the telescope (homotopy
colimit) of `M ≅ S⁰_R ∧_R M → S^{-q₁}_R ∧_R M → ⋯`, glued along multiplication by the `yᵢ` of
EKMM's cofinal sequence: `y₀ = x`, so the first map is `x : M → Σ^{-n} M`, and every `yᵢ` lies
in the ideal `(x)` (it is a power of `x`); `λ : M → M[x⁻¹]` is the inclusion of stage `0`.
Catalogue: ht-def-localization-m-x-1-of-a-module-spectrum-at-an-element-of-r. -/
theorem homotopyLocalization_agreement [HasCoproductsOfShape ℕ C] {n : ℤ}
    (x : unitSphere C n ⟶ 𝟙_ C) (X : ℕ → Σ n, unitSphere C n ⟶ 𝟙_ C)
    (hX : ∀ i, X i = ⟨n, x⟩) (M : C) :
    homotopyLocalization X M =
        telescope (fun i => sphereSuspension (localizationDegree (localizationSeq X) i) M)
          (fun i => localizationStageMap (localizationSeq X) i ▷ M) ∧
      homotopyLocalizationMap X M = (λ_ M).inv ≫ (shiftFunctorZero C ℤ).inv.app (𝟙_ C) ▷ M ≫
          telescopeι (fun i => sphereSuspension (localizationDegree (localizationSeq X) i) M)
            (fun i => localizationStageMap (localizationSeq X) i ▷ M) 0 ∧
      localizationSeq X 0 = ⟨n, x⟩ ∧ localizationDegree (localizationSeq X) 1 = -n ∧
      ∀ i, HomotopyIdealSpan [⟨n, x⟩] (localizationSeq X i).1 (localizationSeq X i).2 := by
  refine ⟨rfl, rfl, hX 0, ?_, fun i => ?_⟩
  · show 0 - (X 0).1 = -n
    rw [hX 0, zero_sub]
  · induction i with
    | zero => exact .of (X 0) (List.mem_singleton.2 (hX 0))
    | succ i ih => exact HomotopyIdealSpan.mul (homotopyPrefixProd X (i + 2)).2 ih

end Agreement

end CategoryTheory.RingSpectrum.Sanity
