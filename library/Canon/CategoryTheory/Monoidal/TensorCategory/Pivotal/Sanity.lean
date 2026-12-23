import Canon.CategoryTheory.Monoidal.TensorCategory.Pivotal
import Canon.CategoryTheory.Monoidal.Fusion.SixJSymbol
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Canon.Models.QuantumSl2.Bridge
import Canon.RingTheory.HopfAlgebra.Representation.Monoidal

noncomputable section

namespace CategoryTheory.TensorCategoryPivotalSanity

open MonoidalCategory

section Rigid

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- For `X_i = X_{i*} = 𝟙`, the coevaluation element `β` followed by the unitor is the inclusion
of the summand `X_j` of `𝟙`.
Catalogue: qt-not-evaluation-coevaluation-elements-ij-ij. -/
theorem coevElement_unit_comp {B : C} (e : Retract B (𝟙_ C)) :
    coevElement (A := 𝟙_ C) (D := 𝟙_ C) e ≫ (ρ_ (𝟙_ C)).hom = e.i := by
  change (e.i ≫ (ρ_ _).inv) ≫ (ρ_ _).hom = e.i
  simp

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]

/-- For the unit object (`X_i = X_{i*} = X_j = 𝟙`, `End(𝟙) = k`), `α(β) = 1`: the rigidity
normalisation `ev ∘ coev = id_𝟙`.
Catalogue: qt-not-evaluation-coevaluation-elements-ij-ij. -/
theorem evElement_coevElement_unit (h : IsScalarSimple k (𝟙_ C)) :
    evElement k (A := 𝟙_ C) (D := 𝟙_ C) (Retract.refl (𝟙_ C)) h
      (coevElement (Retract.refl (𝟙_ C))) = 1 := by
  have h1 : coevElement (A := 𝟙_ C) (D := 𝟙_ C) (Retract.refl (𝟙_ C)) ≫
      ε_ (𝟙_ C) (𝟙_ C) ≫ (Retract.refl (𝟙_ C)).r = 𝟙 (𝟙_ C) := by
    change (𝟙 (𝟙_ C) ≫ (ρ_ (𝟙_ C)).inv) ≫ (ρ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C)
    simp
  have h' : Function.Bijective (LinearMap.toSpanSingleton k (𝟙_ C ⟶ 𝟙_ C) (𝟙 (𝟙_ C))) := h
  have key : evElement k (A := 𝟙_ C) (D := 𝟙_ C) (Retract.refl (𝟙_ C)) h
      (coevElement (Retract.refl (𝟙_ C))) = (LinearEquiv.ofBijective _ h').symm
        (coevElement (A := 𝟙_ C) (D := 𝟙_ C) (Retract.refl (𝟙_ C)) ≫
          ε_ (𝟙_ C) (𝟙_ C) ≫ (Retract.refl (𝟙_ C)).r) := rfl
  rw [key, h1, LinearEquiv.symm_apply_eq]
  simp

end Rigid

end CategoryTheory.TensorCategoryPivotalSanity

namespace CategoryTheory.TensorCategoryPivotalSanity

open MonoidalCategory PivotalCategory

section Agreement

variable {C : Type*} [Category C] [MonoidalCategory C] [LeftRigidCategory C]

/-- Agreement (EGNO, Definitions 4.7.7–4.7.8): a pivotal structure on the rigid monoidal category
`C` is exactly a family of isomorphisms `a_X : X ≅ X**` (the double dual `ᘁᘁX`) natural in `X`
and monoidal, `a_{X ⊗ Y} = a_X ⊗ a_Y` read through `(X ⊗ Y)** ≅ X** ⊗ Y**`.
Catalogue: qt-def-pivotal-structure. -/
theorem nonempty_pivotalCategory_iff_agreement :
    Nonempty (PivotalCategory C) ↔ ∃ a : ∀ X : C, X ≅ ᘁ(ᘁX),
      (∀ {X Y : C} (f : X ⟶ Y),
        f ≫ (a Y).hom = (a X).hom ≫ leftAdjointMate (leftAdjointMate f)) ∧
      ∀ X Y : C, (a (X ⊗ Y)).hom = ((a X).hom ⊗ₘ (a Y).hom) ≫
        (leftDualTensorIso (ᘁY) (ᘁX)).inv ≫ leftAdjointMate (leftDualTensorIso X Y).hom :=
  ⟨fun ⟨P⟩ => ⟨P.pivot, P.pivot_naturality, P.pivot_tensor⟩,
    fun ⟨a, h₁, h₂⟩ => ⟨⟨a, h₁, h₂⟩⟩⟩

/-- Agreement (EGNO, Definition 4.7.14), one direction: a spherical category in the sense of
`IsSpherical` (Barrett–Westbury, `tr_L = tr_R` on every endomorphism) satisfies EGNO's dimension
condition `dim(V) = dim(V*)`, in the library's reading `dim_L(V) = dim_R(V)` for every `V`. The
converse holds in the semisimple case (DSPS, Proposition 3.5.4), not proved here.
Catalogue: qt-def-spherical-category. -/
theorem isSpherical_agreement [PivotalCategory C] [PivotalCategory.IsSpherical C] (V : C) :
    leftDim V = rightDim V :=
  PivotalCategory.IsSpherical.leftTrace_eq_rightTrace _

variable [Preadditive C] (k : Type*) [Field k] [Linear k C] [PivotalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsNondegenerateSpherical C k]

/-- Agreement (EGNO §4.9, (4.12)–(4.13)): read through the trace pairings
(`homDualEquiv`, `unitScalar : End(𝟙) ≅ k`), the 6j-symbol `sixjPlus` sends `β ⊗ δ` (a vector of
the decomposition of `d ⊗ (c ⊗ a)`) to the functional whose value on `α ⊗ γ` (a vector of the
decomposition of `(d ⊗ c) ⊗ a`) is the trace of `β ≫ (d ◁ δ) ≫ α⁻¹_{d,c,a} ≫ (α ▷ a) ≫ γ`: the
matrix coefficient of the associativity constraint between the two fusion-space bases.
Catalogue: qt-def-6j-symbols. -/
theorem sixjPlus_agreement (a b c d e f : C) (β : f ⟶ d ⊗ b) (δ : b ⟶ c ⊗ a)
    (α : d ⊗ c ⟶ e) (γ : e ⊗ a ⟶ f) :
    TensorProduct.dualDistrib k (d ⊗ c ⟶ e) (e ⊗ a ⟶ f)
        (TensorProduct.map (homDualEquiv k (d ⊗ c) e).toLinearMap
          (homDualEquiv k (e ⊗ a) f).toLinearMap (sixjPlus k a b c d e f (β ⊗ₜ δ)))
        (α ⊗ₜ γ) =
      unitScalar C k (leftTrace (β ≫ d ◁ δ ≫ (α_ d c a).inv ≫ α ▷ a ≫ γ)) := by
  have := IsAdditiveSpherical.finiteDimensional_hom (C := C) (k := k) (d ⊗ c) e
  have := IsAdditiveSpherical.finiteDimensional_hom (C := C) (k := k) (e ⊗ a) f
  have key : ∀ z, TensorProduct.dualDistrib k (d ⊗ c ⟶ e) (e ⊗ a ⟶ f) z =
      TensorProduct.dualDistribEquiv k (d ⊗ c ⟶ e) (e ⊗ a ⟶ f) z := fun _ => rfl
  simp only [sixjPlus, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_map,
    LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
    TensorProduct.map_id, LinearMap.id_apply, key, LinearEquiv.apply_symm_apply,
    TensorProduct.lift.tmul, LinearMap.mk₂_apply]

end Agreement

section QuantumSixj

open Kauffman

/-- Agreement (EGNO, Exercise 4.9.6): at generic `q` (`q = 4`, not a root of unity,
`Δ₁ = -(q + q⁻¹) = -17/4`) the q-Racah coefficients `{1 1 i; 1 1 j}`, `i, j ∈ {0, 2}`, of four
spin-½ labels are the block `Φ^1_{111}` of the associativity constraint of `Rep U_q(sl₂)` in the
Temperley–Lieb bases: the matrix `[[1/Δ₁, 1], [1 - 1/Δ₁², -1/Δ₁]]`, an involution.
Catalogue: qt-def-quantum-6j-symbols. -/
theorem quantumSixj_agreement :
    quantumSixj (Units.mk0 (4 : ℚ) four_ne_zero) 1 1 0 1 1 0 = -4 / 17 ∧
    quantumSixj (Units.mk0 (4 : ℚ) four_ne_zero) 1 1 2 1 1 0 = 1 ∧
    quantumSixj (Units.mk0 (4 : ℚ) four_ne_zero) 1 1 0 1 1 2 = 273 / 289 ∧
    quantumSixj (Units.mk0 (4 : ℚ) four_ne_zero) 1 1 2 1 1 2 = 4 / 17 := by
  norm_num [quantumSixj, Admissible, tet, theta, Kauffman.qFactorial, Kauffman.qInt,
    balancedFactorial, balancedInt, Int.sign_eq_one_of_pos, Finset.sum_range_succ,
    Finset.prod_range_succ, Nat.even_iff]

end QuantumSixj

open scoped UqSl2 in
/-- The finite-dimensional modules over the library's `U_q(sl₂)` (`QuantumGroup.Uqsl2 q`), with
the scoped Hopf structure of `UqSl2` (coproduct `Δ E = E ⊗ K + 1 ⊗ E`), form a `k`-linear
monoidal category, for every field `k` and every invertible `q`, generic `q` included. This is
the category in which EGNO's blocks of the associativity constraint of `Rep U_q(sl₂)` live.
Catalogue: qt-def-quantum-6j-symbols. -/
theorem monoidalLinear_fdRep_uqsl2 (k : Type*) [Field k] (q : kˣ) :
    MonoidalLinear k (HopfAlgebra.FDRep k (QuantumGroup.Uqsl2 q)) :=
  inferInstance

end CategoryTheory.TensorCategoryPivotalSanity
