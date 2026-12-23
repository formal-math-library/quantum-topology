/-
Tests for `CochainComplex.unsignedShift`.
-/
import Canon.Algebra.Homology.UnsignedShift
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Tests for the shift `Ω[s]`

* the object of `Ω[s]` in degree `r` is `Ω^{r+s}`, and the differential of `Ω[1]` out of degree
  `r` is the differential of `Ω` out of degree `r + 1`;
* `Ω[0] ≅ Ω` and `Ω[s][t] ≅ Ω[t + s]`, by identity maps;
* Mathlib's shift `Ω⟦s⟧` has the same objects and the differentials of `Ω[s]` times `(-1)^s`;
  the two complexes are isomorphic, by the maps `(-1)^{rs}`;
* the complex with `A` in degree `0` and zero elsewhere, shifted by `s`, has `A` in degree `-s`
  and zero elsewhere; for the abelian group `ℤ` and `s = 1` the shift is nonzero in degree `-1`
  and zero in degrees `0` and `1`;
* for the complex `ℤ ⟶ ℤ` (identity, degrees `0` and `1`), the differential of the shift by `1`
  out of degree `-1` is the differential of the complex out of degree `0`, and is not zero.
-/

namespace UnsignedShiftSanity

open CategoryTheory CochainComplex

variable {C : Type*} [Category C] [Preadditive C]

/-- The object of `Ω[s]` in degree `r` is `Ω^{r+s}`. -/
theorem unsignedShift_X (Ω : CochainComplex C ℤ) (s r : ℤ) :
    (Ω.unsignedShift s).X r = Ω.X (r + s) :=
  rfl

/-- The differential of `Ω[1]` out of degree `r` is the differential of `Ω` out of degree
`r + 1`. -/
theorem unsignedShift_one_d (Ω : CochainComplex C ℤ) (r : ℤ) :
    (Ω.unsignedShift 1).d r (r + 1) = Ω.d (r + 1) (r + 1 + 1) :=
  rfl

/-- Shifting by `0` does nothing: `Ω[0] ≅ Ω`, by the identity maps. -/
theorem exists_iso_unsignedShift_zero (Ω : CochainComplex C ℤ) :
    ∃ e : Ω.unsignedShift 0 ≅ Ω, ∀ r, e.hom.f r = (Ω.XIsoOfEq (add_zero r)).hom :=
  ⟨HomologicalComplex.Hom.isoOfComponents (fun r => Ω.XIsoOfEq (add_zero r)) (by
    intro i j _
    change (Ω.XIsoOfEq (add_zero i)).hom ≫ Ω.d i j =
      Ω.d (i + 0) (j + 0) ≫ (Ω.XIsoOfEq (add_zero j)).hom
    simp), fun _ => rfl⟩

/-- Shifts compose: `Ω[s][t] ≅ Ω[t + s]`, by the identity maps. -/
theorem exists_iso_unsignedShift_unsignedShift (Ω : CochainComplex C ℤ) (s t : ℤ) :
    ∃ e : (Ω.unsignedShift s).unsignedShift t ≅ Ω.unsignedShift (t + s),
      ∀ r, e.hom.f r = (Ω.XIsoOfEq (add_assoc r t s)).hom :=
  ⟨HomologicalComplex.Hom.isoOfComponents (fun r => Ω.XIsoOfEq (add_assoc r t s)) (by
    intro i j _
    change (Ω.XIsoOfEq (add_assoc i t s)).hom ≫ Ω.d (i + (t + s)) (j + (t + s)) =
      Ω.d (i + t + s) (j + t + s) ≫ (Ω.XIsoOfEq (add_assoc j t s)).hom
    simp), fun _ => rfl⟩

/-- Mathlib's shift has the same objects, and its differentials are those of `Ω[s]` times
`(-1)^s`. -/
theorem shift_d_eq (Ω : CochainComplex C ℤ) (s r r' : ℤ) :
    (Ω⟦s⟧).d r r' = s.negOnePow • (Ω.unsignedShift s).d r r' :=
  rfl

/-- For even `s` the differentials of `Ω[s]` are those of Mathlib's shift. -/
theorem shift_d_of_even (Ω : CochainComplex C ℤ) {s : ℤ} (hs : Even s) (r r' : ℤ) :
    (Ω⟦s⟧).d r r' = (Ω.unsignedShift s).d r r' := by
  rw [shift_d_eq, Int.negOnePow_even s hs, one_smul]

/-- For odd `s` the differentials of `Ω[s]` are the negatives of those of Mathlib's shift. -/
theorem shift_d_of_odd (Ω : CochainComplex C ℤ) {s : ℤ} (hs : Odd s) (r r' : ℤ) :
    (Ω⟦s⟧).d r r' = -(Ω.unsignedShift s).d r r' := by
  rw [shift_d_eq, Int.negOnePow_odd s hs, Units.neg_smul, one_smul]

/-- The complex `Ω[s]` is isomorphic to Mathlib's shift `Ω⟦s⟧`, by the maps `(-1)^{rs}`. -/
theorem exists_iso_shift (Ω : CochainComplex C ℤ) (s : ℤ) :
    ∃ e : Ω.unsignedShift s ≅ Ω⟦s⟧, ∀ r, e.hom.f r = (r * s).negOnePow • 𝟙 (Ω.X (r + s)) := by
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun r =>
    ⟨(r * s).negOnePow • 𝟙 (Ω.X (r + s)), (r * s).negOnePow • 𝟙 (Ω.X (r + s)), ?_, ?_⟩) ?_,
    fun _ => rfl⟩
  · change ((r * s).negOnePow • 𝟙 (Ω.X (r + s))) ≫ ((r * s).negOnePow • 𝟙 (Ω.X (r + s))) =
      𝟙 (Ω.X (r + s))
    rw [Linear.units_smul_comp, Linear.comp_units_smul, Category.comp_id, smul_smul,
      Int.units_mul_self, one_smul]
  · change ((r * s).negOnePow • 𝟙 (Ω.X (r + s))) ≫ ((r * s).negOnePow • 𝟙 (Ω.X (r + s))) =
      𝟙 (Ω.X (r + s))
    rw [Linear.units_smul_comp, Linear.comp_units_smul, Category.comp_id, smul_smul,
      Int.units_mul_self, one_smul]
  · intro i j hij
    have hj : i + 1 = j := hij
    subst hj
    change ((i * s).negOnePow • 𝟙 (Ω.X (i + s))) ≫ (s.negOnePow • Ω.d (i + s) (i + 1 + s)) =
      Ω.d (i + s) (i + 1 + s) ≫ (((i + 1) * s).negOnePow • 𝟙 (Ω.X (i + 1 + s)))
    rw [Linear.units_smul_comp, Linear.comp_units_smul, Linear.comp_units_smul, Category.id_comp,
      Category.comp_id, smul_smul, add_mul, one_mul, Int.negOnePow_add]

section Single

variable [Limits.HasZeroObject C]

/-- The complex with `A` in degree `0` and zero elsewhere, shifted by `s`, has `A` in degree
`-s`. -/
theorem nonempty_iso_single_unsignedShift_X (A : C) (s : ℤ) :
    Nonempty ((unsignedShift ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj A) s).X
      (-s) ≅ A) :=
  ⟨HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A (-s + s) (neg_add_cancel s)⟩

/-- The complex with `A` in degree `0` and zero elsewhere, shifted by `s`, is zero in every
degree other than `-s`. -/
theorem isZero_single_unsignedShift_X (A : C) (s r : ℤ) (hr : r ≠ -s) :
    Limits.IsZero
      ((unsignedShift ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj A) s).X r) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 A (r + s) (by omega)

end Single

/-! ### Examples over the integers -/

/-- The complex of abelian groups with `ℤ` in degree `0` and zero elsewhere. -/
noncomputable abbrev intAtZero : CochainComplex (ModuleCat ℤ) ℤ :=
  (HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)

/-- The shift by `1` of `ℤ` in degree `0` is not zero in degree `-1`. -/
theorem not_isZero_intAtZero_unsignedShift_one :
    ¬ Limits.IsZero ((intAtZero.unsignedShift 1).X (-1)) := by
  intro h
  have h0 : Limits.IsZero (ModuleCat.of ℤ ℤ) :=
    h.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm
  have := ModuleCat.subsingleton_of_isZero h0
  exact absurd (Subsingleton.elim (1 : ℤ) 0) one_ne_zero

/-- The shift by `1` of `ℤ` in degree `0` is zero in degree `0`. -/
theorem isZero_intAtZero_unsignedShift_one_zero :
    Limits.IsZero ((intAtZero.unsignedShift 1).X 0) := by
  change Limits.IsZero (((HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.up ℤ) 0).obj
    (ModuleCat.of ℤ ℤ)).X (0 + 1))
  exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ) (0 + 1)
    (by decide)

/-- The shift by `1` of `ℤ` in degree `0` is zero in degree `1`: the complex moves towards lower
degrees. -/
theorem isZero_intAtZero_unsignedShift_one_one :
    Limits.IsZero ((intAtZero.unsignedShift 1).X 1) := by
  change Limits.IsZero (((HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.up ℤ) 0).obj
    (ModuleCat.of ℤ ℤ)).X (1 + 1))
  exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ) (1 + 1)
    (by decide)

/-- Degree `1` follows degree `0`. -/
theorem rel_zero_one : (ComplexShape.up ℤ).Rel 0 1 := by
  simp

/-- The complex of abelian groups `ℤ ⟶ ℤ`, the identity map from degree `0` to degree `1`. -/
noncomputable abbrev intIdentity : CochainComplex (ModuleCat ℤ) ℤ :=
  HomologicalComplex.double (𝟙 (ModuleCat.of ℤ ℤ)) rel_zero_one

/-- The differential of `intIdentity` from degree `0` to degree `1` is not zero. -/
theorem intIdentity_d_ne_zero : intIdentity.d 0 1 ≠ 0 := by
  intro h
  have h1 : intIdentity.d 0 1 = _ :=
    HomologicalComplex.double_d (𝟙 (ModuleCat.of ℤ ℤ)) rel_zero_one (by decide)
  have h2 : 𝟙 (ModuleCat.of ℤ ℤ) =
      (HomologicalComplex.doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) rel_zero_one).inv ≫
        intIdentity.d 0 1 ≫
          (HomologicalComplex.doubleXIso₁ (𝟙 (ModuleCat.of ℤ ℤ)) rel_zero_one (by decide)).hom := by
    rw [h1]
    simp
  rw [h, Limits.zero_comp, Limits.comp_zero] at h2
  have h4 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom (1 : ℤ)) h2
  exact absurd h4 one_ne_zero

/-- The differential of the shift by `1` of `intIdentity` out of degree `-1` is the differential
of `intIdentity` out of degree `0`. -/
theorem intIdentity_unsignedShift_one_d :
    (intIdentity.unsignedShift 1).d (-1) 0 = intIdentity.d 0 1 :=
  rfl

/-- The differential of the shift by `1` of `intIdentity` out of degree `-1` is not zero, and the
differential out of degree `0` is zero. -/
theorem intIdentity_unsignedShift_one_d_ne_zero :
    (intIdentity.unsignedShift 1).d (-1) 0 ≠ 0 ∧ (intIdentity.unsignedShift 1).d 0 1 = 0 :=
  ⟨intIdentity_d_ne_zero, HomologicalComplex.double_d_eq_zero₀ (𝟙 (ModuleCat.of ℤ ℤ))
    rel_zero_one (0 + 1) (1 + 1) (by decide)⟩

end UnsignedShiftSanity
