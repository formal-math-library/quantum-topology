import Canon.Algebra.Homology.HomotopyCategory.Additive
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.Single

universe v u

open CategoryTheory Limits

namespace ShiftAgreement

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Shifting a complex concentrated in a single degree: if `Ω^r = 0` for every `r ≠ n`, then
`Ω[s]^r = 0` for every `r ≠ n - s`, under both of Mathlib's names for the shift.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, Geom. Topol. 9 (2005), Lemma
4.4.
Catalogue: qt-not-shift-translation-of-a-chain-complex. -/
theorem isZero_shift_X_of_concentrated (K : CochainComplex C ℤ) (n s : ℤ)
    (hK : ∀ r, r ≠ n → IsZero (K.X r)) (r : ℤ) (hr : r ≠ n - s) :
    IsZero (((CochainComplex.shiftFunctor C s).obj K).X r) ∧
      IsZero (((shiftFunctor (CochainComplex C ℤ) s).obj K).X r) :=
  ⟨hK (r + s) (by omega), hK (r + s) (by omega)⟩

/-- The object `A` placed in degree `0`, shifted by `s`, is `A` placed in degree `-s`: its term
in degree `-s` is isomorphic to `A`, and every other term is zero.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, Geom. Topol. 9 (2005), Lemma
4.4.
Catalogue: qt-not-shift-translation-of-a-chain-complex. -/
theorem shift_single_zero [HasZeroObject C] (A : C) (s : ℤ) :
    Nonempty (((CochainComplex.shiftFunctor C s).obj
        ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj A)).X (-s) ≅ A) ∧
      Nonempty (((shiftFunctor (CochainComplex C ℤ) s).obj
        ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj A)).X (-s) ≅ A) ∧
      ∀ r, r ≠ -s → IsZero (((shiftFunctor (CochainComplex C ℤ) s).obj
        ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj A)).X r) :=
  ⟨⟨HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A (-s + s) (by omega)⟩,
    ⟨HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A (-s + s) (by omega)⟩,
    fun r hr => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 A (r + s)
      (by omega)⟩

/-- Mathlib's sign on the shifted differential, for even `s`: none, `d_{Ω[s]} = d_Ω` moved by
`s` degrees, under both names.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, Geom. Topol. 9 (2005), Lemma
4.4.
Catalogue: qt-not-shift-translation-of-a-chain-complex. -/
theorem shift_d_of_even (K : CochainComplex C ℤ) (s : ℤ) (hs : Even s) (i j : ℤ) :
    ((CochainComplex.shiftFunctor C s).obj K).d i j = K.d (i + s) (j + s) ∧
      ((shiftFunctor (CochainComplex C ℤ) s).obj K).d i j = K.d (i + s) (j + s) := by
  rw [CochainComplex.shiftFunctor_obj_d', CochainComplex.shiftFunctor_obj_d,
    Int.negOnePow_even s hs, one_smul]
  exact ⟨rfl, rfl⟩

/-- Mathlib's sign on the shifted differential, for odd `s`: `d_{Ω[s]} = -d_Ω` moved by `s`
degrees, the same sign in every degree, under both names.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, Geom. Topol. 9 (2005), Lemma
4.4.
Catalogue: qt-not-shift-translation-of-a-chain-complex. -/
theorem shift_d_of_odd (K : CochainComplex C ℤ) (s : ℤ) (hs : Odd s) (i j : ℤ) :
    ((CochainComplex.shiftFunctor C s).obj K).d i j = -K.d (i + s) (j + s) ∧
      ((shiftFunctor (CochainComplex C ℤ) s).obj K).d i j = -K.d (i + s) (j + s) := by
  rw [CochainComplex.shiftFunctor_obj_d', CochainComplex.shiftFunctor_obj_d,
    Int.negOnePow_odd s hs, Units.neg_smul, one_smul]
  exact ⟨rfl, rfl⟩

/-- The sign-free `Ω[s]` is Mathlib's `Ω⟦s⟧` up to
isomorphism: there is a complex with `r`-th term `Ω^{r+s}` and differential `d_Ω^{r+s}`
(no sign) isomorphic to `(CochainComplex.shiftFunctor C s).obj Ω`, which is also
`(shiftFunctor (CochainComplex C ℤ) s).obj Ω`. The isomorphism is `(-1)^{s r}` in degree `r`.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, Geom. Topol. 9 (2005), Lemma
4.4.
Catalogue: qt-not-shift-translation-of-a-chain-complex. -/
theorem signFree_iso_shift (K : CochainComplex C ℤ) (s : ℤ) :
    ∃ (Ω : CochainComplex C ℤ) (hX : ∀ r, Ω.X r = K.X (r + s)),
      (∀ i j, Ω.d i j = eqToHom (hX i) ≫ K.d (i + s) (j + s) ≫ eqToHom (hX j).symm) ∧
      Nonempty (Ω ≅ (CochainComplex.shiftFunctor C s).obj K) ∧
      Nonempty (Ω ≅ (shiftFunctor (CochainComplex C ℤ) s).obj K) := by
  let Ω : CochainComplex C ℤ :=
    { X := fun r => K.X (r + s)
      d := fun i j => K.d (i + s) (j + s)
      shape := fun i j hij => K.shape _ _ (by
        simp only [ComplexShape.up_Rel] at hij ⊢
        omega)
      d_comp_d' := fun i j k _ _ => K.d_comp_d _ _ _ }
  have sq : ∀ (X : C) (u : ℤˣ), (u • 𝟙 X) ≫ (u • 𝟙 X) = 𝟙 X := fun X u => by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self,
      one_smul, Category.id_comp]
  have comm : ∀ i : ℤ, ((s * i).negOnePow • 𝟙 (K.X (i + s))) ≫
      (s.negOnePow • K.d (i + s) (i + 1 + s)) =
        K.d (i + s) (i + 1 + s) ≫ ((s * (i + 1)).negOnePow • 𝟙 (K.X (i + 1 + s))) := fun i => by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Category.id_comp,
      Linear.comp_units_smul, Category.comp_id, mul_add, mul_one, Int.negOnePow_add]
  let e : ∀ r, Ω.X r ≅ ((CochainComplex.shiftFunctor C s).obj K).X r := fun r =>
    { hom := (s * r).negOnePow • 𝟙 (K.X (r + s))
      inv := (s * r).negOnePow • 𝟙 (K.X (r + s))
      hom_inv_id := sq _ _
      inv_hom_id := sq _ _ }
  have iso : Ω ≅ (CochainComplex.shiftFunctor C s).obj K :=
    HomologicalComplex.Hom.isoOfComponents e (fun i j hij => by
      simp only [ComplexShape.up_Rel] at hij
      subst hij
      exact comm i)
  exact ⟨Ω, fun _ => rfl, fun i j => by simp [Ω], ⟨iso⟩, ⟨iso⟩⟩

end ShiftAgreement
