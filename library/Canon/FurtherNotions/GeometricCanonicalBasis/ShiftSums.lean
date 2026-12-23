import Canon.KTheory.Shift
import Canon.Lemmas.KTheory.KrullSchmidtBasis
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.ShiftAdditive

/-!
# Direct sums of shifts

Let `C` be an additive category with a shift by `ℤ`.

## Main definitions

* `OccursUpToShift L M`: some shift of `L` is a direct summand of `M`.
* `shiftSums P`: the finite direct sums of shifts of objects with the property `P`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [HasShift C ℤ]

/-- The object `L` occurs, up to shift, as a direct summand of `M`. -/
def OccursUpToShift (L M : C) : Prop :=
  ∃ (n : ℤ) (N : C), Nonempty (M ≅ L⟦n⟧ ⊞ N)

/-- The objects that are isomorphic to a finite direct sum of shifts of objects of `P`. -/
def shiftSums (P : ObjectProperty C) : ObjectProperty C := fun X =>
  ∃ (m : ℕ) (L : Fin m → C) (n : Fin m → ℤ),
    (∀ r, P (L r)) ∧ Nonempty (X ≅ ⨁ fun r => (L r)⟦n r⟧)

variable (P : ObjectProperty C)

/-- A finite direct sum of shifts may be indexed by any finite type. -/
theorem shiftSums_of_iso {J : Type} [Fintype J] {X : C} (L : J → C) (n : J → ℤ)
    (hL : ∀ j, P (L j)) (e : X ≅ ⨁ fun j => (L j)⟦n j⟧) : shiftSums P X := by
  let e' := Fintype.equivFin J
  exact ⟨Fintype.card J, fun r => L (e'.symm r), fun r => n (e'.symm r), fun r => hL _,
    ⟨e ≪≫ (biproduct.whiskerEquiv (f := fun r => (L (e'.symm r))⟦n (e'.symm r)⟧)
      (g := fun j => (L j)⟦n j⟧) e'.symm fun r => Iso.refl _).symm⟩⟩

instance : (shiftSums P).IsClosedUnderIsomorphisms where
  of_iso := by
    rintro X Y e ⟨m, L, n, hL, ⟨f⟩⟩
    exact ⟨m, L, n, hL, ⟨e.symm ≪≫ f⟩⟩

instance : (shiftSums P).ContainsZero where
  exists_zero := by
    refine ⟨⨁ fun r : Fin 0 => (r.elim0 : C)⟦(0 : ℤ)⟧, ?_, ?_⟩
    · rw [IsZero.iff_id_eq_zero]
      exact biproduct.hom_ext _ _ fun j => j.elim0
    · exact ⟨0, fun r => r.elim0, fun _ => 0, fun r => r.elim0, ⟨Iso.refl _⟩⟩

/-- The direct sum of two finite direct sums of shifts is one. -/
theorem shiftSums_biprod {X Y : C} (hX : shiftSums P X) (hY : shiftSums P Y) :
    shiftSums P (X ⊞ Y) := by
  obtain ⟨m, L, n, hL, ⟨e⟩⟩ := hX
  obtain ⟨m', L', n', hL', ⟨e'⟩⟩ := hY
  obtain ⟨f⟩ := nonempty_biprod_iso_biproduct_sum
    (fun x : Fin m ⊕ Fin m' => (Sum.elim L L' x)⟦Sum.elim n n' x⟧)
  exact shiftSums_of_iso P (Sum.elim L L') (Sum.elim n n')
    (by rintro (r | r); exacts [hL r, hL' r]) (biprod.mapIso e e' ≪≫ f)

instance : (shiftSums P).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    have e : X ≅ h.diag.obj ⟨.left⟩ ⊞ h.diag.obj ⟨.right⟩ :=
      IsLimit.conePointsIsoOfNatIso h.isLimit (BinaryBiproduct.isLimit _ _)
        (diagramIsoPair h.diag)
    exact (shiftSums P).prop_of_iso e.symm
      (shiftSums_biprod P (h.prop_diag_obj _) (h.prop_diag_obj _))

instance : (shiftSums P).IsClosedUnderFiniteProducts :=
  have : HasFiniteProducts C := inferInstance
  .mk'

instance : HasFiniteBiproducts (shiftSums P).FullSubcategory :=
  HasFiniteBiproducts.of_hasFiniteProducts

section

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

instance : (shiftSums P).IsStableUnderShift ℤ where
  isStableUnderShiftBy a :=
    { le_shift := by
        rintro X ⟨m, L, n, hL, ⟨e⟩⟩
        exact ⟨m, L, fun r => n r + a, hL, ⟨(shiftFunctor C a).mapIso e ≪≫
          (shiftFunctor C a).mapBiproduct _ ≪≫
          biproduct.mapIso fun r => (shiftAdd (L r) (n r) a).symm⟩⟩ }

end

end ComparisonTheorems.GeometricCanonicalBasis
