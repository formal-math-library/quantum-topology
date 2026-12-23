import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Maps that are torsion for a set of scalars

In a triangulated category linear over a commutative ring, the objects whose shifts have only
torsion maps to a fixed object form a triangulated subcategory closed under retracts.  Shifts need
not be linear: only composition is used.

## Main definitions and results

* `CategoryTheory.Triangulated.torsionMapsTo C b`: the objects with torsion maps to `b`;
* `CategoryTheory.Triangulated.torsionMapsTo.ext_target`: extensions of the targets.
-/

universe v u

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated
open scoped ZeroObject

variable {B : Type u} [Category.{v} B] [Preadditive B] {R : Type*} [CommRing R] [Linear R B]
  [HasShift B ℤ]

/-- The objects all of whose shifts have, for every member of `C`, only torsion maps to `b`. -/
def torsionMapsTo (C : Set R) (b : B) : ObjectProperty B := fun X =>
  ∀ (n : ℤ) (f : X⟦n⟧ ⟶ b), ∀ c ∈ C, ∃ p : ℕ, c ^ p • f = 0

variable {C : Set R} {b : B}

instance : (torsionMapsTo C b).IsStableUnderRetracts where
  of_retract {X Y} r h n f c hc := by
    obtain ⟨p, hp⟩ := h n (r.r⟦n⟧' ≫ f) c hc
    have hf : f = (r.i⟦n⟧' ≫ r.r⟦n⟧' ) ≫ f := by
      rw [← Functor.map_comp, r.retract, Functor.map_id, id_comp]
    exact ⟨p, by rw [hf, assoc, ← Linear.comp_smul, hp, comp_zero]⟩

variable [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]

instance : (torsionMapsTo C b).IsTriangulated where
  exists_zero := ⟨0, isZero_zero B, fun n f c _ => ⟨0, by
    rw [((shiftFunctor B n).map_isZero (isZero_zero B)).eq_zero_of_src f, smul_zero]⟩⟩
  isStableUnderShiftBy a :=
    { le_shift := fun X h n f c hc => by
        obtain ⟨p, hp⟩ := h (a + n) (((shiftFunctorAdd B a n).app X).hom ≫ f) c hc
        exact ⟨p, (cancel_epi ((shiftFunctorAdd B a n).app X).hom).1
          (by rw [Linear.comp_smul, hp, comp_zero])⟩ }
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun n f c hc => by
    let T' := (Triangle.shiftFunctor B n).obj T
    have hT' : T' ∈ distTriang B := Triangle.shift_distinguished T hT n
    obtain ⟨p, hp⟩ := h₁ n (T'.mor₁ ≫ f) c hc
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T' hT' (c ^ p • f) ((Linear.comp_smul ..).trans hp)
    obtain ⟨q, hq⟩ := h₃ n g c hc
    refine ⟨q + p, ?_⟩
    rw [pow_add, mul_smul, hg]
    exact (Linear.comp_smul ..).symm.trans ((congrArg (T'.mor₂ ≫ ·) hq).trans comp_zero)

omit [∀ n : ℤ, (shiftFunctor B n).Additive] [HasZeroObject B] [Pretriangulated B] in
/-- An object isomorphic to the target has the same objects with torsion maps to it. -/
theorem torsionMapsTo.of_iso {X b' : B} (e : b ≅ b') (h : torsionMapsTo C b X) :
    torsionMapsTo C b' X := fun n f c hc => by
  obtain ⟨p, hp⟩ := h n (f ≫ e.inv) c hc
  exact ⟨p, (cancel_mono e.inv).1 (by rw [Linear.smul_comp, hp, zero_comp])⟩

/-- The targets of torsion maps from an object are closed under extensions. -/
theorem torsionMapsTo.ext_target {X : B} (T : Triangle B) (hT : T ∈ distTriang B)
    (h₁ : torsionMapsTo C T.obj₁ X) (h₃ : torsionMapsTo C T.obj₃ X) :
    torsionMapsTo C T.obj₂ X := fun n f c hc => by
  obtain ⟨p, hp⟩ := h₃ n (f ≫ T.mor₂) c hc
  rw [← Linear.smul_comp] at hp
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT _ hp
  obtain ⟨q, hq⟩ := h₁ n g c hc
  exact ⟨q + p, by rw [pow_add, mul_smul, hg, ← Linear.smul_comp, hq, zero_comp]⟩

end CategoryTheory.Triangulated
