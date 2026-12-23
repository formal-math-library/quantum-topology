import Canon.Lemmas.CategoryTheory.TwistedLine
import Canon.Lemmas.CategoryTheory.GradedMatVec
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Two non-degenerate spherical categories at the border of semisimplicity

* `evenOdd`: the parity graded rational spaces with an even number of odd lines. The odd line
  alone is missing, so the pair of odd lines is a sum of objects that are not present.
* The lines graded by an infinite group: every morphism passes uniquely through the lines, of
  which there are infinitely many.
-/

noncomputable section

namespace CategoryTheory.SphericalSimples

open MonoidalCategory PivotalCategory

open scoped Canon.Models.GradedMatVec

/-- The graded spaces of even odd dimension. -/
def evenOdd : ObjectProperty Canon.Models.GradedMatVec.Obj := fun X => ∑ i, X.deg i = 0

instance : evenOdd.IsMonoidal where
  prop_unit := Finset.sum_eq_zero fun _ _ => rfl
  prop_tensor X Y (hX : ∑ i, X.deg i = 0) (hY : ∑ i, Y.deg i = 0) := by
    show ∑ p : X.I × Y.I, (X.deg p.1 + Y.deg p.2) = 0
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hX, hY]

/-- Duals keep the degrees. -/
instance : LeftRigidCategory evenOdd.FullSubcategory where
  leftDual X :=
    { leftDual := ⟨ᘁX.obj, X.property⟩
      exact :=
        { coevaluation' := ObjectProperty.homMk (η_ (ᘁX.obj) X.obj)
          evaluation' := ObjectProperty.homMk (ε_ (ᘁX.obj) X.obj)
          coevaluation_evaluation' := ObjectProperty.hom_ext _
            (ExactPairing.coevaluation_evaluation' (X := ᘁX.obj) (Y := X.obj))
          evaluation_coevaluation' := ObjectProperty.hom_ext _
            (ExactPairing.evaluation_coevaluation' (X := ᘁX.obj) (Y := X.obj)) } }

/-- The pivot of the ambient category. -/
instance : PivotalCategory evenOdd.FullSubcategory where
  pivot X := evenOdd.isoMk (pivot X.obj)
  pivot_naturality f := ObjectProperty.hom_ext _ (pivot_naturality f.hom)
  pivot_tensor X Y := ObjectProperty.hom_ext _ (pivot_tensor X.obj Y.obj)

/-- Graded spaces with an even number of odd lines are non-degenerate spherical. -/
theorem isNondegenerateSpherical_evenOdd :
    IsNondegenerateSpherical evenOdd.FullSubcategory ℚ := by
  have h := Canon.Models.GradedMatVec.isNondegenerateSpherical
  refine { leftTrace_eq_rightTrace := ?_, bijective_smul_id := ?_, finiteDimensional_hom := ?_, nondegenerate := ?_ }
  · intro A f
    exact ObjectProperty.hom_ext _ (h.leftTrace_eq_rightTrace f.hom)
  · refine ⟨fun a b e => ?_, fun f => ?_⟩
    · have e' := congrArg InducedCategory.Hom.hom e
      exact h.bijective_smul_id.1 e'
    obtain ⟨c, hc⟩ := h.bijective_smul_id.2 f.hom
    exact ⟨c, ObjectProperty.hom_ext _ hc⟩
  · intro X Y
    exact Module.Finite.of_injective (InducedCategory.homLinearEquiv (R := ℚ) (F := _)).toLinearMap (LinearEquiv.injective _)
  · intro A B
    constructor
    · intro f hf
      exact ObjectProperty.hom_ext _ ((h.nondegenerate A.obj B.obj).1 f.hom fun g => by
        have e := congrArg InducedCategory.Hom.hom (hf (ObjectProperty.homMk g))
        exact e)
    · intro f hf
      exact ObjectProperty.hom_ext _ ((h.nondegenerate A.obj B.obj).2 f.hom fun g => by
        have e := congrArg InducedCategory.Hom.hom (hf (ObjectProperty.homMk g))
        exact e)

/-- The pair of odd lines. -/
def oddPair : evenOdd.FullSubcategory :=
  ⟨⟨Fin 2, fun _ => 1⟩, by show (∑ _i : Fin 2, (1 : ZMod 2)) = 0; rfl⟩

/-- The lines with trivial character are non-degenerate spherical, whatever the group. -/
theorem isNondegenerateSpherical_twistedLine {G : Type} [Group G] :
    IsNondegenerateSpherical (TwistedLine ℚ G 1) ℚ := by
  refine { leftTrace_eq_rightTrace := ?_, bijective_smul_id := ?_, finiteDimensional_hom := ?_,
           nondegenerate := ?_ }
  · intro A f
    exact TwistedLine.hom_ext (by
      simp [TwistedLine.scalar_leftTrace, TwistedLine.scalar_rightTrace])
  · exact ⟨fun a b h => by simpa using congrArg TwistedLine.scalar h,
      fun f => ⟨TwistedLine.scalar f, TwistedLine.hom_ext (by simp)⟩⟩
  · exact fun X Y => inferInstanceAs
      (FiniteDimensional ℚ ↥(TwistedLine.homSubmodule ℚ X.deg Y.deg))
  · intro A B
    constructor
    · intro f hf
      by_cases h : A.deg = B.deg
      · have e := congrArg TwistedLine.scalar (hf (TwistedLine.ofEq h.symm 1))
        change TwistedLine.scalar (leftTrace (f ≫ TwistedLine.ofEq h.symm 1)) = _ at e
        exact TwistedLine.hom_ext (by simpa [TwistedLine.scalar_leftTrace] using e)
      · exact TwistedLine.hom_ext (TwistedLine.scalar_eq_zero f h)
    · intro g hg
      by_cases h : B.deg = A.deg
      · have e := congrArg TwistedLine.scalar (hg (TwistedLine.ofEq h.symm 1))
        change TwistedLine.scalar (leftTrace (TwistedLine.ofEq h.symm 1 ≫ g)) = _ at e
        exact TwistedLine.hom_ext (by simpa [TwistedLine.scalar_leftTrace] using e)
      · exact TwistedLine.hom_ext (TwistedLine.scalar_eq_zero g h)

open scoped Classical in
/-- Composition through all lines decomposes every space of morphisms, whatever the group. -/
theorem bijective_compSum_twistedLine {G : Type} [Group G] (X Y : TwistedLine ℚ G 1) :
    Function.Bijective (DirectSum.toModule ℚ (Set.univ : Set (TwistedLine ℚ G 1)) (X ⟶ Y)
      fun a => TensorProduct.lift (Linear.comp X a.1 Y)) := by
  let s : (Set.univ : Set (TwistedLine ℚ G 1)) := ⟨X, trivial⟩
  let inc := DirectSum.lof ℚ (Set.univ : Set (TwistedLine ℚ G 1))
    (fun a => TensorProduct ℚ (X ⟶ a.1) (a.1 ⟶ Y)) s
  let back : (X ⟶ Y) →ₗ[ℚ] _ := inc ∘ₗ TensorProduct.mk ℚ (X ⟶ X) (X ⟶ Y) (𝟙 X)
  refine Function.bijective_iff_has_inverse.2 ⟨back, fun x => ?_, fun f => ?_⟩
  · refine LinearMap.congr_fun (?_ : back ∘ₗ DirectSum.toModule ℚ _ _ _ = LinearMap.id) x
    refine DirectSum.linearMap_ext ℚ fun a => TensorProduct.ext' fun f g => ?_
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, TensorProduct.lift.tmul,
      Linear.comp_apply, LinearMap.id_apply, back, TensorProduct.mk_apply]
    by_cases h : X.deg = a.1.deg
    · obtain rfl : s = a := Subtype.ext (by cases X; cases a; simp_all [s])
      have hf : f = TwistedLine.scalar f • 𝟙 X :=
        TwistedLine.hom_ext (by simp)
      rw [hf]
      simp [inc, s, TensorProduct.smul_tmul]
    · obtain rfl : f = 0 := TwistedLine.hom_ext (TwistedLine.scalar_eq_zero f h)
      simp
  · simp [back, inc, s, DirectSum.toModule_lof]

end CategoryTheory.SphericalSimples
