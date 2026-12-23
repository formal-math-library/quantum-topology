import Canon.Lemmas.CategoryTheory.Triangulated.EndomorphismFibres
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Tensor products on a summand of a monoidal triangulated category

A full subcategory has a right adjoint if every object has a summand in it through which all maps
from the subcategory factor.  If the ambient category is monoidal and triangulated, then a
coefficient which arises from a shift of the unit by fibres of endomorphisms acts on the
subcategory.

## Main results

* `CategoryTheory.exists_rightAdjoint_of_retract`: the right adjoint.
* `CategoryTheory.Triangulated.exists_comp_iso_tensorLeft`: the action, and how it changes degrees.
-/

universe v v' u u'

namespace CategoryTheory

/-- **The right adjoint of the inclusion of a summand.** -/
theorem exists_rightAdjoint_of_retract {C : Type u'} [Category.{v'} C] {D : Type u} [Category.{v} D]
    (i : C ⥤ D) [i.Full] [i.Faithful] (h : ∀ F : D, ∃ (N : C) (r : Retract (i.obj N) F),
      ∀ (H : C) (f : i.obj H ⟶ F), (f ≫ r.r) ≫ r.i = f) :
    ∃ p : D ⥤ C, Nonempty (i ⊣ p) ∧ ∀ F, Nonempty (Retract (i.obj (p.obj F)) F) := by
  choose N r hr using h
  let e (H : C) (F : D) : (i.obj H ⟶ F) ≃ (H ⟶ N F) :=
    { toFun f := i.preimage (f ≫ (r F).r)
      invFun g := i.map g ≫ (r F).i
      left_inv f := by simpa using hr F H f
      right_inv g := by simp }
  exact ⟨_, ⟨Adjunction.adjunctionOfEquivRight e fun H' H F f g => i.map_injective (by simp [e])⟩,
    fun F => ⟨r F⟩⟩

namespace Triangulated

open Limits Pretriangulated MonoidalCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [Preadditive A] [HasZeroObject A]
  [HasShift A ℤ] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [∀ K : A, (tensorLeft K).CommShift ℤ] [∀ K : A, (tensorLeft K).IsTriangulated]
  [∀ K : A, (tensorRight K).CommShift ℤ] [∀ K : A, (tensorRight K).IsTriangulated]
  {C : Type u'} [Category.{v'} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Tensor products on a triangulated summand** with a coefficient that arises from a shift of the
unit by repeated fibres of endomorphisms. -/
theorem exists_comp_iso_tensorLeft {i : C ⥤ A} [i.CommShift ℤ] [i.IsTriangulated] [i.Full]
    [i.Faithful] {p : A ⥤ C} (adj : i ⊣ p) {D E : A} {b : ℤ} (e : E ≅ (𝟙_ A)⟦b⟧)
    (hD : Relation.ReflTransGen IsEndFibre E D) :
    ∃ (Q : C ⥤ C) (_ : Q.CommShift ℤ) (_ : Q.IsTriangulated),
      Nonempty (Q ⋙ i ≅ i ⋙ tensorLeft D) ∧
      (∀ N, ∃ N', Nonempty (N' ≅ N⟦b⟧) ∧ Relation.ReflTransGen IsEndFibre N' (Q.obj N)) ∧
      (∀ (Φ : ObjectProperty C) [Φ.IsTriangulated] [Φ.IsClosedUnderIsomorphisms] (F : C), Φ F →
        Φ (Q.obj F)) ∧
      ∀ s : TStructure C, (∃ b₂ : ℤ, ∀ F, s.ge 0 F → s.ge (-b₂) (Q.obj F)) ∧
        ∃ b₃ : ℤ, ∀ (N F : C) (i₀ : ℤ), (∀ i ≥ i₀, ∀ u : N ⟶ F⟦i⟧, u = 0) →
          ∀ i ≥ i₀ + b₃, ∀ u : Q.obj N ⟶ F⟦i⟧, u = 0 := by
  let _ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  let act : A ⥤ C ⥤ C := tensoringLeft A ⋙ (Functor.whiskeringLeft C A A).obj i ⋙
    (Functor.whiskeringRight C A C).obj p
  let _ : ∀ N, (act.flip.obj N).CommShift ℤ := fun N =>
    (inferInstance : (tensorRight (i.obj N) ⋙ p).CommShift ℤ)
  have : ∀ N, (act.flip.obj N).IsTriangulated := fun N =>
    (inferInstance : (tensorRight (i.obj N) ⋙ p).IsTriangulated)
  -- the action of the first coefficient
  let eE (N) : E ⊗ i.obj N ≅ i.obj (N⟦b⟧) := (tensorRight (i.obj N)).mapIso e ≪≫
    ((tensorRight (i.obj N)).commShiftIso b).app (𝟙_ A) ≪≫ (shiftFunctor A b).mapIso (λ_ _) ≪≫
      (i.commShiftIso b).symm.app N
  let eN (N) : (act.obj E).obj N ≅ N⟦b⟧ :=
    p.mapIso (eE N) ≪≫ (asIso (adj.unit.app (N⟦b⟧))).symm
  have hQ (N) : Relation.ReflTransGen IsEndFibre ((act.obj E).obj N) ((act.obj D).obj N) :=
    hD.lift _ fun _ _ h => h.map (act.flip.obj N)
  have hi (N) : IsIso (adj.counit.app (D ⊗ i.obj N)) :=
    (adj.isIso_counit_app_iff_mem_essImage).2 (prop_of_reflTransGen
      (hD.lift _ fun _ _ h => h.map (tensorRight (i.obj N))) i.essImage ⟨_, ⟨(eE N).symm⟩⟩)
  exact ⟨i ⋙ tensorLeft D ⋙ p, inferInstance, inferInstance,
    ⟨NatIso.ofComponents (fun N => @asIso _ _ _ _ _ (hi N)) fun _ => adj.counit.naturality _⟩,
    fun N => ⟨_, ⟨eN N⟩, hQ N⟩, fun Φ _ _ F hF => prop_of_reflTransGen (hQ F) Φ
      (Φ.prop_of_iso (eN F).symm (Φ.le_shift b _ hF)),
    exists_bounds_of_isEndFibre (act := act) (fun N => ⟨eN N⟩) hD⟩

end Triangulated

end CategoryTheory
