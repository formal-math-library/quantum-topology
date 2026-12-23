import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Compact generators transported along left adjoints

A left adjoint whose right adjoint preserves coproducts sends compact objects to compact objects.
If such right adjoints jointly detect zero objects, compact generators of their targets go to
compact generators of the source. This is how a stack exhausted by co-truncative opens gets its
compact generators from those of the opens.
-/

open CategoryTheory Limits Opposite

universe w u u'

namespace CategoryTheory.Triangulated.CompactGenerationAdjoint

variable {C : Type u} [Category.{w} C] [Preadditive C]

section

variable {D : Type u'} [Category.{w} D] [Preadditive D] {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)

include adj

/-- A left adjoint whose right adjoint preserves coproducts preserves compact objects. -/
lemma preservesColimits_coyoneda_obj [L.Additive] (X : D) (J : Type w)
    [PreservesColimitsOfShape (Discrete J) R]
    [PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op X))] :
    PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op (L.obj X))) := by
  have e : R ⋙ preadditiveCoyoneda.obj (op X) ≅ preadditiveCoyoneda.obj (op (L.obj X)) :=
    NatIso.ofComponents (fun Y => (adj.homAddEquiv X Y).symm.toAddCommGrpIso) fun {Y Z} f => by
      ext g
      exact adj.homEquiv_naturality_right_symm g f
  exact preservesColimitsOfShape_of_natIso e

end

variable [HasShift C ℤ] {A : Type w} {D : A → Type u'} [∀ a, Category.{w} (D a)]
  [∀ a, Preadditive (D a)] [∀ a, HasShift (D a) ℤ] {L : ∀ a, D a ⥤ C} {R : ∀ a, C ⥤ D a}

/-- If the right adjoints `R a` jointly detect zero objects and the objects `G a i` detect zero
objects of `D a`, then the images of the `G a i` under the left adjoints detect zero objects. -/
lemma isZero_of_forall_leftAdjoint_hom_eq_zero (adj : ∀ a, L a ⊣ R a)
    [∀ a, (L a).Additive] [∀ a, (L a).CommShift ℤ]
    (hR : ∀ X : C, (∀ a, IsZero ((R a).obj X)) → IsZero X)
    {ι : A → Type w} (G : ∀ a, ι a → D a)
    (hgen : ∀ a (Y : D a), (∀ (i : ι a) (n : ℤ) (f : (G a i)⟦n⟧ ⟶ Y), f = 0) → IsZero Y)
    (X : C) (hX : ∀ (p : Σ a, ι a) (n : ℤ) (f : ((L p.1).obj (G p.1 p.2))⟦n⟧ ⟶ X), f = 0) :
    IsZero X := by
  refine hR X fun a => hgen a _ fun i n f => ?_
  apply ((adj a).homEquiv _ _).symm.injective
  rw [Adjunction.homAddEquiv_symm_zero,
    ← cancel_epi (((L a).commShiftIso n).app (G a i)).inv]
  exact (hX ⟨a, i⟩ n _).trans comp_zero.symm

omit [HasShift C ℤ] [∀ a, HasShift (D a) ℤ] in
/-- The images under the left adjoints of families of compact objects are compact. -/
lemma preservesColimits_coyoneda_obj_sigma (adj : ∀ a, L a ⊣ R a) [∀ a, (L a).Additive]
    (hR : ∀ a (J : Type w), PreservesColimitsOfShape (Discrete J) (R a))
    {ι : A → Type w} (G : ∀ a, ι a → D a)
    (hG : ∀ a i (J : Type w),
      PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op (G a i))))
    (p : Σ a, ι a) (J : Type w) :
    PreservesColimitsOfShape (Discrete J)
      (preadditiveCoyoneda.obj (op ((L p.1).obj (G p.1 p.2)))) :=
  have := hR p.1 J
  have := hG p.1 p.2 J
  preservesColimits_coyoneda_obj (adj p.1) (G p.1 p.2) J

end CategoryTheory.Triangulated.CompactGenerationAdjoint
