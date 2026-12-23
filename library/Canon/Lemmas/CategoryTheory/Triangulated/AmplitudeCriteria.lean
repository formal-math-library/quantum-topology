import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Criteria for left amplitude

A right adjoint of a functor of bounded amplitude on the right has bounded amplitude on the left,
and being in degrees at least `n` may be tested after jointly conservative exact t-exact functors.
These are the formal steps in the bound on the coarse Langlands functor.
-/

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- If the left adjoint sends objects in degrees at most `m` to objects in degrees at most
`m + d`, then the right adjoint sends objects in degrees at least `n` to objects in degrees at
least `n - d`. -/
lemma isGE_obj_of_adjunction {D : Type*} [Category D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (t' : TStructure D)
    {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R) [R.PreservesZeroMorphisms] (d : ℤ)
    (hL : ∀ (Y : D) (m : ℤ), t'.IsLE Y m → t.IsLE (L.obj Y) (m + d))
    (X : C) (n : ℤ) [t.IsGE X n] : t'.IsGE (R.obj X) (n - d) := by
  rw [t'.isGE_iff_orthogonal (n - d - 1) (n - d) (by lia)]
  intro Y f hY
  have := hL Y _ hY
  rw [← (adj.homEquiv Y X).apply_symm_apply f,
    t.zero ((adj.homEquiv Y X).symm f) (n - d - 1 + d) n (by lia), Adjunction.homEquiv_unit,
    Functor.map_zero, comp_zero]

/-- An object is in degrees at least `n` if its images under a jointly conservative family of
t-exact triangulated functors are. -/
lemma isGE_of_jointly_conservative {A : Type*} {D : A → Type*} [∀ a, Category (D a)]
    [∀ a, Preadditive (D a)] [∀ a, HasZeroObject (D a)] [∀ a, HasShift (D a) ℤ]
    [∀ a (n : ℤ), (shiftFunctor (D a) n).Additive] [∀ a, Pretriangulated (D a)]
    (t' : ∀ a, TStructure (D a)) (R : ∀ a, C ⥤ D a) [∀ a, (R a).CommShift ℤ]
    [∀ a, (R a).IsTriangulated]
    (hLE : ∀ a (X : C) (m : ℤ), t.IsLE X m → (t' a).IsLE ((R a).obj X) m)
    (hGE : ∀ a (X : C) (m : ℤ), t.IsGE X m → (t' a).IsGE ((R a).obj X) m)
    (hR : ∀ X : C, (∀ a, IsZero ((R a).obj X)) → IsZero X)
    (X : C) (n : ℤ) (hX : ∀ a, (t' a).IsGE ((R a).obj X) n) : t.IsGE X n := by
  rw [t.isGE_iff_isZero_truncLT_obj]
  refine hR _ fun a => ?_
  have h₁ : (t' a).IsLE ((R a).obj ((t.truncLT n).obj X)) (n - 1) := hLE a _ _ inferInstance
  have h₃ : (t' a).IsGE ((R a).obj ((t.truncGE n).obj X)) n := hGE a _ _ inferInstance
  have hT := inv_rot_of_distTriang _
    ((R a).map_distinguished _ (t.triangleLTGE_distinguished n X))
  have h₁' : (t' a).IsGE ((R a).obj ((t.truncLT n).obj X)) n := by
    refine (t' a).isGE₂ _ hT n ?_ (hX a)
    have h₄ : (t' a).IsGE (((R a).obj ((t.truncGE n).obj X))⟦(-1 : ℤ)⟧) (n + 1) :=
      (t' a).isGE_shift _ n (-1) (n + 1) (by lia)
    change (t' a).IsGE (((R a).obj ((t.truncGE n).obj X))⟦(-1 : ℤ)⟧) n
    exact (t' a).isGE_of_ge _ n (n + 1) (by lia)
  exact (t' a).isZero _ (n - 1) n

end CategoryTheory.Triangulated.TStructure
