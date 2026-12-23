import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.Data.DFinsupp.WellFounded

/-!
# Detecting noetherian objects

We show that noetherian objects can be detected by finitely many functors that preserve
monomorphisms and jointly reflect isomorphisms.
-/

open CategoryTheory

namespace CategoryTheory.JointlyReflectIsomorphisms

variable {C I : Type*} [Category* C] {D : I → Type*} [∀ i, Category* (D i)] {F : ∀ i, C ⥤ D i}

/-- If finitely many functors preserve monomorphisms and jointly reflect isomorphisms, then they
detect noetherian objects. -/
theorem isNoetherianObject (hF : JointlyReflectIsomorphisms F)
    [∀ i, (F i).PreservesMonomorphisms] [Finite I] (X : C) [∀ i, IsNoetherianObject ((F i).obj X)] :
    IsNoetherianObject X := by
  let f (S : Subobject X) (i : I) : Subobject ((F i).obj X) := .mk ((F i).map S.arrow)
  have hf : StrictMono f := fun S T h ↦ by
    have w (i : I) : (F i).map (S.ofLE T h.le) ≫ (F i).map T.arrow = (F i).map S.arrow := by
      rw [← Functor.map_comp, Subobject.ofLE_arrow]
    refine Pi.lt_def.2 ⟨fun i ↦ Subobject.mk_le_mk_of_comm _ (w i), ?_⟩
    by_contra! H
    have : IsIso (S.ofLE T h.le) := (hF.isIso_iff _).2 fun i ↦ by
      by_contra hi
      exact H i ((Subobject.mk_lt_mk_iff_of_comm _ (w i)).2 hi)
    exact h.not_ge (Subobject.le_of_comm (inv (S.ofLE T h.le)) (by simp))
  have : WellFoundedGT (∀ i, Subobject ((F i).obj X)) :=
    inferInstanceAs (WellFoundedLT (∀ i, (Subobject ((F i).obj X))ᵒᵈ))
  exact ⟨hf.wellFoundedGT⟩

end CategoryTheory.JointlyReflectIsomorphisms
