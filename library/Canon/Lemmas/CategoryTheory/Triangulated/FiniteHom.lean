import Canon.Lemmas.GroupTheory.FiniteExact
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Finite groups of morphisms in triangulated categories

The objects of a triangulated category with finitely many morphisms to every shift of a given object
form a triangulated subcategory, and so do the objects to whose shifts the members of a given class
have finitely many morphisms.

## Main definitions

* `CategoryTheory.finiteHomTo L`: the objects with finitely many morphisms to the shifts of `L`.
* `CategoryTheory.finiteHomFrom c`: the objects to whose shifts the members of `c` have finitely
  many morphisms.
-/

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasShift C ℤ]

/-- The morphisms between two shifts of objects are the morphisms to one shift. -/
theorem finite_hom_shift {K L : C} {m n : ℤ} (h : Finite (K ⟶ L⟦n - m⟧)) : Finite (K⟦m⟧ ⟶ L⟦n⟧) :=
  let F := Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C m)
  .of_equiv (K ⟶ L⟦n - m⟧) <| F.homEquiv.trans <| (Iso.refl _).homCongr
    ((shiftFunctorAdd' C (n - m) m n (sub_add_cancel n m)).symm.app L)

/-- The objects with finitely many morphisms to every shift of `L`. -/
def finiteHomTo (L : C) : ObjectProperty C := fun K ↦ ∀ n : ℤ, Finite (K ⟶ L⟦n⟧)

/-- The objects to whose shifts the members of `c` have finitely many morphisms. -/
def finiteHomFrom (c : ObjectProperty C) : ObjectProperty C := fun K ↦ c ≤ finiteHomTo K

/-- An adjunction preserves finiteness of morphisms if the right adjoint commutes with shifts. -/
theorem finiteHomTo_obj_iff {D : Type*} [Category* D] [HasShift D ℤ] {F : D ⥤ C} {G : C ⥤ D}
    [G.CommShift ℤ] (adj : F ⊣ G) {K : C} {M : D} :
    finiteHomTo (G.obj K) M ↔ finiteHomTo K (F.obj M) :=
  forall_congr' fun n ↦ Equiv.finite_iff <|
    ((Iso.refl M).homCongr ((G.commShiftIso n).symm.app K)).trans (adj.homEquiv _ _).symm

variable (L : C) (c : ObjectProperty C)

instance : (finiteHomTo L).IsClosedUnderIsomorphisms where
  of_iso e h n := have := h n; .of_equiv _ (e.homCongr (.refl (L⟦n⟧)))

instance : (finiteHomFrom c).IsClosedUnderIsomorphisms where
  of_iso e h L hL n := have := h L hL n; .of_equiv _ ((Iso.refl L).homCongr
    ((shiftFunctor C n).mapIso e))

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

instance : (finiteHomTo L).IsTriangulated where
  exists_zero := ⟨_, isZero_zero C, fun _ ↦ @Finite.of_subsingleton _ ⟨(isZero_zero C).eq_of_src⟩⟩
  isStableUnderShiftBy m := ⟨fun _ h n ↦ finite_hom_shift (h (n - m))⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n ↦ have := h₁ n; have := h₃ n
    finite_of_ker_le_range (f := Preadditive.leftComp (L⟦n⟧) T.mor₂)
      (g := Preadditive.leftComp (L⟦n⟧) T.mor₁) fun f hf ↦ by
        obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT f hf
        exact ⟨g, hg.symm⟩

instance : (finiteHomFrom c).IsTriangulated where
  exists_zero := ⟨_, isZero_zero C, fun _ _ n ↦
    @Finite.of_subsingleton _ ⟨((shiftFunctor C n).map_isZero (isZero_zero C)).eq_of_tgt⟩⟩
  isStableUnderShiftBy m := ⟨fun K h L hL n ↦ have := h L hL (m + n); .of_equiv (L ⟶ K⟦m + n⟧) <|
    (Iso.refl L).homCongr ((shiftFunctorAdd C m n).app K)⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ L hL n ↦ have := h₁ L hL n; have := h₃ L hL n
    finite_of_ker_le_range (f := Preadditive.rightComp L ((shiftFunctor C n).map T.mor₁))
      (g := Preadditive.rightComp L ((shiftFunctor C n).map T.mor₂)) fun f hf ↦ by
        obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished T hT n) f <|
          (Preadditive.comp_zsmul _ _ _).trans ((congrArg (_ • ·) hf).trans (zsmul_zero _))
        exact ⟨n.negOnePow • g, (Preadditive.zsmul_comp _ _ _).trans
          ((Preadditive.comp_zsmul _ _ _).symm.trans hg.symm)⟩

end CategoryTheory
