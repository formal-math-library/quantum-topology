import Canon.CategoryTheory.MorphismProperty.AlgebraicWeakFactorizationSystem
import Mathlib.CategoryTheory.MorphismProperty.RetractArgument

/-!
# The underlying weak factorization system of an algebraic weak factorization system

For an algebraic weak factorization system `(C, F)`, every `C`-coalgebra lifts against every
`F`-algebra, the two factors of a map are a cofree coalgebra and a free algebra, and so the left
class is the class of maps with the left lifting property against the right class.
-/

universe v u

namespace CategoryTheory

open MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- The lifting argument in plain terms: if `f` has a map `s` back from its codomain into a
factorization `p ∘ i` of `f`, with `s ∘ f = i` and `p ∘ s = 1`, if `g` has a map `t` from a
factorization `p' ∘ i'` of `g` to its domain, with `t ∘ i' = 1` and `g ∘ t = p'`, and if every
square from `f` to `g` induces a map between the two factorizations, then `f` lifts against
`g`. -/
theorem hasLiftingProperty_of_factorizations {X Y Z W E E' : C} {f : X ⟶ Y} {g : Z ⟶ W}
    {i : X ⟶ E} {p : E ⟶ Y} {i' : Z ⟶ E'} {p' : E' ⟶ W} {s : Y ⟶ E} {t : E' ⟶ Z}
    (hs1 : f ≫ s = i) (hs2 : s ≫ p = 𝟙 Y) (ht1 : i' ≫ t = 𝟙 Z) (ht2 : t ≫ g = p')
    (h : ∀ (u : X ⟶ Z) (v : Y ⟶ W), u ≫ g = f ≫ v →
      ∃ k : E ⟶ E', u ≫ i' = i ≫ k ∧ k ≫ p' = p ≫ v) :
    HasLiftingProperty f g := by
  refine ⟨fun {u v} sq => ?_⟩
  obtain ⟨k, hk1, hk2⟩ := h u v sq.w
  refine ⟨⟨⟨s ≫ k ≫ t, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, hs1, ← Category.assoc, ← hk1, Category.assoc, ht1, Category.comp_id]
  · rw [Category.assoc, Category.assoc, ht2, hk2, ← Category.assoc, hs2, Category.id_comp]

namespace AlgebraicWeakFactorizationSystem

variable (A : AlgebraicWeakFactorizationSystem C)

/-- A map with a coalgebra structure lifts against a map with an algebra structure: the lift of
a square is the composite of the coalgebra structure, the factorization of the square and the
algebra structure. -/
theorem hasLiftingProperty_of_cellular_of_algebraMaps {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W}
    (hf : A.cellular f) (hg : A.algebraMaps g) : HasLiftingProperty f g := by
  obtain ⟨⟨cA, ca, counit, coassoc⟩, hc⟩ := hf
  obtain ⟨⟨aA, aa, unit, assoc⟩, ha⟩ := hg
  dsimp only at hc ha
  subst hc ha
  have h1 : ca.left = 𝟙 X :=
    (Category.comp_id ca.left).symm.trans (congrArg Arrow.Hom.left counit)
  have h4 : aa.right = 𝟙 W :=
    (Category.id_comp aa.right).symm.trans (congrArg Arrow.Hom.right unit)
  exact hasLiftingProperty_of_factorizations (i := A.fact.i.app (Arrow.mk f))
    (p := A.fact.p.app (Arrow.mk f)) (i' := A.fact.i.app (Arrow.mk g))
    (p' := A.fact.p.app (Arrow.mk g)) (s := ca.right) (t := aa.left)
    (ca.w.symm.trans ((congrArg (fun k => k ≫ (A.toComonad.obj (Arrow.mk f)).hom) h1).trans
      (Category.id_comp _)))
    (congrArg Arrow.Hom.right counit) (congrArg Arrow.Hom.left unit)
    (aa.w.trans ((congrArg (fun k => (A.toMonad.obj (Arrow.mk g)).hom ≫ k) h4).trans
      (Category.comp_id _)))
    fun u v w => ⟨A.fact.Z.map (Arrow.homMk u v w : Arrow.mk f ⟶ Arrow.mk g),
      A.fact.i.naturality (Arrow.homMk u v w : Arrow.mk f ⟶ Arrow.mk g),
      A.fact.p.naturality (Arrow.homMk u v w : Arrow.mk f ⟶ Arrow.mk g)⟩

/-- The left factor of a map is cellular: it carries the cofree coalgebra structure. -/
theorem cellular_i_app (f : Arrow C) : A.cellular (A.fact.i.app f) :=
  ⟨(Comonad.cofree A.toComonad).obj f, rfl⟩

/-- The right factor of a map carries the free algebra structure. -/
theorem algebraMaps_p_app (f : Arrow C) : A.algebraMaps (A.fact.p.app f) :=
  ⟨(Monad.free A.toMonad).obj f, rfl⟩

/-- The classes of the underlying weak factorization system determine each other: the left
class of an algebraic weak factorization system consists of the maps with the left lifting
property against its right class. -/
theorem leftClass_eq_llp_rightClass : A.leftClass = A.rightClass.llp := by
  apply le_antisymm
  · have h : A.cellular ≤ A.algebraMaps.llp := fun _ _ f hf _ _ g hg =>
      A.hasLiftingProperty_of_cellular_of_algebraMaps hf hg
    rw [leftClass, rightClass, retracts_le_iff, le_llp_iff_le_rlp, retracts_le_iff,
      ← le_llp_iff_le_rlp]
    exact h
  · intro X Y f hf
    have : HasLiftingProperty f (A.fact.p.app (Arrow.mk f)) :=
      hf _ (le_retracts _ _ (A.algebraMaps_p_app (Arrow.mk f)))
    have fac : A.fact.i.app (Arrow.mk f) ≫ A.fact.p.app (Arrow.mk f) = f := A.fact.fac_app
    exact ⟨_, _, _, @RetractArrow.ofLeftLiftingProperty C _ X _ Y f _ _ fac this,
      A.cellular_i_app (Arrow.mk f)⟩

end AlgebraicWeakFactorizationSystem

end CategoryTheory
