import Canon.CobordismLurie.DualizablePart.Proofs
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.NFold.Witnesses.CompleteObjects

/-!
# The space of fully dualizable objects and the universal part with duals

For a symmetric monoidal `(∞, n)`-category `C`, the space of fully dualizable objects is the
underlying `∞`-groupoid of the universal part with duals `C^fd` of `C`: the map `C^fd ⟶ C` induces
an isomorphism from the space of objects of `C^fd` to it.

## Main results

* `Checks.HigherCatDuals.exists_core_iso_fullyDualizableCore`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie

namespace Checks.HigherCatDuals

-- the statement finds the quiver of a category through `CategoryStruct`
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- An inclusion of path components whose image in the vertices is the set of vertices of a full
simplicial subset is an isomorphism onto that subset. -/
theorem exists_iso_of_range_eq {K L : SSet.{0}} {f : K ⟶ L} (hf : IsPathComponentInclusion f)
    (S : L.Subcomplex) (hS : ∀ {m : ℕ} (s : L _⦋m⦌),
      s ∈ S.obj (op ⦋m⦌) ↔ ∀ v : ⦋0⦌ ⟶ ⦋m⦌, L.map v.op s ∈ Set.range (f.app (op ⦋0⦌))) :
    ∃ e : K ≅ (S : SSet.{0}), e.hom ≫ S.ι = f := by
  have hr : SSet.Subcomplex.range f = S := by
    ext ⟨⟨m⟩⟩ s
    refine Iff.trans ⟨?_, fun h => hf.2 s (SimplexCategory.const _ _ 0) (h _)⟩ (hS s).symm
    rintro ⟨t, rfl⟩ v
    exact ⟨K.map v.op t, NatTrans.naturality_apply f v.op t⟩
  subst hr
  have : Mono f := by
    rw [NatTrans.mono_iff_mono_app]
    exact fun l => (mono_iff_injective _).2 (hf.1 l)
  exact ⟨asIso (SSet.Subcomplex.toRange f), rfl⟩

/-- **The space of fully dualizable objects is the underlying `∞`-groupoid of `C^fd`.** For `n ≥ 1`
every symmetric monoidal `(∞, n)`-category `C` has a universal part `i : C^fd ⟶ C` with duals, and
`i` induces an isomorphism from the space of objects of `C^fd` to the space of fully dualizable
objects of `C`. -/
theorem exists_core_iso_fullyDualizableCore (n : ℕ) (hn : 1 ≤ n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C) :
    ∃ (Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (i : Cfd ⟶ C),
      IsSymmetricMonoidalComplete Cfd ∧ HasDuals Cfd ∧
      (∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete D → HasDuals D →
        IsWeakEquivalence ((funPostcomp D i).app (op fun _ => ⦋0⦌))) ∧
      ∃ e : (Cfd.obj (1 : ℕ)).core ≅ (fullyDualizableCore C hC : SSet.{0}),
        e.hom ≫ (fullyDualizableCore C hC).ι = (i.app (1 : ℕ)).app (op (zeroIndex n)) := by
  obtain ⟨D, i, hD, hd, hu, hi, hobj⟩ := exists_universal_part_with_duals_proved n hn C hC
  refine ⟨D, i, hD, hd, hu, exists_iso_of_range_eq (hi (1 : ℕ) _) _ fun s => ?_⟩
  refine forall_congr' fun v => ?_
  have hc : CobordismLow.DualLink.IsComponentInclusion ((i.app (1 : ℕ)).app (op (zeroIndex n))) :=
    ⟨(hi (1 : ℕ) _).1, (hi (1 : ℕ) _).2⟩
  refine (hobj _).symm.trans ⟨?_, ?_⟩
  · rintro ⟨d, h⟩
    exact (hc.mem_range_of_π₀_eq
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).1 h)).1 ⟨d, rfl⟩
  · rintro ⟨d, h⟩
    exact ⟨d, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2 (congrArg _ h)⟩

end Checks.HigherCatDuals
