import Canon.InfinityCat.EquivalentOver
import Canon.FurtherNotions.FunctorsOver

/-!
# Equivalences between maps over a base are recognised on components

The comparison of two notions of equivalence over the base of an inner fibration: equivalent
objects of the infinity-category of maps over the base, and maps joined by a transformation over
the base whose components are equivalences in the fibres.
-/

universe u

open CategoryTheory Simplicial

namespace ComparisonTheorems.EquivalentOver

/-- Let `q : D ⟶ S` be an inner fibration, with nothing asked of `D` and `S`, and `p : C ⟶ S` any
map.  Then the maps from `C` to `D` over `S` form an infinity-category, and so do the fibres of `q`.
A morphism `h : F ⟶ G` between maps over `S` is an equivalence exactly when it has a right inverse
`g` and a left inverse `l`, exhibited by triangles, and exactly when its component at every vertex
`k` of `C` is an equivalence in the fibre over `p k`.  So two maps over `S` are equivalent objects
of that infinity-category, with no part of `C` held fixed, exactly when they are naturally
equivalent over `S` in the sense of `InfinityCat.AreNaturallyEquivalentOver`.

Catalogue: qt-thm-w-std-bridge-1-30-are-naturally-equivalent-over
First proved or stated (we believe): Joyal (2008); Lurie (2009). -/
theorem areEquivalentOver_iff_areNaturallyEquivalentOver {C D S : SSet.{u}} (p : C ⟶ S)
    (q : D ⟶ S) [SSet.InnerFibration q] :
    ∃ (_ : SSet.Quasicategory (Export.liftSpace p q))
      (_ : ∀ s : S _⦋0⦌, SSet.Quasicategory (SSet.fiber q s)),
      (∀ {F G : (Export.liftSpace p q) _⦋0⦌} (h : SSet.Edge F G),
        (h.IsEquivalence ↔ ∃ g l : SSet.Edge G F,
          Nonempty (h.CompStruct g (.id F)) ∧ Nonempty (l.CompStruct h (.id G))) ∧
        (h.IsEquivalence ↔ ∀ k : C _⦋0⦌, (SSet.Edge.mk' (component h.edge k)).IsEquivalence)) ∧
      ∀ F G : C ⟶ D, F ≫ q = p → G ≫ q = p →
        (AreEquivalentOver (⊥ : C.Subcomplex).ι q F G ↔
          InfinityCat.AreNaturallyEquivalentOver q F G) := sorry

end ComparisonTheorems.EquivalentOver
