import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.SegalSpace.Sanity
import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Lemmas.HigherCat.KanEdge

/-!
# Symmetric monoidal categories in Segal's form as symmetric monoidal complete Segal spaces

A functor `G` from Segal's category `Γ` to categories that satisfies Segal's condition, the
functor from `G⟨m⟩` to the `m`-fold power of `G⟨1⟩` induced by the Segal maps being an
equivalence for every `m`, is a symmetric monoidal category. Taking classification diagrams
turns it into a functor `HigherCat.gammaNerve G` from `Γ` to 1-uple simplicial spaces that is a
symmetric monoidal 1-fold Segal space in the sense of `HigherCat.IsSymmetricMonoidal`, with
complete values, whose objects are the objects of `G⟨1⟩` and in which two objects are
equivalent exactly when they are isomorphic in `G⟨1⟩`.

## Main statements

* `HigherCat.isSymmetricMonoidal_gammaNerve`: Segal's condition on `G` gives the symmetric
  monoidal structure of `gammaNerve G`.
* `HigherCat.isCompleteNFoldSegal_gammaNerve_obj`: the values of `gammaNerve G` are complete.
* `HigherCat.isEquivalentObj_isoNervePoint_iff`: objects of a category are equivalent in its
  classification diagram exactly when they are isomorphic.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- A functor `G` from Segal's category to categories that satisfies Segal's condition gives a
symmetric monoidal 1-fold Segal space: the values of `gammaNerve G` are classification
diagrams, which are Segal spaces, and the Segal maps are, level by level, nerves of the
functors from the groupoids of chains of arrows of `G⟨m⟩` to the products of those of `G⟨1⟩`,
which are equivalences. -/
theorem isSymmetricMonoidal_gammaNerve (G : SegalGamma ⥤ Cat.{v, u})
    (h : ∀ m : ℕ, (Functor.pi' fun β : Fin m =>
      (G.map (SegalGamma.segalMorphism m β)).toFunctor).IsEquivalence) :
    IsSymmetricMonoidal (gammaNerve G) := by
  refine ⟨fun m => (NUpleSimplicialSpace.isNFoldSegal_ofSimplicial_iff _).2
    (isSegalSpace_isoNerve _), fun m k => ?_⟩
  exact isWeakEquivalence_pi_lift_nerveMap _
    (isEquivalence_pi_core_whiskeringRight _ _ (h m))

/-- The values of the functor from Segal's category given by a functor to categories are
complete 1-fold Segal spaces. -/
theorem isCompleteNFoldSegal_gammaNerve_obj (G : SegalGamma ⥤ Cat.{v, u}) (m : SegalGamma) :
    IsCompleteNFoldSegal ((gammaNerve G).obj m) :=
  (NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff _).2
    (isCompleteSegalSpace_isoNerve _)

/-- Two objects of a category `C` are equivalent objects of its classification diagram exactly
when they are isomorphic in `C`: the classification diagram is complete, so equivalent objects
lie in one path component of the nerve of the groupoid of isomorphisms of `C`. -/
theorem isEquivalentObj_isoNervePoint_iff {C : Type u} [Category.{v} C] (a b : C) :
    IsEquivalentObj (NUpleSimplicialSpace.ofSimplicial.obj (isoNerve C)) (isoNervePoint a)
      (isoNervePoint b) ↔ Nonempty (a ≅ b) := by
  rw [isEquivalentObj_ofSimplicial_iff_of_isCompleteSegalSpace _ (isCompleteSegalSpace_isoNerve C)]
  constructor
  · intro h
    have := kanComplex_isoNerve_obj C (op ⦋0⦌)
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
    exact ⟨(nerve.homEquiv e).iso.app 0⟩
  · rintro ⟨i⟩
    exact SSet.π₀.sound (nerve.homEquiv.symm
      (⟨ComposableArrows.isoMk₀ i⟩ : Core.mk (ComposableArrows.mk₀ a) ⟶
        Core.mk (ComposableArrows.mk₀ b)))

end HigherCat
