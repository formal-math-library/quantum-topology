import Canon.AlgebraicTopology.Spectrum.GammaSpace.Sanity

universe u

open CategoryTheory

noncomputable section

open FinBasedSet

/-- Reduced functors on the printed `Γ`, with values in all spaces as in `GammaSpace`: functors
`X` from the category of the based sets `n₊ = {0, 1, …, n}` to spaces whose value `X(0₊)` is a
one-point space.
See more: Schwede, Global homotopy theory, Construction B.20. -/
abbrev PrintedGammaSpace : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : PrintedGamma ⥤ TopCat.{u} =>
    Nonempty (Unique (X.obj (0 : ℕ)))

/-- Reduced functors on the skeleton `Skel`, with values in all spaces as in `GammaSpace`. -/
abbrev SkelGammaSpace : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : Skel ⥤ TopCat.{u} => Nonempty (Unique (X.obj (0 : ℕ)))

namespace GammaSpace

/-- Homeomorphic spaces are together one-point spaces or not. -/
theorem nonempty_unique_congr {A B : TopCat.{u}} (e : A ≅ B) :
    Nonempty (Unique A) ↔ Nonempty (Unique B) :=
  ⟨fun ⟨_⟩ => ⟨((forget TopCat).mapIso e).toEquiv.symm.unique⟩,
    fun ⟨_⟩ => ⟨((forget TopCat).mapIso e).toEquiv.unique⟩⟩

/-- Restriction to the printed `Γ` is an equivalence from Γ-spaces to reduced functors on the
printed `Γ`; its functor restricts along the inclusion `printedIncl`. -/
def restrictPrinted : GammaSpace.{u} ≌ PrintedGammaSpace.{u} :=
  haveI : ObjectProperty.IsClosedUnderIsomorphisms
      (fun X : PrintedGamma ⥤ TopCat.{u} => Nonempty (Unique (X.obj (0 : ℕ)))) :=
    ⟨fun e h => (nonempty_unique_congr (e.app (0 : ℕ))).1 h⟩
  (Equivalence.congrLeft printedEquivalence.symm).congrFullSubcategory (by
    funext X
    exact propext (nonempty_unique_congr (X.mapIso (printedPlusIso 0))))

/-- The functor of `restrictPrinted` restricts a Γ-space along the inclusion of the printed `Γ`. -/
theorem restrictPrinted_functor_obj (X : GammaSpace.{u}) :
    (restrictPrinted.functor.obj X).obj = printedIncl ⋙ X.obj := rfl

/-- Restriction to `Skel` is an equivalence from Γ-spaces to reduced functors on `Skel`; its
functor restricts along the inclusion of the objects `plus n`. -/
def restrictSkel : GammaSpace.{u} ≌ SkelGammaSpace.{u} :=
  haveI : ObjectProperty.IsClosedUnderIsomorphisms
      (fun X : Skel ⥤ TopCat.{u} => Nonempty (Unique (X.obj (0 : ℕ)))) :=
    ⟨fun e h => (nonempty_unique_congr (e.app (0 : ℕ))).1 h⟩
  (Equivalence.congrLeft skelEquivalence.symm).congrFullSubcategory rfl

/-- The functor of `restrictSkel` restricts a Γ-space along the inclusion of `Skel`. -/
theorem restrictSkel_functor_obj (X : GammaSpace.{u}) :
    (restrictSkel.functor.obj X).obj = inducedFunctor plus ⋙ X.obj := rfl

end GammaSpace
