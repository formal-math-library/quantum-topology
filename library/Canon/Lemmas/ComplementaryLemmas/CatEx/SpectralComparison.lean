import Canon.AlgebraicTopology.KTheory.Noncommutative.Presheaf.RestrictedYoneda
import Canon.Lemmas.ComplementaryLemmas.CatEx.InitialSpectrum
import Canon.Lemmas.ComplementaryLemmas.CatEx.PointedInitial
import Canon.Lemmas.InfinityCat.ContractibleSpaces
import Canon.Lemmas.InfinityCat.Stable.FunctorCofibres
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.PointedPullback
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectraDiagrams

/-!
# The comparison of spectrum objects with presheaves of spectra

The spectrum objects of pointed presheaves are compared with the presheaves of spectra by exchanging
the arguments: the space of a presheaf of spectra at an object and a place of the grid is the value
at that object of the pointed presheaf at that place.  So the comparison takes an initial spectrum
object, all of whose places are zero, to a terminal presheaf of spectra.

## Main results

* `ComplementaryLemmas.isHomTerminal_terminalPresheaf`: the constant presheaf at the point.
* `ComplementaryLemmas.comp_evalAt_of_ihomSwap`: the values of the comparison.
* `ComplementaryLemmas.isHomTerminal_comparison`: the image of an initial spectrum object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas

/-- The values of the constant presheaf at the point are terminal. -/
theorem isHomTerminal_evalAt_terminalPresheaf {C : SSet.{u + 1}} (k : C.op _⦋0⦌) :
    IsHomTerminal kanComplexNerve.{u} ((SSet.evalAt _ k).app _ (terminalPresheaf C)) := by
  rw [evalAt_app_diagramVertex, SSet.const_app_vertex]
  exact (congrArg (IsHomTerminal kanComplexNerve.{u}) (SpacesPoint.vertex_ext _ _ rfl)).mp
    isHomTerminal_pt.{u}

/-- The constant presheaf at the point is terminal. -/
theorem isHomTerminal_terminalPresheaf (C : SSet.{u + 1}) :
    IsHomTerminal (presheaves.{u} C) (terminalPresheaf C) :=
  have := quasicategory_infinityCategoryOfSpaces.{u}
  isHomTerminal_of_evalAt isHomTerminal_evalAt_terminalPresheaf

/-- Exchanging the arguments of a map exchanges its values. -/
theorem ihomSwap_comp_evalAt {A B Y : SSet.{u}} (a : A _⦋0⦌) (b : B _⦋0⦌) :
    ihomSwap A B Y ≫ SSet.evalAt _ b ≫ SSet.evalAt _ a = SSet.evalAt _ a ≫ SSet.evalAt _ b := by
  rw [← Category.assoc, InfinityCat.comp_evalAt, InfinityCat.comp_evalAt,
    MonoidalClosed.uncurry_natural_left, ihomSwap, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]
  ext d x
  rfl

/-- The values of a map whose composite with maps of values is an exchange. -/
theorem comp_evalAt_of_ihomSwap {A B V W X Y Z : SSet.{u}} {c : X ⟶ (ihom A).obj Z}
    {i : Z ⟶ (ihom B).obj W} {f : W ⟶ Y} {j : X ⟶ (ihom B).obj V} {g : V ⟶ (ihom A).obj Y}
    (h : c ≫ (ihom A).map (i ≫ (ihom B).map f) = j ≫ (ihom B).map g ≫ ihomSwap B A Y)
    (a : A _⦋0⦌) (b : B _⦋0⦌) : c ≫ SSet.evalAt Z a ≫ (i ≫ SSet.evalAt W b) ≫ f =
      (j ≫ SSet.evalAt V b) ≫ g ≫ SSet.evalAt Y a := by
  have := congrArg (· ≫ SSet.evalAt _ a ≫ SSet.evalAt _ b) h
  simp only [Category.assoc, ihomSwap_comp_evalAt] at this
  rw [← Category.assoc ((ihom A).map _), InfinityFoundations.map_comp_evalAt,
    ← Category.assoc ((ihom B).map g), InfinityFoundations.map_comp_evalAt, Category.assoc,
    Category.assoc, Category.assoc, InfinityFoundations.map_comp_evalAt] at this
  rw [Category.assoc, Category.assoc]
  exact this

/-- A map takes all terminal objects to terminal objects as soon as it does so for one. -/
theorem isHomTerminal_app {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y)
    {x y : X _⦋0⦌} (hx : IsHomTerminal X x) (hy : IsHomTerminal X y)
    (h : IsHomTerminal Y (F.app _ x)) : IsHomTerminal Y (F.app _ y) := by
  rw [← isStronglyFinal_iff_isHomTerminal] at hx hy h ⊢
  obtain ⟨e⟩ := hx.nonempty_edge y
  obtain ⟨I⟩ := (hy.isInvertibleEdge hx e).nonempty_invStruct
  exact h.of_edge_to (isInvertibleEdge_of_invStruct (I.map F))

/-- The comparison takes initial spectrum objects to terminal presheaves of spectra. -/
theorem isHomTerminal_comparison {D : (catPerf.{u} : SSet.{u + 1}).Subcomplex}
    (ψ : SpectralRestrictedYoneda D)
    {E : (stabilization (pointedPresheaves (D : SSet.{u + 1})) : SSet.{u + 1}) _⦋0⦌}
    (hE : IsStronglyInitial E) :
    IsHomTerminal (spectralPresheaves (D : SSet.{u + 1})) (ψ.comparison.app _ E) := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory infinityCategoryOfPointedSpaces.{u} := fullSubcomplex_isQuasicategory _
  have : Quasicategory infinityCategoryOfSpectra.{u} := fullSubcomplex_isQuasicategory _
  have := ψ.quasicategory
  have ht := isHomTerminal_terminalPresheaf (D : SSet.{u + 1})
  obtain ⟨z, hz⟩ := exists_forget_eq (terminalPresheaf (D : SSet.{u + 1}))
  have hz₀ := isZeroVertex_pointedObjects ht (hz.symm ▸ ht)
  refine isHomTerminal_of_evalAt fun b => isHomTerminal_of_evalAt_stabilization fun j =>
    ((isZeroVertex_pointedObject_iff _).2 ?_).2
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (comp_evalAt_of_ihomSwap ψ.comparison_map_ι b j) (op ⦋0⦌)) E
  have hb : IsHomTerminal kanComplexNerve.{u}
      ((pointedPresheaves.forget _ ≫ SSet.evalAt _ b).app _ z) :=
    (congrArg (fun v => IsHomTerminal _ ((SSet.evalAt _ b).app _ v)) hz).mpr
      (isHomTerminal_evalAt_terminalPresheaf b)
  have := isHomTerminal_app _ hz₀.2 (isHomTerminal_evalAt_of_isStronglyInitial hz₀ hE j) hb
  exact (congrArg (IsHomTerminal kanComplexNerve.{u}) h).mpr this

end ComplementaryLemmas
