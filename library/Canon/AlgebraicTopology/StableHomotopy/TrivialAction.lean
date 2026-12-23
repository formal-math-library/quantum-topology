import Canon.AlgebraicTopology.StableHomotopy.Equivariant

/-!
# The trivial action on the homotopy categories

Giving a spectrum the trivial action of a topological group `G` is a functor `S ⥤ Sh_G` from
spectra to naive `G`-spectra (Freed–Hopkins §6.2.1). It takes weak equivalences of spectra to
Borel weak equivalences, and so it passes to the homotopy categories: this file defines the
resulting functor `ho S ⥤ ho Sh_G`. For a compact Lie group its right adjoint is the functor of
homotopy fixed points of the same section.

## Main definitions

* `Action.trivialHomotopyFunctor G`: the functor `ho S ⥤ ho Sh_G` induced by the trivial action.
-/

universe u

open CategoryTheory

/-- The trivial-action functor `S ⥤ Sh_G`, followed by the universal functor `Sh_G ⥤ ho Sh_G`,
takes the weak equivalences of spectra to isomorphisms: a weak equivalence of spectra is a Borel
weak equivalence of the spectra with the trivial action. -/
theorem GSpectrum.isInvertedBy_trivial_comp_toBorelHomotopyCategory (G : Type u) [Group G]
    [TopologicalSpace G] :
    SequentialSpectrum.weakEquivalences.{u}.IsInvertedBy
      (GSpectrum.trivial G ⋙ GSpectrum.toBorelHomotopyCategory G) :=
  fun _ _ f hf =>
    MorphismProperty.Q_inverts (GSpectrum.borelWeakEquivalences G) ((GSpectrum.trivial G).map f) hf

/-- The functor `ho S ⥤ ho Sh_G` that the trivial action induces on the homotopy categories, the
first functor of Freed–Hopkins §6.2.1 (induced by `S → Sh_G`): the functor out of the localization
`ho S` obtained from the trivial-action functor `S ⥤ Sh_G`
followed by the universal functor `Sh_G ⥤ ho Sh_G`, a composite that inverts the weak
equivalences of spectra. It sends the class of a spectrum `X` to the class of `X` with every
element of `G` acting by the identity, and the class of a map of spectra to the class of the
same map, regarded as equivariant.

See more: freed-hopkins-reflection-positivity-invertible-phases p.45
Convention: this is the section's first functor, `ho S → ho Sh_G` induced by `S → Sh_G`, to which, in the source, the fixed point and orbit functors defined after it are adjoint (`G` compact Lie); neither of those is defined here. `G` is any group with a topology, a generalisation of a compact Lie group. -/
noncomputable def Action.trivialHomotopyFunctor (G : Type u) [Group G] [TopologicalSpace G] :
    SequentialSpectrum.HomotopyCategory.{u} ⥤ GSpectrum.BorelHomotopyCategory.{u} G :=
  Localization.Construction.lift (GSpectrum.trivial G ⋙ GSpectrum.toBorelHomotopyCategory G)
    (GSpectrum.isInvertedBy_trivial_comp_toBorelHomotopyCategory G)
