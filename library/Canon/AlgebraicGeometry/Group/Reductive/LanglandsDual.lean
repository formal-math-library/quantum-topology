import Canon.Algebra.Lie.LanglandsDual.Basic
import Canon.AlgebraicGeometry.Group.Reductive.Pinning

namespace HopfAlgebra.SplitReductiveGroup

variable {k k' : Type*} [CommRing k] [CommRing k'] {H H' : Type*} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k' H'] {ι ι' X Y X' Y' : Type*} [Finite ι] [Finite ι']
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] [Module.Finite ℤ X'] [Module.Finite ℤ Y']

/-- `Gv = Ǧ` is a Langlands dual group of `G`: the root datum of `Ǧ` is isomorphic to the dual
root datum of `G` (characters and cocharacters, roots and coroots exchanged).

See more: Raskin, *W-algebras and Whittaker categories*, §7.5, unnumbered.
Catalogue: rt-def-langlands-dual-group-18. -/
def IsLanglandsDual (G : SplitReductiveGroup k H ι X Y)
    (Gv : SplitReductiveGroup k' H' ι' X' Y') : Prop :=
  G.rootDatum.IsLanglandsDual Gv.rootDatum

/-- The pinning `pv` of `Ǧ` is Langlands dual to the pinning `p` of `G`: an isomorphism of the
root datum of `Ǧ` with the dual root datum of `G` carries the base of `pv` (the Borel `B̌`) onto
the flipped base `p.base.flip` (the simple coroots of `G`).

See more: Raskin, *W-algebras and Whittaker categories*, §7.5, unnumbered.
Catalogue: rt-def-langlands-dual-group-18. -/
def Pinning.IsLanglandsDual {G : SplitReductiveGroup k H ι X Y}
    {Gv : SplitReductiveGroup k' H' ι' X' Y'} (p : G.Pinning) (pv : Gv.Pinning) : Prop :=
  ∃ e : RootPairing.Equiv Gv.rootDatum G.rootDatum.flip,
    ∀ i, i ∈ pv.base.support ↔ e.indexEquiv i ∈ p.base.flip.support

end HopfAlgebra.SplitReductiveGroup
