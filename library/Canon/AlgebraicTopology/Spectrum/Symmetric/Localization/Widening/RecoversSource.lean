import Canon.AlgebraicTopology.Spectrum.Symmetric.Localization.Sanity

open CategoryTheory MonoidalCategory Equiv FinInjOmega
universe v u v' u'
namespace SymmetricSpectrum.Sanity

/-- For injections `α : p → p'` and `β : q → q'` (not only permutations), `α + β` is the block sum
(the map in `IPairing.naturality`; for `selfMapPairing` it gives `Z(h, α + β)`): `α` on the first
block, `β` on the second, shifted past `p'`. Stated jointly for `i : Fin p` and `j : Fin q`: it says
nothing when `p = 0` or `q = 0`.
See more: Schwede, Symmetric spectra, Construction 6.52.
Catalogue: ht-con-pairing-of-localizations. -/
theorem sum_apply_of_injective {p p' q q' : ℕ} (α : FinitePart.of p ⟶ FinitePart.of p')
    (β : FinitePart.of q ⟶ FinitePart.of q') (i : Fin p) (j : Fin q) :
    (show Fin (p + q) ↪ Fin (p' + q') from (FinitePart.sum α β).hom) (Fin.castAdd q i) =
        Fin.castAdd q' ((show Fin p ↪ Fin p' from α.hom) i) ∧
      (show Fin (p + q) ↪ Fin (p' + q') from (FinitePart.sum α β).hom) (Fin.natAdd p j) =
        Fin.natAdd p' ((show Fin q ↪ Fin q' from β.hom) j) := by
  constructor
  · change finSumFinEquiv (Sum.map (show Fin p ↪ Fin p' from α.hom)
      (show Fin q ↪ Fin q' from β.hom) (finSumFinEquiv.symm (Fin.castAdd q i))) = _
    simp only [finSumFinEquiv_symm_apply_castAdd, Sum.map_inl, finSumFinEquiv_apply_left]
  · change finSumFinEquiv (Sum.map (show Fin p ↪ Fin p' from α.hom)
      (show Fin q ↪ Fin q' from β.hom) (finSumFinEquiv.symm (Fin.natAdd p j))) = _
    simp only [finSumFinEquiv_symm_apply_natAdd, Sum.map_inr, finSumFinEquiv_apply_right]

end SymmetricSpectrum.Sanity
