import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups

open CategoryTheory Limits OnePoint

noncomputable section

universe u

namespace SymmetricSpectrum

/-- The dot action `· : π̂_k X × πˢ_l → π̂_{k+l} X`, biadditive, with `[f]·[g] = (-1)^{nl}[f·g]`
for `f : S^{k+n} → Xₙ`, `g : S^{l+m} → Sᵐ`, `f·g = σᵐ ∘ (f ∧ g) : S^{k+n+l+m} → Xₙ₊ₘ`.
The law determines `dot`; its existence (well-definedness) is Schwede's Example 1.11.
This structure is a specification of the pairing (1.12) on the naive homotopy groups only, not
the operation itself: a term is a biadditive `dot` obeying the law. The sign is written
`(-1)^(n·|l|)`, of the same parity as `(-1)^{nl}`. For every pair of representatives a cube
`f·g` exists, so the law applies to every pair of classes and the structure has at most one term.
Not claimed: a term of the structure (none is built), associativity of the action,
the ring structure of the stable stems and its unit, `stableStem` as `π̂_*` of the sphere spectrum,
or the action on the true homotopy groups.
See more: Schwede, Symmetric spectra, Example 1.11.
Catalogue: ht-con-module-structure-of-x-over-the-stable-homotopy-ring-s. -/
structure StableStemAction (X : SymmetricSpectrum.{u}) where
  /-- The pairing `π̂_k X × πˢ_l → π̂_{k+l} X`, additive in each variable. -/
  dot (k l : ℤ) : X.naiveHomotopyGroup k →+ stableStem l →+ X.naiveHomotopyGroup (k + l)
  /-- `[f] · [g] = (-1)^{nl} [σᵐ ∘ (f ∧ g)]`, `f` at level `n`, `g` at level `m`. -/
  dot_class (k l : ℤ) (j j' : ℕ)
    (p : GenLoop (Fin (k.toNat + j + 2)) (X.X ((-k).toNat + j + 2)) (X.base _))
    (q : GenLoop (Fin (l.toNat + j' + 2)) (sphere ((-l).toNat + j' + 2)) ∞)
    (r : GenLoop (Fin (k.toNat + j + 2 + (l.toNat + j' + 2)))
      (X.X ((-k).toNat + j + 2 + ((-l).toNat + j' + 2))) (X.base _))
    (hr : ∀ t, r t = iterStructureMap X.base X.σ _ _ (p fun i => t (Fin.castAdd _ i))
      (q fun i => t (Fin.natAdd _ i))) :
    dot k l (colimit.ι (X.naiveLevels k) j (Additive.ofMul ⟦p⟧))
        (colimit.ι (stableStemLevels l) j' (Additive.ofMul ⟦q⟧)) =
      (-1 : ℤ) ^ (((-k).toNat + j + 2) * l.natAbs) • X.naiveClass (k + l)
        (d := k.toNat + j + 2 + (l.toNat + j' + 2))
        (e := (-k).toNat + j + 2 + ((-l).toNat + j' + 2)) (by omega) (by omega) ⟦r⟧

end SymmetricSpectrum
