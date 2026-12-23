import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Monoidal

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet

noncomputable section

namespace AlgebraicGeometry

namespace AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)

variable {Y₁ Y₂ Z : AffineScheme.{u}ᵒᵖ ⥤ Type u}

variable (k : Type u) [Field k] [∀ Y : AffineScheme.{u}ᵒᵖ ⥤ Type u, (Q.qcoh Y).Quasicategory]

/-- A first-order stand-in for the symmetric monoidal structure on `QCoh_{Sch^aft}` (`f ↦ f_*`)
obtained by passing to
adjoints: for `f : X → Z`, `f' : X' → Z'` and `g = f ×_k f'` between products, the comparison
`f_* F ⊠ f'_* F' → g_*(F ⊠ F')` obtained by passing to adjoints (`QCohSchAft.pushBox`) is
invertible, the structure maps being the `⊠` of `QCoh*`. This is the only field added here:
no associativity, symmetry or higher coherences are asked, and the `⊠` of `QCoh*` is not asked
to be an equivalence.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
structure QCohSchAftMonoidal extends Q.QCohSchAft k where
  isIso_pushBox {X X' Z Z' : SchAft k} (f : X ⟶ Z) (f' : X' ⟶ Z') {c : BinaryFan X X'}
    {d : BinaryFan Z Z'} (hc : IsLimit c) (hd : IsLimit d) (g : c.pt ⟶ d.pt)
    (hg : g ≫ d.fst = c.fst ≫ f ∧ g ≫ d.snd = c.snd ≫ f') :
    @IsIso _ (Bicategory.homCategory _ _) _ _ (toQCohSchAft.pushBox f f' c d g hg)

end AffineQCoh

end AlgebraicGeometry

end
