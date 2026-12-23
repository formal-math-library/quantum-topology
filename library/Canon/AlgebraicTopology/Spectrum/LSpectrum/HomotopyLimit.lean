import Canon.AlgebraicTopology.Spectrum.LSpectrum.HomotopyColimit
import Canon.AlgebraicTopology.Spectrum.LSpectrum.Realization

universe w u v

open CategoryTheory Limits Opposite

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  {𝒟 : Type w} [SmallCategory 𝒟]

/-- The *homotopy limit* `holim E = Tot C^•(E, 𝒟, ∗)` of a contravariant diagram of spectra
`E : 𝒟ᵒᵖ ⥤ S_A`, `𝒟` small: the totalization `∫_q F(Δ^q₊, C^q)` (`Spectrum.totalization`, for the
cotensoring `F(K₊, X) = X^K` of spectra by the compact simplices `|Δ^q|`) of the two-sided cobar
construction `C^q(E, 𝒟, ∗) = ∏_{f_q → ⋯ → f₀} E(f_q)` (`Functor.cobarConstruction`), the point-set
construction dual to `hocolim D = |B_•(∗, 𝒟, D)|`. The products over the strings of `𝒟` and the
end over `Δ` are assumed to exist (spectra are complete).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §X.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definitions 19.5, 19.6; (6.9), Proposition 7.10.
Catalogue: ht-def-homotopy-limit-3. -/
noncomputable def Spectrum.holim [HasProducts.{w} (Spectrum.{u, v} A)]
    [HasLimitsOfSize.{0, 0} (Spectrum.{u, v} A)] (E : 𝒟ᵒᵖ ⥤ Spectrum.{u, v} A) :
    Spectrum.{u, v} A :=
  Spectrum.totalization A E.cobarConstruction

end CoordinateFree
