/-
The framed cobracket of a planar surface and central Jacobians: statement.
-/
import Canon.GoldmanTuraev.Expansion.Basic
import Canon.GoldmanTuraev.KashiwaraVergne
import Canon.FurtherTheorems.GoldmanTuraev.Expansions

/-!
# The framed cobracket and central Jacobians

* `FurtherTheorems.GoldmanTuraev.framedCobracket_eq_divCobracket_iff`: the expansion of a tangential
  automorphism `F` that solves the first Kashiwara–Vergne equation carries the framed cobracket of a
  planar surface to the cobracket `δ^alg` of cyclic words exactly when the Jacobian of `F⁻¹` is
  central.
-/

noncomputable section

namespace FurtherTheorems.GoldmanTuraev

open KV GradedCompletion _root_.GoldmanTuraev

/-- **The framed cobracket and central Jacobians.**  Let `γ₁, …, γₙ` be a standard system of loops
of a genus zero surface with `n + 1` boundary circles, and let `F = exp u` in `TAut(Lₙ)` satisfy
`F(x₁ + ⋯ + xₙ) = log (e^{x₁} ⋯ e^{xₙ})`.  Let `θ_F = F⁻¹ ∘ θ^exp`, the expansion with
`γᵢ ↦ F⁻¹(e^{xᵢ})`.  Then `θ_F` carries the framed cobracket `δ⁺` of the surface to the cobracket
`δ^alg`, with equality at all pairs of cyclic words, the pairs with an empty word included, if and
only if `j(F⁻¹)` is central for the necklace bracket.  This holds if and only if `F G` satisfies the
second Kashiwara–Vergne equation for some `G` in the kernel of the action `ρ` on series; these
products `F G = exp w` are the elements of `TAut(Lₙ)` that act as `F` does.  In particular it holds
whenever `F` solves the Kashiwara–Vergne problem.

Catalogue: qt-thm-w-part-goldman-turaev-kashiwara-vergne-1

See more: akkn-goldman-turaev-lie p.36
Convention: an element `F = exp u` of `TAut(Lₙ)` is given by the tuple `u`; the products `F G` with `G` in the kernel of `ρ` are the elements `exp w` with the same action on series as `F`, `tanExp w = tanExp u`. -/
theorem framedCobracket_eq_divCobracket_iff (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (P : PlanarSurface n) (γ : Fin n → P.Pi) (hγ : P.IsStandardSystem γ)
    (u : ↥(tangentialDerivations K n)) (hu : tanExp u.1 (∑ i, Ass.gen i) = bchList n) :
    ∃ f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n),
      (∀ i, tangentialExpansion hγ u (γ i) = tanExp (-u.1) (exp (Ass.gen i))) ∧
      IsInducedMap (tangentialExpansion hγ u) f ∧
      (CarriesFramedCobracket γ (tangentialExpansion hγ u) f divCobracket ↔
        ∀ a, necklaceBracket (jacobian (-u.1)) a = 0) ∧
      (CarriesFramedCobracket γ (tangentialExpansion hγ u) f divCobracket ↔
        ∃ w : ↥(tangentialDerivations K n), tanExp w.1 = tanExp u.1 ∧ HasDufloFunction w.1) ∧
      (IsKVSolution u.1 → CarriesFramedCobracket γ (tangentialExpansion hγ u) f divCobracket) :=
  sorry

end FurtherTheorems.GoldmanTuraev

end
