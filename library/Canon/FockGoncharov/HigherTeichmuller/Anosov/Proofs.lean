/-
Labourie's theorem: proof.
-/
import Canon.FockGoncharov.HigherTeichmuller.Anosov.Statements
import Canon.FockGoncharov.HigherTeichmuller.Positive.Proofs.CellComponent
import Canon.Lemmas.GarsideBaxter.Anosov.PositiveRep

/-!
# Hitchin representations are Borel–Anosov

The classes of the positive homomorphisms of a closed surface group form a component of the space
of all classes, which contains those of the Fuchsian ones, so every Hitchin representation is
positive; and a positive representation of a cocompact group is Borel–Anosov.
-/

open GarsideBaxter.HigherTeichmuller

namespace FockGoncharov

/-- **Labourie's theorem**: Hitchin representations are Borel–Anosov.

Route: not Labourie's deformation argument, but the positivity of Fock and Goncharov.
* The fundamental group acts cocompactly
  (`GarsideBaxter.HigherTeichmuller.isCocompactRep_fundamentalGroup`).
* Positive representations contain the Fuchsian ones
  (`GarsideBaxter.HigherTeichmuller.isPositiveRep_fuchsianLift`) and their classes form a connected
  component (`GarsideBaxter.HigherTeichmuller.connectedComponent_isPositiveRep_fundamentalGroup`),
  as they are closed and open among all homomorphisms
  (`GarsideBaxter.HigherTeichmuller.isClosed_setOf_isPositiveRep`,
  `GarsideBaxter.HigherTeichmuller.isOpen_setOf_isPositiveRep`); so a Hitchin representation is
  positive.
* A positive representation of a cocompact group is Borel–Anosov
  (`GarsideBaxter.Anosov.isBorelAnosov_of_isPositiveRep`): the image of a long word is a product of
  boundedly many fixed matrices and linearly many totally positive ones
  (`GarsideBaxter.Anosov.exists_coding`, `GarsideBaxter.Anosov.exists_frames`), whose contraction
  gives the linear growth of the gaps (`GarsideBaxter.Anosov.isBorelAnosov_of_chains`).
Departures: openness of the Anosov condition, hyperconvex Frenet curves and the equivalence with the
definition by the geodesic flow are not used. That word length and displacement are comparable is
part of `GarsideBaxter.Anosov.exists_coding`. -/
theorem hitchinRep_isBorelAnosov_proved {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S)
    (gens : Finset (FundamentalGroup S x₀))
    (hgens : Subgroup.closure (gens : Set (FundamentalGroup S x₀)) = ⊤)
    {m : ℕ} (hm : 2 ≤ m) (ρ : FundamentalGroup S x₀ →* RealPGL m) (hρ : IsHitchinRep ρ) :
    IsBorelAnosov (gens : Set (FundamentalGroup S x₀)) ρ := by
  obtain ⟨-, ρ₀, h₀, hmem⟩ := hρ
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_fundamentalGroup hS (one_le_two.trans hg) x₀ h₀
  exact GarsideBaxter.Anosov.isBorelAnosov_of_isPositiveRep h₀ hC hcov gens.finite_toSet hgens
    (((connectedComponent_isPositiveRep_fundamentalGroup hS hg x₀ hm h₀ (P := fun _ => True)
      (fun _ _ => trivial) _ (isPositiveRep_fuchsianLift m ρ₀)).1 ρ trivial).1
        (isPreconnected_connectedComponentIn.subset_connectedComponent
          (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hmem⟩)) hmem))

end FockGoncharov
