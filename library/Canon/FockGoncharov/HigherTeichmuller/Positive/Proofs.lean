/-
Positive representations of closed surface groups form the Hitchin component: the proof.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive.Proofs.CellComponent
import Canon.FockGoncharov.HigherTeichmuller.Positive.Statements
import Canon.Lemmas.FurtherTheory.HitchinComponent
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.ComponentOrder
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.CyclicOrder
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Closed

/-!
# Positive representations and the Hitchin component: proof

The proof of `FockGoncharov.mem_hitchinComponent_iff_isPositiveRep`.
-/

open GarsideBaxter.HigherTeichmuller
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace FockGoncharov

/-- **Positive representations form the Hitchin component.**

Route: the scheme of Fock–Goncharov for their Theorem 1.15. The positive homomorphisms contain the
Fuchsian ones (their Corollary 7.2; `GarsideBaxter.HigherTeichmuller.isPositiveRep_fuchsianLift`)
and are reductive, their elements having real eigenvalues of distinct size (their Theorem 1.13;
`GarsideBaxter.HigherTeichmuller.isAdReductive_of_isPositiveRep_fundamentalGroup`). Their classes
are connected (their Theorem 7.6): for cutting and gluing along a loop (their Theorem 1.16) there
stands one cut along a closed geodesic of a model surface, with the coordinates of a polygon
(`GarsideBaxter.HigherTeichmuller.cellHom`,
`GarsideBaxter.HigherTeichmuller.nonempty_cellParam_homeomorph`,
`GarsideBaxter.HigherTeichmuller.connectedComponent_isPositiveRep_fundamentalGroup`). So they are a
component, and it is the Hitchin component (`FurtherTheory.hitchinComponent_eq_of_forall`). The
endpoints are countable, one attracting point for each deck transformation, and two structures have
the boundary map `GarsideBaxter.HigherTeichmuller.exists_boundaryHomeomorphism`, which keeps the
order when they lie in one component
(`GarsideBaxter.HigherTeichmuller.exists_orderedBoundaryHomeomorphism`). Departures: openness is
proved directly, by limit maps near a positive homomorphism
(`GarsideBaxter.HigherTeichmuller.isOpen_setOf_isPositiveRep`); closedness holds among all
homomorphisms, by a bound below on the root gaps, which makes the limit map transversal
(`GarsideBaxter.HigherTeichmuller.isClosed_setOf_isPositiveRep`), so their Lemmas 7.7 to 7.9 and the
irreducibility of Hitchin representations (Labourie, Lemma 10.1) are not used; the independence of
the hyperbolic structure is proved with the boundary map of two structures
(`GarsideBaxter.HigherTeichmuller.isPositiveRep_congr`), one structure coming from a Fuchsian model
of the surface (`GarsideBaxter.HigherTeichmuller.exists_isHyperbolicHolonomy`). Hitchin's theorem is
not used. -/
theorem mem_hitchinComponent_iff_isPositiveRep_proved {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S) {m : ℕ} (hm : 2 ≤ m)
    (ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)) (h₀ : IsDiscreteFaithful ρ₀) :
    let H : Set (ConjClassSpace fun _ : FundamentalGroup S x₀ →* RealPGL m => True) :=
      hitchinComponent x₀ m
    let e := OnePoint.equivProjectivization ℝ
    (geodesicEndpoints ρ₀).Countable ∧
      (∀ (γ : FundamentalGroup S x₀) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ →
        ∀ x ∈ geodesicEndpoints ρ₀, M • x ∈ geodesicEndpoints ρ₀) ∧
      (∀ (ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ)) (h₁ : IsDiscreteFaithful ρ₁),
        ∃ h : ℙ ℝ (Fin 2 → ℝ) ≃ ℙ ℝ (Fin 2 → ℝ),
          h '' geodesicEndpoints ρ₀ = geodesicEndpoints ρ₁ ∧
          (∀ (γ : FundamentalGroup S x₀) (M N : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ →
            (N : PSL(2, ℝ)) = ρ₁ γ → ∀ x, h (M • x) = N • h x) ∧
          (∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), IsCyclicallyOrdered x →
            IsCyclicallyOrdered (h ∘ x)) ∧
          (conjClass ρ₁ h₁ ∈ connectedComponent (conjClass ρ₀ h₀) → ∀ a b c, sbtw a b c →
            sbtw (e.symm (h (e a))) (e.symm (h (e b))) (e.symm (h (e c))))) ∧
      IsConnected H ∧
      (∀ ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ), IsDiscreteFaithful ρ₁ →
        connectedComponent (conjClass (fuchsianLift m (pslToPGL.comp ρ₁)) trivial) = H) ∧
      ∀ ρ : FundamentalGroup S x₀ →* RealPGL m,
        (conjClass ρ trivial ∈ H ↔ FockGoncharov.IsPositiveRep ρ) ∧
          (FockGoncharov.IsPositiveRep ρ ↔ ∃ Ψ, IsPositiveEquivariantMap ρ₀ ρ Ψ) ∧
          (FockGoncharov.IsPositiveRep ρ → ∀ a : RealPGL m,
            FockGoncharov.IsPositiveRep ((MulAut.conj a).toMonoidHom.comp ρ)) := by
  intro H e₀
  have hcoc := fun {ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ)} =>
    isCocompactRep_fundamentalGroup hS (one_le_two.trans hg) x₀ (ρ₀ := ρ₁)
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x₀
  have : Countable (Surface.surfaceGroup g) := (PresentedGroup.mk_surjective _).countable
  have : Countable (FundamentalGroup S x₀) := e.injective.countable
  refine ⟨?_, fun γ M hM x hx => GarsideBaxter.Anosov.smul_mem_endpoints hM hx, fun ρ₁ h₁ => ?_,
    ?_⟩
  · refine (Set.countable_iUnion fun γ => Set.Subsingleton.countable (fun x hx y hy =>
      IsAttracting.unique hx hy) : (⋃ γ, {x | IsAttracting ρ₀ γ x}).Countable).mono ?_
    intro x hx
    obtain ⟨γ, -, hγ⟩ := mem_geodesicEndpoints_iff.1 hx
    exact Set.mem_iUnion.2 ⟨γ, hγ⟩
  · by_cases hcomp : conjClass ρ₁ h₁ ∈ connectedComponent (conjClass ρ₀ h₀)
    · obtain ⟨h, -, -, hequiv, -, hG, ho⟩ :=
        exists_orderedBoundaryHomeomorphism (fun _ => hcoc) h₀ h₁ hcomp
      exact ⟨h, hG, hequiv, fun n x => Or.imp (ho n x) (ho n _), fun _ a b c =>
        sbtw_of_isInPositiveOrder ho⟩
    obtain ⟨h, -, -, hequiv, -, hG, hord⟩ :=
      exists_boundaryHomeomorphism h₀ (hcoc h₀) h₁ (hcoc h₁)
    refine ⟨h, hG, hequiv, fun n x hx => ?_, fun h => (hcomp h).elim⟩
    rcases hord with ho | ho <;> rcases hx with hx | hx
    · exact .inl (ho n x hx)
    · exact .inr (ho n _ hx)
    · exact .inr (ho n x hx)
    · exact .inl (by simpa [Function.comp_def] using ho n _ hx)
  obtain ⟨hmem, -⟩ := connectedComponent_isPositiveRep_fundamentalGroup hS hg x₀ hm h₀
    (P := fun _ => True) (fun _ _ => trivial) _ (isPositiveRep_fuchsianLift m ρ₀)
  have hcomp := fun (ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ)) (h₁ : IsDiscreteFaithful ρ₁) =>
    (connectedComponent_eq ((hmem _ trivial).2
      ((isPositiveRep_iff_of_isDiscreteFaithful hS (by omega) x₀ h₀ h₁ _).2
        (isPositiveRep_fuchsianLift m ρ₁)))).symm
  have hH : H = _ := FurtherTheory.hitchinComponent_eq_of_forall hS hg hcomp (fun ρ hρ =>
    isAdReductive_of_isPositiveRep_fundamentalGroup hS (by omega) x₀ h₀ ((hmem ρ trivial).1 hρ)) h₀
  have hpos : ∀ ρ, conjClass ρ trivial ∈ H ↔ FockGoncharov.IsPositiveRep ρ := fun ρ =>
    hH ▸ (hmem ρ trivial).trans (isPositiveRep_iff_of_isOfType hS hg x₀ h₀ ρ).symm
  refine ⟨hH ▸ isConnected_connectedComponent, hH ▸ hcomp, fun ρ => ⟨hpos ρ,
    isPositiveRep_iff_exists_isPositiveEquivariantMap hS hg x₀ h₀ ρ, fun hρ a => (hpos _).1 ?_⟩⟩
  have he : conjClass (P := fun _ => True) ρ trivial =
      conjClass ((MulAut.conj a).toMonoidHom.comp ρ) trivial :=
    Quotient.sound ⟨a, fun γ => rfl⟩
  exact he ▸ (hpos ρ).2 hρ

end FockGoncharov
