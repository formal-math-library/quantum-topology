/-
A lifted triangulation has no bad pattern.
-/
import Canon.Bridge.Proofs.EquivariantSphere.DeckTranslation
import Canon.Bridge.Proofs.EquivariantSphere.LiftedComplex
import Canon.Bridge.Proofs.EquivariantSphere.Straighten
import Canon.Bridge.Proofs.EquivariantSphere.Touching
import Canon.Bridge.Proofs.EquivariantSphere.Translation
import Canon.Lemmas.Manifold3.EquivariantSphere.Finish

/-!
# No bad pattern over an irreducible base

If bad patterns admit the exchange and one with a returning arc has a lighter one, a least one is
straightened; its translates are then equal or disjoint, and descent contradicts the
irreducibility of the base.

## Main results

* `EquivariantSphere.LiftedComplex.not_isBadPattern`
-/

open Set Topology Geometry

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E} {φ : K.Polyhedron ≃ₜ M}
  {p : X → M} {V : Type*} [LinearOrder V]

/-- **No bad pattern.** -/
theorem LiftedComplex.not_isBadPattern (L : LiftedComplex K φ p V) [T2Space M]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (hp : IsCoveringMap p)
    (hirr : Manifold3.IsIrreducible M)
    (h2 : ∀ (x : M) (a : FundamentalGroup M x), a * a = 1 → a = 1)
    (hall : ∀ τ, IsTrace L.tets τ → HasBadFill L.tets τ → ∀ q r,
      IsFillData L.tets τ q r → IsBadSphere L.tets (fill L.tets τ q r))
    (hexch : HasExchange (IsBadPattern L.tets))
    (hret : ∀ (K' : TetraComplex V) (P : K'.Pattern), IsBadPattern L.tets K' P →
      ¬ HasNoReturn P → ∃ (L' : TetraComplex V) (Q : L'.Pattern),
        IsBadPattern L.tets L' Q ∧ Q.weight < P.weight)
    {K' : TetraComplex V} {P : K'.Pattern} : ¬ IsBadPattern L.tets K' P := by
  intro hP
  have hT := L.isManifoldComplex
  obtain ⟨_, P₀, u, hleast, hR, hc⟩ := exists_isLeastPlaced_mod hT.card_eq hT.finite_star
    L.isColourable L.exists_translation_mem (C := IsBadPattern L.tets) (fun _ _ h => h.1)
    (fun _ _ _ _ hfit hf hfull h => isBadPattern_carry hfit hf hfull h) ⟨K', P, hP⟩
    (fun K₁ P₁ h₁ hle => ⟨by_contra fun hn => by
      obtain ⟨L', Q, hQ, hlt⟩ := hret K₁ P₁ h₁ hn
      exact hlt.not_ge (hle L' Q hQ), h₁.2.1⟩)
  obtain ⟨hτ, -, hbad⟩ := IsBadPattern.hasBadFill_chordSet hT hleast.mem hR hleast.placing
  refine false_of_disjoint_translates hT
    (fun g hg s hs => finsetCongr_mem_of_mem_deckTranslations (h := L.homeo) (p := p) hg hs)
    (fun g hg hne w hw => translate_ne_of_mem_deckTranslations hp L.exists_mem hg hne hw)
    (fun g hg => eq_one_of_mul_self_deckTranslations hp L.exists_mem h2 hg)
    (hp.comp_homeomorph L.homeo) (fun a b hab => ?_) hirr hτ (fun g hg => ?_) (hall _ hτ hbad)
  · refine exists_mem_deckTranslations hp (fun g hg => ?_) hab
    obtain ⟨f, hf, -, hw⟩ := L.exists_translation_deck g hg
    exact ⟨f, hf, hw⟩
  · exact hleast.translate_chordSet hT.card_eq hT.finite_star L.isColourable hexch
      (fun _ _ h => h.1) (fun _ _ _ _ hfit hf hfull h => isBadPattern_carry hfit hf hfull h) hR hc
      hg.1

end EquivariantSphere

end
