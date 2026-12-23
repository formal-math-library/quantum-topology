/-
No tower bounds together with a solution of the next level.
-/
import Canon.Knot.Solvable.Proofs.Rank.Independence
import Canon.Lemmas.TopologicalTheories.Rank.Assembly.Obstruction
import Canon.Lemmas.TopologicalTheories.Rank.Linking.LoopCocycle
import Canon.Lemmas.TopologicalTheories.Rho.Transport

/-!
# The obstruction from the closed model

A solution of level `n.5` and a tower on one space have a closed model.  There the signature
argument contradicts the survival of the meridians.

## Main results

* `FarTopology.Rank.towerObstruction`: the obstruction.
-/

open CategoryTheory AlgebraicTopology GroupRing TopologicalFour TopologicalFour.LTwo
open TopologicalFour.InfiniteRank TopManifold TopManifold.IsEquivariantL2Signature
open TopManifold.IsRhoInvariant

noncomputable section

namespace FarTopology.Rank

/-- **The obstruction**, from the closed models, the classes of the bases, the depth step and the
equality of the signatures of closed four-manifolds. -/
theorem towerObstruction {n : ℕ}
    (hmodel : ∀ {M V W : Type} [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
      {iV : C(M, V)} {iW : C(M, W)} {zW : singularChain W 4} {N : ℕ} {w : Fin N → ℕ}
      {s : Fin N → ℤ} [PathConnectedSpace M],
      TopManifold.IsSolution (2 * n + 1) iV → IsTower n w s iW zW →
      (∃ (m : M) (χ : FundamentalGroup M m →* Multiplicative ℤ), χ ≠ 1) →
      ∃ (zV : singularChain V 4) (Y : Type) (_ : TopologicalSpace Y), CompactSpace Y ∧ T2Space Y ∧
        SecondCountableTopology Y ∧ PathConnectedSpace Y ∧ IsRelativeFundamentalCycle zV ∧
          Nonempty (ClosedModel iV iW zV zW Y))
    (hclassesOf : HasBaseClasses n)
    (hstep : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      [SecondCountableTopology Y] [PathConnectedSpace Y],
      (∀ x : Y, ∃ Φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source) →
      ∀ {z : singularChain Y 4}, IsLocallyGenerating z →
        HasDepthStep z n fun e => HasFamilies z n e)
    (hclosed : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      [SecondCountableTopology Y],
      (∀ x : Y, ∃ Φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source) →
      ∀ {z : singularChain Y 4}, IsLocallyGenerating z →
      ∀ (Γ : Type) [Group Γ], Group.IsPolyTorsionFreeAbelian Γ →
      ∀ a : singularCochain Y Γ 1, IsGroupCocycle a →
      ∃ σ, HasPairingSignature (Rho.cocyclePairing a z ∅) σ ∧
        HasPairingSignature (Rho.cocyclePairing (fun _ => (1 : Γ)) z ∅) σ) :
    TowerObstruction n := by
  intro M V W _ _ _ iV iW zW N j s hV hW hM hE hs x₀ hsame
  obtain ⟨m, ⟨E⟩⟩ := hE
  obtain ⟨zV, Y, tY, hY₁, hY₂, hY₃, hY₄, hzV, ⟨S⟩⟩ := hmodel hV hW
    ⟨m, E.toMonoidHom.comp Abelianization.of, fun h => one_ne_zero (α := ℤ) <| by
      obtain ⟨g, hg⟩ := (E.surjective.comp (QuotientGroup.mk_surjective)) (Multiplicative.ofAdd 1)
      exact congrArg Multiplicative.toAdd (hg.symm.trans (DFunLike.congr_fun h g))⟩
  refine false_of_closedModel S hV hzV ⟨m, ⟨E⟩⟩ hW hs hclassesOf
    (hstep S.exists_chart S.isLocallyGenerating) (hclosed S.exists_chart S.isLocallyGenerating)
    (fun y φ => ?_) x₀ hsame
  obtain ⟨a, ha, hφ⟩ := Twisted.exists_cocycle_of_hom y φ
  exact ⟨a, Rho.isGroupCocycle_of_isCocycle ha,
    fun γ => (congrArg a (Rho.pathSimplex_eq_ofPath γ)).trans (hφ γ)⟩

end FarTopology.Rank

end
