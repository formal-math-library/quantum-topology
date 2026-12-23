/-
The glued mass of a Heegaard word is the partition function.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.TupleClasses
import Canon.Lemmas.FusionFieldTheory.Closed.HeegaardWord

/-!
# The glued mass of a splitting

The bundles on a closed manifold with a Heegaard splitting are the classes on the surface which
extend over the standard handlebody, directly and along the gluing diffeomorphism, so its partition
function is the glued mass of the word of the splitting.

## Main results

* `FusionFieldTheory.exists_handlebodyWord_gluedMass`: **the word and its mass.**
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB FiniteGauge Manifold3 Function

noncomputable section

namespace FusionFieldTheory

variable {G : Type} [Group G]

/-- A class extends over a bordism when a bundle on the bordism restricts to it. -/
theorem mem_range_classPullback_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(Y, X)) (c : BundleClass G Y) :
    c ∈ Set.range (classPullback f) ↔
      ∃ Q : PrincipalBundleB G X, IsIsomorphic (Q.pullback f) c.out := by
  constructor
  · rintro ⟨d, hd⟩
    induction d using Quotient.inductionOn with
    | _ Q => exact ⟨Q, Quotient.exact (hd.trans (Quotient.out_eq c).symm)⟩
  · rintro ⟨Q, hQ⟩
    exact ⟨Quotient.mk _ Q, (Quotient.sound hQ).trans (Quotient.out_eq c)⟩

/-- **The word and its mass.** For every genus there are a connected surface and a bordism from
the empty surface to it, realising a handlebody of that genus, such that every splitting of this
genus is the word of a diffeomorphism of the surface, and the glued mass along the inverse of this
diffeomorphism is the partition function of the manifold. -/
theorem exists_handlebodyWord_gluedMass (g : ℕ) :
    ∃ (L : ClosedOrientedManifold 2) (W : BordismB (ClosedOrientedManifold.empty 2) L),
      (PathConnectedSpace W.carrier ∧ PathConnectedSpace L.carrier ∧
        ∀ y, Surjective (FundamentalGroup.map W.outEnd y)) ∧
      (∀ w, ∃ γ : Fin g → FundamentalGroup W.carrier w, ∀ (G : Type) [Group G],
        Bijective fun (β : FundamentalGroup W.carrier w →* G) i => β (γ i)) ∧
      (∃ (D : ClosedOrientedManifold 3) (H : Set D.carrier)
          (j : W.carrier → D.toBordism.carrier), IsSmoothHandlebody g H ∧
        IsOutgoingRegion (Manifold.OverHalfSpace.orientation 3 D.orientation) H W j) ∧
      ∀ (M : ClosedOrientedManifold 3) (H₁ H₂ : Set M.carrier),
        IsSmoothHeegaardSplitting g H₁ H₂ →
          ∃ (φ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hφ : L.orientation.Preserves L.orientation φ),
            ((Hom.mk W : ClosedOrientedManifold.empty 2 ⟶ L) ≫
                (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom ≫ Hom.mk W.reverse) =
              Hom.mk M.toBordism ∧
            ∀ (G : Type) [Group G] [Finite G],
              gluedMass G W (ContinuousMap.mk φ.symm φ.symm.continuous) =
                FiniteGauge.partitionFunction G M.carrier := by
  obtain ⟨L, W, hW, hfree, hreg, hsplit⟩ := exists_handlebodyWord g
  refine ⟨L, W, hW, hfree, hreg, fun M H₁ H₂ h => ?_⟩
  obtain ⟨φ, hφ, hword, hmass⟩ := hsplit M H₁ H₂ h
  refine ⟨φ, hφ, hword, fun G _ _ => ?_⟩
  let ψ : C(L.carrier, L.carrier) := φ.toHomeomorph
  let θ : C(L.carrier, L.carrier) := ContinuousMap.mk φ.symm φ.symm.continuous
  have hψθ : ψ.comp θ = ContinuousMap.id _ := ContinuousMap.ext φ.apply_symm_apply
  have hθψ : θ.comp ψ = ContinuousMap.id _ := ContinuousMap.ext φ.symm_apply_apply
  have hout : ∀ c : BundleClass G L.carrier,
      classMass c = c.out.mass := fun c => by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  rw [hmass G]
  refine finsum_mem_congr (Set.ext fun c => ?_) fun c _ => hout c
  rw [Set.mem_inter_iff, Set.mem_preimage, extendingClasses, mem_range_classPullback_iff,
    Set.mem_ofPred_eq, ← mem_range_classPullback_iff (W.outEnd.comp ψ)]
  refine and_congr_right fun _ => ⟨fun ⟨d, hd⟩ => ⟨d, ?_⟩, fun ⟨d, hd⟩ => ⟨d, ?_⟩⟩
  · rw [← classPullback_comp, hd, classPullback_comp, hθψ, classPullback_id]
  · rw [← hd, classPullback_comp, ContinuousMap.comp_assoc, hψθ, ContinuousMap.comp_id]

end FusionFieldTheory
