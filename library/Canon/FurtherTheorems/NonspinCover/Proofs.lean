/-
Semisimple field theories of dimension four on manifolds with universal covers that are not spin:
proof.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.SemisimpleInvariance
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.StablyDiffeomorphic
import Canon.Lemmas.FurtherTheorems.StableTheory.SignatureHomotopy
import Canon.FurtherTheorems.NonspinCover.Proofs.Pieces
import Canon.FurtherTheorems.NonspinCover.Proofs.Turns
import Canon.FurtherTheorems.NonspinCover.Statements

/-!
# Semisimple theories on 4-manifolds with universal covers that are not spin: proof

Connected manifolds with the same invariants are stably diffeomorphic, and semisimple theories do
not see stable diffeomorphisms.  Homotopy equivalences are treated component by component.

## Main results

* `FurtherTheorems.NonspinCover.partitionFunction_eq_proved`: the theorem.
-/

open AlgebraicTopology BordismB CategoryTheory ContinuousMap MonoidalCategory
open HandleCalculus.Wall (ClosedFour)
open FurtherTheorems.StableTheory
open scoped Manifold

universe u

noncomputable section

namespace FurtherTheorems.NonspinCover

variable {k : Type u} [Field k] {Z : TQFT 3 (ModuleCat.{u} k)} {M N : ClosedFour}

/-- Connected manifolds with the same invariants have the same value. -/
theorem partitionFunction_eq_of_sameImageClass (hZ : Z.IsSemisimple) [ConnectedSpace M.carrier]
    [ConnectedSpace N.carrier] (hM : ∀ x : M.carrier, ¬ HasSpinUniversalCover (𝓡∂ 4) x)
    (hN : ∀ x : N.carrier, ¬ HasSpinUniversalCover (𝓡∂ 4) x) {K : Type} [TopologicalSpace K]
    [PathConnectedSpace K] {c : C(M.carrier, K)} {d : C(N.carrier, K)} (hc : InjectiveOnLoops c)
    (hc' : SurjectiveOnPaths c) (hd : InjectiveOnLoops d) (hd' : SurjectiveOnPaths d)
    (hχ : eulerCharacteristic M.carrier = eulerCharacteristic N.carrier)
    (hs : ∀ s, Manifold.IsSignature 1 M.orientation s ↔ Manifold.IsSignature 1 N.orientation s)
    (h : SameImageClass M N c d) : Z.partitionFunction M = Z.partitionFunction N := by
  obtain ⟨x⟩ : Nonempty M.carrier := inferInstance
  obtain ⟨y⟩ : Nonempty N.carrier := inferInstance
  unfold TQFT.partitionFunction
  rw [TQFT.map_eq_of_isStablyDiffeomorphic_of_hasSemisimpleFusionAlgebra Z hZ.2 M N
    (isStablyDiffeomorphic_of_sameImageClass (turnBounds (hM x)) (turnBounds (hN y)) hc hc' hd hd'
      hχ hs h)]

/-- A map of path connected spaces which is one to one on fundamental groups is so on closed
curves. -/
theorem injectiveOnLoops_of_injective {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [PathConnectedSpace X] {f : C(X, K)} {x : X}
    (h : Function.Injective (FundamentalGroup.map f x)) : InjectiveOnLoops f := fun γ hγ => by
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop x γ
  refine hg.eq_one_iff_nullhomotopic.1 (h ?_)
  rw [(hg.map f).eq_one_iff_nullhomotopic.2 hγ, map_one]

/-- Connected manifolds which are homotopy equivalent with orientation have the same value. -/
theorem partitionFunction_eq_of_homotopyEquiv (hZ : Z.IsSemisimple) [ConnectedSpace M.carrier]
    (hM : ∀ x : M.carrier, ¬ HasSpinUniversalCover (𝓡∂ 4) x)
    (hN : ∀ x : N.carrier, ¬ HasSpinUniversalCover (𝓡∂ 4) x) {h : M.carrier ≃ₕ N.carrier}
    (hh : IsOrientationPreserving M N h) : Z.partitionFunction M = Z.partitionFunction N := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) M.carrier
  have : PathConnectedSpace N.carrier := h.symm.pathConnectedSpace
  have hs : ∀ s, Manifold.IsSignature 1 M.orientation s → Manifold.IsSignature 1 N.orientation s :=
    fun s hs => by
      obtain ⟨y, z, w, hy, hz, hw⟩ := hh
      rw [singularChainPush_id] at hw
      exact isSignature_of_homotopyEquiv hs h hy hz ⟨w, hw⟩
  have hid : SurjectiveOnPaths (.id N.carrier) := fun x y p => ⟨p, .refl p⟩
  refine partitionFunction_eq_of_sameImageClass hZ hM hN (c := h.toFun) (fun γ ⟨y, hy⟩ => ?_)
    (.of_comp (i := h.invFun) (hid.of_homotopic h.right_inv.symm)) (fun γ hγ => by
      rwa [ContinuousMap.id_comp] at hγ) hid
    (eulerCharacteristic_eq_of_homotopyEquiv h) (fun s => ⟨hs s, fun hs' => ?_⟩) hh
  · exact ⟨h.invFun y, (h.left_inv.comp (.refl γ)).symm.trans ((Homotopic.refl h.invFun).comp hy)⟩
  · obtain ⟨s', hs₀, -⟩ := Manifold.existsUnique_isSignature (k := 1) (by simp) M.orientation
    rwa [hs'.eq_of_compactSpace (hs s' hs₀)]

/-- Proof of `FurtherTheorems.NonspinCover.partitionFunction_eq`.

Route: as in the source, the theorem follows from two results.  The invariance of semisimple
theories under stable diffeomorphisms is
`BordismB.TQFT.map_eq_of_isStablyDiffeomorphic_of_hasSemisimpleFusionAlgebra`.  The part of Kreck's
classification of stable diffeomorphism classes which is used here is
`FurtherTheorems.StableTheory.isStablyDiffeomorphic_of_sameImageClass`; departure: it is proved without
modified surgery, from a bordism over `K` (`FurtherTheorems.StableTheory.isBordantMap_of_signature_eq`)
whose Morse functions give surgeries on pairs of points and on circles
(`FurtherTheorems.StableTheory.exists_steps`), and those on circles are confluent
(`FurtherTheorems.StableTheory.join_of_reflTransGen`).  Departure: homotopy equivalences of manifolds
with several components, on which the source is silent, are treated component by component with
`BordismB.TQFT.partitionFunction_eq_of_piece`. -/
theorem partitionFunction_eq_proved (k : Type u) [Field k] [IsAlgClosed k]
    (Z : TQFT 3 (ModuleCat.{u} k)) (hZ : Z.IsSemisimple)
    (M N : BordismB (𝟙_ (BordismB.ClosedOrientedManifold 3))
      (𝟙_ (BordismB.ClosedOrientedManifold 3)))
    (hM : ∀ x : M.carrier, ¬ HasSpinUniversalCover (𝓡∂ 4) x)
    (hN : ∀ x : N.carrier, ¬ HasSpinUniversalCover (𝓡∂ 4) x) :
    ((∃ h : M.carrier ≃ₕ N.carrier, IsOrientationPreserving M N h) →
      Z.partitionFunction M = Z.partitionFunction N) ∧
    ∀ (K : Type) [TopologicalSpace K] (c : C(M.carrier, K)) (d : C(N.carrier, K)),
      IsClassifyingMap c → IsClassifyingMap d →
      eulerCharacteristic M.carrier = eulerCharacteristic N.carrier →
      (∀ s, Manifold.IsSignature 1 M.orientation s ↔ Manifold.IsSignature 1 N.orientation s) →
      SameImageClass M N c d → Z.partitionFunction M = Z.partitionFunction N := by
  refine ⟨fun ⟨h, hh⟩ => ?_, fun K _ c d hc hd hχ hs h => ?_⟩
  · refine TQFT.partitionFunction_eq_of_piece Z (R := fun M N =>
      ((∀ x : M.carrier, ¬ HasSpinUniversalCover (𝓡∂ 4) x) ∧
        ∀ x : N.carrier, ¬ HasSpinUniversalCover (𝓡∂ 4) x) ∧
          ∃ h : M.carrier ≃ₕ N.carrier, IsOrientationPreserving M N h)
      (fun M N ⟨_, h, _⟩ hM => ⟨fun y => hM.elim (h.invFun y)⟩) (fun M N ⟨⟨hM, hN⟩, h, hh⟩ U => ?_)
      (fun M N ⟨⟨hM, hN⟩, h, hh⟩ _ => partitionFunction_eq_of_homotopyEquiv hZ hM hN hh)
      ⟨⟨hM, hN⟩, h, hh⟩
    obtain ⟨V, hV, hV'⟩ := hh.exists_piece U
    exact ⟨V, ⟨⟨fun x hx => hM _ hx.of_piece, fun x hx => hN _ hx.of_piece⟩, hV⟩,
      ⟨fun x hx => hM _ hx.of_piece, fun x hx => hN _ hx.of_piece⟩, hV'⟩
  · have := hc.1
    have := hd.1
    obtain ⟨x⟩ : Nonempty M.carrier := inferInstance
    obtain ⟨y⟩ : Nonempty N.carrier := inferInstance
    have := (hc.2 x).1.1
    exact partitionFunction_eq_of_sameImageClass hZ hM hN
      (injectiveOnLoops_of_injective (hc.2 x).2.1) (.of_surjective (hc.2 x).2.2)
      (injectiveOnLoops_of_injective (hd.2 y).2.1) (.of_surjective (hd.2 y).2.2) hχ hs h

end FurtherTheorems.NonspinCover

end
