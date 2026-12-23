/-
The classes of the standard handlebody on the end of a bordism which realises it.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.TupleClasses
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Meridians

/-!
# Classes on a realised handlebody

Let a bordism be carried to the standard handlebody by a homeomorphism that carries its outgoing
end to the standard surface.  Then the classes that extend over the bordism are those of the
standard handlebody, and a map from tuples which gives on the standard surface the extending
classes with `#G` times their masses gives them on the end as well.

## Main results

* `FusionFieldTheory.mem_extendingClasses_iff_of_homeomorph`.
* `FusionFieldTheory.range_and_card_of_homeomorph`: **the tuples on the end.**
-/

open scoped Manifold
open CategoryTheory BordismB FiniteGauge FiniteGauge.PrincipalBundleB Manifold3 Function
open Surface.StandardModel

noncomputable section

namespace FusionFieldTheory

variable {G : Type} [Group G] {g : ℕ} {L : ClosedOrientedManifold 2}
  {W : BordismB (ClosedOrientedManifold.empty 2) L} (e : smoothHandlebody g ≃ₜ W.carrier)
  (s : carrier g ≃ₜ L.carrier) (hs : ∀ q, W.outEnd (s q) = e (Handles.carrierIncl g q))

include hs

/-- A class extends over the bordism exactly when it does over the standard handlebody. -/
theorem mem_extendingClasses_iff_of_homeomorph (P : BundleClass G L.carrier) :
    P ∈ extendingClasses W ↔
      classPullback (s : C(carrier g, L.carrier)) P ∈
        Set.range (classPullback (G := G) (Handles.carrierIncl g)) := by
  let es : C(smoothHandlebody g, W.carrier) := e
  let si : C(L.carrier, carrier g) := s.symm
  have h₁ : W.outEnd.comp (s : C(carrier g, L.carrier)) = es.comp (Handles.carrierIncl g) :=
    ContinuousMap.ext hs
  have h₂ : W.outEnd = (es.comp (Handles.carrierIncl g)).comp si := ContinuousMap.ext fun y =>
    (congrArg W.outEnd (s.apply_symm_apply y)).symm.trans (hs _)
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨classPullback es d, by rw [classPullback_comp, classPullback_comp, h₁]⟩
  · rintro ⟨d, hd⟩
    refine ⟨classPullback (e.symm : C(W.carrier, smoothHandlebody g)) d, ?_⟩
    have he : (e.symm : C(W.carrier, smoothHandlebody g)).comp es = ContinuousMap.id _ :=
      ContinuousMap.ext e.symm_apply_apply
    have hs' : (s : C(carrier g, L.carrier)).comp si = ContinuousMap.id _ :=
      ContinuousMap.ext s.apply_symm_apply
    rw [h₂, classPullback_comp, ← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, he,
      ContinuousMap.id_comp, ← classPullback_comp, hd, classPullback_comp, hs', classPullback_id]

/-- **The tuples on the end.** A map from tuples which gives the extending classes of the standard
surface with `#G` times their masses gives those of the end when carried there. -/
theorem range_and_card_of_homeomorph (K : Type*) [Field K] [CharZero K] {J : Type*}
    (σ : J → BundleClass G (carrier g))
    (hrange : Set.range σ = Set.range (classPullback (G := G) (Handles.carrierIncl g)))
    (hcard : ∀ c ∈ Set.range σ,
      (Nat.card {x // σ x = c} : K) = (Nat.card G : K) * (classMass c : K)) :
    let σ' := fun x => classPullback (s.symm : C(L.carrier, carrier g)) (σ x)
    Set.range σ' = extendingClasses W ∧ ∀ c ∈ Set.range σ',
      (Nat.card {x // σ' x = c} : K) = (Nat.card G : K) * (classMass c : K) := by
  intro σ'
  have hleft : ∀ c : BundleClass G (carrier g),
      classPullback (s : C(carrier g, L.carrier))
        (classPullback (s.symm : C(L.carrier, carrier g)) c) = c := fun c => by
    rw [classPullback_comp]
    conv_rhs => rw [← classPullback_id c]
    exact congrArg (classPullback · c) (ContinuousMap.ext s.symm_apply_apply)
  have hright : ∀ c : BundleClass G L.carrier,
      classPullback (s.symm : C(L.carrier, carrier g))
        (classPullback (s : C(carrier g, L.carrier)) c) = c := fun c => by
    rw [classPullback_comp]
    conv_rhs => rw [← classPullback_id c]
    exact congrArg (classPullback · c) (ContinuousMap.ext s.apply_symm_apply)
  refine ⟨Set.ext fun c => ?_, ?_⟩
  · rw [mem_extendingClasses_iff_of_homeomorph e s hs, ← hrange]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, by rw [← hx, hleft]⟩,
      fun ⟨x, hx⟩ => ⟨x, (congrArg _ hx).trans (hright c)⟩⟩
  rintro _ ⟨x, rfl⟩
  have : PathConnectedSpace (carrier g) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_carrier g)
  have : PathConnectedSpace L.carrier := s.surjective.pathConnectedSpace s.continuous
  have := Handles.locallyPathConnectedSpace_carrier g
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) L.carrier
  let y := s (Handles.carrierUp g (Handles.northPole g))
  have hsurj : Surjective (FundamentalGroup.map (s.symm : C(L.carrier, carrier g)) y) :=
    (FundamentalGroup.mulEquivOfHomotopyEquiv s.symm.toHomotopyEquiv y).surjective
  rw [classMass_classPullback _ y hsurj]
  refine Eq.trans ?_ (hcard _ ⟨x, rfl⟩)
  exact congrArg (fun n : ℕ => (n : K)) (Nat.card_congr (Equiv.subtypeEquivRight fun x' =>
    ⟨fun h => by rw [← hleft (σ x'), ← hleft (σ x)]; exact congrArg _ h, congrArg _⟩))

end FusionFieldTheory
