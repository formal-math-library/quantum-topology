/-
The Euler characteristic from models of the layers of a stabilised collar.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.Assembly
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarExists
import Canon.InstantonFloer.Closed.Proofs.Casson.SmallSpan
import Canon.InstantonFloer.Closed.Proofs.Casson.StabilisedPair
import Canon.InstantonFloer.Closed.Proofs.Casson.WordChange

/-!
# From models of collar layers to the Euler characteristic

A homology sphere has a twice stabilised marked splitting on the two sides of a middle surface,
whose collar layers have the stabilised words in changed free generators.  So models of the small
layer times of such collar layers give models for the marking, and with them twice Casson's
invariant.  The inputs from the other clauses and the models of the layers are hypotheses.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_hasLocalSign_of_wordChange`
* `FarTopology.InstantonClosed.eulerChar_of_collarModels`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Module Filter Topology MeasureTheory

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed Canon.CassonHeegaard Canon.CassonHeegaard.Transverse
open FarTopology.InstantonClosed.Casson SU2Rep

namespace Casson

/-- If the irreducible meetings of a word of layers have signs, so have those in other free
generators of the handlebodies. -/
theorem exists_hasLocalSign_of_wordChange {G N : ℕ} {wU wV : Fin G × Fin 2 → FreeGroup (Fin G)}
    (T : Fin N → TwistCurve G) (u : Fin N → ℝ) (hp : IsSplittingPair wU wV)
    (α β : FreeGroup (Fin G) ≃* FreeGroup (Fin G))
    (hsig : ∀ x y, IsIrreducibleTuple x → IsIrreducibleTuple y →
      layerWord T u (restriction wU x) = restriction wV y →
        ∃ t, HasLocalSign (layerWord T u ∘ restriction wU) (restriction wV) x y t)
    {x y : SUTwoTuple (Fin G)} (hx : IsIrreducibleTuple x) (hy : IsIrreducibleTuple y)
    (he : layerWord T u (restriction (fun j => α (wU j)) x) = restriction (fun j => β (wV j)) y) :
    ∃ t, HasLocalSign (layerWord T u ∘ restriction fun j => α (wU j))
      (restriction fun j => β (wV j)) x y t := by
  have hlift : ∀ γ : FreeGroup (Fin G) ≃* FreeGroup (Fin G),
      FreeGroup.lift (fun i => γ (FreeGroup.of i)) = γ.toMonoidHom :=
    fun γ => FreeGroup.ext_hom _ _ fun i => by simp
  have hr : ∀ (w : Fin G × Fin 2 → FreeGroup (Fin G)) (γ : FreeGroup (Fin G) ≃* FreeGroup (Fin G)),
      restriction (fun j => γ (w j)) = restriction w ∘ wordMap fun i => γ (FreeGroup.of i) := by
    intro w γ
    rw [restriction_eq_wordMap, show (fun j => γ (w j)) =
      fun j => FreeGroup.lift (fun i => γ (FreeGroup.of i)) (w j) by simp [hlift], wordMap_lift]
    rfl
  rw [hr, hr] at he ⊢
  obtain ⟨t, ht⟩ := hsig _ _ ((isIrreducibleTuple_wordMap_iff α x).2 hx)
    ((isIrreducibleTuple_wordMap_iff β y).2 hy) he
  exact ⟨_, hasLocalSign_comp_wordMap
    (isSurfaceMap_layerWord T u (isSurfaceMap_restriction hp.closure_range_left hp.relator_left))
    (isSurfaceMap_restriction hp.closure_range_right hp.relator_right) α β hx hy ht⟩

end Casson

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Twice Casson's invariant, from the models of the small times of collar layers.** -/
theorem eulerChar_of_collarModels
    {lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M],
      Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ}
    (hlam : _root_.Casson.IsCassonInvariant lam)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hadm : ∀ (e : OrientedFrame (-o)) (P : PerturbationSpace e) (π : P.Element),
      IsAdmissible P.toPerturbationFamily π →
      Finite (IrreducibleCriticalClass P.toPerturbationFamily π) ∧
        Nonempty (OrientationData P.toPerturbationFamily π) ∧
        ∀ d : OrientationData P.toPerturbationFamily π,
          (∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) ∧
            differential d ∘ₗ differential d = 0)
    (hiso : ∀ (e e' : OrientedFrame (-o)) (P : PerturbationSpace e) (π : P.Element)
      (P' : PerturbationSpace e') (π' : P'.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (d' : OrientationData P'.toPerturbationFamily π'),
      IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
        ∀ j : ZMod 8, Nonempty (gradedHomology d j ≃+ gradedHomology d' j))
    (hC : ∀ (g : ℕ) (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)), 2 ≤ g → IsSplittingPair wU wV →
      ∀ (C : CollarLayers o (g + 1 + 1))
        (aU aV : FreeGroup (Fin (g + 1 + 1)) ≃* FreeGroup (Fin (g + 1 + 1))),
      (∀ j, C.leftWord j = aU (stabiliseLeft (stabiliseLeft wU) j)) →
      (∀ j, C.rightWord j = aV (stabiliseRight (stabiliseRight wV) j)) →
      ∀ (N : ℕ) (T : Fin N → TwistCurve g),
      let L := layerWord fun i => (T i).stabilise.stabilise
      ∃ (e : OrientedFrame (-o)) (P : PerturbationSpace e) (K : ℝ), ∃ ρ > (0 : ℝ),
        ∀ u : Fin N → ℝ, ‖u‖ < ρ →
        (∀ x y, IsIrreducibleTuple x → IsIrreducibleTuple y →
          L u (restriction C.leftWord x) = restriction C.rightWord y →
            ∃ t, HasLocalSign (L u ∘ restriction C.leftWord) (restriction C.rightWord) x y t) →
        ∃ π : P.Element, ‖π‖ ≤ K * ‖u‖ ∧
          (∀ A ∈ criticalSet P.toPerturbationFamily π, IsIrreducible e A →
            IsNondegenerate P.toPerturbationFamily π A) ∧
          ∃ rep : IrreducibleCriticalClass P.toPerturbationFamily π →
              SUTwoTuple (Fin (g + 1 + 1)) × SUTwoTuple (Fin (g + 1 + 1)),
            (∀ a, IsIrreducibleTuple (rep a).1 ∧ IsIrreducibleTuple (rep a).2 ∧
              L u (restriction C.leftWord (rep a).1) = restriction C.rightWord (rep a).2) ∧
            (∀ x y, IsIrreducibleTuple x → IsIrreducibleTuple y →
              L u (restriction C.leftWord x) = restriction C.rightWord y →
                ∃! a, ∃ k, conjugate k x = (rep a).1 ∧ conjugate k y = (rep a).2) ∧
            ∀ a i, HasDegree a i → ∀ x y k, conjugate k x = (rep a).1 →
              conjugate k y = (rep a).2 → ∀ t,
              HasLocalSign (L u ∘ restriction C.leftWord) (restriction C.rightWord) x y t →
                (-1) ^ (i.val + 1) =
                  (-1) ^ (g + 1 + 1) * (homologyMatrix C.leftWord C.rightWord).det.sign * t)
    (e : OrientedFrame (-o)) (P : PerturbationSpace e) (π : P.Element)
    (d : OrientationData P.toPerturbationFamily π) (hπ : IsAdmissible P.toPerturbationFamily π) :
    (∀ j : ZMod 8, Module.Finite ℤ (gradedHomology d (j + 3))) ∧
      ∑ j : ZMod 8, (-1) ^ j.val * (finrank ℤ (gradedHomology d (j + 3)) : ℤ) =
        2 * lam M o hM := by
  have : ConnectedSpace M := hM.2.2.2.2.1
  obtain ⟨g, U₀, V₀, D, S, U, V, m, base, x, eU, eV, hcard, hU, hV, hg, -, hst, hb, hl, hr⟩ :=
    exists_stabilisedPair_middleSurface o hM
  obtain ⟨C, aU, aV, hCU, hCV⟩ := exists_collarLayers S hcard hU hV hst hb eU eV
  have hCU' : ∀ j, C.leftWord j = aU (stabiliseLeft (stabiliseLeft m.leftWord) j) := fun j => by
    rw [hCU, ← hl, MulEquiv.symm_apply_apply]
  have hCV' : ∀ j, C.rightWord j = aV (stabiliseRight (stabiliseRight m.rightWord) j) :=
    fun j => by rw [hCV, ← hr, MulEquiv.symm_apply_apply]
  have hp := m.isSplittingPair
  refine eulerChar_of_layerModels hlam hM hadm hiso m (exists_smallSpan hp)
    (fun N T => ?_) e P π d hπ
  obtain ⟨e₁, P₁, K, ρ, hρ, hmodel⟩ :=
    hC g m.leftWord m.rightWord hg hp C aU aV hCU' hCV' N T
  refine ⟨e₁, P₁, K, ρ, hρ, fun u hu hsig => ?_⟩
  rw [show C.leftWord = fun j => aU (stabiliseLeft (stabiliseLeft m.leftWord) j) from funext hCU',
    show C.rightWord = fun j => aV (stabiliseRight (stabiliseRight m.rightWord) j)
      from funext hCV'] at hmodel
  obtain ⟨π₁, hπ₁, hnd, rep, hmeet, honly, hsign⟩ := hmodel u hu fun a b ha hb he =>
    exists_hasLocalSign_of_wordChange _ u hp.stabilise.stabilise aU aV hsig ha hb he
  exact ⟨π₁, hπ₁, hnd, exists_rep_of_wordChange _ u hp.stabilise.stabilise aU aV
    (fun a i => HasDegree a i) rep hmeet honly hsign⟩

end FarTopology.InstantonClosed

end
