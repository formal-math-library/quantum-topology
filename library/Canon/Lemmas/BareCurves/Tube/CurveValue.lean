/-
Lemmas only: a value of curves in the standard tube.
-/
import Canon.Lemmas.BareCurves.ReducedValue
import Canon.Lemmas.BareCurves.Tube.Chains
import Canon.Lemmas.BareCurves.Value.Subring
import Canon.Lemmas.BareCurves.ValueTop

/-!
# A value of curves in the standard tube

The four-chains of the two solid tori lie over two circles.  So the value of a curve between the two
solid tori has no factors of hits: it is that of the boundary, up to the power of `z` that belongs
to the Euler characteristic.

## Main result

* `BareCurves.exists_isCurveValue_tube`: the value.
-/

open AlgebraicTopology Homfly Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- **A value of curves in the standard tube** without framing factors at the curves between the two
solid tori.  The path of structures may be run through at any smooth speed. -/
theorem exists_isCurveValue_tube {a : Fin 2 → Rˣ} {z : Rˣ} {Φ : ClosedLink tubeRegion → V}
    (hΦ : IsSkeinValue tubeIndex a (z : R) Φ) {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l)
    (hl0 : ∀ t, 0 < l t) : ∃ T : ℝ × BareMap (range tubeBrane) → V,
      (∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → IsCurveValue (fun t => productStructure (l (τ t)) 1) tubeBrane
        (thickeningOrientation tubeRegion) fun q => T (τ q.1, q.2)) ∧
      (∀ (t : ℝ) (u : BareMap (range tubeBrane)) (L : ClosedLink tubeRegion),
        IsClean (Fin 3 → ℂ) u → IsEdgeHolomorphic (productStructure (l t) 1) u.toFun →
        (∀ p ∈ (𝓡∂ 2).interior u.carrier, ‖(u.toFun p).1 0‖ ∈ Ioo 1 2) →
        (∀ p, (connectedComponent p ∩ (𝓡∂ 2).boundary u.carrier).Nonempty) →
        IsBoundaryLink tubeBrane (fun _ => vertical) u.toFun L →
          T (t, u) = ((z ^ (-eulerCharacteristic u.carrier) : Rˣ) : R) • Φ L) ∧
      ∀ (S : Subring R) (N : AddSubgroup V), (∀ r ∈ S, ∀ v ∈ N, r • v ∈ N) → (∀ D, Φ D ∈ N) →
        (∀ j, (a j : R) ∈ S ∧ ((a j)⁻¹ : Rˣ).val ∈ S) → ∀ q, ∃ v ∈ N,
          T q = ((z ^ (-eulerCharacteristic q.2.carrier) : Rˣ) : R) • v := by
  obtain ⟨C, hC, hC0⟩ := exists_chainSystem_tube hl hl0
  obtain ⟨σ, hσ⟩ := exists_isProductForm (fun z hz => tube_apply_zero_ne_zero ⟨z, hz⟩) one_pos
    one_pos
  have hi := FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1
    (isLagrangianEmbedding_tubeBrane hσ).2.1
  have hpart : ∀ p ∈ Homfly.thickening tubeRegion, ∀ᶠ q in 𝓝 p, tubeIndex q = tubeIndex p :=
    fun p hp => by
      filter_upwards [(C.piece (tubeIndex p)).isOpen.mem_nhds ((C.mem_piece_iff p hp _).2 rfl)]
        with q hq using (C.mem_piece_iff q (C.piece_le _ hq) _).1 hq
  have hb : IsHomotopyInvariant fun _ : BareMap (∅ : Set tube) => (1 : R) :=
    fun _ _ _ _ _ _ _ _ => rfl
  refine ⟨C.value a z (fun _ => 1) Φ, fun τ => C.isCurveValue_comp hi hpart hΦ hb,
    fun t u L hu hu' h h0 hL => ?_,
    fun S N hSN hΦN ha q => C.exists_value_eq_smul z hSN hΦN ha (fun _ => one_mem S) q⟩
  rw [C.value_eq hpart hi hΦ hu hu' h0 (fun m _ => ⟨1, one_pos, (hC t m).trans (one_smul ..).symm⟩)
    hL]
  simp [hC0 t u _ h]

end BareCurves
