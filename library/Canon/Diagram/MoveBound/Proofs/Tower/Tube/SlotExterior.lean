/-
Exteriors of tubes in the pyramid without the rod.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.Slot
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.ExteriorPolyhedron
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Exteriors of tubes in the pyramid without the rod

In affine coordinates of a slot of the open tube, the exterior of the tube over the removed rod
and outside of the pyramid is the slot exterior.  The removed set is decided by ten signs, so the
exterior is a polyhedron of bounded size, and a homeomorphism that keeps the parameters of two
tubes and is the identity on their side of the slot makes the tubes agree near the removed set.

## Main results

* `LowDimensionalTopology.Tower.Tube.image_tubeExterior_slot`.
* `LowDimensionalTopology.Tower.Tube.isPolyhedronWith_slotExterior`.
* `LowDimensionalTopology.Tower.Tube.agreesOff_slot`.
-/

open Set Bornology
open LowDimensionalTopology.Tower.Exteriors

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

variable {ι : Type*} {next : ι → ι} {v v' : ι → EuclideanSpace ℝ (Fin 3)}
  {o o' : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)} {ε R : ℝ}
  (Z : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] (ℝ × ℝ) × ℝ)

/-- In the coordinates of the slot the exterior of the tube is the slot exterior. -/
theorem image_tubeExterior_slot :
    Z '' tubeExterior (Z ⁻¹' slotRemoved R) next v o ε =
      slotExterior R (Z '' openTube next v o ε) := by
  rw [tubeExterior, slotExterior, image_compl_eq Z.bijective, image_union,
    image_preimage_eq _ Z.surjective]

variable {Z}

/-- The exterior is closed. -/
theorem isClosed_tubeExterior_slot (hO : IsSlotted R (Z '' openTube next v o ε)) :
    IsClosed (tubeExterior (Z ⁻¹' slotRemoved R) next v o ε) := by
  have h := (isCompact_slotExterior hO).isClosed.preimage Z.continuous_of_finiteDimensional
  rwa [← image_tubeExterior_slot, preimage_image_eq _ Z.injective] at h

variable (Z)

/-- The part kept by the removed set is bounded. -/
theorem isBounded_compl_slot (R : ℝ) : IsBounded (Z ⁻¹' slotRemoved R)ᶜ := by
  refine (((ProperSpace.isCompact_closedBall (0 : (ℝ × ℝ) × ℝ) R).image
    Z.symm.continuous_of_finiteDimensional).isBounded).subset fun x hx => ⟨Z x, ?_, by simp⟩
  rw [mem_closedBall_zero_iff]
  exact le_of_not_gt fun h => hx (mem_slotRemoved_of_lt h)

/-- Ten signs decide the removed set. -/
theorem exists_signs_slotRemoved (R : ℝ) :
    ∃ ψ : Fin 10 → EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ, ∀ x y, signsAt ψ x = signsAt ψ y →
      x ∈ Z ⁻¹' slotRemoved R → y ∈ Z ⁻¹' slotRemoved R := by
  let fa : (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) ℝ).toAffineMap
  let fb : (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ :=
    (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) ℝ).toAffineMap
  let fz : (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
  let c : ℝ → (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ := fun r => AffineMap.const ℝ _ r
  let χ : Fin 10 → (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ :=
    ![fz - c 1, (5 / 4 : ℝ) • fz - c (1 / 2) - fa, (5 / 4 : ℝ) • fz - c (1 / 2) + fa,
      (5 / 4 : ℝ) • fz - c (1 / 2) - fb, (5 / 4 : ℝ) • fz - c (1 / 2) + fb,
      (2 : ℝ) • fa + fz - c R, -((2 : ℝ) • fa) + fz - c R,
      (2 : ℝ) • fb + fz - c R, -((2 : ℝ) • fb) + fz - c R, -fz - c R]
  refine ⟨fun j => (χ j).comp Z.toAffineMap, fun x y hxy hx => ?_⟩
  have hs : ∀ j, (0 ≤ χ j (Z x) → 0 ≤ χ j (Z y)) ∧ (0 < χ j (Z x) → 0 < χ j (Z y)) := fun j => by
    have hj : SignType.sign (χ j (Z x)) = SignType.sign (χ j (Z y)) := congrFun hxy j
    rcases lt_trichotomy (χ j (Z x)) 0 with e | e | e
    · exact ⟨fun h => absurd h (not_le.2 e), fun h => absurd h (not_lt.2 e.le)⟩
    · rw [e, sign_zero, eq_comm, sign_eq_zero_iff] at hj
      rw [e, hj]
      exact ⟨id, id⟩
    · rw [sign_pos e, eq_comm, sign_eq_one_iff] at hj
      exact ⟨fun _ => hj.le, fun _ => hj⟩
  have c0 := hs 0
  have c1 := hs 1
  have c2 := hs 2
  have c3 := hs 3
  have c4 := hs 4
  have c5 := hs 5
  have c6 := hs 6
  have c7 := hs 7
  have c8 := hs 8
  have c9 := hs 9
  simp [χ, fa, fb, fz, c] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  rcases hx with ⟨hz, hq⟩ | hp
  · rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_lt, abs_lt] at hq
    refine .inl ⟨c0.1 hz, ?_⟩
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_lt, abs_lt]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    exact ⟨⟨by linarith [c2.2 (by linarith)], by linarith [c1.2 (by linarith)]⟩,
      by linarith [c4.2 (by linarith)], by linarith [c3.2 (by linarith)]⟩
  · refine .inr ?_
    simp only [mem_ofPred_eq, pyramidGauge, lt_max_iff, Prod.norm_def, Real.norm_eq_abs] at hp ⊢
    rcases hp with h | h
    · refine .inl ?_
      rcases max_choice |(Z x).1.1| |(Z x).1.2| with e | e <;> rw [e] at h <;>
        rcases abs_choice (Z x).1.1 with e₁ | e₁ <;> rcases abs_choice (Z x).1.2 with e₂ | e₂ <;>
          simp only [e₁, e₂] at h
      · have := c5.2 (by linarith)
        linarith [le_max_left |(Z y).1.1| |(Z y).1.2|, le_abs_self (Z y).1.1]
      · have := c5.2 (by linarith)
        linarith [le_max_left |(Z y).1.1| |(Z y).1.2|, le_abs_self (Z y).1.1]
      · have := c6.2 (by linarith)
        linarith [le_max_left |(Z y).1.1| |(Z y).1.2|, neg_le_abs (Z y).1.1]
      · have := c6.2 (by linarith)
        linarith [le_max_left |(Z y).1.1| |(Z y).1.2|, neg_le_abs (Z y).1.1]
      · have := c7.2 (by linarith)
        linarith [le_max_right |(Z y).1.1| |(Z y).1.2|, le_abs_self (Z y).1.2]
      · have := c8.2 (by linarith)
        linarith [le_max_right |(Z y).1.1| |(Z y).1.2|, neg_le_abs (Z y).1.2]
      · have := c7.2 (by linarith)
        linarith [le_max_right |(Z y).1.1| |(Z y).1.2|, le_abs_self (Z y).1.2]
      · have := c8.2 (by linarith)
        linarith [le_max_right |(Z y).1.1| |(Z y).1.2|, neg_le_abs (Z y).1.2]
    · exact .inr (by linarith [c9.2 (by linarith)])

/-- **The exterior of a tube in the pyramid without the rod is a polyhedron of bounded size.** -/
theorem isPolyhedronWith_slotExterior [Fintype ι]
    (hinj : ∀ a, InjOn (tubePoint next v o ε a) PrismParam)
    (hO : IsSlotted R (Z '' openTube next v o ε)) :
    IsPolyhedronWith (((2 * (1215 * Fintype.card ι + 10) + 1) ^ 3 + 1) ^ 4)
      (tubeExterior (Z ⁻¹' slotRemoved R) next v o ε) := by
  obtain ⟨ψ, hψ⟩ := exists_signs_slotRemoved Z R
  simpa using isPolyhedronWith_tubeExterior hinj (isClosed_tubeExterior_slot hO)
    (isBounded_compl_slot Z R) ψ hψ

/-- Where the removed set reaches the closure of the open set it is the face of the slot. -/
theorem slot_face {O : Set ((ℝ × ℝ) × ℝ)} (hO : IsSlotted R O) {x : (ℝ × ℝ) × ℝ}
    (hxO : x ∈ closure O) (hx : x ∈ closure (slotRemoved R)) : ‖x‖ ≤ 2 ∧ x.2 ≤ 1 := by
  have hnorm : ‖x‖ ≤ R / 8 := le_of_forall_gt_imp_ge_of_dense fun r hr => by
    have : x ∈ closure (Metric.closedBall (0 : (ℝ × ℝ) × ℝ) (R / 8)) :=
      closure_mono (fun y hy => mem_closedBall_zero_iff.2 (hO.norm_lt y hy).le) hxO
    rw [Metric.isClosed_closedBall.closure_eq, mem_closedBall_zero_iff] at this
    linarith
  have hclosed : IsClosed ({y : (ℝ × ℝ) × ℝ | 1 ≤ y.2 ∧ ‖y.1‖ ≤ 5 / 4 * y.2 - 1 / 2} ∪
      {y | R ≤ pyramidGauge y}) :=
    IsClosed.union ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_fst.norm
        ((continuous_const.mul continuous_snd).sub continuous_const)))
      (isClosed_le continuous_const continuous_pyramidGauge)
  have hx' := hclosed.closure_subset (closure_mono
    (union_subset_union (s₁ := openRod)
      (s₂ := {y : (ℝ × ℝ) × ℝ | 1 ≤ y.2 ∧ ‖y.1‖ ≤ 5 / 4 * y.2 - 1 / 2})
      (fun y hy => ⟨hy.1, hy.2.le⟩)
      fun y (hy : R < pyramidGauge y) => (le_of_lt hy : R ≤ pyramidGauge y)) hx)
  have hR := hO.le_radius
  rcases hx' with ⟨h1, h2⟩ | h
  · rcases lt_or_ge ‖x‖ 2 with hn | hn
    · exact ⟨hn.le, hO.snd_le_one hxO hn⟩
    · exact absurd hxO (hO.notMem_way x hn (by linarith))
  · exfalso
    have := norm_fst_le x
    have := (le_abs_self x.2).trans (norm_snd_le x)
    have := (neg_le_abs x.2).trans (norm_snd_le x)
    have h' : R ≤ max (2 * ‖x.1‖ + x.2) (-x.2) := h
    rcases max_cases (2 * ‖x.1‖ + x.2) (-x.2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h' <;> linarith

variable {Z}

/-- **Tubes that a map fixed near the slot carries into each other agree near the removed set.** -/
theorem agreesOff_slot (hO : IsSlotted R (Z '' openTube next v o ε))
    (hO' : IsSlotted R (Z '' openTube next v' o' ε))
    (Φ : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)) (hfix : ∀ x, ‖x‖ ≤ 2 → x.2 ≤ 1 → Φ x = x)
    (hΦ : ∀ a, ∀ p ∈ PrismParam,
      Φ (Z (tubePoint next v o ε a p)) = Z (tubePoint next v' o' ε a p)) :
    AgreesOff (Z ⁻¹' slotRemoved R) next v v' o o' ε := by
  intro a p hp
  have hclos : ∀ (u : ι → EuclideanSpace ℝ (Fin 3)) (s : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)),
      Z (tubePoint next u s ε a p) ∈ closure (Z '' openTube next u s ε) := fun u s =>
    image_closure_subset_closure_image Z.continuous_of_finiteDimensional
      (mem_image_of_mem Z (tubeSet_subset_closure (mem_iUnion.2 ⟨a, p, hp, rfl⟩)))
  have hF : ∀ x, x ∈ closure (Z ⁻¹' slotRemoved R) → Z x ∈ closure (slotRemoved R) := fun x hx =>
    Z.continuous_of_finiteDimensional.closure_preimage_subset _ hx
  by_cases h : tubePoint next v o ε a p ∈ closure (Z ⁻¹' slotRemoved R)
  · obtain ⟨h1, h2⟩ := slot_face hO (hclos v o) (hF _ h)
    exact .inr (Z.injective ((hfix _ h1 h2).symm.trans (hΦ a p hp)))
  by_cases h' : tubePoint next v' o' ε a p ∈ closure (Z ⁻¹' slotRemoved R)
  · obtain ⟨h1, h2⟩ := slot_face hO' (hclos v' o') (hF _ h')
    exact .inr (Z.injective (Φ.injective ((hΦ a p hp).trans (hfix _ h1 h2).symm)))
  exact .inl ⟨h, h'⟩

end LowDimensionalTopology.Tower.Tube
