/-
The chart of an end of a surface, read from the plane to which the end is capped.
-/
import Canon.HomologyTheories.Proofs.Surface.EndCap
import Canon.HomologyTheories.Proofs.Surface.EndSimplyConnected
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OpenPlane

/-!
# The chart of a capped end

An open set `E` of a surface `X` is capped by a surface `Y` when a continuous map `X → Y` sends
the complement of `E` to a point `p`, sends `E` bijectively onto the complement of `p`, and is
proper on the closure of `E`.  If the closure of `E` is not compact and `Y` is simply connected,
then `Y` is a plane, and an inversion centred at `p` gives a chart of `E` from the punctured
plane whose small punctured discs are the neighbourhoods of the end.

## Main results

* `HomologyTheories.exists_endChart_of_collapse`
* `HomologyTheories.IsEndBand.exists_endChart`: the chart of a piece with one collared frontier
  circle, when maps constant off the piece kill all loops.
-/

open Set Metric Topology

namespace HomologyTheories

open Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The chart of a capped end.  Let a continuous map to a surface send the complement of the set
`E` to `p`, restrict to an open embedding of `E` onto the complement of `p`, and be proper on the
closure of the open set `E`, which is not compact.  If the target is simply connected, then `E` is
the target of a chart from the punctured plane outside whose small punctured discs the closure of
`E` is compact, and each compact set misses a small punctured disc. -/
theorem exists_endChart_of_collapse [T2Space Y] [SigmaCompactSpace Y] [SimplyConnectedSpace Y]
    (hY : HasPlaneCharts Y) {E : Set X} (hE : IsOpen E) (c : C(X, Y)) {p : Y}
    (hcE : ∀ x ∉ E, c x = p) (hc : IsOpenEmbedding fun x : E => c x) (hrange : c '' E = {p}ᶜ)
    (hprop : ∀ L, IsCompact L → IsCompact (c ⁻¹' L ∩ closure E))
    (hnc : ¬ IsCompact (closure E)) :
    ∃ e : OpenPartialHomeomorph ℂ X, e.source = {0}ᶜ ∧ e.target = E ∧
      (∀ r > 0, IsCompact (closure E \ e '' (ball 0 r \ {0}))) ∧
      ∀ K, IsCompact K → ∃ r > 0, Disjoint K (e '' (ball 0 r \ {0})) := by
  have hinj : InjOn c E := injOn_iff_injective.2 hc.injective
  have hncY : ¬ CompactSpace Y := fun h => hnc <| by simpa using hprop univ isCompact_univ
  obtain ⟨φ₀⟩ := hY.nonempty_homeomorph_complex hncY
  set φ : ℂ ≃ₜ Y := (Homeomorph.addLeft (φ₀.symm p)).trans φ₀
  have hφ0 : φ 0 = p := by simp [φ]
  have hEne : E.Nonempty := nonempty_iff_ne_empty.2 fun h => hnc (by simp [h])
  have : Nonempty X := hEne.to_type
  obtain ⟨h, hsource, htarget, hcoe⟩ : ∃ h : OpenPartialHomeomorph X Y,
      h.source = E ∧ h.target = {p}ᶜ ∧ ∀ x, h x = c x :=
    ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv c E)
      c.continuous.continuousOn hc.isOpenMap hE, rfl, hrange, fun _ => rfl⟩
  set e := (((inversionChart 0).trans φ.toOpenPartialHomeomorph).trans h.symm)
  have hne : ∀ z : ℂ, z ≠ 0 → φ z⁻¹ ∈ h.target := fun z hz => by
    rw [htarget, mem_compl_singleton_iff, ← hφ0, φ.injective.ne_iff]
    exact inv_ne_zero hz
  have hes : e.source = {0}ᶜ := by
    ext z
    simpa [e, inversionChart] using fun hz => hne z hz
  have het : e.target = E := by
    ext x
    simp only [e, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      hsource, mem_inter_iff, mem_preimage, OpenPartialHomeomorph.symm_symm,
      Homeomorph.toOpenPartialHomeomorph_target, mem_univ, true_and, and_iff_left_iff_imp]
    intro hx
    show φ.symm (h x) ≠ 0
    rw [hcoe, ne_eq, ← φ.injective.eq_iff, φ.apply_symm_apply, hφ0]
    exact hrange.subset ⟨x, hx, rfl⟩
  have happ : ∀ z ≠ 0, e z = h.symm (φ z⁻¹) := fun z _ => by simp [e, inversionChart]
  -- the punctured disc of radius `r` is seen in the plane outside the disc of radius `r⁻¹`
  have key : ∀ (r : ℝ), 0 < r → ∀ x, x ∈ e '' (ball 0 r \ {0}) ↔
      x ∈ E ∧ φ.symm (c x) ∉ closedBall 0 r⁻¹ := by
    intro r hr x
    rw [mem_closedBall_zero_iff, not_le]
    constructor
    · rintro ⟨z, ⟨hz, hz0 : z ≠ 0⟩, rfl⟩
      have hm : e z ∈ E := by rw [← het]; exact e.map_source (hes ▸ hz0)
      refine ⟨hm, ?_⟩
      rw [happ z hz0, ← hcoe, h.right_inv (hne z hz0), φ.symm_apply_apply, norm_inv]
      exact inv_strictAnti₀ (norm_pos_iff.2 hz0) (mem_ball_zero_iff.1 hz)
    · rintro ⟨hxE, hxr⟩
      have hw : φ.symm (c x) ≠ 0 := norm_pos_iff.1 (lt_trans (inv_pos.2 hr) hxr)
      refine ⟨(φ.symm (c x))⁻¹, ⟨?_, inv_ne_zero hw⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_inv]
        exact inv_lt_of_inv_lt₀ hr hxr
      · rw [happ _ (inv_ne_zero hw), inv_inv, φ.apply_symm_apply, ← hcoe,
          h.left_inv (hsource ▸ hxE)]
  refine ⟨e, hes, het, fun r hr => ?_, fun K hK => ?_⟩
  · have hset : closure E \ e '' (ball 0 r \ {0}) = c ⁻¹' (φ '' closedBall 0 r⁻¹) ∩ closure E := by
      ext x
      simp only [mem_sdiff, key r hr, mem_inter_iff, mem_preimage, not_and, not_not,
        φ.image_eq_preimage_symm]
      refine ⟨fun hx => ⟨?_, hx.1⟩, fun hx => ⟨hx.2, fun _ => hx.1⟩⟩
      by_cases hxE : x ∈ E
      · exact hx.2 hxE
      · rw [hcE x hxE, ← hφ0, φ.symm_apply_apply]
        exact mem_closedBall_self (inv_nonneg.2 hr.le)
    rw [hset]
    exact hprop _ ((isCompact_closedBall _ _).image φ.continuous)
  · obtain ⟨R, hR, hKR⟩ :=
      (hK.image (φ.symm.continuous.comp c.continuous)).isBounded.exists_pos_norm_le
    refine ⟨R⁻¹, inv_pos.2 hR, disjoint_left.2 fun x hxK hx => ?_⟩
    have := ((key _ (inv_pos.2 hR) x).1 hx).2
    exact this (mem_closedBall_zero_iff.2 (by simpa using hKR _ ⟨x, hxK, rfl⟩))

universe u

/-- The chart of an end of a surface.  Let `E` be a connected piece of a surface whose frontier is
the core of a band, and suppose that maps constant on a set outside the piece kill all loops.  If
the closure of `E` is not compact, then `E` is a punctured plane whose small punctured discs lie
near infinity of the surface. -/
theorem IsEndBand.exists_endChart {X : Type u} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyPathConnectedSpace X] (hX : HasPlaneCharts X) {E : Set X}
    {β : Circle × ℝ → X} (h : IsEndBand E β) (hEc : IsConnected E) {C : Set X} (hCE : C ⊆ Eᶜ)
    (hkill : ∀ {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) (y : Y), (∀ x ∈ C, f x = y) →
      ∀ (x : X) (q : Path x x), (q.map f.continuous).Homotopic (Path.refl (f x)))
    (hnc : ¬ IsCompact (closure E)) :
    ∃ e : OpenPartialHomeomorph ℂ X, e.source = {0}ᶜ ∧ e.target = E ∧
      (∀ r > 0, IsCompact (closure E \ e '' (ball 0 r \ {0}))) ∧
      ∀ K, IsCompact K → ∃ r > 0, Disjoint K (e '' (ball 0 r \ {0})) := by
  let c : C(X, EndCap E) := ⟨EndCap.collapse, EndCap.continuous_collapse⟩
  have hc : (fun x : E => c x) = EndCap.incl := funext EndCap.collapse_coe
  have hrange : c '' E = {EndCap.centre}ᶜ := by rw [image_eq_range, hc, EndCap.range_incl]
  have := h.t2Space_endCap
  have := h.sigmaCompactSpace_endCap hX
  have : SimplyConnectedSpace (EndCap E) := simplyConnectedSpace_of_collapse (f := c)
    (h.isOpen.isConnected_iff_isPathConnected.1 hEc) (hc ▸ h.isOpenEmbedding_incl) hrange
    h.isOpenEmbedding_centreChart h.centreChart_zero
    (hkill c EndCap.centre fun x hx => EndCap.collapse_of_notMem (hCE hx))
  refine exists_endChart_of_collapse (h.hasPlaneCharts_endCap hX) h.isOpen c
    (fun x hx => EndCap.collapse_of_notMem hx) (hc ▸ h.isOpenEmbedding_incl) hrange
    (fun L hL => ?_) hnc
  rw [inter_comm]
  exact h.isCompact_closure_inter_preimage_collapse hL

end HomologyTheories
