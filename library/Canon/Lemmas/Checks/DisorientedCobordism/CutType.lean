/-
The type of a smooth disoriented surface, read off from the surface cut open along the seams.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.CutParts
import Canon.Lemmas.Checks.DisorientedCobordism.NonemptyCut
import Canon.Lemmas.OpenClosedTFT.Marked.ExistsDatum

/-!
# The type of a disoriented surface and the datum of the surface cut open

The datum of the surface cut open along the seams determines the type of a smooth disoriented
surface, so every smooth disoriented surface has a type.

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.Cut.hasType_of_hasDatum`.
* `ClarkMorrisonWalker.SmoothCobordism.exists_hasType`.
-/

open Set Filter Function Topology Module Manifold Sum
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

variable {S T : DisorientedSmoothing}

namespace SmoothCobordism

open OpenClosedTFT

variable {M : SmoothCobordism S T}

namespace Cut

variable (C : M.Cut)

instance : LocallyConnectedSpace C.surface.carrier :=
  ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) C.surface.openings.Opened

theorem isClosedMap_glue : IsClosedMap C.glue := C.continuous_glue.isClosedMap

/-- The components of the surface cut open are open. -/
theorem eventually_mk_eq (x : C.surface.carrier) :
    ∀ᶠ y in 𝓝 x, ConnectedComponents.mk y = ConnectedComponents.mk x := by
  filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))] with y hy
  exact ConnectedComponents.coe_eq_coe'.2 hy

/-- **The type read off from the datum** of the surface cut open: it is `Y` if the seams and the
components are named by the seams and the regions of `Y` as the marks and sides prescribe. -/
theorem hasType_of_hasDatum (Y : DisorientedSurface S T)
    {d : SurfaceDatum.{0, 0, 0} (C.Loop × Bool ⊕ (S.Circle ⊕ T.Circle)) (C.Arc × Bool)}
    (e : d.Comp ≃ ConnectedComponents C.surface.carrier)
    (hc : ∀ c z, ConnectedComponents.mk (C.surface.circleEnd c z) = e (d.circ c))
    (hi : ∀ a s, ConnectedComponents.mk (C.surface.intervalEnd a s) = e (d.intv a))
    (hχ : ∀ p, AlgebraicTopology.eulerCharacteristic (C.surface.component (e p)) = d.eulerChar p)
    (s : C.Arc ⊕ C.Loop ≃ Y.Seam) (r : d.Comp ≃ Y.Region)
    (hm : ∀ m, Y.seamOf m = s (inl (C.arcAt m)))
    (hr : ∀ x, Y.regionOf (pieceEquiv s x) = r (Sum.elim d.circ d.intv x))
    (heuler : ∀ p, Y.euler (r p) = d.eulerChar p)
    (hdots : ∀ p, Y.dots (r p) = M.dots (C.regionEquiv (e p))) : M.HasType Y := by
  have hreg : ∀ w h, (C.regionEquiv.symm.trans (e.symm.trans r)) (M.region (C.glue w) h) =
      r (e.symm (.mk w)) := fun w h => by
    simp only [Equiv.trans_apply, ← C.regionEquiv_mk, Equiv.symm_apply_apply]
  refine ⟨C.seamEquiv.symm.trans s, C.regionEquiv.symm.trans (e.symm.trans r), fun m h => ?_,
    fun c z h => ?_, fun x => ?_, fun R => ?_⟩
  · have h1 : C.glue (C.surface.intervalEnd (C.arcAt m, true) (time m.isEntry)) = M.mark m :=
      C.glue_corner (m, true)
    rw [hm, Equiv.trans_apply, Equiv.apply_eq_iff_eq, Equiv.symm_apply_eq,
      C.seamEquiv_inl _ true (time m.isEntry) (h1 ▸ h)]
    exact congrArg ConnectedComponents.mk (Subtype.ext h1.symm)
  · obtain ⟨w, hw⟩ := C.exists_glue_circleEnd_eq c z
    have h1 := hreg (C.surface.circleEnd (inr c) w) (by rwa [hw])
    simp only [hw] at h1
    rw [h1, hc, Equiv.symm_apply_apply]
    exact (hr (inl (inr c))).symm
  · obtain ⟨φ, hφ⟩ := exists_isDefiningFunction x.2
    refine ⟨φ, hφ, ?_⟩
    have key := C.isClosedMap_glue.eventually_nhds_fiber (x : M.carrier) (p := fun w =>
      ∀ h : C.glue w ∉ M.seam, r (e.symm (.mk w)) = Y.regionOf (inr (inr
        ((C.seamEquiv.symm.trans s) (.mk x), decide (0 < φ (C.glue w)))))) fun w hw => by
      obtain ⟨x, hx⟩ := x
      obtain rfl : C.glue w = x := hw
      rcases (C.glue_mem_seam_iff w).1 hx with ⟨a, b, t, rfl⟩ | ⟨l, b, z, rfl⟩
      · filter_upwards [C.side_arc a b t φ hφ, C.eventually_mk_eq _] with w h1 h2 h
        rw [h2, hi, Equiv.symm_apply_apply, ← C.seamEquiv_inl a b t hx, Equiv.trans_apply,
          Equiv.symm_apply_apply,
          (Bool.decide_congr (h1 h)).trans Bool.decide_eq_true]
        exact (hr (inr (a, b))).symm
      · filter_upwards [C.side_loop l b z φ hφ, C.eventually_mk_eq _] with w h1 h2 h
        rw [h2, hc, Equiv.symm_apply_apply, ← C.seamEquiv_inr l b z hx, Equiv.trans_apply,
          Equiv.symm_apply_apply,
          (Bool.decide_congr (h1 h)).trans Bool.decide_eq_true]
        exact (hr (inl (inl (l, b)))).symm
    filter_upwards [key] with y hy h
    obtain ⟨w, rfl⟩ := C.surjective_glue y
    rw [hreg]
    exact hy w rfl h
  · obtain ⟨p, rfl⟩ := C.regionEquiv.surjective R
    obtain ⟨p, rfl⟩ := e.surjective p
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact ⟨by rw [heuler, C.eulerCharacteristic_regionSet, hχ], hdots p⟩

include C in
/-- A disoriented surface that can be cut open has a type. -/
theorem exists_hasType : ∃ Y, M.HasType Y := by
  obtain ⟨d, e, A, hs, hf, hsucc, hc, hi, hp⟩ := C.surface.exists_hasDatum
  have hw := C.isEmpty_window A hs hf
  have hexit : ∀ a, ∃ m : EndMark S T, m.isEntry = false ∧ C.arcAt m = a := fun a =>
    ⟨_, C.isEntry_finish a, C.arcAt_endMark a false⟩
  have hsucc' (k k') (h : EndMark.isEntry (k : EndMark S T × Bool).1 = false)
      (h' : EndMark.isEntry (k' : EndMark S T × Bool).1 = true)
      (hk : ∃ i : EndInterval S T, i.start = k ∧ i.finish = k' ∨ i.finish = k ∧ i.start = k') :
      d.succ (C.arcAt k.1, k.2) = (C.arcAt k'.1, k'.2) := by
    rw [← hsucc, C.succ_arcAt A hs hf h h' hk]
  let regionOf (x : BoundaryPiece S T (C.Arc ⊕ C.Loop)) : d.Comp :=
    Sum.elim d.circ d.intv ((pieceEquiv (Equiv.refl _)).symm x)
  have hr (x) : regionOf (pieceEquiv (Equiv.refl _) x) = Equiv.refl _ (Sum.elim d.circ d.intv x) :=
    congrArg (Sum.elim d.circ d.intv) (Equiv.symm_apply_apply _ x)
  refine ⟨{
    Seam := C.Arc ⊕ C.Loop
    Region := d.Comp
    seamOf := fun m => inl (C.arcAt m)
    regionOf := regionOf
    regionOf_step := ?_
    euler := d.eulerChar
    dots := fun p => M.dots (C.regionEquiv (e p))
    seam_ends := ?_
    exists_genus := fun p => ⟨d.genus p, ?_⟩ }, C.hasType_of_hasDatum _ e hc hi (fun p => (hp p).2)
      (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) hr (fun _ => rfl) fun _ => rfl⟩
  · intro q q' h
    obtain ⟨i, rfl, rfl⟩ := intervalStep_iff.1 h
    have h1 := i.isEntry_finish
    refine (hr (inr (C.arcAt i.start.1, i.start.2))).trans
      (.trans ?_ (hr (inr (C.arcAt i.finish.1, i.finish.2))).symm)
    show d.intv _ = d.intv _
    cases h' : i.start.1.isEntry
    · rw [← hsucc' _ _ h' (by rw [h1, h']; rfl) ⟨i, .inl ⟨rfl, rfl⟩⟩, d.intv_succ]
    · rw [← hsucc' _ _ (by rw [h1, h']; rfl) h' ⟨i, .inr ⟨rfl, rfl⟩⟩, d.intv_succ]
  · rintro (a | l)
    · refine .inr ⟨C.start a, C.finish a, C.isEntry_start a, C.isEntry_finish a, fun m => ?_⟩
      rw [inl_injective.eq_iff]
      constructor
      · rintro rfl
        have h := C.endMark_arcAt m
        cases h' : m.isEntry <;> rw [h'] at h
        · exact .inr h.symm
        · exact .inl h.symm
      · rintro (rfl | rfl)
        · exact C.arcAt_endMark a true
        · exact C.arcAt_endMark a false
    · exact .inl fun m => inl_ne_inr
  · have h := natCard_boundaryCurveOf (seamOf := fun m => inl (C.arcAt m)) d (Equiv.refl _)
      (Equiv.refl _) C.arcAt (fun _ => rfl) hr hexit hsucc' p ((hp p).1.trans (by simp))
    exact congrArg (fun n : ℕ => 2 - 2 * (d.genus p : ℤ) - n) h.symm

end Cut

/-- **Every smooth disoriented surface has a type.** -/
theorem exists_hasType (M : SmoothCobordism S T) : ∃ Y, M.HasType Y :=
  M.nonempty_cut.elim Cut.exists_hasType

end SmoothCobordism

end ClarkMorrisonWalker
