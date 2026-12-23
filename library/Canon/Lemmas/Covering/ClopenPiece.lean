/-
A clopen piece of a covering space.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Covering.Basic

/-!
# Clopen pieces of covering spaces

Over a locally connected base a clopen part of a covering space is a covering space, as each sheet
over a connected evenly covered neighbourhood lies in it or misses it.  A covering space of a clopen
part of the base is one of the base.

## Main results

* `IsCoveringMap.comp_subtypeVal_of_isClopen`, `IsCoveringMap.subtypeVal_comp_of_isClopen`
-/

open Set Topology

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- **A clopen part of a covering space is a covering space** over a locally connected base. -/
theorem IsCoveringMap.comp_subtypeVal_of_isClopen [LocallyConnectedSpace X] (hp : IsCoveringMap p)
    {K : Set E} (hK : IsClopen K) : IsCoveringMap fun e : K => p e := by
  intro x
  obtain ⟨hI, U, hxU, hU, -, H, hH⟩ := hp x
  obtain ⟨V, hVU, hV, hxV, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› x U (hU.mem_nhds hxU)
  let G : ↥V × ↥(p ⁻¹' {x}) → E := fun w => H.symm (⟨w.1.1, hVU w.1.2⟩, w.2)
  have hGc : Continuous G := by fun_prop
  have hpG : ∀ w, p (G w) = w.1.1 := fun w => by
    rw [← hH, Homeomorph.apply_symm_apply]
  let v₀ : ↥V := ⟨x, hxV⟩
  have : PreconnectedSpace ↥V := isPreconnected_iff_preconnectedSpace.1 hVc.isPreconnected
  -- a sheet lies in the part or misses it
  have hsheet : ∀ v i, G (v, i) ∈ K ↔ G (v₀, i) ∈ K := fun v i => by
    have hcl : IsClopen ((fun v => G (v, i)) ⁻¹' K) := hK.preimage (by fun_prop)
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · exact eq_univ_iff_forall.1 (hcl.eq_univ ⟨v, hv⟩) v₀
    · exact eq_univ_iff_forall.1 (hcl.eq_univ ⟨v₀, hv⟩) v
  have hmem : ∀ e : (fun e : K => p e) ⁻¹' V,
      G (⟨p e.1.1, e.2⟩, (H ⟨e.1.1, hVU e.2⟩).2) = e.1.1 := fun e => by
    show (H.symm _).1 = _
    rw [show ((⟨p e.1.1, hVU e.2⟩, (H ⟨e.1.1, hVU e.2⟩).2) : ↥U × ↥(p ⁻¹' {x})) =
      H ⟨e.1.1, hVU e.2⟩ from Prod.ext (Subtype.ext (hH ⟨e.1.1, hVU e.2⟩).symm) rfl,
      H.symm_apply_apply]
  let H' : (fun e : K => p e) ⁻¹' V ≃ₜ ↥V × ↥{i | G (v₀, i) ∈ K} :=
    { toFun := fun e => (⟨p e.1.1, e.2⟩,
        ⟨(H ⟨e.1.1, hVU e.2⟩).2, (hsheet ⟨p e.1.1, e.2⟩ _).1 ((hmem e).symm ▸ e.1.2)⟩)
      invFun := fun w => ⟨⟨G (w.1, w.2.1), (hsheet _ _).2 w.2.2⟩,
        show p (G (w.1, w.2.1)) ∈ V from (hpG _).symm ▸ w.1.2⟩
      left_inv := fun e => Subtype.ext (Subtype.ext (hmem e))
      right_inv := fun w => Prod.ext (Subtype.ext (hpG _)) (Subtype.ext (by
        show (H ⟨G (w.1, w.2.1), _⟩).2 = _
        rw [show (⟨G (w.1, w.2.1), _⟩ : ↥(p ⁻¹' U)) = H.symm (⟨w.1.1, hVU w.1.2⟩, w.2.1) from
          Subtype.ext rfl, H.apply_symm_apply]))
      continuous_toFun := by
        have := hp.continuous
        fun_prop
      continuous_invFun := by fun_prop }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ↥{i | G (v₀, i) ∈ K})
    ⟨inferInstance, V, hxV, hV, hV.preimage (hp.continuous.comp continuous_subtype_val), H',
      fun e => rfl⟩

/-- **A covering space of a clopen part of the base** is one of the base. -/
theorem IsCoveringMap.subtypeVal_comp_of_isClopen {C : Set X} (hC : IsClopen C) {q : E → C}
    (hq : IsCoveringMap q) : IsCoveringMap fun e => (q e : X) := fun x => by
  by_cases hx : x ∈ C
  · exact ((hq ⟨x, hx⟩).subtypeVal_comp C hC.isOpen).to_isEvenlyCovered_preimage
  · refine (IsEvenlyCovered.of_preimage_eq_empty Empty (hC.compl.isOpen.mem_nhds hx)
      ?_).to_isEvenlyCovered_preimage
    exact eq_empty_of_forall_notMem fun e he => he (q e).2
