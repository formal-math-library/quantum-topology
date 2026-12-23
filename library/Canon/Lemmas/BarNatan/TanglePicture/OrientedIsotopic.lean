/-
Isotopic oriented tangle diagrams have the same records.
-/
import Canon.Lemmas.BarNatan.TanglePicture.Isotopic
import Canon.Lemmas.BarNatan.TanglePicture.Oriented

/-!
# Isotopic oriented tangle diagrams have the same records

## Main result

* `BarNatan.OrientedTangleDiagram.Draws.iso`
-/

open Set Metric Filter Topology Jordan

namespace BarNatan

open TangleDiagram TangleDiagram.Drawing

variable {s : List Bool} {T T' : OrientedTangleDiagram s} {D D' : OrientedTanglePicture s}

/-- **Isotopic oriented tangle diagrams have the same records.** -/
theorem OrientedTangleDiagram.Draws.iso (h : T.Draws D) (h' : T'.Draws D') (hD : D.Isotopic D') :
    T.Iso T' := by
  obtain ⟨P, hP, hs, L, R, hN, hl⟩ := h
  obtain ⟨P', hP', hs', L', R', hN', hl'⟩ := h'
  obtain ⟨ψ, hψ, hst, hcc⟩ := hD
  rw [← hP, ← hP'] at hψ
  obtain ⟨e, r, eL, eR, ⟨h1, h2, h3, h4, h5⟩, -, hx, hL, hR⟩ := exists_renumbering hN hN' hψ
  refine ⟨e, r, eL, eR, h1, h2, ?_, h3, h4, h5, fun l => ?_⟩
  · rintro (q | ⟨c, q⟩)
    · exact (T'.start_outer q).trans (T.start_outer q).symm
    have key : ∀ q, T'.start (relabel e r (.inr ⟨c, q⟩)) → T.start (.inr ⟨c, q⟩) := fun q hq => by
      refine (hs _).2 ?_
      have hc : P.centre c ∈ D.crossings := by
        rw [← hP]
        exact mem_range_self c
      filter_upwards [(hx _).1.eventually ((hs' _).1 hq), (hst _ hc).filter_mono (tip_le_nhds q)]
        with z hz hz'
      exact hz'.1 hz
    have h6 : T'.start (relabel e r (.inr ⟨c, q + 2⟩)) = !T'.start (relabel e r (.inr ⟨c, q⟩)) :=
      (congrArg (fun p => T'.start (.inr ⟨e c, p⟩)) (add_right_comm q 2 (r c))).trans
        (T'.start_opp (e c) (q + r c))
    have h7 := key (q + 2)
    rw [h6, T.start_opp] at h7
    exact Bool.eq_iff_iff.2 ⟨key q, fun h8 => by simpa [h8] using h7⟩
  · have h6 : R' (T'.left (eL l)) ⊆ inside (L' (eL l)) ↔
        R' (eR (T.left l)) ⊆ inside (L' (eL l)) := by
      rw [hl', hL, ← hcc, ψ.injective.image_injective.mem_set_image, ← hl,
        ← spread_subset_inside_iff hN, ← hL, ← spread_subset_inside_iff hN', hL, hR, inside_image,
        image_subset_image_iff ψ.injective]
    have h7 : eR (T.left l) ∈ T'.sides (eL l) := by
      rw [h5]
      exact Sym2.mem_map.2 ⟨_, T.left_mem l, rfl⟩
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : Fin T'.regions, T'.sides (eL l) = s(a, b) ∧
      R' a ⊆ inside (L' (eL l)) ∧ ¬R' b ⊆ inside (L' (eL l)) := hN'.exists_sides (eL l)
    have h8 := T'.left_mem (eL l)
    rw [hab, Sym2.mem_iff] at h7 h8
    rcases h7 with h7 | h7 <;> rcases h8 with h8 | h8 <;> rw [h7, h8] at h6 ⊢
    exacts [absurd (h6.2 ha) hb, absurd (h6.1 ha) hb]

end BarNatan
