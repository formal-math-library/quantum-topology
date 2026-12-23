/-
The regions of a code without some of its crossings.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Fill

/-!
# Bigons and squares after deleting crossings

Along a line of deleted crossings the regions on one side are squares or end in one bigon in the
middle, so deleting crossings leaves regions with at most four corners and keeps the weighted
count of bigons.

## Main results

* `FloerAnalysis.Gadget.IsDeletable.skipNext_four`: the regions have at most four corners.
* `FloerAnalysis.Gadget.IsDeletable.sum_bigons`: the count of bigons.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {hc : IsDartCode edge circ} {K : Set (Fin m)} {P : Finset (Fin m × ZMod 4)}

/-- No corner of the line that starts at `z` lies at the basepoint. -/
def IsClear (hc : IsDartCode edge circ) (K : Set (Fin m)) (P : Finset (Fin m × ZMod 4))
    (z : Fin m × ZMod 4) : Prop :=
  ∀ u, endColour u = true → start hc K u = z → u ∉ P

include hc in
/-- The corners opposite in two neighbouring regions. -/
theorem opposite_edge_turn (u : Fin m × ZMod 4) :
    faceNext edge (faceNext edge (edge (turn (faceNext edge (faceNext edge u))))) =
      (codeMap hc).east u := by
  rw [faceNext_edge_turn hc]
  have e : edge (rotate (faceNext edge (faceNext edge u))) = faceNext edge u :=
    facePrev_faceNext hc _
  rw [faceNext, e, east_eq, turn, faceNext]
  refine Prod.ext rfl ?_
  have : ∀ j : ZMod 4, j - 1 - 1 = j + 2 := by decide
  exact this _

variable (hd : IsDeletable hc K P)
include hd

theorem IsDeletable.line_west {u : Fin m × ZMod 4} (h : u.1 ∉ K) :
    start hc K (edge (turn u)) = start hc K u ∧
      depth hc K (edge (turn u)) + 1 = depth hc K u := by
  have e : (edge (edge (turn u))).1 ∉ K := by rw [hc.edge_edge]; exact h
  constructor
  · conv_rhs => rw [← east_edge_turn hc u, start_east hd.meets e]
  · conv_rhs => rw [← east_edge_turn hc u, depth_east hd.meets e]

theorem IsDeletable.eq_of_line {u v : Fin m × ZMod 4} (hs : start hc K u = start hc K v)
    (hdepth : depth hc K u = depth hc K v) : u = v := by
  rw [← east_iterate_depth (hc := hc) hd.meets u, hs, hdepth, east_iterate_depth hd.meets]

theorem IsDeletable.depth_le_last (u : Fin m × ZMod 4) :
    depth hc K u ≤ depth hc K (last hc K u) := by
  refine line_induction (hc := hc)
    (motive := fun u => depth hc K u ≤ depth hc K (last hc K u)) hd.meets
    (fun u h => by rw [last_eq h]) (fun u h ih => ?_) u
  rw [last_east hd.meets h, depth_east hd.meets h] at ih
  omega

theorem IsDeletable.last_eq_of_start {u v : Fin m × ZMod 4}
    (hs : start hc K u = start hc K v) : last hc K u = last hc K v := by
  rw [← last_start (hc := hc) hd.meets u, hs, last_start hd.meets]

theorem IsDeletable.deleted_of_depth_lt {u v : Fin m × ZMod 4}
    (hs : start hc K u = start hc K v) (hlt : depth hc K u < depth hc K v) :
    (edge u).1 ∉ K := by
  intro h
  have := hd.depth_le_last v
  rw [← hd.last_eq_of_start hs, last_eq h] at this
  omega

/-- The second corner after the start of a line. -/
theorem IsDeletable.skipNext_skipNext {u : Fin m × ZMod 4} (hu : endColour u = true) :
    skipNext hc K (skipNext hc K (start hc K u)) =
      start hc K (faceNext edge (faceNext edge (last hc K u))) := by
  have hl : endColour (last hc K u) = true := (endColour_last u).trans hu
  conv_lhs => rw [← start_last (hc := hc) hd.meets u, hd.skipNext_start (edge_last_mem hd.meets u)]
  exact hd.junction _ (by rw [endColour_faceNext hc, hl]; rfl) (edge_last_mem hd.meets u)

/-- Going on along a line whose opposite corners lie on the same line. -/
theorem IsDeletable.pair_step {u : Fin m × ZMod 4} (hu : endColour u = true)
    (hz : IsClear hc K P (start hc K u))
    (hs : start hc K (faceNext edge (faceNext edge u)) = start hc K u) (hq : (edge u).1 ∉ K) :
    (faceNext edge (faceNext edge u)).1 ∉ K ∧
      faceNext edge (faceNext edge ((codeMap hc).east u)) =
        edge (turn (faceNext edge (faceNext edge u))) := by
  have hv : endColour (faceNext edge u) = false := by rw [endColour_faceNext hc, hu]; rfl
  have hu' : (faceNext edge (faceNext edge u)).1 ∉ K := fun hk => by
    have hk' : (edge (faceNext edge u)).1 ∈ K := hk
    have h := (hd.boundary _ hv hq hk').1
    rw [facePrev_faceNext hc] at h
    rw [start_of_mem h, start_of_mem hk] at hs
    exact hd.boundary_ne _ hv hq hk' (hs.trans (facePrev_faceNext hc u).symm)
  refine ⟨hu', ?_⟩
  have hw := hd.line_west hu'
  have hwP : edge (turn (faceNext edge (faceNext edge u))) ∉ P := hz _
    (by rw [hc.colour_edge, endColour_turn, endColour_faceNext hc, hv]; rfl) (hw.1.trans hs)
  conv_lhs => rw [← opposite_edge_turn (hc := hc) u]
  exact hd.nice _ hwP

/-- Along such a line the places of opposite corners have one sum. -/
theorem IsDeletable.pair_last (u : Fin m × ZMod 4) : endColour u = true →
    IsClear hc K P (start hc K u) →
    start hc K (faceNext edge (faceNext edge u)) = start hc K u →
      start hc K (faceNext edge (faceNext edge (last hc K u))) = start hc K u ∧
        depth hc K u + depth hc K (faceNext edge (faceNext edge u)) =
          depth hc K (last hc K u) +
            depth hc K (faceNext edge (faceNext edge (last hc K u))) := by
  refine line_induction (hc := hc) (motive := fun u => endColour u = true →
    IsClear hc K P (start hc K u) →
    start hc K (faceNext edge (faceNext edge u)) = start hc K u →
      start hc K (faceNext edge (faceNext edge (last hc K u))) = start hc K u ∧
        depth hc K u + depth hc K (faceNext edge (faceNext edge u)) =
          depth hc K (last hc K u) +
            depth hc K (faceNext edge (faceNext edge (last hc K u)))) hd.meets
    (fun u h _ _ hs => by rw [last_eq h]; exact ⟨hs, rfl⟩) (fun u h ih hu hz hs => ?_) u
  obtain ⟨hu', e⟩ := hd.pair_step hu hz hs h
  obtain ⟨hw, hwd⟩ := hd.line_west hu'
  obtain ⟨h1, h2⟩ := ih (by rw [endColour_east, hu]) (by rwa [start_east hd.meets h])
    (by rw [e, hw, hs, start_east hd.meets h])
  rw [last_east hd.meets h, start_east hd.meets h] at h1
  rw [last_east hd.meets h, depth_east hd.meets h, e] at h2
  exact ⟨h1, by omega⟩

/-- A line that returns after two corners has a bigon. -/
theorem IsDeletable.exists_bigon {u : Fin m × ZMod 4} (hu : endColour u = true)
    (hz : IsClear hc K P (start hc K u))
    (hs : start hc K (faceNext edge (faceNext edge u)) = start hc K u)
    (hle : depth hc K (faceNext edge (faceNext edge u)) ≤ depth hc K u) :
    ∃ b, endColour b = true ∧ faceNext edge (faceNext edge b) = b ∧
      start hc K b = start hc K u := by
  induction hn : depth hc K u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    set u' := faceNext edge (faceNext edge u) with hu'def
    have hcol' : endColour u' = true := by
      rw [hu'def, endColour_faceNext hc, endColour_faceNext hc, hu]; rfl
    rcases eq_or_lt_of_le hle with he | hlt
    · exact ⟨u, hu, hd.eq_of_line hs he, rfl⟩
    have hq := hd.deleted_of_depth_lt hs hlt
    have hopp : faceNext edge (faceNext edge u') = u := hd.nice u (hz u hu rfl)
    have huK : u.1 ∉ K := fun hk => by rw [depth_of_mem hk] at hlt; omega
    obtain ⟨hw, hwd⟩ := hd.line_west huK
    have e := opposite_edge_turn (hc := hc) u'
    rw [hopp] at e
    have h1 := start_east (hc := hc) hd.meets hq
    have h2 := depth_east (hc := hc) hd.meets hq
    rcases eq_or_lt_of_le (show depth hc K u' + 1 ≤ depth hc K u from hlt) with he | hlt'
    · exfalso
      have hue : u = (codeMap hc).east u' :=
        hd.eq_of_line (by rw [h1, hs]) (by omega)
      refine hc.edge_ne (faceNext edge u') ?_
      have e1 : edge (faceNext edge u') = rotate u := by
        conv_rhs => rw [← hopp, rotate, faceNext]
        exact Prod.ext rfl (sub_add_cancel _ _).symm
      rw [e1, hue, east_eq, rotate, turn, faceNext]
      refine Prod.ext rfl ?_
      have : ∀ j : ZMod 4, j + 2 + 1 = j - 1 := by decide
      exact this _
    · obtain ⟨b, hb⟩ := ih _ (by omega) (u := edge (turn u))
        (by rw [hc.colour_edge, endColour_turn, hu]) (by rwa [hw]) (by rw [e, h1, hw, hs])
        (by rw [e]; omega) rfl
      exact ⟨b, hb.1, hb.2.1, hb.2.2.trans hw⟩

/-- **The regions of the code without the deleted crossings have at most four corners.** -/
theorem IsDeletable.skipNext_four {z : Fin m × ZMod 4} (hz : z.1 ∈ K)
    (hcol : endColour z = true) (hclear : IsClear hc K P z) :
    skipNext hc K (skipNext hc K (skipNext hc K (skipNext hc K z))) = z := by
  have key : ∀ n u, depth hc K u = n → endColour u = true → start hc K u = z →
      (u.1 ∈ K → (faceNext edge (faceNext edge u)).1 ∈ K → (edge u).1 ∈ K) →
      start hc K (faceNext edge (faceNext edge
        (last hc K (faceNext edge (faceNext edge u))))) = z := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u hn hu hs hcond
      have huP := hclear u hu hs
      set u' := faceNext edge (faceNext edge u) with hu'def
      have hopp : faceNext edge (faceNext edge u') = u := hd.nice u huP
      have hcol' : endColour u' = true := by
        rw [hu'def, endColour_faceNext hc, endColour_faceNext hc, hu]; rfl
      by_cases hq : (edge u').1 ∈ K
      · rw [last_eq hq, hopp, hs]
      have huK : u.1 ∉ K := fun hk => by
        have hv : endColour (faceNext edge u') = false := by
          rw [endColour_faceNext hc, hcol']; rfl
        have hk' : (edge (faceNext edge u')).1 ∈ K := by
          have : (faceNext edge (faceNext edge u')).1 ∈ K := by rwa [hopp]
          exact this
        obtain ⟨h1, h2⟩ := hd.boundary _ hv hq hk'
        rw [facePrev_faceNext hc] at h1
        rw [hopp] at h2
        exact h2 (hcond hk h1)
      obtain ⟨hw, hwd⟩ := hd.line_west huK
      have e := opposite_edge_turn (hc := hc) u'
      rw [hopp] at e
      have h := ih _ (by omega) (edge (turn u)) rfl
        (by rw [hc.colour_edge, endColour_turn, hu]) (hw.trans hs) fun _ hk => absurd hk (by
          rw [e, east_eq]; exact hq)
      rwa [e, last_east hd.meets hq] at h
  have e1 := hd.skipNext_skipNext hcol
  rw [start_of_mem hz] at e1
  have hl : endColour (last hc K z) = true := (endColour_last z).trans hcol
  rw [e1, hd.skipNext_skipNext (by rw [endColour_faceNext hc, endColour_faceNext hc, hl]; rfl)]
  exact key _ _ rfl hl ((start_last hd.meets z).trans (start_of_mem hz))
    fun _ _ => edge_last_mem hd.meets z

open scoped Classical in
/-- **Deleting crossings keeps the count of bigons.** -/
theorem IsDeletable.sum_bigons {G : Fin m × ZMod 4 → ℤ} (hG : IsKeptInvariant hc K P G) :
    (∑ d with endColour d = true ∧ faceNext edge (faceNext edge d) = d, fill hc K G d) =
      ∑ u with endColour u = true ∧ u.1 ∈ K ∧ skipNext hc K (skipNext hc K u) = u, G u := by
  have hfill : ∀ d, endColour d = true → fill hc K G d = G (start hc K d) := fun d h => by
    rw [fill, h, if_pos rfl]
  have hclear : ∀ z, G z ≠ 0 → IsClear hc K P z := fun z hz u hu hs hP =>
    hz (hs ▸ hG.zero u hP hu)
  refine sum_bij_ne_zero (fun d _ _ => start hc K d) ?_ ?_ ?_ ?_
  · intro d hd' hne
    obtain ⟨hu, hb⟩ := (mem_filter.1 hd').2
    rw [hfill d hu] at hne
    refine mem_filter.2 ⟨mem_univ _, (endColour_start d).trans hu, start_mem hd.meets d, ?_⟩
    rw [hd.skipNext_skipNext hu,
      (hd.pair_last d hu (hclear _ hne) (by rw [hb])).1]
  · intro a ha hane b hb hbne hab
    obtain ⟨hua, hba⟩ := (mem_filter.1 ha).2
    obtain ⟨hub, hbb⟩ := (mem_filter.1 hb).2
    rw [hfill a hua] at hane
    rw [hfill b hub] at hbne
    have h1 := (hd.pair_last a hua (hclear _ hane) (by rw [hba])).2
    have h2 := (hd.pair_last b hub (hclear _ hbne) (by rw [hbb])).2
    rw [hba, hd.last_eq_of_start hab] at h1
    rw [hbb] at h2
    exact hd.eq_of_line hab (by omega)
  · intro z hz hne
    obtain ⟨hu, hk, hret⟩ := (mem_filter.1 hz).2
    have hl : endColour (last hc K z) = true := (endColour_last z).trans hu
    have hs : start hc K (last hc K z) = z := (start_last hd.meets z).trans (start_of_mem hk)
    have e1 := hd.skipNext_skipNext hu
    rw [start_of_mem hk, hret] at e1
    have hle := hd.depth_le_last (faceNext edge (faceNext edge (last hc K z)))
    rw [hd.last_eq_of_start (v := z) (e1.symm.trans (start_of_mem hk).symm)] at hle
    obtain ⟨b, hb1, hb2, hb3⟩ := hd.exists_bigon hl (by rw [hs]; exact hclear z hne)
      (by rw [hs]; exact e1.symm) hle
    refine ⟨b, mem_filter.2 ⟨mem_univ _, hb1, hb2⟩, ?_, hb3.trans hs⟩
    rwa [hfill b hb1, hb3, hs]
  · intro d hd' _
    exact hfill d (mem_filter.1 hd').2.1

end FloerAnalysis.Gadget
