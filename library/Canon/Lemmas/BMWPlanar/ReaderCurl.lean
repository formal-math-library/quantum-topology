/-
A box with two neighbouring end points joined is a curl of the diagram code.
-/
import Canon.Lemmas.BMWPlanar.BridgeErase

/-!
# A box with two neighbouring end points joined is a curl

Relation (iii) of the planar algebra BMW, read on diagram codes: when a box of a network has its
two right end points joined, or its two upper end points, a code of the network is a code of the
network without the box, with a curl added.  The curl is positive or negative according to the
label of the box and to the side on which the end points are joined.

* `PlanarAlgebraB.BMW.Model.Presents.addsCurl_right`: the two right end points are joined.
* `PlanarAlgebraB.BMW.Model.Presents.addsCurl_top`: the two upper end points are joined.

Both are computed in a finite picture of the pairing of the network near the box
(`Canon.Lemmas.BMWPlanar.BridgeErase`).
-/

namespace PlanarAlgebraB

namespace BMW

namespace Model

open Diagram

/-- A block with one box, in which the dart `k₀` of the box is joined to the next dart
counterclockwise, adds a curl to the code when the crossing of the box can be erased. -/
theorem Presents.addsCurl_of_erases {nu nb nv : List (ℕ × Slice Label)} {D D' : PD} {ν : ℕ}
    {fb : Bool} {k₀ : ZMod 4} (hadm : Admissible (nu ++ nb ++ nv))
    (hD : Presents (boxNames (nu ++ nb ++ nv)) (boxFlags ((nu ++ nb ++ nv).map Prod.snd))
      (runWord (nu ++ nb ++ nv) init) D)
    (hbn : boxNames nb = [ν]) (hfl : boxFlags (nb.map Prod.snd) = [fb])
    (he : (runWord nb (runWord nu init)).e (Pt.dart ν k₀) = Pt.dart ν (k₀ + 1))
    (hcs : ∃ cs : List D.Crossing,
      cs.map (fun c : D.Crossing => (c : ℕ)) = List.range' (boxNames nu).length 1 ∧
        D.Erases cs D') :
    PD.AddsCurl (!(decide (k₀ = 1 ∨ k₀ = 3) == fb)) D' D := by
  obtain ⟨cs, hval, her⟩ := hcs
  obtain ⟨c, rfl, hc⟩ := List.map_eq_singleton_iff.1 hval
  have hbnD : boxNames (nu ++ nb ++ nv) = boxNames nu ++ [ν] ++ boxNames nv := by
    rw [boxNames_append, boxNames_append, hbn]
  have hflD : boxFlags ((nu ++ nb ++ nv).map Prod.snd) =
      boxFlags (nu.map Prod.snd) ++ [fb] ++ boxFlags (nv.map Prod.snd) := by
    rw [List.map_append, List.map_append, boxFlags_append, boxFlags_append, hfl]
  have hname : (boxNames (nu ++ nb ++ nv)).getD (c : ℕ) 0 = ν := by
    rw [hbnD, hc]
    simp
  have hflag : (boxFlags ((nu ++ nb ++ nv).map Prod.snd)).getD (c : ℕ) false = fb := by
    rw [hflD, hc, ← length_boxFlags nu]
    simp
  -- the pair of darts of the curl is not touched by the slices that follow
  have W₁ : WF (runWord nb (runWord nu init)) := by
    have := wf_runWord_init hadm.left
    rwa [runWord_append] at this
  have hfr : ∀ ng ∈ nv, Fresh (runWord nb (runWord nu init)) ng := fun ng hng => by
    have := fresh_runWord_init hadm hng
    rwa [runWord_append] at this
  have hF : (runWord (nu ++ nb ++ nv) init).e (Pt.dart ν k₀) = Pt.dart ν (k₀ + 1) := by
    rw [runWord_append, runWord_append, runWord_e_of W₁ hadm.right hfr
      (fun hh => W₁.marker _ hh ν k₀ rfl) (by rw [he]; exact fun hh => W₁.marker _ hh ν _ rfl)
      (fun ng _ => dart_notMem_named ν k₀ ng)
      (fun ng _ => by rw [he]; exact dart_notMem_named ν _ ng), he]
  refine ⟨(c, k₀), ?_, ?_, her⟩
  · apply pt_injective (nodup_boxNames hadm) (le_of_eq hD.num)
    rw [← hD.apply_pt]
    simp only [pt, PD.rot, hname]
    exact hF
  · rw [hD.isOver, Bool.not_not]
    simp only [PD.overOfOdd, hflag]

/-- The names of the boxes before and after a block are different from the name of its box. -/
theorem ne_of_mem_boxNames {nu nb nv : List (ℕ × Slice Label)} {ν : ℕ}
    (hadm : Admissible (nu ++ nb ++ nv)) (hbn : ν ∈ boxNames nb) {c : ℕ}
    (hc : c ∈ boxNames (nu ++ nv)) : ν ≠ c := by
  rintro rfl
  have hnd := nodup_boxNames hadm
  rw [boxNames_append, boxNames_append] at hnd
  rw [boxNames_append] at hc
  rcases List.mem_append.1 hc with hc | hc
  · exact (List.disjoint_of_nodup_append (List.nodup_append.1 hnd).1) hc hbn
  · exact (List.disjoint_of_nodup_append hnd) (List.mem_append_right _ hbn) hc

/-- The block of a box with its two right end points joined: the darts `2` and `3` of the box
are joined, and the crossing of the box can be erased. -/
theorem erases_curl_right {nu nv : List (ℕ × Slice Label)} {D D' : PD} {ν μ i : ℕ} (l : Label 2)
    (hadm : Admissible (nu ++ [(μ, Slice.cap (i + 1)), (ν, Slice.box i l),
      (0, Slice.cup (i + 1))] ++ nv))
    (hrow : i + 1 ≤ (runWord nu init).row.length)
    (hD : Presents (boxNames (nu ++ [(μ, Slice.cap (i + 1)), (ν, Slice.box i l),
        (0, Slice.cup (i + 1))] ++ nv))
      (boxFlags ((nu ++ [(μ, Slice.cap (i + 1)), (ν, Slice.box i l),
        (0, Slice.cup (i + 1))] ++ nv).map Prod.snd))
      (runWord (nu ++ [(μ, Slice.cap (i + 1)), (ν, Slice.box i l),
        (0, Slice.cup (i + 1))] ++ nv) init) D)
    (hD' : Presents (boxNames (nu ++ nv)) (boxFlags ((nu ++ nv).map Prod.snd))
      (runWord (nu ++ nv) init) D') :
    (runWord [(μ, Slice.cap (i + 1)), (ν, Slice.box i l), (0, Slice.cup (i + 1))]
        (runWord nu init)).e (Pt.dart ν 2) = Pt.dart ν 3 ∧
      ∃ cs : List D.Crossing,
        cs.map (fun c : D.Crossing => (c : ℕ)) = List.range' (boxNames nu).length 1 ∧
          D.Erases cs D' := by
  set nb : List (ℕ × Slice Label) :=
    [(μ, Slice.cap (i + 1)), (ν, Slice.box i l), (0, Slice.cup (i + 1))] with hnb
  have hadm' : Admissible (nu ++ [] ++ nv) := by
    rw [List.append_nil]
    exact List.Pairwise.sublist (List.Sublist.append (List.sublist_append_left nu nb)
      (List.Sublist.refl nv)) hadm
  have W₀ : WF (runWord nu init) := wf_runWord_init hadm.left.left
  obtain ⟨lrow, r, p, hrow0, hl⟩ := exists_row_eq_one (Nat.lt_of_succ_le hrow)
  have hfμ : Fresh (runWord nu init) (μ, Slice.cap (i + 1)) :=
    fresh_runWord_init hadm.left (by simp [hnb])
  have hfν : Fresh (runWord nu init) (ν, Slice.box i l) :=
    fresh_runWord_init hadm.left (by simp [hnb])
  have H : IsLocal (runWord nu init) (fun _ : Fin 1 => p) (fun _ : Fin 1 => ν)
      (fun _ : Fin 1 => μ) :=
    { wf := W₀
      mem := fun _ => by rw [hrow0]; simp
      inj := fun _ _ _ => Subsingleton.elim _ _
      apart := fun _ _ => W₀.pairing.2 p
      bx_inj := fun _ _ _ => Subsingleton.elim _ _
      cp_inj := fun _ _ _ => Subsingleton.elim _ _
      box := fun _ k => hfν _ ⟨k, rfl⟩
      cap := fun _ s => hfμ _ ⟨s, rfl⟩ }
  have hrow₀ : (runWord nu init).row = lrow ++ [Loc.hang (0 : Fin 1)].map
      (Loc.pt (fun _ : Fin 1 => p) (runWord nu init).e (fun _ : Fin 1 => ν)
        (fun _ : Fin 1 => μ)) ++ r := by
    rw [hrow0]; simp [Loc.pt]
  have w0 : Window (Loc.pt (fun _ : Fin 1 => p) (runWord nu init).e (fun _ : Fin 1 => ν)
      (fun _ : Fin 1 => μ)) (runWord nu init).e lrow r (runWord nu init).loops Loc.base
      [Loc.hang 0] 0 (runWord nu init) :=
    ⟨H.frame, W₀.pairing, hrow₀, rfl⟩
  have w1 := w0.capStep hl [Loc.hang 0] [] rfl rfl (m := μ) (Loc.leg 0 false) (Loc.leg 0 true)
    rfl rfl
  have w2 := w1.boxStep hl [] [Loc.leg 0 true] rfl rfl (c := ν) (Loc.mark 0 0) (Loc.mark 0 1)
    (Loc.mark 0 2) (Loc.mark 0 3) rfl rfl rfl rfl
  have w3 := w2.cupStep hl [Loc.mark 0 1] [] rfl rfl
  have w4 := w3.cut (Loc.dart 0 0) (Loc.dart 0 2)
  have w5 := w4.cut (Loc.dart 0 1) (Loc.dart 0 3)
  have hpart : ∀ j : Fin 1, (Loc.part j : Loc 1 1 1) ∈ {j : Loc 1 1 1 | j.isHP = true} ∧
      Equiv.swap (Loc.hang 0 : Loc 1 1 1) (Loc.mark 0 1) (Loc.part j) = Loc.part j := by decide
  have hsim := H.sim hrow₀ (by decide) w5 w0 W₀ (Equiv.swap (Loc.hang 0) (Loc.mark 0 1))
    {j | j.isHP = true} (by decide) (by decide) (by decide) (by decide) hpart
  refine ⟨(w3.frame.on (Loc.dart 0 2)).trans (congrArg _ (by decide : _ = Loc.dart 0 3)), ?_⟩
  refine Presents.erases_block (nb := nb) (nb' := []) hadm hadm' hD
    (by rw [List.append_nil]; exact hD') rfl (π := liftPerm H.injective _) hsim
    (fun ng hng x hx => ?_) (fun c hc k => ?_) ?_
  · have hfr : Fresh (runWord nu init) ng := by
      have hadm2 : Admissible (nu ++ (nb ++ nv)) := by rw [← List.append_assoc]; exact hadm
      exact fresh_runWord_init hadm2 (List.mem_append_right _ hng)
    refine H.named_mem _ _ hfr (fun _ k hk => ?_) (fun _ s hs => ?_) hx
    · exact Set.disjoint_left.1 (hadm.disjoint (ng := (ν, Slice.box i l))
        (List.mem_append_right _ (by simp [hnb])) hng) ⟨k, rfl⟩ hk
    · exact Set.disjoint_left.1 (hadm.disjoint (ng := (μ, Slice.cap (i + 1)))
        (List.mem_append_right _ (by simp [hnb])) hng) ⟨s, rfl⟩ hs
  · exact H.dart_mem _ _ hpart
      (fun _ => ne_of_mem_boxNames hadm (show ν ∈ [ν] from List.mem_singleton_self ν) hc) k
  · exact w5.loops_eq w0 (by decide)

/-- **Relation (iii), right.**  A box with its two right end points joined is a curl: a code
of a network with such a box is a code of the network without it, with a curl added, positive
for the label `R` and negative for `Q`. -/
theorem Presents.addsCurl_right {nu nv : List (ℕ × Slice Label)} {D D' : PD} {ν μ i : ℕ}
    (l : Label 2)
    (hadm : Admissible (nu ++ [(μ, Slice.cap (i + 1)), (ν, Slice.box i l),
      (0, Slice.cup (i + 1))] ++ nv))
    (hrow : i + 1 ≤ (runWord nu init).row.length)
    (hD : Presents (boxNames (nu ++ [(μ, Slice.cap (i + 1)), (ν, Slice.box i l),
        (0, Slice.cup (i + 1))] ++ nv))
      (boxFlags ((nu ++ [(μ, Slice.cap (i + 1)), (ν, Slice.box i l),
        (0, Slice.cup (i + 1))] ++ nv).map Prod.snd))
      (runWord (nu ++ [(μ, Slice.cap (i + 1)), (ν, Slice.box i l),
        (0, Slice.cup (i + 1))] ++ nv) init) D)
    (hD' : Presents (boxNames (nu ++ nv)) (boxFlags ((nu ++ nv).map Prod.snd))
      (runWord (nu ++ nv) init) D') :
    PD.AddsCurl (decide (l = Label.R)) D' D := by
  obtain ⟨he, hcs⟩ := erases_curl_right l hadm hrow hD hD'
  cases l
  · exact Presents.addsCurl_of_erases (k₀ := 2) (fb := true) hadm hD rfl rfl he hcs
  · exact Presents.addsCurl_of_erases (k₀ := 2) (fb := false) hadm hD rfl rfl he hcs

/-- The block of a box with its two upper end points joined: the darts `3` and `0` of the box
are joined, and the crossing of the box can be erased. -/
theorem erases_curl_top {nu nv : List (ℕ × Slice Label)} {D D' : PD} {ν μ i : ℕ} (l : Label 2)
    (hadm : Admissible (nu ++ [(μ, Slice.cap i), (ν, Slice.box i l),
      (0, Slice.cup (i + 1))] ++ nv))
    (hrow : i + 1 ≤ (runWord nu init).row.length)
    (hD : Presents (boxNames (nu ++ [(μ, Slice.cap i), (ν, Slice.box i l),
        (0, Slice.cup (i + 1))] ++ nv))
      (boxFlags ((nu ++ [(μ, Slice.cap i), (ν, Slice.box i l),
        (0, Slice.cup (i + 1))] ++ nv).map Prod.snd))
      (runWord (nu ++ [(μ, Slice.cap i), (ν, Slice.box i l),
        (0, Slice.cup (i + 1))] ++ nv) init) D)
    (hD' : Presents (boxNames (nu ++ nv)) (boxFlags ((nu ++ nv).map Prod.snd))
      (runWord (nu ++ nv) init) D') :
    (runWord [(μ, Slice.cap i), (ν, Slice.box i l), (0, Slice.cup (i + 1))]
        (runWord nu init)).e (Pt.dart ν 3) = Pt.dart ν (3 + 1) ∧
      ∃ cs : List D.Crossing,
        cs.map (fun c : D.Crossing => (c : ℕ)) = List.range' (boxNames nu).length 1 ∧
          D.Erases cs D' := by
  set nb : List (ℕ × Slice Label) :=
    [(μ, Slice.cap i), (ν, Slice.box i l), (0, Slice.cup (i + 1))] with hnb
  have hadm' : Admissible (nu ++ [] ++ nv) := by
    rw [List.append_nil]
    exact List.Pairwise.sublist (List.Sublist.append (List.sublist_append_left nu nb)
      (List.Sublist.refl nv)) hadm
  have W₀ : WF (runWord nu init) := wf_runWord_init hadm.left.left
  obtain ⟨lrow, r, p, hrow0, hl⟩ := exists_row_eq_one (Nat.lt_of_succ_le hrow)
  have hfμ : Fresh (runWord nu init) (μ, Slice.cap i) :=
    fresh_runWord_init hadm.left (by simp [hnb])
  have hfν : Fresh (runWord nu init) (ν, Slice.box i l) :=
    fresh_runWord_init hadm.left (by simp [hnb])
  have H : IsLocal (runWord nu init) (fun _ : Fin 1 => p) (fun _ : Fin 1 => ν)
      (fun _ : Fin 1 => μ) :=
    { wf := W₀
      mem := fun _ => by rw [hrow0]; simp
      inj := fun _ _ _ => Subsingleton.elim _ _
      apart := fun _ _ => W₀.pairing.2 p
      bx_inj := fun _ _ _ => Subsingleton.elim _ _
      cp_inj := fun _ _ _ => Subsingleton.elim _ _
      box := fun _ k => hfν _ ⟨k, rfl⟩
      cap := fun _ s => hfμ _ ⟨s, rfl⟩ }
  have hrow₀ : (runWord nu init).row = lrow ++ [Loc.hang (0 : Fin 1)].map
      (Loc.pt (fun _ : Fin 1 => p) (runWord nu init).e (fun _ : Fin 1 => ν)
        (fun _ : Fin 1 => μ)) ++ r := by
    rw [hrow0]; simp [Loc.pt]
  have w0 : Window (Loc.pt (fun _ : Fin 1 => p) (runWord nu init).e (fun _ : Fin 1 => ν)
      (fun _ : Fin 1 => μ)) (runWord nu init).e lrow r (runWord nu init).loops Loc.base
      [Loc.hang 0] 0 (runWord nu init) :=
    ⟨H.frame, W₀.pairing, hrow₀, rfl⟩
  have w1 := w0.capStep hl [] [Loc.hang 0] rfl rfl (m := μ) (Loc.leg 0 false) (Loc.leg 0 true)
    rfl rfl
  have w2 := w1.boxStep hl [] [Loc.hang 0] rfl rfl (c := ν) (Loc.mark 0 0) (Loc.mark 0 1)
    (Loc.mark 0 2) (Loc.mark 0 3) rfl rfl rfl rfl
  have w3 := w2.cupStep hl [Loc.mark 0 1] [] rfl rfl
  have w4 := w3.cut (Loc.dart 0 0) (Loc.dart 0 2)
  have w5 := w4.cut (Loc.dart 0 1) (Loc.dart 0 3)
  have hpart : ∀ j : Fin 1, (Loc.part j : Loc 1 1 1) ∈ {j : Loc 1 1 1 | j.isHP = true} ∧
      Equiv.swap (Loc.hang 0 : Loc 1 1 1) (Loc.mark 0 1) (Loc.part j) = Loc.part j := by decide
  have hsim := H.sim hrow₀ (by decide) w5 w0 W₀ (Equiv.swap (Loc.hang 0) (Loc.mark 0 1))
    {j | j.isHP = true} (by decide) (by decide) (by decide) (by decide) hpart
  refine ⟨(w3.frame.on (Loc.dart 0 3)).trans (congrArg _ (by decide : _ = Loc.dart 0 (3 + 1))), ?_⟩
  refine Presents.erases_block (nb := nb) (nb' := []) hadm hadm' hD
    (by rw [List.append_nil]; exact hD') rfl (π := liftPerm H.injective _) hsim
    (fun ng hng x hx => ?_) (fun c hc k => ?_) ?_
  · have hfr : Fresh (runWord nu init) ng := by
      have hadm2 : Admissible (nu ++ (nb ++ nv)) := by rw [← List.append_assoc]; exact hadm
      exact fresh_runWord_init hadm2 (List.mem_append_right _ hng)
    refine H.named_mem _ _ hfr (fun _ k hk => ?_) (fun _ s hs => ?_) hx
    · exact Set.disjoint_left.1 (hadm.disjoint (ng := (ν, Slice.box i l))
        (List.mem_append_right _ (by simp [hnb])) hng) ⟨k, rfl⟩ hk
    · exact Set.disjoint_left.1 (hadm.disjoint (ng := (μ, Slice.cap i))
        (List.mem_append_right _ (by simp [hnb])) hng) ⟨s, rfl⟩ hs
  · exact H.dart_mem _ _ hpart
      (fun _ => ne_of_mem_boxNames hadm (show ν ∈ [ν] from List.mem_singleton_self ν) hc) k
  · exact w5.loops_eq w0 (by decide)

/-- **Relation (iii), top.**  A box with its two upper end points joined is a curl: a code of
a network with such a box is a code of the network without it, with a curl added, positive for
the label `Q` and negative for `R`. -/
theorem Presents.addsCurl_top {nu nv : List (ℕ × Slice Label)} {D D' : PD} {ν μ i : ℕ}
    (l : Label 2)
    (hadm : Admissible (nu ++ [(μ, Slice.cap i), (ν, Slice.box i l),
      (0, Slice.cup (i + 1))] ++ nv))
    (hrow : i + 1 ≤ (runWord nu init).row.length)
    (hD : Presents (boxNames (nu ++ [(μ, Slice.cap i), (ν, Slice.box i l),
        (0, Slice.cup (i + 1))] ++ nv))
      (boxFlags ((nu ++ [(μ, Slice.cap i), (ν, Slice.box i l),
        (0, Slice.cup (i + 1))] ++ nv).map Prod.snd))
      (runWord (nu ++ [(μ, Slice.cap i), (ν, Slice.box i l),
        (0, Slice.cup (i + 1))] ++ nv) init) D)
    (hD' : Presents (boxNames (nu ++ nv)) (boxFlags ((nu ++ nv).map Prod.snd))
      (runWord (nu ++ nv) init) D') :
    PD.AddsCurl (decide (l = Label.Q)) D' D := by
  obtain ⟨he, hcs⟩ := erases_curl_top l hadm hrow hD hD'
  cases l
  · exact Presents.addsCurl_of_erases (k₀ := 3) (fb := true) hadm hD rfl rfl he hcs
  · exact Presents.addsCurl_of_erases (k₀ := 3) (fb := false) hadm hD rfl rfl he hcs

end Model

end BMW

end PlanarAlgebraB
