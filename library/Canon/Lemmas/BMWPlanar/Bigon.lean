/-
Two boxes with different labels that bound a face with two sides are a bigon of the diagram code.
-/
import Canon.Lemmas.BMWPlanar.ReaderCurl

/-!
# Two boxes with different labels bound a bigon

Relations (i) and (ii) of the planar algebra BMW, read on diagram codes: when two boxes with
different labels of a network are joined by two strings that bound a face with two sides, a code
of the network is a code of the network without the two boxes, with a bigon added.

* `PlanarAlgebraB.BMW.Model.Presents.addsBigon_box_box`: a box above a box; without the boxes two
  strings remain.
* `PlanarAlgebraB.BMW.Model.Presents.addsBigon_beside`: two boxes side by side, joined above by a
  cap and below by a cup; without the boxes a cup above a cap remains.

Both are computed in a finite picture of the pairing of the network near the two boxes
(`Canon.Lemmas.BMWPlanar.BridgeErase`).  Two points hang at the block, and they may be partners
of each other; the picture then holds one of them with its partner, and the permutation that
compares two readings of the block moves the partner.  The first part of the file allows this:

* `PlanarAlgebraB.BMW.Model.IsLocal.sim_of_part`: two readings of a block correspond, for a
  permutation that fixes the partners that do not hang in the window.
* `PlanarAlgebraB.BMW.Model.IsLocal.erases_block`: erasing the boxes of a block, from two windows
  and a permutation of the indices that carries one picture to the other.
* `PlanarAlgebraB.BMW.Model.Presents.addsBigon_of_erases`: two erased crossings joined by two arcs,
  on strands of which one passes over at both, are a bigon.
-/

namespace PlanarAlgebraB

namespace BMW

namespace Model

open Diagram

/-! ### Blocks whose window holds a pair of partners -/

namespace IsLocal

variable {S : St} {h b c : ℕ} {P : Fin h → Pt} {bx : Fin b → ℕ} {cp : Fin c → ℕ}

/-- A point of the picture that hangs beside the window does not hang in the window. -/
theorem notMem_of_mem (H : IsLocal S P bx cp) {lrow r : List Pt} {T₀ : List (Loc h b c)}
    (hrow₀ : S.row = lrow ++ T₀.map (Loc.pt P S.e bx cp) ++ r) {x : Loc h b c}
    (hx : Loc.pt P S.e bx cp x ∈ lrow ++ r) : x ∉ T₀ := by
  intro hxT
  have hnd := H.wf.nodup
  rw [hrow₀] at hnd
  have h1 : Loc.pt P S.e bx cp x ∈ T₀.map (Loc.pt P S.e bx cp) := List.mem_map_of_mem hxT
  rcases List.mem_append.1 hx with h' | h'
  · exact (List.disjoint_of_nodup_append (List.nodup_append.1 hnd).1) h' h1
  · exact (List.disjoint_of_nodup_append hnd) (List.mem_append_right _ h1) h'

/-- **Two readings of a block correspond**, also when partners of points that hang in the window
hang in the window themselves: the permutation `σ` of the indices need not fix these. -/
theorem sim_of_part (H : IsLocal S P bx cp) {lrow r : List Pt} {T₀ : List (Loc h b c)}
    (hrow₀ : S.row = lrow ++ T₀.map (Loc.pt P S.e bx cp) ++ r) (hT₀ : ∀ j, Loc.hang j ∈ T₀)
    {n₀ : ℕ} {τ₁ τ₂ : Loc h b c → Loc h b c} {T₁ T₂ : List (Loc h b c)} {n₁ n₂ : ℕ}
    {S₁ S₂ : St} (w₁ : Window (Loc.pt P S.e bx cp) S.e lrow r n₀ τ₁ T₁ n₁ S₁)
    (w₂ : Window (Loc.pt P S.e bx cp) S.e lrow r n₀ τ₂ T₂ n₂ S₂) (W₂ : WF S₂)
    (σ : Equiv.Perm (Loc h b c)) (J : Set (Loc h b c)) (hJ : ∀ j ∈ J, τ₂ j ∈ J)
    (hσ : ∀ j ∈ J, τ₁ (σ j) = σ (τ₂ j)) (hT : T₁ = T₂.map σ) (hTJ : ∀ j ∈ T₂, j ∈ J)
    (hpart : ∀ j, Loc.part j ∈ T₀ ∨ Loc.part j ∈ J ∧ σ (Loc.part j) = Loc.part j) :
    Sim (liftPerm H.injective σ)
      ((Set.range (Loc.pt P S.e bx cp))ᶜ ∪ Loc.pt P S.e bx cp '' J) S₁ S₂ := by
  subst hT
  have key : ∀ j, Loc.pt P S.e bx cp j ∈ lrow ++ r → j ∈ J ∧ σ j = j := fun j hj => by
    obtain ⟨j', rfl⟩ := H.eq_part_of_mem hrow₀ hT₀ hj
    exact (hpart j').resolve_left (H.notMem_of_mem hrow₀ hj)
  have hfix : ∀ l' : List Pt, (∀ y ∈ l', y ∈ lrow ++ r) →
      l'.map (liftPerm H.injective σ) = l' := fun l' hl' =>
    map_liftPerm_eq_self H.injective σ l' fun j hj => (key j (hl' _ hj)).2
  refine Frame.sim w₁.frame w₂.frame w₁.pairing W₂ σ J hJ hσ ?_ fun j hj => ?_
  · rw [w₁.row, w₂.row, List.map_append, List.map_append,
      hfix lrow fun y hy => List.mem_append_left _ hy,
      hfix r fun y hy => List.mem_append_right _ hy, List.map_map, List.map_map]
    congr 2
    exact List.map_congr_left fun j _ => (liftPerm_apply H.injective σ j).symm
  · rw [w₂.row] at hj
    rcases List.mem_append.1 hj with hj | hj
    · rcases List.mem_append.1 hj with hj | hj
      · exact (key j (List.mem_append_left _ hj)).1
      · obtain ⟨j', hj', hjj⟩ := List.mem_map.1 hj
        rw [← H.injective hjj]
        exact hTJ j' hj'
    · exact (key j (List.mem_append_right _ hj)).1

/-- The darts of the boxes other than those of the block are points of comparison, fixed by
the permutation, also when partners of points that hang in the window hang in the window
themselves. -/
theorem dart_mem_of_part (H : IsLocal S P bx cp) {lrow r : List Pt} {T₀ : List (Loc h b c)}
    (hrow₀ : S.row = lrow ++ T₀.map (Loc.pt P S.e bx cp) ++ r) (σ : Equiv.Perm (Loc h b c))
    (J : Set (Loc h b c))
    (hpart : ∀ j, Loc.part j ∈ T₀ ∨ Loc.part j ∈ J ∧ σ (Loc.part j) = Loc.part j) {c' : ℕ}
    (hc' : ∀ j, bx j ≠ c') (k : ZMod 4) :
    Pt.dart c' k ∈ (Set.range (Loc.pt P S.e bx cp))ᶜ ∪ Loc.pt P S.e bx cp '' J ∧
      liftPerm H.injective σ (Pt.dart c' k) = Pt.dart c' k := by
  by_cases hr : Pt.dart c' k ∈ Set.range (Loc.pt P S.e bx cp)
  · obtain ⟨x, hx⟩ := hr
    obtain ⟨j, rfl⟩ := H.eq_part_of_dart hc' hx
    rcases hpart j with hj | hj
    · have hmem : Loc.pt P S.e bx cp (Loc.part j) ∈ S.row := by
        rw [hrow₀]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hj))
      exact absurd hx (H.wf.marker _ hmem c' k)
    · rw [← hx]
      exact ⟨Or.inr ⟨_, hj.1, rfl⟩, by rw [liftPerm_apply, hj.2]⟩
  · exact ⟨Or.inl hr, liftPerm_of_notMem _ _ hr⟩

/-- **Erasing the boxes of a block, in a finite picture.**  Two lists of named slices differ in
a block, which has no boxes in the second list.  When the state read off the first list up to
and including its block, with the boxes of the block cut out, and the state read off the second
list up to and including its block are seen through the same window, their pictures correspond
by a permutation of the indices and show as many closed strings, then a code of the second list
is a code of the first with the crossings of the boxes of the block erased. -/
theorem erases_block {nu nb nb' nv : List (ℕ × Slice Label)} {D D' : PD}
    (H : IsLocal (runWord nu init) P bx cp) (hadm : Admissible (nu ++ nb ++ nv))
    (hadm' : Admissible (nu ++ nb' ++ nv))
    (hD : Presents (boxNames (nu ++ nb ++ nv)) (boxFlags ((nu ++ nb ++ nv).map Prod.snd))
      (runWord (nu ++ nb ++ nv) init) D)
    (hD' : Presents (boxNames (nu ++ nb' ++ nv)) (boxFlags ((nu ++ nb' ++ nv).map Prod.snd))
      (runWord (nu ++ nb' ++ nv) init) D')
    (hnb' : boxNames nb' = []) (hbx : ∀ j, bx j ∈ boxNames nb)
    (hcp : ∀ j s, ∃ ng, (ng ∈ nb ∨ ng ∈ nb') ∧ Pt.leg (cp j) s ∈ named ng)
    {lrow r : List Pt} {T₀ : List (Loc h b c)}
    (hrow₀ : (runWord nu init).row =
      lrow ++ T₀.map (Loc.pt P (runWord nu init).e bx cp) ++ r)
    (hT₀ : ∀ j, Loc.hang j ∈ T₀) {τ₁ τ₂ : Loc h b c → Loc h b c} {T₁ T₂ : List (Loc h b c)}
    {n₁ n₂ : ℕ}
    (w₁ : Window (Loc.pt P (runWord nu init).e bx cp) (runWord nu init).e lrow r
      (runWord nu init).loops τ₁ T₁ n₁ (cutBoxes (boxNames nb) (runWord nb (runWord nu init))))
    (w₂ : Window (Loc.pt P (runWord nu init).e bx cp) (runWord nu init).e lrow r
      (runWord nu init).loops τ₂ T₂ n₂ (runWord nb' (runWord nu init)))
    (σ : Equiv.Perm (Loc h b c)) (J : Set (Loc h b c)) (hJ : ∀ j ∈ J, τ₂ j ∈ J)
    (hσ : ∀ j ∈ J, τ₁ (σ j) = σ (τ₂ j)) (hT : T₁ = T₂.map σ) (hTJ : ∀ j ∈ T₂, j ∈ J)
    (hpart : ∀ j, Loc.part j ∈ T₀ ∨ Loc.part j ∈ J ∧ σ (Loc.part j) = Loc.part j)
    (hn : n₁ = n₂) :
    ∃ cs : List D.Crossing,
      cs.map (fun c : D.Crossing => (c : ℕ)) =
        List.range' (boxNames nu).length (boxNames nb).length ∧ D.Erases cs D' := by
  have W₂ : WF (runWord nb' (runWord nu init)) := by
    have := wf_runWord_init hadm'.left
    rwa [runWord_append] at this
  have hsim := H.sim_of_part hrow₀ hT₀ w₁ w₂ W₂ σ J hJ hσ hT hTJ hpart
  refine Presents.erases_block hadm hadm' hD hD' hnb' hsim (fun ng hng x hx => ?_)
    (fun c' hc' k => ?_) (w₁.loops_eq w₂ hn)
  · have hfr : Fresh (runWord nu init) ng := by
      have hadm2 : Admissible (nu ++ (nb ++ nv)) := by rw [← List.append_assoc]; exact hadm
      exact fresh_runWord_init hadm2 (List.mem_append_right _ hng)
    refine H.named_mem _ _ hfr (fun j k hk => ?_) (fun j s hs => ?_) hx
    · obtain ⟨ng', h1, h2⟩ := mem_boxNames (hbx j)
      exact Set.disjoint_left.1 (hadm.disjoint (List.mem_append_right _ h1) hng) (h2 k) hk
    · obtain ⟨ng', h1 | h1, h2⟩ := hcp j s
      · exact Set.disjoint_left.1 (hadm.disjoint (List.mem_append_right _ h1) hng) h2 hs
      · exact Set.disjoint_left.1 (hadm'.disjoint (List.mem_append_right _ h1) hng) h2 hs
  · exact H.dart_mem_of_part hrow₀ _ _ hpart
      (fun j => ne_of_mem_boxNames hadm (hbx j) hc') k

end IsLocal

/-! ### From two erased crossings to a bigon -/

/-- A block with two boxes, in which the dart after `ka` of the first box is joined to the dart
`kb` of the second and the dart after `kb` of the second to the dart `ka` of the first, on
strands of which one passes over at both boxes, adds a bigon to the code when the crossings of
the two boxes can be erased. -/
theorem Presents.addsBigon_of_erases {nu nb nv : List (ℕ × Slice Label)} {D D' : PD}
    {ν₁ ν₂ : ℕ} {f₁ f₂ : Bool} {ka kb : ZMod 4} (hadm : Admissible (nu ++ nb ++ nv))
    (hD : Presents (boxNames (nu ++ nb ++ nv)) (boxFlags ((nu ++ nb ++ nv).map Prod.snd))
      (runWord (nu ++ nb ++ nv) init) D)
    (hbn : boxNames nb = [ν₁, ν₂]) (hfl : boxFlags (nb.map Prod.snd) = [f₁, f₂])
    (h₁ : (runWord nb (runWord nu init)).e (Pt.dart ν₁ (ka + 1)) = Pt.dart ν₂ kb)
    (h₂ : (runWord nb (runWord nu init)).e (Pt.dart ν₂ (kb + 1)) = Pt.dart ν₁ ka)
    (hpar : (decide (ka = 1 ∨ ka = 3) == f₁) ≠ (decide (kb = 1 ∨ kb = 3) == f₂))
    (hcs : ∃ cs : List D.Crossing,
      cs.map (fun c : D.Crossing => (c : ℕ)) = List.range' (boxNames nu).length 2 ∧
        D.Erases cs D') :
    PD.AddsBigon D' D := by
  obtain ⟨cs, hval, her⟩ := hcs
  rw [show List.range' (boxNames nu).length 2 = [(boxNames nu).length, (boxNames nu).length + 1]
    from rfl] at hval
  obtain ⟨x₁, cs', rfl, hx₁, hval'⟩ := List.map_eq_cons_iff.1 hval
  obtain ⟨x₂, rfl, hx₂⟩ := List.map_eq_singleton_iff.1 hval'
  have hbnD : boxNames (nu ++ nb ++ nv) = boxNames nu ++ [ν₁, ν₂] ++ boxNames nv := by
    rw [boxNames_append, boxNames_append, hbn]
  have hflD : boxFlags ((nu ++ nb ++ nv).map Prod.snd) =
      boxFlags (nu.map Prod.snd) ++ [f₁, f₂] ++ boxFlags (nv.map Prod.snd) := by
    rw [List.map_append, List.map_append, boxFlags_append, boxFlags_append, hfl]
  have hn₁ : (boxNames (nu ++ nb ++ nv)).getD (x₁ : ℕ) 0 = ν₁ := by
    rw [hbnD, hx₁]
    simp
  have hn₂ : (boxNames (nu ++ nb ++ nv)).getD (x₂ : ℕ) 0 = ν₂ := by
    rw [hbnD, hx₂]
    simp
  have hg₁ : (boxFlags ((nu ++ nb ++ nv).map Prod.snd)).getD (x₁ : ℕ) false = f₁ := by
    rw [hflD, hx₁, ← length_boxFlags nu]
    simp
  have hg₂ : (boxFlags ((nu ++ nb ++ nv).map Prod.snd)).getD (x₂ : ℕ) false = f₂ := by
    rw [hflD, hx₂, ← length_boxFlags nu]
    simp
  -- the arcs between the two boxes are not touched by the slices that follow
  have W₁ : WF (runWord nb (runWord nu init)) := by
    have := wf_runWord_init hadm.left
    rwa [runWord_append] at this
  have hfr : ∀ ng ∈ nv, Fresh (runWord nb (runWord nu init)) ng := fun ng hng => by
    have := fresh_runWord_init hadm hng
    rwa [runWord_append] at this
  have hF : ∀ {c c' : ℕ} {k k' : ZMod 4},
      (runWord nb (runWord nu init)).e (Pt.dart c k) = Pt.dart c' k' →
      (runWord (nu ++ nb ++ nv) init).e (Pt.dart c k) = Pt.dart c' k' := by
    intro c c' k k' he
    rw [runWord_append, runWord_append, runWord_e_of W₁ hadm.right hfr
      (fun hh => W₁.marker _ hh c k rfl) (by rw [he]; exact fun hh => W₁.marker _ hh c' _ rfl)
      (fun ng _ => dart_notMem_named c k ng)
      (fun ng _ => by rw [he]; exact dart_notMem_named c' _ ng), he]
  have hinj := pt_injective (nodup_boxNames hadm) (le_of_eq hD.num)
  refine ⟨(x₁, ka), (x₂, kb), ?_, ?_, ?_, ?_, her⟩
  · show x₁ ≠ x₂
    intro hx
    rw [hx] at hx₁
    omega
  · apply hinj
    rw [← hD.apply_pt]
    simp only [pt, PD.rot, hn₁, hn₂]
    exact hF h₁
  · apply hinj
    rw [← hD.apply_pt]
    simp only [pt, PD.rot, hn₁, hn₂]
    exact hF h₂
  · rw [hD.isOver, hD.isOver]
    simp only [PD.overOfOdd, hg₁, hg₂]
    exact hpar

/-! ### Two points that hang and two fresh boxes -/

/-- Two points that hang side by side are different. -/
theorem WF.ne_of_row_eq {S : St} (hS : WF S) {lrow r : List Pt} {p q : Pt}
    (hrow : S.row = lrow ++ p :: q :: r) : p ≠ q := by
  have hnd := hS.nodup
  rw [hrow] at hnd
  rintro rfl
  exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 List.mem_cons_self

/-- Of two points that are not partners, neither is the partner of itself or of the other. -/
theorem WF.apart_pair {S : St} (hS : WF S) {p q : Pt} (hpq : S.e p ≠ q) (j j' : Fin 2) :
    S.e (![p, q] j) ≠ ![p, q] j' := by
  fin_cases j <;> fin_cases j'
  · exact hS.pairing.2 p
  · exact hpq
  · intro hh
    have hh' : S.e q = p := hh
    exact hpq (by rw [← hh']; exact hS.pairing.1 q)
  · exact hS.pairing.2 q

/-- The marks of two boxes whose names are fresh for a state are the partners of the darts and
do not hang. -/
theorem Fresh.pair_box {S : St} {ν₁ ν₂ i₁ i₂ : ℕ} {l l' : Label 2}
    (h₁ : Fresh S (ν₁, Slice.box i₁ l)) (h₂ : Fresh S (ν₂, Slice.box i₂ l')) (j : Fin 2)
    (k : ZMod 4) :
    S.e (Pt.mark (![ν₁, ν₂] j) k) = Pt.dart (![ν₁, ν₂] j) k ∧ Pt.mark (![ν₁, ν₂] j) k ∉ S.row := by
  fin_cases j
  · exact h₁ _ ⟨k, rfl⟩
  · exact h₂ _ ⟨k, rfl⟩

/-! ### A box above a box -/

variable {nu nv : List (ℕ × Slice Label)} {D D' : PD}

/-- The block of two boxes one above the other: the darts `2` and `1` of the upper box are
joined to the darts `3` and `0` of the lower box, and the crossings of the two boxes can be
erased. -/
theorem erases_box_box {ν₁ ν₂ i : ℕ} (l l' : Label 2)
    (hadm : Admissible (nu ++ [(ν₁, Slice.box i l), (ν₂, Slice.box i l')] ++ nv))
    (hrow : i + 2 ≤ (runWord nu init).row.length)
    (hD : Presents (boxNames (nu ++ [(ν₁, Slice.box i l), (ν₂, Slice.box i l')] ++ nv))
      (boxFlags ((nu ++ [(ν₁, Slice.box i l), (ν₂, Slice.box i l')] ++ nv).map Prod.snd))
      (runWord (nu ++ [(ν₁, Slice.box i l), (ν₂, Slice.box i l')] ++ nv) init) D)
    (hD' : Presents (boxNames (nu ++ nv)) (boxFlags ((nu ++ nv).map Prod.snd))
      (runWord (nu ++ nv) init) D') :
    (runWord [(ν₁, Slice.box i l), (ν₂, Slice.box i l')] (runWord nu init)).e
        (Pt.dart ν₁ (1 + 1)) = Pt.dart ν₂ 3 ∧
      (runWord [(ν₁, Slice.box i l), (ν₂, Slice.box i l')] (runWord nu init)).e
        (Pt.dart ν₂ (3 + 1)) = Pt.dart ν₁ 1 ∧
      ∃ cs : List D.Crossing,
        cs.map (fun c : D.Crossing => (c : ℕ)) = List.range' (boxNames nu).length 2 ∧
          D.Erases cs D' := by
  set nb : List (ℕ × Slice Label) := [(ν₁, Slice.box i l), (ν₂, Slice.box i l')] with hnb
  have hadm' : Admissible (nu ++ [] ++ nv) := by
    rw [List.append_nil]
    exact List.Pairwise.sublist (List.Sublist.append (List.sublist_append_left nu nb)
      (List.Sublist.refl nv)) hadm
  have hD'' : Presents (boxNames (nu ++ [] ++ nv)) (boxFlags ((nu ++ [] ++ nv).map Prod.snd))
      (runWord (nu ++ [] ++ nv) init) D' := by
    rw [List.append_nil]
    exact hD'
  have W₀ : WF (runWord nu init) := wf_runWord_init hadm.left.left
  obtain ⟨lrow, r, p, q, hrow0, hl⟩ := exists_row_eq hrow
  have hfν₁ : Fresh (runWord nu init) (ν₁, Slice.box i l) :=
    fresh_runWord_init hadm.left (by simp [hnb])
  have hfν₂ : Fresh (runWord nu init) (ν₂, Slice.box i l') :=
    fresh_runWord_init hadm.left (by simp [hnb])
  have hν : ν₁ ≠ ν₂ := by
    rintro rfl
    have h := hadm.left.right
    rw [Admissible, List.pairwise_cons] at h
    exact Set.disjoint_left.1 (h.1 (ν₁, Slice.box i l') (List.mem_singleton.2 rfl))
      (show Pt.mark ν₁ 0 ∈ named (ν₁, Slice.box i l) from ⟨0, rfl⟩)
      (show Pt.mark ν₁ 0 ∈ named (ν₁, Slice.box i l') from ⟨0, rfl⟩)
  have hbx : ∀ j : Fin 2, ![ν₁, ν₂] j ∈ boxNames nb := by
    intro j
    fin_cases j
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  by_cases hpq : (runWord nu init).e p = q
  · -- the two points that hang at the block are partners
    subst hpq
    have H : IsLocal (runWord nu init) (fun _ : Fin 1 => p) ![ν₁, ν₂] (Fin.elim0 : Fin 0 → ℕ) :=
      { wf := W₀
        mem := fun _ => by rw [hrow0]; simp
        inj := fun _ _ _ => Subsingleton.elim _ _
        apart := fun _ _ => W₀.pairing.2 p
        bx_inj := injective_pair_iff_ne.2 hν
        cp_inj := fun j => j.elim0
        box := hfν₁.pair_box hfν₂
        cap := fun j => j.elim0 }
    have hrow₀ : (runWord nu init).row = lrow ++ [Loc.hang (0 : Fin 1), Loc.part 0].map
        (Loc.pt (fun _ : Fin 1 => p) (runWord nu init).e ![ν₁, ν₂] Fin.elim0) ++ r := by
      rw [hrow0]
      simp [Loc.pt]
    have w0 : Window (Loc.pt (fun _ : Fin 1 => p) (runWord nu init).e ![ν₁, ν₂] Fin.elim0)
        (runWord nu init).e lrow r (runWord nu init).loops Loc.base
        [Loc.hang 0, Loc.part 0] 0 (runWord nu init) :=
      ⟨H.frame, W₀.pairing, hrow₀, rfl⟩
    have w1 := w0.boxStep hl [] [] rfl rfl (c := ν₁) (Loc.mark 0 0) (Loc.mark 0 1)
      (Loc.mark 0 2) (Loc.mark 0 3) rfl rfl rfl rfl
    have w2 := w1.boxStep hl [] [] rfl rfl (c := ν₂) (Loc.mark 1 0) (Loc.mark 1 1)
      (Loc.mark 1 2) (Loc.mark 1 3) rfl rfl rfl rfl
    have w3 := w2.cut (Loc.dart 1 0) (Loc.dart 1 2)
    have w4 := w3.cut (Loc.dart 1 1) (Loc.dart 1 3)
    have w5 := w4.cut (Loc.dart 0 0) (Loc.dart 0 2)
    have w6 := w5.cut (Loc.dart 0 1) (Loc.dart 0 3)
    refine ⟨(w2.frame.on (Loc.dart 0 (1 + 1))).trans (congrArg _ (by decide : _ = Loc.dart 1 3)),
      (w2.frame.on (Loc.dart 1 (3 + 1))).trans (congrArg _ (by decide : _ = Loc.dart 0 1)), ?_⟩
    exact H.erases_block (nb := nb) (nb' := []) hadm hadm' hD hD'' rfl hbx
      (fun j => j.elim0) hrow₀ (by decide) w6 w0
      (Equiv.swap (Loc.hang 0) (Loc.mark 1 1) * Equiv.swap (Loc.part 0) (Loc.mark 1 2))
      {j | j.isHP = true} (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide +kernel)
  · -- the two points that hang at the block are not partners
    have H : IsLocal (runWord nu init) ![p, q] ![ν₁, ν₂] (Fin.elim0 : Fin 0 → ℕ) :=
      { wf := W₀
        mem := fun j => by rw [hrow0]; fin_cases j <;> simp
        inj := injective_pair_iff_ne.2 (W₀.ne_of_row_eq hrow0)
        apart := W₀.apart_pair hpq
        bx_inj := injective_pair_iff_ne.2 hν
        cp_inj := fun j => j.elim0
        box := hfν₁.pair_box hfν₂
        cap := fun j => j.elim0 }
    have hrow₀ : (runWord nu init).row = lrow ++ [Loc.hang (0 : Fin 2), Loc.hang 1].map
        (Loc.pt ![p, q] (runWord nu init).e ![ν₁, ν₂] Fin.elim0) ++ r := by
      rw [hrow0]
      simp [Loc.pt]
    have w0 : Window (Loc.pt ![p, q] (runWord nu init).e ![ν₁, ν₂] Fin.elim0)
        (runWord nu init).e lrow r (runWord nu init).loops Loc.base
        [Loc.hang 0, Loc.hang 1] 0 (runWord nu init) :=
      ⟨H.frame, W₀.pairing, hrow₀, rfl⟩
    have w1 := w0.boxStep hl [] [] rfl rfl (c := ν₁) (Loc.mark 0 0) (Loc.mark 0 1)
      (Loc.mark 0 2) (Loc.mark 0 3) rfl rfl rfl rfl
    have w2 := w1.boxStep hl [] [] rfl rfl (c := ν₂) (Loc.mark 1 0) (Loc.mark 1 1)
      (Loc.mark 1 2) (Loc.mark 1 3) rfl rfl rfl rfl
    have w3 := w2.cut (Loc.dart 1 0) (Loc.dart 1 2)
    have w4 := w3.cut (Loc.dart 1 1) (Loc.dart 1 3)
    have w5 := w4.cut (Loc.dart 0 0) (Loc.dart 0 2)
    have w6 := w5.cut (Loc.dart 0 1) (Loc.dart 0 3)
    refine ⟨(w2.frame.on (Loc.dart 0 (1 + 1))).trans (congrArg _ (by decide : _ = Loc.dart 1 3)),
      (w2.frame.on (Loc.dart 1 (3 + 1))).trans (congrArg _ (by decide : _ = Loc.dart 0 1)), ?_⟩
    exact H.erases_block (nb := nb) (nb' := []) hadm hadm' hD hD'' rfl hbx
      (fun j => j.elim0) hrow₀ (by decide) w6 w0
      (Equiv.swap (Loc.hang 0) (Loc.mark 1 1) * Equiv.swap (Loc.hang 1) (Loc.mark 1 2))
      {j | j.isHP = true} (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide +kernel)

/-- **Relation (i), second half.**  A box above a box with the other label bounds a bigon: a
code of a network with two such boxes is a code of the network without them, with a bigon
added. -/
theorem Presents.addsBigon_box_box {ν₁ ν₂ i : ℕ} {l l' : Label 2} (hl : l ≠ l')
    (hadm : Admissible (nu ++ [(ν₁, Slice.box i l), (ν₂, Slice.box i l')] ++ nv))
    (hrow : i + 2 ≤ (runWord nu init).row.length)
    (hD : Presents (boxNames (nu ++ [(ν₁, Slice.box i l), (ν₂, Slice.box i l')] ++ nv))
      (boxFlags ((nu ++ [(ν₁, Slice.box i l), (ν₂, Slice.box i l')] ++ nv).map Prod.snd))
      (runWord (nu ++ [(ν₁, Slice.box i l), (ν₂, Slice.box i l')] ++ nv) init) D)
    (hD' : Presents (boxNames (nu ++ nv)) (boxFlags ((nu ++ nv).map Prod.snd))
      (runWord (nu ++ nv) init) D') : PD.AddsBigon D' D := by
  obtain ⟨h₁, h₂, hcs⟩ := erases_box_box l l' hadm hrow hD hD'
  have hfl : boxFlags ([(ν₁, Slice.box i l), (ν₂, Slice.box i l')].map Prod.snd) =
      [decide (l = Label.R), decide (l' = Label.R)] := by
    cases l <;> cases l' <;> rfl
  refine Presents.addsBigon_of_erases (ka := 1) (kb := 3) hadm hD rfl hfl h₁ h₂ ?_ hcs
  revert hl
  cases l <;> cases l' <;> decide

/-! ### Two boxes side by side -/

/-- The block of two boxes side by side, joined above by a cap and below by a cup: the darts
`3` and `2` of the left box are joined to the darts `0` and `1` of the right box, and the
crossings of the two boxes can be erased, which leaves a cup above a cap. -/
theorem erases_beside {ν₁ ν₂ μ μ' i : ℕ} (l l' : Label 2)
    (hadm : Admissible (nu ++ [(μ, Slice.cap (i + 1)), (ν₁, Slice.box i l),
      (ν₂, Slice.box (i + 2) l'), (0, Slice.cup (i + 1))] ++ nv))
    (hadm' : Admissible (nu ++ [(0, Slice.cup i), (μ', Slice.cap i)] ++ nv))
    (hrow : i + 2 ≤ (runWord nu init).row.length)
    (hD : Presents (boxNames (nu ++ [(μ, Slice.cap (i + 1)), (ν₁, Slice.box i l),
        (ν₂, Slice.box (i + 2) l'), (0, Slice.cup (i + 1))] ++ nv))
      (boxFlags ((nu ++ [(μ, Slice.cap (i + 1)), (ν₁, Slice.box i l),
        (ν₂, Slice.box (i + 2) l'), (0, Slice.cup (i + 1))] ++ nv).map Prod.snd))
      (runWord (nu ++ [(μ, Slice.cap (i + 1)), (ν₁, Slice.box i l),
        (ν₂, Slice.box (i + 2) l'), (0, Slice.cup (i + 1))] ++ nv) init) D)
    (hD' : Presents (boxNames (nu ++ [(0, Slice.cup i), (μ', Slice.cap i)] ++ nv))
      (boxFlags ((nu ++ [(0, Slice.cup i), (μ', Slice.cap i)] ++ nv).map Prod.snd))
      (runWord (nu ++ [(0, Slice.cup i), (μ', Slice.cap i)] ++ nv) init) D') :
    (runWord [(μ, Slice.cap (i + 1)), (ν₁, Slice.box i l), (ν₂, Slice.box (i + 2) l'),
        (0, Slice.cup (i + 1))] (runWord nu init)).e (Pt.dart ν₁ (2 + 1)) = Pt.dart ν₂ 0 ∧
      (runWord [(μ, Slice.cap (i + 1)), (ν₁, Slice.box i l), (ν₂, Slice.box (i + 2) l'),
        (0, Slice.cup (i + 1))] (runWord nu init)).e (Pt.dart ν₂ (0 + 1)) = Pt.dart ν₁ 2 ∧
      ∃ cs : List D.Crossing,
        cs.map (fun c : D.Crossing => (c : ℕ)) = List.range' (boxNames nu).length 2 ∧
          D.Erases cs D' := by
  set nb : List (ℕ × Slice Label) := [(μ, Slice.cap (i + 1)), (ν₁, Slice.box i l),
    (ν₂, Slice.box (i + 2) l'), (0, Slice.cup (i + 1))] with hnb
  set nb' : List (ℕ × Slice Label) := [(0, Slice.cup i), (μ', Slice.cap i)] with hnb'
  have W₀ : WF (runWord nu init) := wf_runWord_init hadm.left.left
  obtain ⟨lrow, r, p, q, hrow0, hl⟩ := exists_row_eq hrow
  have hfμ : Fresh (runWord nu init) (μ, Slice.cap (i + 1)) :=
    fresh_runWord_init hadm.left (by simp [hnb])
  have hfμ' : Fresh (runWord nu init) (μ', Slice.cap i) :=
    fresh_runWord_init hadm'.left (by simp [hnb'])
  have hfν₁ : Fresh (runWord nu init) (ν₁, Slice.box i l) :=
    fresh_runWord_init hadm.left (by simp [hnb])
  have hfν₂ : Fresh (runWord nu init) (ν₂, Slice.box (i + 2) l') :=
    fresh_runWord_init hadm.left (by simp [hnb])
  have hν : ν₁ ≠ ν₂ := by
    rintro rfl
    have h := hadm.left.right
    rw [Admissible, List.pairwise_cons, List.pairwise_cons] at h
    exact Set.disjoint_left.1 (h.2.1 (ν₁, Slice.box (i + 2) l') (by simp))
      (show Pt.mark ν₁ 0 ∈ named (ν₁, Slice.box i l) from ⟨0, rfl⟩)
      (show Pt.mark ν₁ 0 ∈ named (ν₁, Slice.box (i + 2) l') from ⟨0, rfl⟩)
  have hbx : ∀ j : Fin 2, ![ν₁, ν₂] j ∈ boxNames nb := by
    intro j
    fin_cases j
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  rcases eq_or_ne μ μ' with rfl | hμ <;> by_cases hpq : (runWord nu init).e p = q
  · -- the two caps have the same name, and the two points that hang at the block are partners
    subst hpq
    have H : IsLocal (runWord nu init) (fun _ : Fin 1 => p) ![ν₁, ν₂] (fun _ : Fin 1 => μ) :=
      { wf := W₀
        mem := fun _ => by rw [hrow0]; simp
        inj := fun _ _ _ => Subsingleton.elim _ _
        apart := fun _ _ => W₀.pairing.2 p
        bx_inj := injective_pair_iff_ne.2 hν
        cp_inj := fun _ _ _ => Subsingleton.elim _ _
        box := hfν₁.pair_box hfν₂
        cap := fun _ s => hfμ _ ⟨s, rfl⟩ }
    have hrow₀ : (runWord nu init).row = lrow ++ [Loc.hang (0 : Fin 1), Loc.part 0].map
        (Loc.pt (fun _ : Fin 1 => p) (runWord nu init).e ![ν₁, ν₂] (fun _ : Fin 1 => μ)) ++ r := by
      rw [hrow0]
      simp [Loc.pt]
    have w0 : Window
        (Loc.pt (fun _ : Fin 1 => p) (runWord nu init).e ![ν₁, ν₂] (fun _ : Fin 1 => μ))
        (runWord nu init).e lrow r (runWord nu init).loops Loc.base
        [Loc.hang 0, Loc.part 0] 0 (runWord nu init) :=
      ⟨H.frame, W₀.pairing, hrow₀, rfl⟩
    have w1 := w0.capStep hl [Loc.hang 0] [Loc.part 0] rfl rfl (m := μ) (Loc.leg 0 false)
      (Loc.leg 0 true) rfl rfl
    have w2 := w1.boxStep hl [] [Loc.leg 0 true, Loc.part 0] rfl rfl (c := ν₁) (Loc.mark 0 0)
      (Loc.mark 0 1) (Loc.mark 0 2) (Loc.mark 0 3) rfl rfl rfl rfl
    have w3 := w2.boxStep hl [Loc.mark 0 1, Loc.mark 0 2] [] rfl rfl (c := ν₂) (Loc.mark 1 0)
      (Loc.mark 1 1) (Loc.mark 1 2) (Loc.mark 1 3) rfl rfl rfl rfl
    have w4 := w3.cupStep hl [Loc.mark 0 1] [Loc.mark 1 2] rfl rfl
    have w5 := w4.cut (Loc.dart 1 0) (Loc.dart 1 2)
    have w6 := w5.cut (Loc.dart 1 1) (Loc.dart 1 3)
    have w7 := w6.cut (Loc.dart 0 0) (Loc.dart 0 2)
    have w8 := w7.cut (Loc.dart 0 1) (Loc.dart 0 3)
    have v1 := w0.cupStep hl [] [] rfl rfl
    have v2 := v1.capStep hl [] [] rfl rfl (m := μ) (Loc.leg 0 false) (Loc.leg 0 true)
      rfl rfl
    refine ⟨(w4.frame.on (Loc.dart 0 (2 + 1))).trans
        (congrArg _ (by decide +kernel : _ = Loc.dart 1 0)),
      (w4.frame.on (Loc.dart 1 (0 + 1))).trans
        (congrArg _ (by decide +kernel : _ = Loc.dart 0 2)), ?_⟩
    exact H.erases_block (nb := nb) (nb' := nb') hadm hadm' hD hD' rfl hbx
      (fun _ s => ⟨(μ, Slice.cap (i + 1)), Or.inl (by simp [hnb]), s, rfl⟩) hrow₀ (by decide) w8 v2
      (Equiv.swap (Loc.leg 0 false) (Loc.mark 0 1) *
        Equiv.swap (Loc.leg 0 true) (Loc.mark 1 2))
      {j | j ∈ [Loc.leg 0 false, Loc.leg 0 true]}
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide +kernel)
  · -- the two caps have the same name, and the two points are not partners
    have H : IsLocal (runWord nu init) ![p, q] ![ν₁, ν₂] (fun _ : Fin 1 => μ) :=
      { wf := W₀
        mem := fun j => by rw [hrow0]; fin_cases j <;> simp
        inj := injective_pair_iff_ne.2 (W₀.ne_of_row_eq hrow0)
        apart := W₀.apart_pair hpq
        bx_inj := injective_pair_iff_ne.2 hν
        cp_inj := fun _ _ _ => Subsingleton.elim _ _
        box := hfν₁.pair_box hfν₂
        cap := fun _ s => hfμ _ ⟨s, rfl⟩ }
    have hrow₀ : (runWord nu init).row = lrow ++ [Loc.hang (0 : Fin 2), Loc.hang 1].map
        (Loc.pt ![p, q] (runWord nu init).e ![ν₁, ν₂] (fun _ : Fin 1 => μ)) ++ r := by
      rw [hrow0]
      simp [Loc.pt]
    have w0 : Window (Loc.pt ![p, q] (runWord nu init).e ![ν₁, ν₂] (fun _ : Fin 1 => μ))
        (runWord nu init).e lrow r (runWord nu init).loops Loc.base
        [Loc.hang 0, Loc.hang 1] 0 (runWord nu init) :=
      ⟨H.frame, W₀.pairing, hrow₀, rfl⟩
    have w1 := w0.capStep hl [Loc.hang 0] [Loc.hang 1] rfl rfl (m := μ) (Loc.leg 0 false)
      (Loc.leg 0 true) rfl rfl
    have w2 := w1.boxStep hl [] [Loc.leg 0 true, Loc.hang 1] rfl rfl (c := ν₁) (Loc.mark 0 0)
      (Loc.mark 0 1) (Loc.mark 0 2) (Loc.mark 0 3) rfl rfl rfl rfl
    have w3 := w2.boxStep hl [Loc.mark 0 1, Loc.mark 0 2] [] rfl rfl (c := ν₂) (Loc.mark 1 0)
      (Loc.mark 1 1) (Loc.mark 1 2) (Loc.mark 1 3) rfl rfl rfl rfl
    have w4 := w3.cupStep hl [Loc.mark 0 1] [Loc.mark 1 2] rfl rfl
    have w5 := w4.cut (Loc.dart 1 0) (Loc.dart 1 2)
    have w6 := w5.cut (Loc.dart 1 1) (Loc.dart 1 3)
    have w7 := w6.cut (Loc.dart 0 0) (Loc.dart 0 2)
    have w8 := w7.cut (Loc.dart 0 1) (Loc.dart 0 3)
    have v1 := w0.cupStep hl [] [] rfl rfl
    have v2 := v1.capStep hl [] [] rfl rfl (m := μ) (Loc.leg 0 false) (Loc.leg 0 true)
      rfl rfl
    refine ⟨(w4.frame.on (Loc.dart 0 (2 + 1))).trans
        (congrArg _ (by decide +kernel : _ = Loc.dart 1 0)),
      (w4.frame.on (Loc.dart 1 (0 + 1))).trans
        (congrArg _ (by decide +kernel : _ = Loc.dart 0 2)), ?_⟩
    exact H.erases_block (nb := nb) (nb' := nb') hadm hadm' hD hD' rfl hbx
      (fun _ s => ⟨(μ, Slice.cap (i + 1)), Or.inl (by simp [hnb]), s, rfl⟩) hrow₀ (by decide) w8 v2
      (Equiv.swap (Loc.leg 0 false) (Loc.mark 0 1) *
        Equiv.swap (Loc.leg 0 true) (Loc.mark 1 2))
      {j | j ∈ [Loc.part 0, Loc.part 1, Loc.leg 0 false, Loc.leg 0 true]}
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide +kernel)
  · -- the two caps have different names, and the two points are partners
    subst hpq
    have hcp : ∀ (j : Fin 2) (s : Bool), ∃ ng, (ng ∈ nb ∨ ng ∈ nb') ∧
        Pt.leg (![μ, μ'] j) s ∈ named ng := by
      intro j s
      fin_cases j
      · exact ⟨(μ, Slice.cap (i + 1)), Or.inl (by simp [hnb]), s, rfl⟩
      · exact ⟨(μ', Slice.cap i), Or.inr (by simp [hnb']), s, rfl⟩
    have H : IsLocal (runWord nu init) (fun _ : Fin 1 => p) ![ν₁, ν₂] ![μ, μ'] :=
      { wf := W₀
        mem := fun _ => by rw [hrow0]; simp
        inj := fun _ _ _ => Subsingleton.elim _ _
        apart := fun _ _ => W₀.pairing.2 p
        bx_inj := injective_pair_iff_ne.2 hν
        cp_inj := injective_pair_iff_ne.2 hμ
        box := hfν₁.pair_box hfν₂
        cap := fun j s => by
          fin_cases j
          · exact hfμ _ ⟨s, rfl⟩
          · exact hfμ' _ ⟨s, rfl⟩ }
    have hrow₀ : (runWord nu init).row = lrow ++ [Loc.hang (0 : Fin 1), Loc.part 0].map
        (Loc.pt (fun _ : Fin 1 => p) (runWord nu init).e ![ν₁, ν₂] ![μ, μ']) ++ r := by
      rw [hrow0]
      simp [Loc.pt]
    have w0 : Window (Loc.pt (fun _ : Fin 1 => p) (runWord nu init).e ![ν₁, ν₂] ![μ, μ'])
        (runWord nu init).e lrow r (runWord nu init).loops Loc.base
        [Loc.hang 0, Loc.part 0] 0 (runWord nu init) :=
      ⟨H.frame, W₀.pairing, hrow₀, rfl⟩
    have w1 := w0.capStep hl [Loc.hang 0] [Loc.part 0] rfl rfl (m := μ) (Loc.leg 0 false)
      (Loc.leg 0 true) rfl rfl
    have w2 := w1.boxStep hl [] [Loc.leg 0 true, Loc.part 0] rfl rfl (c := ν₁) (Loc.mark 0 0)
      (Loc.mark 0 1) (Loc.mark 0 2) (Loc.mark 0 3) rfl rfl rfl rfl
    have w3 := w2.boxStep hl [Loc.mark 0 1, Loc.mark 0 2] [] rfl rfl (c := ν₂) (Loc.mark 1 0)
      (Loc.mark 1 1) (Loc.mark 1 2) (Loc.mark 1 3) rfl rfl rfl rfl
    have w4 := w3.cupStep hl [Loc.mark 0 1] [Loc.mark 1 2] rfl rfl
    have w5 := w4.cut (Loc.dart 1 0) (Loc.dart 1 2)
    have w6 := w5.cut (Loc.dart 1 1) (Loc.dart 1 3)
    have w7 := w6.cut (Loc.dart 0 0) (Loc.dart 0 2)
    have w8 := w7.cut (Loc.dart 0 1) (Loc.dart 0 3)
    have v1 := w0.cupStep hl [] [] rfl rfl
    have v2 := v1.capStep hl [] [] rfl rfl (m := μ') (Loc.leg 1 false) (Loc.leg 1 true)
      rfl rfl
    refine ⟨(w4.frame.on (Loc.dart 0 (2 + 1))).trans
        (congrArg _ (by decide +kernel : _ = Loc.dart 1 0)),
      (w4.frame.on (Loc.dart 1 (0 + 1))).trans
        (congrArg _ (by decide +kernel : _ = Loc.dart 0 2)), ?_⟩
    exact H.erases_block (nb := nb) (nb' := nb') hadm hadm' hD hD' rfl hbx
      hcp hrow₀ (by decide) w8 v2
      (Equiv.swap (Loc.leg 1 false) (Loc.mark 0 1) *
        Equiv.swap (Loc.leg 1 true) (Loc.mark 1 2))
      {j | j ∈ [Loc.leg 1 false, Loc.leg 1 true]}
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide +kernel)
  · -- the two caps have different names, and the two points are not partners
    have hcp : ∀ (j : Fin 2) (s : Bool), ∃ ng, (ng ∈ nb ∨ ng ∈ nb') ∧
        Pt.leg (![μ, μ'] j) s ∈ named ng := by
      intro j s
      fin_cases j
      · exact ⟨(μ, Slice.cap (i + 1)), Or.inl (by simp [hnb]), s, rfl⟩
      · exact ⟨(μ', Slice.cap i), Or.inr (by simp [hnb']), s, rfl⟩
    have H : IsLocal (runWord nu init) ![p, q] ![ν₁, ν₂] ![μ, μ'] :=
      { wf := W₀
        mem := fun j => by rw [hrow0]; fin_cases j <;> simp
        inj := injective_pair_iff_ne.2 (W₀.ne_of_row_eq hrow0)
        apart := W₀.apart_pair hpq
        bx_inj := injective_pair_iff_ne.2 hν
        cp_inj := injective_pair_iff_ne.2 hμ
        box := hfν₁.pair_box hfν₂
        cap := fun j s => by
          fin_cases j
          · exact hfμ _ ⟨s, rfl⟩
          · exact hfμ' _ ⟨s, rfl⟩ }
    have hrow₀ : (runWord nu init).row = lrow ++ [Loc.hang (0 : Fin 2), Loc.hang 1].map
        (Loc.pt ![p, q] (runWord nu init).e ![ν₁, ν₂] ![μ, μ']) ++ r := by
      rw [hrow0]
      simp [Loc.pt]
    have w0 : Window (Loc.pt ![p, q] (runWord nu init).e ![ν₁, ν₂] ![μ, μ'])
        (runWord nu init).e lrow r (runWord nu init).loops Loc.base
        [Loc.hang 0, Loc.hang 1] 0 (runWord nu init) :=
      ⟨H.frame, W₀.pairing, hrow₀, rfl⟩
    have w1 := w0.capStep hl [Loc.hang 0] [Loc.hang 1] rfl rfl (m := μ) (Loc.leg 0 false)
      (Loc.leg 0 true) rfl rfl
    have w2 := w1.boxStep hl [] [Loc.leg 0 true, Loc.hang 1] rfl rfl (c := ν₁) (Loc.mark 0 0)
      (Loc.mark 0 1) (Loc.mark 0 2) (Loc.mark 0 3) rfl rfl rfl rfl
    have w3 := w2.boxStep hl [Loc.mark 0 1, Loc.mark 0 2] [] rfl rfl (c := ν₂) (Loc.mark 1 0)
      (Loc.mark 1 1) (Loc.mark 1 2) (Loc.mark 1 3) rfl rfl rfl rfl
    have w4 := w3.cupStep hl [Loc.mark 0 1] [Loc.mark 1 2] rfl rfl
    have w5 := w4.cut (Loc.dart 1 0) (Loc.dart 1 2)
    have w6 := w5.cut (Loc.dart 1 1) (Loc.dart 1 3)
    have w7 := w6.cut (Loc.dart 0 0) (Loc.dart 0 2)
    have w8 := w7.cut (Loc.dart 0 1) (Loc.dart 0 3)
    have v1 := w0.cupStep hl [] [] rfl rfl
    have v2 := v1.capStep hl [] [] rfl rfl (m := μ') (Loc.leg 1 false) (Loc.leg 1 true)
      rfl rfl
    refine ⟨(w4.frame.on (Loc.dart 0 (2 + 1))).trans
        (congrArg _ (by decide +kernel : _ = Loc.dart 1 0)),
      (w4.frame.on (Loc.dart 1 (0 + 1))).trans
        (congrArg _ (by decide +kernel : _ = Loc.dart 0 2)), ?_⟩
    exact H.erases_block (nb := nb) (nb' := nb') hadm hadm' hD hD' rfl hbx
      hcp hrow₀ (by decide) w8 v2
      (Equiv.swap (Loc.leg 1 false) (Loc.mark 0 1) *
        Equiv.swap (Loc.leg 1 true) (Loc.mark 1 2))
      {j | j ∈ [Loc.part 0, Loc.part 1, Loc.leg 1 false, Loc.leg 1 true]}
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide +kernel)

/-- **Relation (ii).**  Two boxes with different labels side by side, joined above by a cap and
below by a cup, bound a bigon: a code of a network with two such boxes is a code of the network
with a cup above a cap in their place, with a bigon added. -/
theorem Presents.addsBigon_beside {ν₁ ν₂ μ μ' i : ℕ} {l l' : Label 2} (hl : l ≠ l')
    (hadm : Admissible (nu ++ [(μ, Slice.cap (i + 1)), (ν₁, Slice.box i l),
      (ν₂, Slice.box (i + 2) l'), (0, Slice.cup (i + 1))] ++ nv))
    (hadm' : Admissible (nu ++ [(0, Slice.cup i), (μ', Slice.cap i)] ++ nv))
    (hrow : i + 2 ≤ (runWord nu init).row.length)
    (hD : Presents (boxNames (nu ++ [(μ, Slice.cap (i + 1)), (ν₁, Slice.box i l),
        (ν₂, Slice.box (i + 2) l'), (0, Slice.cup (i + 1))] ++ nv))
      (boxFlags ((nu ++ [(μ, Slice.cap (i + 1)), (ν₁, Slice.box i l),
        (ν₂, Slice.box (i + 2) l'), (0, Slice.cup (i + 1))] ++ nv).map Prod.snd))
      (runWord (nu ++ [(μ, Slice.cap (i + 1)), (ν₁, Slice.box i l),
        (ν₂, Slice.box (i + 2) l'), (0, Slice.cup (i + 1))] ++ nv) init) D)
    (hD' : Presents (boxNames (nu ++ [(0, Slice.cup i), (μ', Slice.cap i)] ++ nv))
      (boxFlags ((nu ++ [(0, Slice.cup i), (μ', Slice.cap i)] ++ nv).map Prod.snd))
      (runWord (nu ++ [(0, Slice.cup i), (μ', Slice.cap i)] ++ nv) init) D') :
    PD.AddsBigon D' D := by
  obtain ⟨h₁, h₂, hcs⟩ := erases_beside l l' hadm hadm' hrow hD hD'
  have hfl : boxFlags ([(μ, Slice.cap (i + 1)), (ν₁, Slice.box i l),
      (ν₂, Slice.box (i + 2) l'), ((0 : ℕ), Slice.cup (i + 1))].map Prod.snd) =
      [decide (l = Label.R), decide (l' = Label.R)] := by
    cases l <;> cases l' <;> rfl
  refine Presents.addsBigon_of_erases (ka := 2) (kb := 0) hadm hD rfl hfl h₁ h₂ ?_ hcs
  revert hl
  cases l <;> cases l' <;> decide

end Model

end BMW

end PlanarAlgebraB
