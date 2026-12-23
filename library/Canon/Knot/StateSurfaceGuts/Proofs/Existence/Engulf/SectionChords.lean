/-
The chords between the edges of a section of a normal fibred submanifold.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.Sections
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.SeifertCyclic
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.SeifertRegion
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Regions

/-!
# Chords of sections

A region with sections on three sides lies in an interval bundle, as in a Seifert piece the words
are powers of one element, so it has two faces only.  So a chord between two edges of a section
has a partner on either side of the disc and lies in the greatest set, and a section with three
edges shares its region with one other, whose edges have the same faces.

## Main results

* `SkeinStructure.Guts.DiscSystem.ThinPosition.face_eq_of_three_sides`
* `SkeinStructure.Guts.DiscSystem.ThinPosition.mem_chords_of_meetingEdges`
* `SkeinStructure.Guts.DiscSystem.ThinPosition.side_eq_of_three_edges`
* `SkeinStructure.Guts.DiscSystem.ThinPosition.exists_next_section`
-/

open Set Topology Metric Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem.ThinPosition

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P C : Set X} {m : ℕ} {D : DiscSystem P m}
  (T : D.ThinPosition C)
include T

omit [T2Space X] in
/-- A point of a region on an edge met by a section in it. -/
theorem exists_mem_region_edgeFace {y : X} {i : Fin m} {b : Bool} {z : closedBall (0 : ℂ) 1}
    {j : Fin (D.sides i)} (hy : D.side i b z ∈ D.region C y) (hj : j ∈ D.meetingEdges C i z) :
    ∃ u ∈ connectedComponentIn (D.middleTrace C i) z, u ∈ D.edgeArc i j ∧
      D.side i b u ∈ P ∩ D.region C y ∧ D.face (D.side i b u) = D.edgeFace i b j := by
  obtain ⟨u, hu, huj⟩ := hj
  have hz : z ∈ D.middleTrace C i := connectedComponentIn_nonempty_iff.1 ⟨u, hu⟩
  have huR := T.side_mem_region_of_mem_component (b := b) hz hu
  obtain ⟨l, hl, -, hf⟩ := exists_face_side_eq_edgeFace (edgeArc_subset_edges i j huj) j.pos.ne'
  obtain rfl := eq_of_mem_edgeArc hl huj
  exact ⟨u, hu, huj, ⟨(D.side_mem b (edgeArc_subset_edges i l huj)).1,
    (connectedComponentIn_eq hy).symm.subset huR⟩, hf b⟩

/-- **A region with sections on three sides has two faces.** -/
theorem face_eq_of_three_sides (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) {y : X} (w : Fin 3 → Fin m × Bool)
    (hw : Function.Injective w) (z : Fin 3 → closedBall (0 : ℂ) 1)
    (hz : ∀ n, D.side (w n).1 (w n).2 (z n) ∈ D.region C y) {F : Fin 3 → Set X}
    (hF : ∀ n, ∃ p ∈ P ∩ D.region C y, D.face p = F n) : ∃ n n', n ≠ n' ∧ F n = F n' := by
  have := hX.compactSpace
  have hy : y ∈ C ∩ D.cut := connectedComponentIn_nonempty_iff.1 ⟨_, hz 0⟩
  rcases T.isNormal.isFibred.2.2.1 y hy.1 with hW | hW
  · have hWc : IsCompact (connectedComponentIn C y) :=
      (isClosed_component T.isNormal.isFibred.1 y).isCompact
    have h2' := hD.ncard_faces_le_two hX.isClosed hW hWc y
    by_contra! hne
    have hsub : range F ⊆
        D.face '' (P ∩ {x | JoinedIn (connectedComponentIn C y ∩ D.cut) y x}) := by
      rintro _ ⟨n, rfl⟩
      obtain ⟨p, ⟨hpP, hp⟩, hpF⟩ := hF n
      refine ⟨p, ⟨hpP, (T.joinedIn_region hX hm (mem_connectedComponentIn hy) hp).mono
        fun x hx => ⟨?_, (connectedComponentIn_subset _ _ hx).2⟩⟩, hpF⟩
      exact connectedComponentIn_mono y inter_subset_left hx
    have hinj : Function.Injective F := fun n n' e => by_contra fun h => hne n n' h e
    have := (encard_le_encard hsub).trans h2'
    rw [← image_univ, hinj.encard_image] at this
    norm_num at this
  · obtain ⟨g, hg⟩ := D.exists_word_mem_zpowers_of_isSeifertPiece hX hm hD.two_le_sides
      T.isNormal.isFibred hy.1 hW
    exact absurd hz (T.not_three_sides hX hP hm hD h2 hg w hw z)

/-- The faces at a section in a region are among two given faces of another one. -/
theorem edgeFace_eq_or_of_mem_region (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) {i i' : Fin m} {b b' : Bool}
    {z z' : closedBall (0 : ℂ) 1} {j j' : Fin (D.sides i)} {l : Fin (D.sides i')}
    (hj : j ∈ D.meetingEdges C i z) (hj' : j' ∈ D.meetingEdges C i z) (hne : j ≠ j')
    (hA : D.meetingEdges C i z ⊆ {j, j'}) (hR : D.side i' b' z' ∈ D.region C (D.side i b z))
    (hs : (i', b') ≠ (i, b)) (hl : l ∈ D.meetingEdges C i' z') :
    D.edgeFace i' b' l = D.edgeFace i b j ∨ D.edgeFace i' b' l = D.edgeFace i b j' := by
  have hz : z ∈ D.middleTrace C i :=
    connectedComponentIn_nonempty_iff.1 (hj.mono inter_subset_left)
  have hyR : D.side i b z ∈ D.region C (D.side i b z) :=
    mem_connectedComponentIn ⟨(T.isNormal.side_mem_iff i b z).2 hz, side_mem_cut i b z⟩
  obtain ⟨u, hu, hul, huR, huF⟩ := T.exists_mem_region_edgeFace hR hl
  obtain ⟨i₁, b₁, v, l₁, hs₁, hv, hvl, hfv⟩ := T.exists_side_mem_face hX hP hm hD h2
    (b := b') (connectedComponentIn_subset _ _ hu) hul
  rw [show D.region C (D.side i' b' u) = D.region C (D.side i b z) from
    (connectedComponentIn_eq huR.2).symm] at hv
  by_cases e : (i₁, b₁) = (i, b)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hvA : l₁ ∈ D.meetingEdges C i₁ z :=
      ⟨v, (T.side_mem_region_iff hX hm hyR).1 hv, hvl⟩
    rcases hA hvA with rfl | rfl
    exacts [Or.inl hfv.symm, Or.inr hfv.symm]
  obtain ⟨uj, -, -, hujR, hujF⟩ := T.exists_mem_region_edgeFace hyR hj
  obtain ⟨uk, -, -, hukR, hukF⟩ := T.exists_mem_region_edgeFace hyR hj'
  obtain ⟨n, n', hn, hF⟩ := T.face_eq_of_three_sides hX hP hm hD h2
    ![(i, b), (i', b'), (i₁, b₁)] (by
      intro n n'
      fin_cases n <;> fin_cases n' <;>
        simp [hs, hs.symm, e, Ne.symm e, hs₁, hs₁.symm])
    ![z, z', v] (by intro n; fin_cases n <;> simpa using by assumption)
    (F := ![D.edgeFace i b j, D.edgeFace i b j', D.edgeFace i' b' l]) (by
      intro n
      fin_cases n
      exacts [⟨_, hujR, hujF⟩, ⟨_, hukR, hukF⟩, ⟨_, huR, huF⟩])
  have hjj : D.edgeFace i b j ≠ D.edgeFace i b j' := fun h =>
    hne (hD.edgeFace_injective i b h)
  revert hn hF
  fin_cases n <;> fin_cases n' <;> simp [hjj, hjj.symm, eq_comm] <;> tauto

/-- **A chord between two edges of a section has a partner in the region on either side.** -/
theorem exists_partner_section (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) {i : Fin m} {z : closedBall (0 : ℂ) 1}
    {j j' : Fin (D.sides i)} (hj : j ∈ D.meetingEdges C i z) (hj' : j' ∈ D.meetingEdges C i z)
    (hne : j ≠ j') (b : Bool) :
    ∃ (d : D.Chord) (b' : Bool) (z' : closedBall (0 : ℂ) 1), Partner ⟨i, j, j', hne⟩ b d b' ∧
      D.side d.disc b' z' ∈ D.region C (D.side i b z) ∧ d.fst ∈ D.meetingEdges C d.disc z' ∧
      d.snd ∈ D.meetingEdges C d.disc z' := by
  have hz : z ∈ D.middleTrace C i :=
    connectedComponentIn_nonempty_iff.1 (hj.mono inter_subset_left)
  have hyR : D.side i b z ∈ D.region C (D.side i b z) :=
    mem_connectedComponentIn ⟨(T.isNormal.side_mem_iff i b z).2 hz, side_mem_cut i b z⟩
  have hpick : ∀ {l}, l ∈ D.meetingEdges C i z → ∃ i' b' v l', (i', b') ≠ (i, b) ∧
      D.side i' b' v ∈ D.region C (D.side i b z) ∧ l' ∈ D.meetingEdges C i' v ∧
      D.edgeFace i' b' l' = D.edgeFace i b l := by
    intro l hl
    obtain ⟨u, hu, hul, huR, -⟩ := T.exists_mem_region_edgeFace hyR hl
    obtain ⟨i', b', v, l', hs, hv, hvl, hf⟩ := T.exists_side_mem_face hX hP hm hD h2
      (b := b) (connectedComponentIn_subset _ _ hu) hul
    rw [show D.region C (D.side i b u) = D.region C (D.side i b z) from
      (connectedComponentIn_eq huR.2).symm] at hv
    exact ⟨i', b', v, l', hs, hv, ⟨v, mem_connectedComponentIn
      ((T.isNormal.side_mem_iff i' b' v).1 (connectedComponentIn_subset _ _ hv).1), hvl⟩, hf⟩
  have hjj : D.edgeFace i b j ≠ D.edgeFace i b j' := fun h =>
    hne (hD.edgeFace_injective i b h)
  obtain ⟨i₁, b₁, v₁, l₁, hs₁, hv₁, hl₁, hf₁⟩ := hpick hj
  obtain ⟨i₂, b₂, v₂, l₂, hs₂, hv₂, hl₂, hf₂⟩ := hpick hj'
  suffices h : ∃ l ∈ D.meetingEdges C i₁ v₁, D.edgeFace i₁ b₁ l = D.edgeFace i b j' by
    obtain ⟨l, hl, hf⟩ := h
    exact ⟨⟨i₁, l₁, l, fun e => hjj (hf₁.symm.trans (e ▸ hf))⟩, b₁, v₁,
      ⟨hs₁.symm, hf₁.symm, hf.symm⟩, hv₁, hl₁, hl⟩
  by_cases e : (i₂, b₂) = (i₁, b₁)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨u, hu, hul⟩ := hl₂
    refine ⟨l₂, ⟨u, ?_, hul⟩, hf₂⟩
    rw [connectedComponentIn_eq ((T.side_mem_region_iff hX hm hv₁).1 hv₂)]
    exact hu
  obtain ⟨a, ha, a', ha', haa⟩ := T.exists_meetingEdges_ne hX hD
    ((T.isNormal.side_mem_iff i₁ b₁ v₁).1 (connectedComponentIn_subset _ _ hv₁).1)
  obtain ⟨l, hl, hll⟩ : ∃ l ∈ D.meetingEdges C i₁ v₁, l ≠ l₁ := by
    by_cases h : a = l₁
    exacts [⟨a', ha', fun h' => haa (h.trans h'.symm)⟩, ⟨a, ha, h⟩]
  refine ⟨l, hl, ?_⟩
  obtain ⟨uj, -, -, hujR, hujF⟩ := T.exists_mem_region_edgeFace hyR hj
  obtain ⟨uk, -, -, hukR, hukF⟩ := T.exists_mem_region_edgeFace hyR hj'
  obtain ⟨ul, -, -, hulR, hulF⟩ := T.exists_mem_region_edgeFace hv₁ hl
  obtain ⟨n, n', hn, hF⟩ := T.face_eq_of_three_sides hX hP hm hD h2
    ![(i, b), (i₁, b₁), (i₂, b₂)] (by
      intro n n'
      fin_cases n <;> fin_cases n' <;>
        simp [hs₁, hs₁.symm, e, Ne.symm e, hs₂, hs₂.symm])
    ![z, v₁, v₂] (by intro n; fin_cases n <;> simpa using by assumption)
    (F := ![D.edgeFace i b j, D.edgeFace i b j', D.edgeFace i₁ b₁ l]) (by
      intro n
      fin_cases n
      exacts [⟨_, hujR, hujF⟩, ⟨_, hukR, hukF⟩, ⟨_, hulR, hulF⟩])
  have hlj : D.edgeFace i₁ b₁ l ≠ D.edgeFace i b j := fun h =>
    hll (hD.edgeFace_injective i₁ b₁ (h.trans hf₁.symm))
  revert hn hF
  fin_cases n <;> fin_cases n' <;> simp [hjj, hjj.symm, hlj, hlj.symm, eq_comm]

/-- **A chord between two edges of a section is in the greatest set.** -/
theorem mem_chords_of_meetingEdges (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) {c : D.Chord} {z : closedBall (0 : ℂ) 1}
    (hf : c.fst ∈ D.meetingEdges C c.disc z) (hs : c.snd ∈ D.meetingEdges C c.disc z) :
    c ∈ D.chords := by
  refine IsPartnerClosed.subset_chords (S := {c | ∃ z, c.fst ∈ D.meetingEdges C c.disc z ∧
    c.snd ∈ D.meetingEdges C c.disc z}) ?_ ⟨z, hf, hs⟩
  rintro ⟨i, j, j', hne⟩ ⟨v, hj, hj'⟩ b
  obtain ⟨d, b', v', hp, -, hd, hd'⟩ := T.exists_partner_section hX hP hm hD h2 hj hj' hne b
  exact ⟨d, ⟨v', hd, hd'⟩, b', hp⟩

/-- **A section with three edges shares its region with one side.** -/
theorem side_eq_of_three_edges (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) {i : Fin m} {b : Bool} {z : closedBall (0 : ℂ) 1}
    (h3 : 3 ≤ (D.meetingEdges C i z).ncard) {w w' : Fin m × Bool} (hw : w ≠ (i, b))
    (hw' : w' ≠ (i, b)) {v v' : closedBall (0 : ℂ) 1}
    (hv : D.side w.1 w.2 v ∈ D.region C (D.side i b z))
    (hv' : D.side w'.1 w'.2 v' ∈ D.region C (D.side i b z)) : w = w' := by
  by_contra hne
  obtain ⟨a, a', a'', ha, ha', ha'', h1, h1', h1''⟩ := (two_lt_ncard_iff).1 h3
  have hyR : D.side i b z ∈ D.region C (D.side i b z) :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hv⟩)
  obtain ⟨u, -, -, huR, huF⟩ := T.exists_mem_region_edgeFace hyR ha
  obtain ⟨u', -, -, huR', huF'⟩ := T.exists_mem_region_edgeFace hyR ha'
  obtain ⟨u'', -, -, huR'', huF''⟩ := T.exists_mem_region_edgeFace hyR ha''
  obtain ⟨n, n', hn, hF⟩ := T.face_eq_of_three_sides hX hP hm hD h2
    ![(i, b), w, w'] (by
      intro n n'
      fin_cases n <;> fin_cases n' <;> simp [hw, hw.symm, hw', hw'.symm, hne, Ne.symm hne])
    ![z, v, v'] (by intro n; fin_cases n <;> simpa using by assumption)
    (F := ![D.edgeFace i b a, D.edgeFace i b a', D.edgeFace i b a'']) (by
      intro n
      fin_cases n
      exacts [⟨_, huR, huF⟩, ⟨_, huR', huF'⟩, ⟨_, huR'', huF''⟩])
  have hinj := hD.edgeFace_injective i b
  revert hn hF
  fin_cases n <;> fin_cases n' <;>
    simp [hinj.eq_iff, h1, h1', h1'', h1.symm, h1'.symm, h1''.symm]

/-- **The next section.**  A section with three edges has one further section in its region on a
side, and the edges of the two lie on the same faces. -/
theorem exists_next_section (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) {i : Fin m} (b : Bool) {z : closedBall (0 : ℂ) 1}
    (h3 : 3 ≤ (D.meetingEdges C i z).ncard) :
    ∃ i' b' z', (i', b') ≠ (i, b) ∧ D.side i' b' z' ∈ D.region C (D.side i b z) ∧
      3 ≤ (D.meetingEdges C i' z').ncard ∧
      (∀ j ∈ D.meetingEdges C i z, ∃ l ∈ D.meetingEdges C i' z',
        D.edgeFace i' b' l = D.edgeFace i b j) ∧
      ∀ l ∈ D.meetingEdges C i' z', ∃ j ∈ D.meetingEdges C i z,
        D.edgeFace i b j = D.edgeFace i' b' l := by
  obtain ⟨a, a', -, ha, ha', -, h1, -, -⟩ := (two_lt_ncard_iff).1 h3
  obtain ⟨d, b', z', hp, hR, -, -⟩ := T.exists_partner_section hX hP hm hD h2 ha ha' h1 b
  have hs : (d.disc, b') ≠ (i, b) := hp.1.symm
  have hyR : D.side i b z ∈ D.region C (D.side i b z) :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hR⟩)
  have hReq : D.region C (D.side d.disc b' z') = D.region C (D.side i b z) :=
    (connectedComponentIn_eq hR).symm
  have fwd : ∀ j ∈ D.meetingEdges C i z, ∃ l ∈ D.meetingEdges C d.disc z',
      D.edgeFace d.disc b' l = D.edgeFace i b j := by
    intro j hj
    obtain ⟨u, hu, huj, huR, -⟩ := T.exists_mem_region_edgeFace hyR hj
    obtain ⟨i₁, b₁, v, l, hs₁, hv, hvl, hf⟩ := T.exists_side_mem_face hX hP hm hD h2
      (b := b) (connectedComponentIn_subset _ _ hu) huj
    rw [show D.region C (D.side i b u) = D.region C (D.side i b z) from
      (connectedComponentIn_eq huR.2).symm] at hv
    have e := T.side_eq_of_three_edges hX hP hm hD h2 h3 (w := (i₁, b₁)) (w' := (d.disc, b'))
      hs₁ hs hv hR
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨l, ⟨v, (T.side_mem_region_iff hX hm hR).1 hv, hvl⟩, hf⟩
  refine ⟨d.disc, b', z', hs, hR, h3.trans ?_, fwd, fun l hl => ?_⟩
  · classical
    choose f hf hff using fwd
    refine ncard_le_ncard_of_injOn (fun j => if h : j ∈ D.meetingEdges C i z then f j h else d.fst)
      (fun j hj => by simp [hj, hf j hj]) fun j hj k hk e => ?_
    simp only [dif_pos hj, dif_pos hk] at e
    exact hD.edgeFace_injective i b ((hff j hj).symm.trans
      ((congrArg _ e).trans (hff k hk)))
  · obtain ⟨u, hu, hul, huR, -⟩ := T.exists_mem_region_edgeFace hR hl
    obtain ⟨i₁, b₁, v, j, hs₁, hv, hvj, hf⟩ := T.exists_side_mem_face hX hP hm hD h2
      (b := b') (connectedComponentIn_subset _ _ hu) hul
    rw [show D.region C (D.side d.disc b' u) = D.region C (D.side i b z) from
      (connectedComponentIn_eq huR.2).symm] at hv
    by_cases e : (i₁, b₁) = (i, b)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨j, ⟨v, (T.side_mem_region_iff hX hm hyR).1 hv, hvj⟩, hf⟩
    · exact absurd (T.side_eq_of_three_edges hX hP hm hD h2 h3 (w := (i₁, b₁))
        (w' := (d.disc, b')) e hs hv hR) hs₁

end SkeinStructure.Guts.DiscSystem.ThinPosition

end
