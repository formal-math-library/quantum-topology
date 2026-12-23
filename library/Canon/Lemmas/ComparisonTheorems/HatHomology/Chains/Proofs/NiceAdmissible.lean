/-
Lemmas only: nice pointed diagrams are admissible.
-/
import Canon.Lemmas.FloerAnalysis.BP.Assembly
import Canon.Lemmas.FloerAnalysis.HAT.CodeGrading
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain

/-!
# Nice pointed diagrams are admissible

In a nice diagram a non-negative periodic domain off the basepoints is zero: a positive jump across
an edge of one family would spread, through bigons and squares, over a whole piece off the other
family and keep the basepoint out of it (Lipshitz, Manolescu and Wang, *Combinatorial cobordism maps
in hat Heegaard Floer theory*, Corollary 3.2).  The proof runs on the corners of the diagram.

## Main results

* `ComparisonTheorems.HatHomology.dartMap_eq_zero_of_balanced`: the statement on corners.
* `ComparisonTheorems.HatHomology.isAdmissible_of_isNiceForW`: nice diagrams are admissible.
-/

open Set Function FloerAnalysis

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {H : Type*}

/-- **On corners.**  A non-negative function on the corners of a nice map which is constant on
regions, balanced at every vertex and zero on the marked regions is zero. -/
theorem dartMap_eq_zero_of_balanced (M : DartMap H) {P : H → Prop} {D : H → ℤ}
    (hD : M.IsFaceConstant D) (hpos : ∀ h, 0 ≤ D h) (hzero : ∀ h, P h → D h = 0)
    (hnice : ∀ h, ¬P h → M.IsSquareAt h ∨ M.next (M.next h) = h)
    (hjump : ∀ (e : Bool) (f : H → ℤ), M.IsFaceConstant f → (∀ h, P h → f h = 0) →
      (∀ h, M.colour h = e → f (M.flip h) = f h) → f = 0)
    (hbal : ∀ h, M.Balanced D h) : D = 0 := by
  classical
  have hcn : ∀ h, M.colour (M.next.symm h) = !M.colour h := fun h => by
    rw [← M.next.apply_symm_apply h, M.colour_next, Bool.not_not, M.next.apply_symm_apply]
  have hcr : ∀ h, M.colour (M.rot.symm h) = !M.colour h := fun h => by
    rw [← M.rot.apply_symm_apply h, M.colour_rot, Bool.not_not, M.rot.apply_symm_apply]
  have hrr : ∀ h, M.rot.symm h = M.rot (M.rot (M.rot h)) := fun h =>
    M.rot.symm_apply_eq.2 (M.rot_four h).symm
  have hns : ∀ h, M.next.symm h = M.flip (M.rot h) := fun h =>
    M.next.symm_apply_eq.2 (by rw [M.next_apply, M.flip_flip, M.rot_four])
  -- to the other end of the edge of the colour `c`, and across it
  set s : Bool → H → H := fun c h => if M.colour h = c then M.next h else M.next.symm h
  set f : Bool → H → H := fun c h => if M.colour h = c then M.rot.symm h else M.rot h
  have hs : ∀ {c h}, M.colour h = c → s c h = M.next h := fun h => if_pos h
  have hs' : ∀ {c h}, M.colour h = !c → s c h = M.next.symm h := fun {c h} hc =>
    if_neg (by simp [hc])
  have hf : ∀ {c h}, M.colour h = c → f c h = M.rot.symm h := fun h => if_pos h
  have hf' : ∀ {c h}, M.colour h = !c → f c h = M.rot h := fun {c h} hc => if_neg (by simp [hc])
  have hcase : ∀ (c : Bool) h, M.colour h = c ∨ M.colour h = !c := fun c h => by
    rcases Bool.eq_false_or_eq_true (M.colour h) with h | h <;> cases c <;> simp [h]
  have hss : ∀ c, Involutive (s c) := fun c h => by
    rcases hcase c h with hc | hc
    · rw [hs hc, hs' (by rw [M.colour_next, hc]), Equiv.symm_apply_apply]
    · rw [hs' hc, hs (by rw [hcn, hc, Bool.not_not]), Equiv.apply_symm_apply]
  have hff : ∀ c, Involutive (f c) := fun c h => by
    rcases hcase c h with hc | hc
    · rw [hf hc, hf' (by rw [hcr, hc]), Equiv.apply_symm_apply]
    · rw [hf' hc, hf (by rw [M.colour_rot, hc, Bool.not_not]), Equiv.symm_apply_apply]
  have hsf : ∀ c h, s c (f c h) = f c (s c h) := fun c h => by
    rcases hcase c h with hc | hc
    · rw [hf hc, hs' (by rw [hcr, hc]), hs hc, hf' (by rw [M.colour_next, hc]), hns,
        Equiv.apply_symm_apply, M.next_apply, M.rot_four]
    · rw [hf' hc, hs (by rw [M.colour_rot, hc, Bool.not_not]), hs' hc,
        hf (by rw [hcn, hc, Bool.not_not]), hns, hrr, M.next_apply]
  have hflip : ∀ h, s (M.colour h) (f (M.colour h) h) = M.flip h := fun h => by
    rw [hf rfl, hs' (hcr h), hns, Equiv.apply_symm_apply]
  have hφ : ∀ c h, D (s c h) = D h := fun c h => by
    rcases hcase c h with hc | hc
    · rw [hs hc, hD]
    · rw [hs' hc, ← hD, Equiv.apply_symm_apply]
  have hvertex : ∀ c h, D h - D (f c h) = D (f (!c) h) - D (f c (f (!c) h)) := fun c h => by
    have hb := hbal h
    rw [DartMap.Balanced] at hb
    rcases hcase c h with hc | hc
    · rw [hf hc, hf' (c := !c) (by rw [hc, Bool.not_not]), hf' (by rw [M.colour_rot, hc]), hrr]
      linarith
    · rw [hf' hc, hf hc, hf (by rw [hcr, hc, Bool.not_not]), hrr, hrr, M.rot_four]
      linarith
  have hcomm : ∀ c h, ¬P h → s c (s (!c) h) = s (!c) (s c h) := fun c h hh => by
    have h4 : M.next (M.next (M.next (M.next h))) = h := by
      rcases hnice h hh with h' | h'
      · exact h'.1
      · rw [h', h']
    have h2 : M.next.symm (M.next.symm h) = M.next (M.next h) := by
      rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, h4]
    rcases hcase c h with hc | hc
    · rw [hs' (c := !c) (by rw [hc, Bool.not_not]), hs' (by rw [hcn, hc]), hs hc,
        hs (by rw [M.colour_next, hc]), h2]
    · rw [hs hc, hs (by rw [M.colour_next, hc, Bool.not_not]), hs' hc,
        hs' (by rw [hcn, hc]), h2]
  have hreach : ∀ (c : Bool) (T : Set H), T.Nonempty →
      (∀ d ∈ T, s false d ∈ T ∧ s true d ∈ T ∧ f c d ∈ T) → ∃ d ∈ T, P d := by
    intro c T ⟨d, hd⟩ hT
    by_contra! hno
    have hsT : ∀ c h, s c h ∈ T ↔ h ∈ T := fun c h => by
      have key : ∀ h ∈ T, s c h ∈ T := fun h hh => by
        cases c
        exacts [(hT h hh).1, (hT h hh).2.1]
      exact ⟨fun h' => hss c h ▸ key _ h', key h⟩
    have hfT : ∀ h, f c h ∈ T ↔ h ∈ T := fun h =>
      ⟨fun h' => hff c h ▸ (hT _ h').2.2, fun h' => (hT _ h').2.2⟩
    have h0 := hjump c (T.indicator 1) (fun h => ?_) (fun h hh => ?_) fun h hh => ?_
    · simpa [hd] using congrFun h0 d
    · rw [← hs rfl]
      simp only [indicator, hsT, Pi.one_apply]
    · exact indicator_of_notMem (fun h' => hno h h' hh) _
    · rw [← hflip h]
      subst hh
      simp only [indicator, hsT, hfT, Pi.one_apply]
  -- the jump across the edges of the first colour; the faces with a positive one fill a piece off
  -- the other family
  set j : H → ℤ := fun h => D h - D (f false h)
  have hjs : ∀ h, j (s false h) = j h := fun h => by
    simp only [j, ← hsf, hφ]
  have hjf : ∀ h, j (f true h) = j h := fun h => (hvertex false h).symm
  have hle : ∀ h, j h ≤ 0 := by
    intro h
    by_contra! hh
    have hT : ∀ d, 0 < j d ∨ 0 < j (s true d) → ¬P d := fun d hd hP => by
      have h0 := hzero d hP
      rcases hd with hd | hd <;> simp only [j, hφ, h0] at hd
      exacts [by linarith [hpos (f false d)], by linarith [hpos (f false (s true d))]]
    obtain ⟨d, hd, hP⟩ := hreach true {d | 0 < j d ∨ 0 < j (s true d)} ⟨h, Or.inl hh⟩
      fun d hd => by
        have hc : s true (s false d) = s false (s true d) := hcomm true d (hT d hd)
        simp only [mem_ofPred_eq, hc, hjs, hss true d, hsf, hjf] at hd ⊢
        exact ⟨hd, hd.symm, hd⟩
    exact hT d hd hP
  refine hjump false D hD hzero fun h hc => ?_
  have h1 := hle h
  have h2 := hle (f false h)
  simp only [j, hff false h] at h1 h2
  rw [← hflip h, hc, hφ]
  linarith

open Cells in
/-- **Nice diagrams are admissible.** -/
theorem isAdmissible_of_isNiceForW {D : PointedDiagram} (h : BP.IsNiceForW D) :
    D.IsAdmissible := by
  intro φ hφ hpos y hy
  set P := cellPair D
  have hn : P.IsNice (range D.w) := isNice_cellPair h
  have hrc : P.IsRegionConstant φ := fun q hq r hr => hφ.1 q ⟨mem_univ q, hq⟩ r (by
    rw [← compl_eq_univ_sdiff]
    exact hr)
  have hw : ∀ q ∈ P.off, ¬Disjoint (P.regionOf q) (range D.w) → φ q = 0 := fun q hq hd => by
    obtain ⟨x, hx, m, rfl⟩ := not_disjoint_iff.1 hd
    rw [← hrc q hq _ hx]
    exact hφ.2.1 _ (mem_range_self m)
  have h0 : P.dartValue φ = 0 := by
    refine dartMap_eq_zero_of_balanced P.dartMap (P := P.IsMarked (range D.w)) hrc.isFaceConstant
      (fun e => hpos _ ⟨mem_univ _, P.cornerPoint_mem_off e⟩)
      (fun e he => hw _ (P.cornerPoint_mem_off e) he) (fun e he => hn.square_or_bigon he)
      (fun c g hg hgW hjump => hn.eq_zero_of_no_jump (range_w_subset_off D)
        (exists_w_mem_component D (!c)) hg hgW hjump) ?_
    rintro ⟨p, j⟩
    have hp := hφ.2.2 p p.2 _ (P.isCrossingChart_frame p) (fun j => P.cornerPoint (p, j)) fun j =>
      P.cornerPoint_mem_quarter (p, j)
    have hs : P.dartValue φ (p, 0) - P.dartValue φ (p, 1) + P.dartValue φ (p, 2) -
        P.dartValue φ (p, 3) = 0 := by
      rw [CodeDarts.sum_zmod_four] at hp
      simp only [show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
        show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl] at hp
      simp only [CurvePair.dartValue]
      linarith
    simp only [DartMap.Balanced, CurvePair.dartMap_rot]
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 4) + 1 = 1 from rfl, show (1 : ZMod 4) + 1 = 2 from rfl,
        show (2 : ZMod 4) + 1 = 3 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl] <;> linarith
  by_cases hd : Disjoint (P.regionOf y) (range D.w)
  · obtain ⟨e, he⟩ := hn.exists_corner hy.2 hd
    rw [← hrc y hy.2 _ (P.cornerPoint_mem_regionOf_iff.2 he)]
    exact congrFun h0 e
  · exact hw y hy.2 hd

end ComparisonTheorems.HatHomology

end
