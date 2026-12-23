/-
The second Reidemeister move on codes keeps the links.
-/
import Canon.Lemmas.Checks.CodeMoves.OwnFilling
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Goeritz.Erase

/-!
# Removing a bigon keeps the links

A face of a code with two sides, one strand of which passes over at both corners, is surrounded by
a ring.  The code with the two corners erased is a filling of the ring.  So it is a diagram of the
same links.

## Main results

* `Checks.CodeMoves.exists_erasesVia_bigon`: the two corners can be erased without turning the
  labels of the darts.
* `Checks.CodeMoves.isFilling_erased`: the code without the bigon as a filling.
* `Checks.CodeMoves.isDiagramOf_iff_of_erasesCarrying_bigon`: an oriented second move keeps the
  links.
-/

open Set Diagram Diagram.PD
open scoped Manifold

noncomputable section

namespace Checks.CodeMoves

/-- From a dart away from the crossings of a list its arc pulled straight is reached through these
crossings. -/
theorem exits_straightened {D : PD} {cs : List D.Crossing} (hcs : cs.Nodup) {d : D.Dart}
    (hd : d.1 ∉ cs) : Exits D cs (D.edge d) (D.straightened cs d) := by
  obtain ⟨y, hy⟩ := Goeritz.exists_exits hd
  rwa [straightened_eq_of_exits hcs hd hy]

/-- A course restricts to the code with some crossings erased. -/
theorem isCourse_of_erasesVia {k : ℕ} {D X : PD} {cs : List D.Crossing} (hcs : cs.Nodup)
    {f : X.Crossing → D.Crossing} {r : X.Crossing → ZMod 4} (h : D.ErasesVia cs X f r)
    {o : D.Orientation} {o' : X.Orientation} (hout : ∀ x i, o.out (f x, i + r x) = o'.out (x, i))
    {comp : D.Dart → Fin k} {par : D.Dart → ℝ} (hc : IsCourse o comp par) :
    IsCourse o' (fun d => comp (f d.1, d.2 + r d.1)) fun d => par (f d.1, d.2 + r d.1) := by
  obtain ⟨-, hf, hmem, hedge, -⟩ := h
  have hnot : ∀ x, f x ∉ cs := fun x hx => (hmem _).1 hx x rfl
  refine isCourse_of_exits (cs := cs) (g := fun d : X.Dart => (f d.1, d.2 + r d.1)) hc
    (fun d e hde => ?_) (fun d => Prod.ext rfl (add_right_comm _ _ _)) (fun d => hout d.1 d.2)
    (fun d => hnot d.1) fun d _ => ?_
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hde
    have h3 := hf h1
    rw [h3] at h2
    exact Prod.ext h3 (add_right_cancel h2)
  · have := exits_straightened hcs (d := (f d.1, d.2 + r d.1)) (hnot d.1)
    rwa [hedge] at this

/-- **The two corners of a bigon can be erased** without turning the labels of the darts at the
other crossings. -/
theorem exists_erasesVia_bigon {D : PD} {a b : D.Dart} (hab : a.1 ≠ b.1)
    (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = a) :
    ∃ (W : PD) (f : W.Crossing → D.Crossing), D.ErasesVia [a.1, b.1] W f fun _ => 0 := by
  classical
  set cs : List D.Crossing := [a.1, b.1]
  let C : Type := {c : D.Crossing // c ∉ cs}
  let J : C × ZMod 4 → D.Dart := fun d => (d.1.1, d.2)
  have hJ : Function.Injective J := fun d e hde => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hde
    exact Prod.ext (Subtype.ext h1) h2
  let ed : C × ZMod 4 → C × ZMod 4 := fun d =>
    (⟨(D.straightened cs (J d)).1, D.straightened_fst_not_mem d.1.2⟩, (D.straightened cs (J d)).2)
  have hed : ∀ d, J (ed d) = D.straightened cs (J d) := fun d => Prod.mk.eta
  obtain ⟨W, e, hl, hedge, hov⟩ := exists_code ed
    (fun d => hJ (by rw [hed, hed, D.straightened_straightened]))
    (fun d hd => D.straightened_ne cs (J d) (by rw [← hed, hd]))
    (fun z hz hc => by
      let w : D.Dart → ℤ := fun d => if hd : d.1 ∈ cs then 0 else z (⟨d.1, hd⟩, d.2)
      have hw : ∀ d, w (J d) = z d := fun d => dif_neg d.1.2
      obtain ⟨g, hg1, hg2⟩ := D.isPlanar.exists_potential_straightened_bigon hab h1 h2 w
        (fun x hx => dif_pos hx) (fun x => by
          by_cases hx : x.1 ∈ cs
          · rw [show w x = 0 from dif_pos hx,
              show w (D.straightened cs x) = 0 from dif_pos (D.straightened_fst_mem hx), neg_zero]
          · have := hz (⟨x.1, hx⟩, x.2)
            rwa [← hw, ← hw, hed] at this)
        (fun c hc' => by
          have h3 := hc ⟨c, hc'⟩
          simp only [← hw] at h3
          rw [show ∑ i : ZMod 4, w (c, i) = w (c, 0) + w (c, 1) + w (c, 2) + w (c, 3) from
            Fin.sum_univ_four _]
          exact h3)
      have h4 : ∀ d, (z d : ℚ) = g (J d) - g (J (ed d)) := fun d => by
        have := hg2 (J d) d.1.2
        rwa [hw, ← hed] at this
      have h3 : ∀ d, g (D.rot (J d)) = g (J (ed d)) := fun d => by
        have := hg1 (D.straightened cs (J d)) (D.straightened_fst_not_mem d.1.2)
        rwa [D.straightened_straightened, ← hed] at this
      exact ⟨fun d => g (J d), fun d => (h3 d).trans (by rw [h4]; ring), fun d => by rw [h4]; ring⟩)
    (fun d => D.isOver (J d)) (fun c i => D.isOver_rot c.1 i) (D.loops + D.closedStrands cs)
  have hmem : ∀ b, b ∈ cs ↔ ∀ x : W.Crossing, (e.symm x).1 ≠ b := fun b => by
    refine ⟨fun hb x hx => (e.symm x).2 (by rwa [hx]), fun hb => ?_⟩
    by_contra hb'
    exact hb (e ⟨b, hb'⟩) (by simp)
  have hedge' : ∀ (x : W.Crossing) (i : ZMod 4), D.straightened cs ((e.symm x).1, i + 0) =
      ((e.symm (W.edge (x, i)).1).1, (W.edge (x, i)).2 + 0) := fun x i => by
    have h3 := hedge (e.symm x, i)
    simp only [Equiv.apply_symm_apply] at h3
    simp only [h3, Equiv.symm_apply_apply, add_zero]
    exact (hed (e.symm x, i)).symm
  have hov' : ∀ (x : W.Crossing) (i : ZMod 4), D.isOver ((e.symm x).1, i + 0) = W.isOver (x, i) :=
    fun x i => by
    have h3 := hov (e.symm x, i)
    simp only [Equiv.apply_symm_apply] at h3
    rw [h3, add_zero]
  exact ⟨W, fun x => (e.symm x).1, hl, Subtype.val_injective.comp e.symm.injective, hmem, hedge',
    hov'⟩

variable {Y Z W X : PD} {a : ZMod 2 → Y.Dart} {u : Y.Crossing → Z.Crossing}
  {w : ZMod 2 × Bool → Z.Crossing} {lay : ZMod 2 → ℕ} {oY : Y.Orientation} {oZ : Z.Orientation}

/-- **The code without the bigon is a filling** of the ring around the bigon. -/
theorem isFilling_erased (ha : IsFace a) (hr : IsRing a u w)
    (hoY : ∀ d : Y.Dart, oZ.out (u d.1, d.2) = oY.out d) {F : W.Crossing → Z.Crossing}
    (hW : Z.ErasesVia [(corner a u 0).1, (corner a u 1).1] W F fun _ => 0) {oW : W.Orientation}
    (hoW : ∀ x i, oZ.out (F x, i + 0) = oW.out (x, i)) {f : X.Crossing → Y.Crossing}
    {r : X.Crossing → ZMod 4} (hX : Y.ErasesVia [(a 0).1, (a 1).1] X f r) {oX : X.Orientation}
    (hoX : ∀ x i, oY.out (f x, i + r x) = oX.out (x, i)) :
    ∃ (v : offFace a u → W.Crossing) (g : X.Dart → W.Dart),
      IsFilling a u w lay oY oZ oW oX v (fun d => (F d.1, d.2 + 0)) g
        fun d => (f d.1, d.2 + r d.1) := by
  have hA := isFace_corner ha hr
  have hcs : ∀ {D : PD} {b : ZMod 2 → D.Dart}, IsFace b → [(b 0).1, (b 1).1].Nodup := fun hb =>
    List.nodup_cons.2 ⟨fun hm => absurd (hb.inj (List.mem_singleton.1 hm)) (by decide),
      List.nodup_singleton _⟩
  have hF := hW.2.2.1
  have hf := hX.2.2.1
  have hoff : ∀ c ∈ offFace a u, ∃ x, F x = c := fun c hc => by
    by_contra h
    push Not at h
    have h1 := (hF c).2 h
    rw [List.mem_cons, List.mem_singleton] at h1
    rcases h1 with h1 | h1
    exacts [hc 0 h1.symm, hc 1 h1.symm]
  choose V hV using hoff
  have hold : ∀ x : X.Crossing, ∃ y, F y = u (f x) := fun x => by
    by_contra h
    push Not at h
    have h1 := (hF _).2 h
    rw [List.mem_cons, List.mem_singleton] at h1
    have h2 : f x ∈ [(a 0).1, (a 1).1] := by
      rw [List.mem_cons, List.mem_singleton]
      have hu : ∀ j, u (f x) = u (a j).1 → f x = (a j).1 := fun j hj =>
        Sum.inl.inj (hr.bijective.1 (show Sum.elim u w (.inl _) = Sum.elim u w (.inl _) from hj))
      exact h1.imp (hu 0) (hu 1)
    exact (hf _).1 h2 x rfl
  choose G hG using hold
  refine ⟨fun c => V c.1 c.2, fun d => (G d.1, d.2 + r d.1), {
    course_ring := isCourse_of_erasesVia (hcs hA) hW hoW
    numComponents_ring := hW.numComponents_eq (hcs hA)
    kept := fun c i => ?_
    stacked := fun c => ?_
    course := isCourse_of_erasesVia (hcs ha) hX hoX
    numComponents := hX.numComponents_eq (hcs ha)
    place := fun d => ?_
    injective := fun d e hde => ?_
    rot := fun d => ?_
    isOver := fun d => ?_
    out := fun d => ?_
    covers := fun c => ?_ }⟩
  · have h1 : ((F (V c.1 c.2), i + 0) : Z.Dart) = (c.1, i) := Prod.ext (hV _ _) (add_zero i)
    exact ⟨h1, by rw [← h1, hW.2.2.2.2], by rw [← h1, hoW]⟩
  · have hc : F c ∈ offFace a u := fun j hj => by
      have h1 : F c ∈ [(corner a u 0).1, (corner a u 1).1] := by
        rw [List.mem_cons, List.mem_singleton, ← hj]
        fin_cases j
        exacts [Or.inl rfl, Or.inr rfl]
      exact (hF _).1 h1 c rfl
    exact Or.inl ⟨⟨F c, hc⟩, hW.2.1 (hV _ hc)⟩
  · exact Prod.ext (hG d.1) (add_zero _)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hde
    have h3 : u (f d.1) = u (f e.1) := by rw [← hG, ← hG, h1]
    have h4 : d.1 = e.1 := hX.2.1 (Sum.inl.inj (hr.bijective.1
      (show Sum.elim u w (.inl _) = Sum.elim u w (.inl _) from h3)))
    rw [h4] at h2
    exact Prod.ext h4 (add_right_cancel h2)
  · exact Prod.ext rfl (add_right_comm _ _ _)
  · rw [← hW.2.2.2.2, hG, add_zero, hr.isOver_old (f d.1, d.2 + r d.1)]
    exact hX.2.2.2.2 _ _
  · rw [← hoW, hG, add_zero, hoY (f d.1, d.2 + r d.1)]
    exact hoX _ _
  · obtain ⟨y | l, hy⟩ := hr.bijective.2 (F c)
    · obtain ⟨x, hx⟩ : ∃ x, f x = y := by
        by_contra h
        push Not at h
        have h1 := (hf y).2 h
        have h2 : F c ∈ [(corner a u 0).1, (corner a u 1).1] := by
          rw [List.mem_cons, List.mem_singleton] at h1 ⊢
          rw [← hy]
          exact h1.imp (congrArg u) (congrArg u)
        exact (hF _).1 h2 c rfl
      exact Or.inr ⟨(x, 0), hW.2.1 (by rw [hG, hx]; exact hy)⟩
    · exact Or.inl ⟨⟨w l, hr.mem_offFace l⟩, l, hW.2.1 ((hV _ _).trans hy), rfl⟩

/-- The two sides of a bigon lie in layers if one of them passes over at both corners. -/
theorem exists_isLayered₂ (h : Y.isOver (a 0) ≠ Y.isOver (a 1)) : ∃ lay, IsLayered a lay := by
  have key : ∀ x : ZMod 2 → Bool, x 0 ≠ x 1 → ∃ lay : ZMod 2 → Fin 2,
      ∀ j, if x j = true then lay j < lay (j - 1) else lay (j - 1) < lay j := by
    decide
  obtain ⟨lay, hlay⟩ := key (fun j => Y.isOver (a j)) h
  exact ⟨fun j => lay j, hlay⟩

/-- **An oriented second move keeps the links.** -/
theorem isDiagramOf_iff_of_erasesCarrying_bigon {D X : PD} {o : D.Orientation}
    {oX : X.Orientation} {a b : D.Dart} (hab : a.1 ≠ b.1) (h1 : D.edge (D.rot a) = b)
    (h2 : D.edge (D.rot b) = a) (hover : D.isOver a ≠ D.isOver b)
    (h : D.ErasesCarrying [a.1, b.1] X o.out oX.out) {j : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) j} :
    X.IsDiagramOf oX L ↔ D.IsDiagramOf o L := by
  obtain ⟨f, r, hX, hoX⟩ := h
  let c : ZMod 2 → D.Dart := ![a, b]
  have hc : IsFace c := ⟨fun i j hij => by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij hab
      | exact absurd hij.symm hab, fun i => by
    fin_cases i
    exacts [h1, h2]⟩
  obtain ⟨lay, hlay⟩ := exists_isLayered₂ (a := c) hover
  obtain ⟨Z, u, w, hr⟩ := exists_isRing hc
  obtain ⟨oZ, hoZ⟩ := hr.orientation o
  have hA := isFace_corner hc hr
  obtain ⟨W, F, hW⟩ := exists_erasesVia_bigon (a := corner c u 0) (b := corner c u 1)
    (fun h => absurd (hA.inj h) (by decide)) (hA.edge 0) (hA.edge 1)
  obtain ⟨oW, hoW⟩ := hW.exists_orientation oZ
  obtain ⟨v, g, hfill⟩ := isFilling_erased (lay := lay) hc hr hoZ hW hoW hX hoX
  have hself := isFilling_self hr hoZ hlay
  exact ⟨hfill.isDiagramOf hr hoZ hself, hself.isDiagramOf hr hoZ hfill⟩

end Checks.CodeMoves
