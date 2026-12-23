/-
The picture of a code with a crossing smoothed.
-/
import Canon.Lemmas.Diagram.Picture.Chains
import Canon.Lemmas.Diagram.ResolveCircles
import Canon.Lemmas.Diagram.PartialResolution

/-!
# Smoothing a crossing in a picture

In a picture the paths at a crossing are joined by the chains of a smoothing; this gives a picture
of the code with the crossing smoothed, with the same frames at the other crossings.

## Main results

* `Diagram.PD.IsPicture.exists_resolve`: the picture of the smoothed code, which draws what the
  picture draws in the states that take the smoothing at the crossing.
* `Diagram.PD.IsPicture.exists_of_isResolution`: the picture of a code of a partial state.
-/

open Set

namespace Diagram

/-- Neighbours in the image of a list. -/
theorem consec_map {V W : Type*} (f : V → W) {p q : W} : ∀ {l : List V},
    Consec (l.map f) p q ↔ ∃ P Q, Consec l P Q ∧ p = f P ∧ q = f Q
  | [] => by simp [Consec]
  | [a] => by simp [Consec]
  | a :: b :: l => by
    rw [List.map_cons, List.map_cons, consec_cons_cons, ← List.map_cons, consec_map f]
    constructor
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨P, Q, h, rfl, rfl⟩)
      exacts [⟨a, b, Or.inl (Or.inl ⟨rfl, rfl⟩), rfl, rfl⟩,
        ⟨b, a, Or.inl (Or.inr ⟨rfl, rfl⟩), rfl, rfl⟩, ⟨P, Q, Or.inr h, rfl, rfl⟩]
    · rintro ⟨P, Q, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h, rfl, rfl⟩
      exacts [Or.inl (Or.inl ⟨rfl, rfl⟩), Or.inl (Or.inr ⟨rfl, rfl⟩),
        Or.inr ⟨P, Q, h, rfl, rfl⟩]

namespace PD

variable {D : PD} {path : D.Dart → List (ℝ × ℝ)} {loops : List (List (ℝ × ℝ))}

/-- A segment of a smoothing in either sense, brought into the sense of the list. -/
theorem exists_chainSegs {k : ℝ × ℝ} {b : Bool} {P Q : ℝ × ℝ}
    (h : (P, Q) ∈ chainSegs k b ∨ (Q, P) ∈ chainSegs k b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ e ∈ chainSegs k b, ∃ u ∈ Icc (0 : ℝ) 1, segPoint e.1 e.2 u = segPoint P Q t ∧
      (u = 0 ∨ u = 1 → t = 0 ∨ t = 1) ∧ (P = e.1 ∧ Q = e.2 ∨ P = e.2 ∧ Q = e.1) := by
  rcases h with h | h
  · exact ⟨_, h, t, ht, rfl, id, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨_, h, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, segPoint_swap P Q t, ?_,
      Or.inr ⟨rfl, rfl⟩⟩
    rintro (e | e)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

namespace IsPicture

/-- **A picture of the smoothed code.**  The paths at the crossing `c` are joined by the chains
of the smoothing `b`; what is drawn in a state that takes `b` at `c` stays the same. -/
theorem exists_resolve (h : D.IsPicture path loops) (c : D.Crossing) (b : Bool) {k : ℝ × ℝ}
    (hk : IsScale k) :
    ∃ (path' : (D.resolve c b).Dart → List (ℝ × ℝ)) (loops' : List (List (ℝ × ℝ))),
      (D.resolve c b).IsPicture path' loops' ∧
      (∀ x, (D.resolve c b).frame path' x = D.frame path (skip c x)) ∧
      ∀ s : D.Crossing → Option (Bool × (ℝ × ℝ)), s c = some (b, k) →
        (D.resolve c b).stateShadow path' loops' (fun x => s (skip c x)) =
          D.stateShadow path loops s := by
  set s0 : D.State := fun _ => b
  set j : ZMod 4 := 0 - D.overIndex c
  have hj : ((2 : ZMod 4) - D.overIndex c) = j + 2 := by simp only [j]; ring
  set T := D.threads path loops
  set J1 := (joinPoints k b j).map (D.frame path c)
  set J2 := (joinPoints k b (j + 2)).map (D.frame path c)
  set T1 := T.cut (c, 0) (D.smooth s0 (c, 0)) J1
  set T2 := T1.cut (c, 2) (D.smooth s0 (c, 2)) J2
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := D.smooth_zero_two_ne s0 c
  have hf := h.frame_injective c
  -- the new points
  have hJ1 : J1.Nodup := (joinPoints_nodup hk b j).1.map hf
  have hJ2 : J2.Nodup := (joinPoints_nodup hk b (j + 2)).1.map hf
  have hnew : ∀ i, ∀ v ∈ joinPoints k b i, ¬ T.IsPoint (D.frame path c v) := fun i v hv hp => by
    obtain ⟨m, hi⟩ := h.isPoint_frame hp (joinPoints_norm hk b i hv).le
    have := joinPoints_norm hk b i hv
    rw [hi, cornerCoord_norm] at this
    exact lt_irrefl _ this
  have hJ1p : ∀ p ∈ J1, ¬ T.IsPoint p := fun p hp => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
    exact hnew j v hv
  have t1 : T1.IsThreaded :=
    h.threaded.cut (mem_univ _) (mem_univ _) hJ1p n1 hJ1
  have l1 : ∀ x : D.Dart, x ∈ T1.live ↔ x ≠ (c, 0) ∧ x ≠ D.smooth s0 (c, 0) := fun x => by
    rw [Threads.live_cut]
    exact and_iff_right (mem_univ x)
  have ha2 : ((c, 2) : D.Dart) ∈ T1.live := (l1 _).2 ⟨n2.symm, n4.symm⟩
  have hb2 : D.smooth s0 (c, 2) ∈ T1.live := (l1 _).2 ⟨n3.symm, n5.symm⟩
  have hJ2p : ∀ p ∈ J2, ¬ T1.IsPoint p := fun p hp hp1 => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
    rcases Threads.IsThreaded.isPoint_cut (mem_univ _) (mem_univ _) hp1 with hp1 | hp1
    · exact hnew _ v hv hp1
    · obtain ⟨w, hw, e⟩ := List.mem_map.1 hp1
      exact (joinPoints_nodup hk b j).2 w hw (hf e ▸ hv)
  have t2 : T2.IsThreaded := t1.cut ha2 hb2 hJ2p n6 hJ2
  have l2 : ∀ x : D.Dart, x ∈ T2.live ↔ x.1 ≠ c := fun x => by
    rw [Threads.live_cut, l1]
    constructor
    · rintro ⟨⟨g1, g2⟩, g3, g4⟩ e
      rcases D.eq_zero_or_smooth_of_fst s0 c x e with e | e | e | e
      exacts [g1 e, g2 e, g3 e, g4 e]
    · intro e
      have hs : ∀ i, (D.smooth s0 (c, i)).1 = c := fun i => by unfold smooth; split <;> rfl
      exact ⟨⟨fun g => e (g ▸ rfl), fun g => e (g ▸ hs 0)⟩,
        fun g => e (g ▸ rfl), fun g => e (g ▸ hs 2)⟩
  -- the paths keep their beginnings
  have hpre : ∀ x, T.path x <+: T2.path x := fun x =>
    (Threads.path_cut_prefix x).trans (Threads.path_cut_prefix x)
  have hhead : ∀ x, (T2.path x).headI = (path x).headI := fun x => by
    obtain ⟨l, hl⟩ := hpre x
    rw [← hl]
    have := h.three_le x
    cases hp : path x with
    | nil => simp [hp] at this
    | cons a as => simp [T, threads, hp]
  have hsnd : ∀ x, (T2.path x)[1]? = (path x)[1]? := fun x => by
    obtain ⟨l, hl⟩ := hpre x
    rw [← hl]
    exact List.getElem?_append_left (by have := h.three_le x; simp [T, threads]; omega)
  -- the steps
  have hh : ∀ i, (path (c, i)).head? = some (D.frame path c (cornerCoord (i - D.overIndex c))) :=
    fun i => by rw [h.head?_eq, h.headI_corner]
  have hsm : ∀ i, D.smooth s0 (c, i) = (c, D.overIndex c + partner b (i - D.overIndex c)) :=
    smooth_eq_partner c b
  have hA1 : (T.path (c, 0)).head? = some (D.frame path c (cornerCoord j)) := hh 0
  have hB1 : (T.path (D.smooth s0 (c, 0))).head? =
      some (D.frame path c (cornerCoord (partner b j))) := by
    rw [hsm]
    exact (hh _).trans (by rw [add_sub_cancel_left])
  have h1head : ∀ x, (T1.path x).head? = (T.path x).head? := fun x => by
    obtain ⟨l, hl⟩ := (Threads.path_cut_prefix x : T.path x <+: T1.path x)
    rw [← hl, List.head?_append, show (T.path x).head? = some (path x).headI from h.head?_eq x]
    rfl
  have hA2 : (T1.path (c, 2)).head? = some (D.frame path c (cornerCoord (j + 2))) := by
    rw [h1head, ← hj]
    exact hh 2
  have hB2 : (T1.path (D.smooth s0 (c, 2))).head? =
      some (D.frame path c (cornerCoord (partner b (j + 2)))) := by
    rw [h1head, hsm, ← hj]
    exact (hh _).trans (by rw [add_sub_cancel_left])
  have hchain : ∀ i, D.frame path c (cornerCoord i) :: ((joinPoints k b i).map (D.frame path c) ++
      [D.frame path c (cornerCoord (partner b i))]) = (chain k b i).map (D.frame path c) := fun i => by
    simp [chain]
  have hadj : ∀ p q, T2.Adj p q ↔ T.Adj p q ∨ ∃ P Q : ℝ × ℝ,
      ((P, Q) ∈ chainSegs k b ∨ (Q, P) ∈ chainSegs k b) ∧
        p = D.frame path c P ∧ q = D.frame path c Q := fun p q => by
    rw [t1.adj_cut ha2 hb2 n6 hA2 hB2, h.threaded.adj_cut (mem_univ _) (mem_univ _) n1 hA1 hB1,
      hchain, hchain, consec_map, consec_map, or_assoc, ← exists_or]
    simp only [← exists_or, ← or_and_right, consec_chain_iff b j (k := k)]
    rfl
  -- the smoothed code
  let r := D.resolveDart c b
  have hr : ∀ x, r x ∈ T2.live := fun x => (l2 _).2 (D.resolveDart_fst_ne c b x)
  have hre : ∀ x, r ((D.resolve c b).edge x) = T2.edge (r x) := fun x =>
    (D.resolveDart_edge c b x).trans (congrFun (D.resolveEdge_eq_detach c b) _)
  have hlift : ∀ u ∈ T2.live, ∃ x, r x = u := fun u hu =>
    D.exists_resolveDart_eq c b ((l2 u).1 hu)
  set path' : (D.resolve c b).Dart → List (ℝ × ℝ) := fun x => T2.path (r x)
  set T' := (D.resolve c b).threads path' T2.loops
  have hadj' : ∀ p q, T'.Adj p q ↔ T2.Adj p q := fun p q => by
    constructor
    · rintro (⟨x, -, hx⟩ | hl)
      exacts [Or.inl ⟨r x, hr x, hx⟩, Or.inr hl]
    · rintro (⟨u, hu, hx⟩ | hl)
      · obtain ⟨x, rfl⟩ := hlift u hu
        exact Or.inl ⟨x, mem_univ x, hx⟩
      · exact Or.inr hl
  have ht' : T'.IsThreaded :=
    { edge_edge := (D.resolve c b).edge_edge
      edge_ne := (D.resolve c b).edge_ne
      live_edge := fun _ _ => mem_univ _
      three_le := fun x _ => t2.three_le _ (hr x)
      path_edge := fun x _ => by
        show T2.path (r ((D.resolve c b).edge x)) = (T2.path (r x)).reverse
        rw [hre]
        exact t2.path_edge _ (hr x)
      nodup := fun x _ => t2.nodup _ (hr x)
      disjoint := fun x _ y _ p hp hq => by
        rcases t2.disjoint _ (hr x) _ (hr y) p hp hq with e | e
        · exact Or.inl (D.resolveDart_injective c b e)
        · exact Or.inr (D.resolveDart_injective c b (e.trans (hre x).symm))
      loop_three := t2.loop_three
      loop_path := fun l hl x _ => t2.loop_path l hl _ (hr x)
      loop_loop := t2.loop_loop }
  have hframe : ∀ x, (D.resolve c b).frame path' x = D.frame path (skip c x) := fun x => by
    funext v
    simp only [frame, centre, path', hhead]
    rfl
  refine ⟨path', T2.loops, ⟨?_, ht', ?_, ?_, ?_, ?_, ?_, ?_⟩, hframe, ?_⟩
  · rw [Threads.length_loops_cut, Threads.length_loops_cut, show T.loops.length = D.loops from
      h.length_loops, show (D.resolve c b).loops = D.loops + D.resolveLoops c b from rfl, D.resolveLoops_eq_detach, ← Nat.add_assoc]
    rfl
  · intro x
    simp only [path', hhead]
    exact h.corner_add (skip c x)
  · intro x
    simp only [path', hhead]
    exact h.corner_turn (skip c x)
  · intro p q p' q' hpq hpq' t ht u hu he
    rw [hadj', hadj] at hpq hpq'
    have mixed : ∀ {p q P Q : ℝ × ℝ}, T.Adj p q →
        ((P, Q) ∈ chainSegs k b ∨ (Q, P) ∈ chainSegs k b) → ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        segPoint p q t = segPoint (D.frame path c P) (D.frame path c Q) u →
        (t = 0 ∨ t = 1) ∧ (u = 0 ∨ u = 1) := by
      intro p q P Q hpq hPQ t ht u hu he
      obtain ⟨e, he', w, hw, hwe, hend, -⟩ := exists_chainSegs hPQ hu
      rw [← frame_segPoint, ← hwe] at he
      obtain ⟨h1, i, hi⟩ := h.clear_corner hpq ht
        (norm_segPoint_le hw (chainSegs_norm hk b he').1 (chainSegs_norm hk b he').2) he
      exact ⟨h1, hend (chainSegs_corner hk b he' hw hi)⟩
    rcases hpq with hpq | ⟨P, Q, hPQ, rfl, rfl⟩ <;>
      rcases hpq' with hpq' | ⟨P', Q', hPQ', rfl, rfl⟩
    · exact h.separated p q p' q' hpq hpq' t ht u hu he
    · exact Or.inr (mixed hpq hPQ' t ht u hu he)
    · exact Or.inr (mixed hpq' hPQ u hu t ht he.symm).symm
    · obtain ⟨e, he1, w, hw, hwe, hend, hP⟩ := exists_chainSegs hPQ ht
      obtain ⟨e', he1', w', hw', hwe', hend', hP'⟩ := exists_chainSegs hPQ' hu
      rw [← frame_segPoint, ← frame_segPoint, ← hwe, ← hwe'] at he
      rcases chainSegs_separated hk b he1 he1' hw hw' (hf he) with rfl | ⟨g, g'⟩
      · left
        rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hP' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · exact Or.inr ⟨hend g, hend' g'⟩
  · intro d
    obtain ⟨s, hs, hs1⟩ := h.stub (r d)
    refine ⟨s, hs, ?_⟩
    simp only [centre, path', hsnd, hhead]
    exact hs1
  · intro x p q hpq t ht hin
    rw [hadj', hadj] at hpq
    simp only [box, hframe] at hin
    rcases hpq with hpq | ⟨P, Q, hPQ, rfl, rfl⟩
    · obtain ⟨i, hi⟩ := h.clear (skip c x) p q hpq t ht hin
      exact ⟨i, by simp only [path', hhead, hsnd]; exact hi⟩
    · obtain ⟨e, he, w, hw, hwe, -, -⟩ := exists_chainSegs hPQ ht
      rw [← frame_segPoint, ← hwe] at hin
      exact absurd hin (disjoint_left.1 (h.boxes c (skip c x) (skip_ne c x).symm) ⟨_,
        (norm_segPoint_le hw (chainSegs_norm hk b he).1 (chainSegs_norm hk b he).2).trans (by norm_num),
        rfl⟩)
  · intro x x' hxx
    simp only [box, hframe]
    exact h.boxes _ _ fun e => hxx (skip_injective c e)
  · intro s hs
    have hstep : (D.resolve c b).stepSet path' T2.loops =
        D.stepSet path loops ∪ D.statePiece path c (some (b, k)) := by
      ext z
      constructor
      · rintro ⟨p, q, hpq, hz⟩
        rw [hadj', hadj] at hpq
        rcases hpq with hpq | ⟨P, Q, hPQ, rfl, rfl⟩
        · exact Or.inl ⟨p, q, hpq, hz⟩
        · rw [← image_frame_segSet] at hz
          rcases hPQ with hPQ | hPQ
          exacts [Or.inr ⟨_, hPQ, hz⟩, Or.inr ⟨_, hPQ, by rw [segSet_comm]; exact hz⟩]
      · rintro (⟨p, q, hpq, hz⟩ | ⟨e, he, hz⟩)
        · exact ⟨p, q, (hadj' p q).2 ((hadj p q).2 (Or.inl hpq)), hz⟩
        · rw [image_frame_segSet] at hz
          exact ⟨_, _, (hadj' _ _).2 ((hadj _ _).2
            (Or.inr ⟨e.1, e.2, Or.inl he, rfl, rfl⟩)), hz⟩
    have hpiece : ∀ x o, (D.resolve c b).statePiece path' x o = D.statePiece path (skip c x) o :=
      fun x o => by cases o <;> simp only [statePiece, hframe]
    ext z
    simp only [stateShadow, hstep, hpiece, mem_union, mem_iUnion]
    constructor
    · rintro ((hz | hz) | ⟨x, hz⟩)
      exacts [Or.inl hz, Or.inr ⟨c, hs.symm ▸ hz⟩, Or.inr ⟨_, hz⟩]
    · rintro (hz | ⟨x, hz⟩)
      · exact Or.inl (Or.inl hz)
      · by_cases hx : x = c
        · subst hx
          exact Or.inl (Or.inr (hs ▸ hz))
        · exact Or.inr ⟨unskip c x hx, by rw [skip_unskip]; exact hz⟩

/-- **A picture of a partial smoothing.**  It draws what the picture draws in the partial state,
with the same frames at the crossings left. -/
theorem exists_of_isResolution (h : D.IsPicture path loops) {t : D.Crossing → Option Bool}
    {E : PD} (hE : D.IsResolution t E) {s : D.Crossing → Option (Bool × (ℝ × ℝ))}
    (hst : ∀ c, (s c).map Prod.fst = t c) (hsc : ∀ c x, s c = some x → IsScale x.2) :
    ∃ (path' : E.Dart → List (ℝ × ℝ)) (loops' : List (List (ℝ × ℝ)))
      (r : E.Crossing → D.Crossing), E.IsPicture path' loops' ∧ Function.Injective r ∧
        (∀ c, s c = none ↔ ∃ x, r x = c) ∧
        (∀ x, E.frame path' x = D.frame path (r x)) ∧
        E.stateShadow path' loops' (fun _ => none) = D.stateShadow path loops s := by
  induction hE generalizing loops with
  | done D =>
    have hs : ∀ c, s c = none := fun c => Option.map_eq_none_iff.1 (hst c)
    exact ⟨path, loops, id, h, fun _ _ e => e, fun c => ⟨fun _ => ⟨c, rfl⟩, fun _ => hs c⟩,
      fun _ => rfl, congrArg (stateShadow D path loops) (funext fun c => (hs c).symm)⟩
  | @step D t c b E hc _ ih =>
    obtain ⟨⟨b', k⟩, hk, rfl⟩ := Option.map_eq_some_iff.1 ((hst c).trans hc)
    obtain ⟨path₁, loops₁, h₁, hf₁, hs₁⟩ := h.exists_resolve c b' (hsc c _ hk)
    obtain ⟨path', loops', r, h', hr, hkeep, hf, hsh⟩ :=
      ih h₁ (s := fun x => s (skip c x)) (fun x => hst _) fun x => hsc _
    refine ⟨path', loops', fun x => skip c (r x), h', (skip_injective c).comp hr, fun d => ?_,
      fun x => (hf x).trans (hf₁ _), hsh.trans (hs₁ s hk)⟩
    constructor
    · intro hd
      have hdc : d ≠ c := fun e => Option.some_ne_none _ (hk.symm.trans (e ▸ hd))
      obtain ⟨x, hx⟩ := (hkeep (unskip c d hdc)).1
        (show s (skip c (unskip c d hdc)) = none by rw [skip_unskip]; exact hd)
      exact ⟨x, show skip c (r x) = d by rw [hx, skip_unskip]⟩
    · rintro ⟨x, rfl⟩
      exact (hkeep (r x)).2 ⟨x, rfl⟩

end IsPicture

end PD

end Diagram
