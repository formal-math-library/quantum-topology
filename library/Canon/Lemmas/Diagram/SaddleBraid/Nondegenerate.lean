/-
A saddle code without an arc from the crossing of the saddle to itself.
-/
import Canon.Lemmas.Diagram.InsertCrossing
import Canon.Lemmas.Diagram.ResolveCurl
import Canon.Lemmas.Diagram.ResolveMoves
import Canon.Lemmas.Diagram.SaddleBraid.Curl
import Canon.Lemmas.Diagram.SaddleBraid.Marking
import Canon.Lemmas.Diagram.SaddleBraid.SaddleCode

/-!
# Saddle codes without arcs from the saddle to itself

A curl on an arc that joins two darts of the crossing of a saddle code gives a saddle code of the
same links with one such arc less.  A curl that is a component by itself in a smoothing has the
number of a circle of that smoothing, and no other curve has it, as all numbers are those of darts
or of loops.

## Main results

* `Diagram.PD.IsSaddleCode.exists_nondegenerate`: a saddle code with the same pairs of numbers in
  which every arc at the crossing of the saddle leaves it.
-/

open scoped Manifold

namespace Diagram

namespace PD

variable {Q : PD} {c : Q.Crossing} {out : Q.Dart → Bool} {n : Bool → ℕ}
  {comp : ∀ b, Q.Dart → Fin (n b)}
  {L : ∀ b, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n b)}

/-- The smoothings of the crossing of a saddle code join an entering dart to a leaving one. -/
private theorem IsSaddleCode.out_smooth (h : Q.IsSaddleCode c out comp L) (b : Bool) {d : Q.Dart}
    (hd : d.1 = c) : out (Q.smooth (fun _ => b) d) = !out d := by
  obtain ⟨c', j⟩ := d
  obtain rfl : c' = c := hd
  unfold smooth
  split_ifs
  · exact h.out_alt j
  · have e := h.out_alt (j - 1)
    rw [sub_add_cancel] at e
    rw [e, Bool.not_not]

/-- The number of a circle closed up by a smoothing is met only at the crossing of the saddle. -/
private theorem IsSaddleCode.comp_ne_of_circle (h : Q.IsSaddleCode c out comp L) (b : Bool)
    {x : Q.Dart} (hx : x.1 = c) (hy : (Q.edge x).1 = c)
    (hw : (Q.edge (Q.smooth (fun _ => b) x)).1 = c) {d : Q.Dart} (hd : d.1 ≠ c) :
    comp b d ≠ comp b x := by
  obtain ⟨c', i⟩ := x
  obtain rfl : c = c' := hx.symm
  intro he
  obtain ⟨o, D, par, -, -, hm⟩ := h.marked b
  set S := Set.range fun u => comp b (Q.resolveDart c b u)
  have hS : ∀ a : Q.Dart, a.1 ≠ c → comp b a ∈ S := fun a ha =>
    ⟨(unskip c a.1 ha, a.2), congrArg (comp b) (Prod.ext (skip_unskip c _ ha) rfl)⟩
  have hcard : Nat.card (Set.range (comp b)) + Q.loops =
      Nat.card S + (Q.loops + Q.resolveLoops c b) :=
    (h.card_range b).trans hm.card_range_add_loops.symm
  have hne : ∀ a : Q.Dart, Q.smooth (fun _ => b) a ≠ a ∧ Q.smooth (fun _ => b) a ≠ Q.opp a := by
    have key : ∀ j : ZMod 4, j + 1 ≠ j ∧ j - 1 ≠ j ∧ j + 1 ≠ j + 2 ∧ j - 1 ≠ j + 2 := by decide
    rintro ⟨u, j⟩
    unfold smooth
    split_ifs
    · exact ⟨fun e => (key j).1 (congrArg Prod.snd e),
        fun e => (key j).2.2.1 (congrArg Prod.snd e)⟩
    · exact ⟨fun e => (key j).2.1 (congrArg Prod.snd e),
        fun e => (key j).2.2.2 (congrArg Prod.snd e)⟩
  set x : Q.Dart := (c, i) with hxdef
  set w := Q.smooth (fun _ => b) x with hwdef
  set z := Q.opp x with hzdef
  set v := Q.smooth (fun _ => b) z with hvdef
  have hw1 : w.1 = c := Q.smooth_fst _ _
  have hv1 : v.1 = c := Q.smooth_fst _ _
  have hcw : comp b w = comp b x := h.comp_smooth b i
  have hcv : comp b v = comp b z := h.comp_smooth b (i + 2)
  have hwv : w ≠ v := fun e => (by decide : ∀ j : ZMod 4, j ≠ j + 2) i
    (congrArg Prod.snd ((Q.smooth_involutive _).injective e))
  have hfour : ∀ a : Q.Dart, a.1 = c → a = x ∨ a = w ∨ a = z ∨ a = v := by
    have key : ∀ i w v j : ZMod 4, w ≠ i → w ≠ i + 2 → v ≠ i → v ≠ i + 2 → v ≠ w →
        j = i ∨ j = w ∨ j = i + 2 ∨ j = v := by decide
    intro a ha
    have hzz : Q.opp z = x := Prod.ext rfl ((by decide : ∀ j : ZMod 4, j + 2 + 2 = j) i)
    rcases key i w.2 v.2 a.2 (fun e => (hne x).1 (Prod.ext hw1 e))
      (fun e => (hne x).2 (Prod.ext hw1 e)) (fun e => (hne z).2 ((Prod.ext hv1 e).trans hzz.symm))
      (fun e => (hne z).1 (Prod.ext hv1 e)) (fun e => hwv (Prod.ext (hw1.trans hv1.symm) e.symm))
      with e | e | e | e
    exacts [.inl (Prod.ext ha e), .inr (.inl (Prod.ext (ha.trans hw1.symm) e)),
      .inr (.inr (.inl (Prod.ext ha e))), .inr (.inr (.inr (Prod.ext (ha.trans hv1.symm) e)))]
  have hxS : comp b x ∈ S := he ▸ hS d hd
  have hsub : Set.range (comp b) ⊆ insert (comp b z) S := by
    rintro _ ⟨a, rfl⟩
    by_cases ha : a.1 = c
    · rcases hfour a ha with rfl | rfl | rfl | rfl
      exacts [Or.inr hxS, Or.inr (hcw ▸ hxS), Or.inl rfl, Or.inl hcv]
    · exact Or.inr (hS a ha)
  have hle : Nat.card (Set.range (comp b)) ≤ Nat.card S + 1 := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le _ _)
  have hzero : comp b z ∈ S → Q.resolveLoops c b = 0 := fun hzS => by
    have : Nat.card (Set.range (comp b)) ≤ Nat.card S := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_le_ncard (hsub.trans (Set.insert_subset hzS subset_rfl))
    omega
  have hzx : z ≠ x := fun e => (by decide : ∀ j : ZMod 4, j + 2 ≠ j) i (congrArg Prod.snd e)
  have hform := Q.resolveLoops_eq c b x z rfl rfl hzx fun e => (hne x).2 e.symm
  by_cases hyw : Q.edge x = w
  · rw [if_pos hyw] at hform
    by_cases hzv : Q.edge z = v
    · rw [if_pos hzv] at hform
      omega
    · have hoff : (Q.edge z).1 ≠ c := fun hc => by
        rcases hfour _ hc with e | e | e | e
        · have := congrArg Q.edge e
          rw [Q.edge_edge, hyw] at this
          exact (hne x).2 this.symm
        · have := congrArg Q.edge e
          rw [Q.edge_edge, ← hyw, Q.edge_edge] at this
          exact hzx this
        · exact Q.edge_ne z e
        · exact hzv e
      have := hzero ((h.comp_edge b z) ▸ hS _ hoff)
      omega
  · have hwy : Q.edge w ≠ x := fun e => hyw (by rw [← e, Q.edge_edge])
    have hxy : Q.edge w ≠ Q.edge x := fun e =>
      (hne x).1 ((Function.Involutive.injective Q.edge_edge) e)
    have hthird : (Q.edge x = z ∧ Q.edge w = v) ∨ (Q.edge x = v ∧ Q.edge w = z) := by
      rcases hfour _ hy with e | e | e | e
      · exact absurd e (Q.edge_ne x)
      · exact absurd e hyw
      · rcases hfour _ hw with e' | e' | e' | e'
        exacts [absurd e' hwy, absurd e' (Q.edge_ne w), absurd (e'.trans e.symm) hxy,
          .inl ⟨e, e'⟩]
      · rcases hfour _ hw with e' | e' | e' | e'
        exacts [absurd e' hwy, absurd e' (Q.edge_ne w), .inr ⟨e, e'⟩,
          absurd (e'.trans e.symm) hxy]
    have hzS : comp b z ∈ S := by
      rcases hthird with ⟨e, -⟩ | ⟨e, -⟩
      · rwa [← e, h.comp_edge]
      · rwa [← hcv, ← e, h.comp_edge]
    have := hzero hzS
    rw [if_pos hthird] at hform
    omega

/-- A function on the darts of a code extended to one crossing more. -/
private def extendDarts {α : Type*} {m : ℕ} (g : Fin m × ZMod 4 → α) (v : ZMod 4 → α)
    (d : Fin (m + 1) × ZMod 4) : α :=
  Fin.lastCases (motive := fun _ => α) (v d.2) (fun a => g (a, d.2)) d.1

private theorem extendDarts_liftDart {α : Type*} {m : ℕ} (g : Fin m × ZMod 4 → α)
    (v : ZMod 4 → α) (d : Fin m × ZMod 4) : extendDarts g v (liftDart d) = g d := by
  simp [extendDarts, liftDart]

private theorem extendDarts_last {α : Type*} {m : ℕ} (g : Fin m × ZMod 4 → α)
    (v : ZMod 4 → α) (i : ZMod 4) : extendDarts g v (Fin.last m, i) = v i := by
  simp [extendDarts]

/-- **A curl on an arc from the crossing of the saddle to itself.** -/
private theorem IsSaddleCode.exists_curl (h : Q.IsSaddleCode c out comp L) {x : Q.Dart}
    (hx : x.1 = c) (hy : (Q.edge x).1 = c) :
    ∃ (Q' : PD) (c' : Q'.Crossing) (out' : Q'.Dart → Bool) (comp' : ∀ b, Q'.Dart → Fin (n b)),
      Q'.IsSaddleCode c' out' comp' L ∧
      (Finset.univ.filter fun j => (Q'.edge (c', j)).1 = c').card <
        (Finset.univ.filter fun j => (Q.edge (c, j)).1 = c).card ∧
      (∀ d', ∃ d, ∀ b, comp' b d' = comp b d) ∧ ∀ d, ∃ d', ∀ b, comp' b d' = comp b d := by
  have hxy : x ≠ Q.edge x := (Q.edge_ne x).symm
  have hface : ∀ g : Q.Dart → ℚ, (∀ d, g (Q.rot (Q.edge d)) = g d) →
      g x = g (Q.edge (Q.edge x)) := fun g _ => by rw [Q.edge_edge]
  set X := Q.insertCrossing x (Q.edge x) true hxy hface with hX
  let out' : X.Dart → Bool := extendDarts out fun i => if i = 1 ∨ i = 2 then out x else !out x
  let comp' : ∀ b, X.Dart → Fin (n b) := fun b => extendDarts (comp b) fun _ => comp b x
  have hoL : ∀ d, out' (liftDart d) = out d := extendDarts_liftDart _ _
  have hoN : ∀ i, out' (Fin.last _, i) = if i = 1 ∨ i = 2 then out x else !out x :=
    extendDarts_last _ _
  have hcL : ∀ b d, comp' b (liftDart d) = comp b d := fun b => extendDarts_liftDart _ _
  have hcN : ∀ b i, comp' b (Fin.last _, i) = comp b x := fun b => extendDarts_last _ _
  -- the arcs
  have eN0 : X.edge (Fin.last _, 0) = liftDart x := insertCrossing_edge_last_zero _ _ _ _ _ _
  have eN1 : X.edge (Fin.last _, 1) = liftDart (Q.edge x) :=
    insertCrossing_edge_last_one _ _ _ _ _ _
  have eN2 : X.edge (Fin.last _, 2) = (Fin.last _, 3) := by
    rw [insertCrossing_edge_last_two, if_pos (Q.edge_edge x)]
  have eN3 : X.edge (Fin.last _, 3) = (Fin.last _, 2) := by
    rw [insertCrossing_edge_last_three, if_pos rfl]
  have eX : X.edge (liftDart x) = (Fin.last _, 0) := insertCrossing_edge_left _ _ _ _ _ _
  have eY : X.edge (liftDart (Q.edge x)) = (Fin.last _, 1) :=
    insertCrossing_edge_right _ _ _ _ _ _
  have eL : ∀ d, d ≠ x → d ≠ Q.edge x → X.edge (liftDart d) = liftDart (Q.edge d) := fun d h1 h2 =>
    by
    rw [insertCrossing_edge_liftDart _ _ _ _ _ _ h1 h2,
      if_neg fun e => h2 (by rw [← e, Q.edge_edge]),
      if_neg fun e => h1 ((Function.Involutive.injective Q.edge_edge) e)]
  have four : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hsm : ∀ b d, X.smooth (fun _ => b) (liftDart d) = liftDart (Q.smooth (fun _ => b) d) := by
    intro b d
    have e := insertCrossing_isOver_liftDart Q x (Q.edge x) true hxy hface d
    unfold smooth
    rw [e]
    split_ifs <;> rfl
  have hpairs1 : ∀ d', ∃ d, ∀ b, comp' b d' = comp b d := fun d' => by
    rcases exists_liftDart_or_last d' with ⟨d, rfl⟩ | ⟨i, rfl⟩
    exacts [⟨d, fun b => hcL b d⟩, ⟨x, fun b => hcN b i⟩]
  have hedgeC : ∀ b d, comp' b (X.edge d) = comp' b d := by
    intro b d
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · by_cases h1 : d = x
      · rw [h1, eX, hcN, hcL]
      by_cases h2 : d = Q.edge x
      · rw [h2, eY, hcN, hcL, h.comp_edge]
      rw [eL d h1 h2, hcL, hcL, h.comp_edge]
    · rcases four i with rfl | rfl | rfl | rfl
      · rw [eN0, hcN, hcL]
      · rw [eN1, hcN, hcL, h.comp_edge]
      · rw [eN2, hcN, hcN]
      · rw [eN3, hcN, hcN]
  have hsmC : ∀ b j, comp' b (X.smooth (fun _ => b) (c.castSucc, j)) = comp' b (c.castSucc, j) :=
    fun b j => by
      show comp' b (X.smooth (fun _ => b) (liftDart (c, j))) = comp' b (liftDart (c, j))
      rw [hsm, hcL, hcL, h.comp_smooth]
  have hout_edge : ∀ d, out' (X.edge d) = !out' d := by
    intro d
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · by_cases h1 : d = x
      · rw [h1, eX, hoN, if_neg (by decide), hoL]
      by_cases h2 : d = Q.edge x
      · rw [h2, eY, hoN, if_pos (Or.inl rfl), hoL, h.out_edge, Bool.not_not]
      rw [eL d h1 h2, hoL, hoL, h.out_edge]
    · rcases four i with rfl | rfl | rfl | rfl
      · rw [eN0, hoL, hoN, if_neg (by decide), Bool.not_not]
      · rw [eN1, hoL, hoN, if_pos (Or.inl rfl), h.out_edge]
      · rw [eN2, hoN, hoN, if_neg (by decide), if_pos (Or.inr rfl)]
      · rw [eN3, hoN, hoN, if_pos (Or.inr rfl), if_neg (by decide), Bool.not_not]
  have hout_opp : ∀ d, d.1 ≠ c.castSucc → out' (X.opp d) = !out' d := by
    intro d hd
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · show out' (liftDart (Q.opp d)) = _
      rw [hoL, hoL, h.out_opp d fun e => hd (congrArg Fin.castSucc e)]
    · show out' (Fin.last _, i + 2) = _
      rw [hoN, hoN]
      rcases four i with rfl | rfl | rfl | rfl <;> simp +decide
  have hout_smooth : ∀ b d, d.1 = c.castSucc →
      out' (X.smooth (fun _ => b) d) = !out' d := by
    intro b d hd
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [hsm, hoL, hoL, h.out_smooth b (Fin.castSucc_inj.1 hd)]
    · exact absurd hd.symm (Fin.castSucc_ne_last c)
  -- erasing the curl
  have hcurl : X.edge (Fin.last _, 2) = X.rot (Fin.last _, 2) := eN2
  have hvia : X.ErasesVia [Fin.last _] Q Fin.castSucc (fun _ => 0) := by
    refine ⟨?_, Fin.castSucc_injective _, fun a => ⟨fun ha u => ?_, fun ha => ?_⟩, fun u i => ?_,
      fun u i => ?_⟩
    · rw [X.closedStrands_curl_eq hcurl,
        show X.opp (Fin.last _, 2) = (Fin.last _, 0) from rfl, eN0,
        if_neg (liftDart_fst_ne_last x), add_zero]
    · rw [List.mem_singleton.1 ha]
      exact Fin.castSucc_ne_last u
    · induction a using Fin.lastCases with
      | last => exact List.mem_singleton_self _
      | cast u => exact absurd rfl (ha u)
    · rw [add_zero, add_zero]
      show X.straightened [Fin.last _] (liftDart (u, i)) = liftDart (Q.edge (u, i))
      rw [← X.resolveEdge_eq_straightened_of_curl hcurl true (liftDart_fst_ne_last (u, i)),
        X.resolveEdge_eq_detach]
      obtain ⟨s0, s2⟩ : X.smooth (fun _ => true) (Fin.last _, 0) = (Fin.last _, 3) ∧
          X.smooth (fun _ => true) (Fin.last _, 2) = (Fin.last _, 1) :=
        X.smooth_const_of_isOver_ne _ (by
          rw [insertCrossing_isOver_last]
          decide)
      rw [s0, s2]
      exact (congrFun (detach_detach_insEdge Q.edge_edge Q.edge_ne hxy) _).trans
        (insBase_liftDart Q.edge (u, i))
    · rw [add_zero]
      exact insertCrossing_isOver_liftDart _ _ _ _ _ _ (u, i)
  have hlast : Fin.last Q.numCrossings ≠ c.castSucc := (Fin.castSucc_ne_last c).symm
  -- the smoothings
  have hmarked : ∀ b, ∃ (o' : (X.resolve c.castSucc b).Orientation) (D' : PlaneDiagram (n b))
      (par' : (X.resolve c.castSucc b).Dart → ℝ),
      (∀ u, o'.out u = out' (X.resolveDart c.castSucc b u)) ∧ D'.IsDiagramOf (L b) ∧
        (X.resolve c.castSucc b).IsMarking o' D'
          (fun u => comp' b (X.resolveDart c.castSucc b u)) par' := by
    intro b
    obtain ⟨o, D, par, ho, hDL, hm⟩ := h.marked b
    set N := unskip c.castSucc (Fin.last Q.numCrossings) hlast with hN
    have hNd : ∀ i, X.resolveDart c.castSucc b (N, i) = (Fin.last _, i) := fun i =>
      Prod.ext (skip_unskip _ _ hlast) rfl
    have hE := hvia.resolve c b (cs₁ := [N]) (congrArg (fun a => [a]) (skip_unskip _ _ hlast))
    have hcomm : ∀ z : (Q.resolve c b).Dart, X.resolveDart c.castSucc b
        (unskip c.castSucc (skip c z.1).castSucc (fun e => skip_ne c z.1 (Fin.castSucc_inj.1 e)),
          z.2 + 0) = liftDart (Q.resolveDart c b z) := fun z =>
      Prod.ext (skip_unskip _ _ fun e => skip_ne c z.1 (Fin.castSucc_inj.1 e)) (add_zero _)
    have hflip : ∀ d, out' (X.resolveEdge c.castSucc b d) = !out' d ∨ d.1 = c.castSucc := by
      intro d
      unfold resolveEdge
      split_ifs with h1 h2 h3
      · exact Or.inr h1
      · left
        rw [hout_edge]
      · left
        rw [hout_edge, hout_smooth b _ (not_not.1 h2), hout_edge, Bool.not_not]
      · left
        rw [hout_edge, hout_smooth b _ (not_not.1 h3), hout_edge, hout_smooth b _ (not_not.1 h2),
          hout_edge]
        simp
    let o' : (X.resolve c.castSucc b).Orientation :=
      { out := fun u => out' (X.resolveDart c.castSucc b u)
        out_edge := fun u => by
          rw [X.resolveDart_edge]
          exact (hflip _).resolve_right (X.resolveDart_fst_ne _ b u)
        out_opp := fun u => hout_opp _ (X.resolveDart_fst_ne _ b u)
        loopDir := fun _ => false }
    have hd' : (X.resolve c.castSucc b).edge (N, 2) = (X.resolve c.castSucc b).rot (N, 2) := by
      refine X.resolveDart_injective c.castSucc b ?_
      rw [X.resolveDart_edge_of_ne c.castSucc b (N, 2) (by rw [hNd, eN2]; exact hlast), hNd, eN2]
      exact (hNd 3).symm
    have hedge' : ∀ w, comp' b (X.resolveDart c.castSucc b ((X.resolve c.castSucc b).edge w)) =
        comp' b (X.resolveDart c.castSucc b w) := by
      intro w
      have hs : ∀ a : X.Dart, a.1 = c.castSucc →
          comp' b (X.smooth (fun _ => b) a) = comp' b a := by
        rintro ⟨a, j⟩ (rfl : a = c.castSucc)
        exact hsmC b j
      rw [X.resolveDart_edge]
      unfold resolveEdge
      split_ifs with h1 h2 h3
      · exact hs _ h1
      · exact hedgeC b _
      · rw [hedgeC, hs _ (not_not.1 h2), hedgeC]
      · rw [hedgeC, hs _ (not_not.1 h3), hedgeC, hs _ (not_not.1 h2), hedgeC]
    have hopp' : ∀ w, comp' b (X.resolveDart c.castSucc b ((X.resolve c.castSucc b).opp w)) =
        comp' b (X.resolveDart c.castSucc b w) := by
      intro w
      show comp' b (X.opp (X.resolveDart c.castSucc b w)) = _
      have hne := X.resolveDart_fst_ne c.castSucc b w
      rcases exists_liftDart_or_last (X.resolveDart c.castSucc b w) with ⟨d, e⟩ | ⟨i, e⟩
      · rw [e] at hne ⊢
        have hd : d.1 ≠ c := fun e' => hne (congrArg Fin.castSucc e')
        show comp' b (liftDart (Q.opp d)) = _
        rw [hcL, hcL, show d = Q.resolveDart c b (unskip c d.1 hd, d.2) from
          Prod.ext (skip_unskip c _ hd).symm rfl]
        exact hm.comp_opp (unskip c d.1 hd, d.2)
      · rw [e]
        show comp' b (Fin.last _, i + 2) = _
        rw [hcN, hcN]
    obtain ⟨D', comp'', par', hL', hm', hlab⟩ := hm.exists_curl_of_labels hDL (o' := o') hd' hE
      (fun z => by
        show out' (X.resolveDart c.castSucc b _) = _
        rw [hcomm, hoL, ho])
      (lab := fun u => comp' b (X.resolveDart c.castSucc b u)) hedge' hopp'
      (fun z => by rw [hcomm, hcL])
      (fun h23 z => by
        have e := congrArg (X.resolveDart c.castSucc b) h23
        rw [X.resolveDart_edge] at e
        have e0 : X.resolveDart c.castSucc b ((X.resolve c.castSucc b).opp (N, 2)) =
            (Fin.last _, 0) := hNd 0
        have e1 : X.resolveDart c.castSucc b
            ((X.resolve c.castSucc b).opp ((X.resolve c.castSucc b).rot (N, 2))) =
            (Fin.last _, 1) := by
          show X.resolveDart c.castSucc b (N, 2 + 1 + 2) = _
          rw [show (2 : ZMod 4) + 1 + 2 = 1 by decide]
          exact hNd 1
        rw [e0, e1] at e
        have hxc : (liftDart x).1 = c.castSucc := congrArg Fin.castSucc hx
        have hw : (Q.edge (Q.smooth (fun _ => b) x)).1 = c := by
          by_contra hwc
          have h2 : Q.smooth (fun _ => b) x ≠ Q.edge x := fun e' => hwc (by
            rw [e', Q.edge_edge]; exact hx)
          have h1 : Q.smooth (fun _ => b) x ≠ x := fun e' => hwc (by rw [e']; exact hy)
          have hz : X.edge (X.smooth (fun _ => b) (X.edge (Fin.last _, 0))) =
              liftDart (Q.edge (Q.smooth (fun _ => b) x)) := by rw [eN0, hsm, eL _ h1 h2]
          rw [X.resolveEdge_of_edge c.castSucc b _ hlast (by rw [eN0]; exact hxc)
            (by rw [hz]; exact fun e' => hwc (Fin.castSucc_inj.1 e')), hz] at e
          exact liftDart_ne_last _ _ e
        show comp b (Q.resolveDart c b z) ≠ comp' b (X.resolveDart c.castSucc b (N, 2))
        rw [hNd, hcN]
        exact h.comp_ne_of_circle b hx hy hw (Q.resolveDart_fst_ne c b z))
    obtain rfl : comp'' = fun u => comp' b (X.resolveDart c.castSucc b u) := funext hlab
    exact ⟨o', D', par', fun u => rfl, hL', hm'⟩
  refine ⟨X, c.castSucc, out', comp', ⟨hout_edge, hout_opp, fun j => ?_, hedgeC, hsmC, hmarked,
    fun b => ?_⟩, ?_, hpairs1, fun d => ⟨liftDart d, fun b => hcL b d⟩⟩
  · show out' (liftDart (c, j + 1)) = !out' (liftDart (c, j))
    rw [hoL, hoL]
    exact h.out_alt j
  · have e : Set.range (comp' b) = Set.range (comp b) := by
      ext a
      constructor
      · rintro ⟨d', rfl⟩
        obtain ⟨d, hd⟩ := hpairs1 d'
        exact ⟨d, (hd b).symm⟩
      · rintro ⟨d, rfl⟩
        exact ⟨liftDart d, hcL b d⟩
    rw [e]
    exact h.card_range b
  · refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨x.2, ?_, ?_⟩)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases h1 : (c, j) = x
      · rw [h1]; exact hy
      by_cases h2 : (c, j) = Q.edge x
      · rw [h2, Q.edge_edge]; exact hx
      rw [show ((c.castSucc, j) : X.Dart) = liftDart (c, j) from rfl, eL _ h1 h2] at hj
      exact Fin.castSucc_inj.1 hj
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show ((c, x.2) : Q.Dart) = x from Prod.ext hx.symm rfl]
      exact hy
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show ((c.castSucc, x.2) : X.Dart) = liftDart x from
        Prod.ext (congrArg Fin.castSucc hx.symm) rfl, eX]
      exact hlast

/-- **A saddle code whose arcs leave the crossing of the saddle.**  For every saddle code there is
one of the same links, with the same pairs of numbers, in which no arc joins two darts at the
crossing of the saddle. -/
theorem IsSaddleCode.exists_nondegenerate (h : Q.IsSaddleCode c out comp L) :
    ∃ (Q' : PD) (c' : Q'.Crossing) (out' : Q'.Dart → Bool) (comp' : ∀ b, Q'.Dart → Fin (n b)),
      Q'.IsSaddleCode c' out' comp' L ∧ (∀ j, (Q'.edge (c', j)).1 ≠ c') ∧
      (∀ d', ∃ d, ∀ b, comp' b d' = comp b d) ∧ ∀ d, ∃ d', ∀ b, comp' b d' = comp b d := by
  induction hk : (Finset.univ.filter fun j => (Q.edge (c, j)).1 = c).card
    using Nat.strong_induction_on generalizing Q c out comp with
  | _ k ih =>
    by_cases hj : ∃ j, (Q.edge (c, j)).1 = c
    · obtain ⟨j, hj⟩ := hj
      obtain ⟨Q₁, c₁, out₁, comp₁, h₁, hlt, hp, hp'⟩ := h.exists_curl (x := (c, j)) rfl hj
      obtain ⟨Q₂, c₂, out₂, comp₂, h₂, hnd, hq, hq'⟩ := ih _ (hk ▸ hlt) h₁ rfl
      refine ⟨Q₂, c₂, out₂, comp₂, h₂, hnd, fun d' => ?_, fun d => ?_⟩
      · obtain ⟨d₁, e₁⟩ := hq d'
        obtain ⟨d, e⟩ := hp d₁
        exact ⟨d, fun b => (e₁ b).trans (e b)⟩
      · obtain ⟨d₁, e₁⟩ := hp' d
        obtain ⟨d', e⟩ := hq' d₁
        exact ⟨d', fun b => (e b).trans (e₁ b)⟩
    · push Not at hj
      exact ⟨Q, c, out, comp, h, hj, fun d => ⟨d, fun _ => rfl⟩, fun d => ⟨d, fun _ => rfl⟩⟩

end PD

end Diagram
