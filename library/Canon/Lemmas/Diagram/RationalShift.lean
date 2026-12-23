/-
The numerator closure of a tangle with a crossing twisted onto its top ends.
-/
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.RationalTangleJones
import Canon.Lemmas.Diagram.SaddleBraid.Curl

/-!
# Vertical twists under the numerator closure

The numerator closure joins the two top ends of a tangle.  A twist of these ends is a curl of the
closed diagram, which therefore draws the same link; the directions at the two top ends are
exchanged.  Two twists of the rational tangle of the value `x / y` give the value
`x / (y ± 2 x)`.

## Main results

* `Diagram.exists_isDiagramOfSphere_vTwist`: the closed twisted tangle draws the same link.
* `Diagram.exists_isDiagramOfSphere_vTwist_twice`: so does the tangle twisted twice, with the
  directions at all four ends kept.
* `Diagram.rationalAux_map_neg`: negating the continued fraction mirrors the closed
  diagram.
-/

open scoped Manifold
open Sum (inl inr)

namespace Diagram

namespace PD

/-- **A curl between the last dart and the first.**  Let `Y` have one crossing `c` more than `P`,
at which the darts `3` and `0` bound a curl, and let it lie on the arc at `y`, the other arcs being
those of `P`.  Then `P` is `Y` with the curl erased. -/
theorem erasesVia_of_curl_edges_last {P Y : PD} {f : P.Crossing → Y.Crossing} {c : Y.Crossing}
    (hinj : Function.Injective f) (hne : ∀ x, f x ≠ c) (hcover : ∀ b, b ≠ c → ∃ x, f x = b)
    (hloops : Y.loops = P.loops) (hover : ∀ a : P.Dart, Y.isOver (f a.1, a.2) = P.isOver a)
    (hcurl : Y.edge (c, 0) = (c, 3)) {y : P.Dart} (h2 : Y.edge (c, 2) = (f y.1, y.2))
    (h1 : Y.edge (c, 1) = (f (P.edge y).1, (P.edge y).2))
    (hother : ∀ a, a ≠ y → a ≠ P.edge y →
      Y.edge (f a.1, a.2) = (f (P.edge a).1, (P.edge a).2)) :
    Y.ErasesVia [c] P f fun _ => 0 := by
  have hold : ∀ a b : P.Dart, ((f a.1, a.2) : Y.Dart) = (f b.1, b.2) → a = b := fun a b e =>
    Prod.ext (hinj (congrArg (fun w : Y.Dart => w.1) e)) (congrArg (fun w : Y.Dart => w.2) e)
  have hnew : ∀ (a : P.Dart) i, ((f a.1, a.2) : Y.Dart) ≠ (c, i) := fun a i e =>
    hne a.1 (congrArg (fun w : Y.Dart => w.1) e)
  have h3 : Y.edge (c, 3) = (c, 0) := by rw [← hcurl, Y.edge_edge]
  have hy : P.edge y ≠ y := P.edge_ne y
  have nc : ∀ {j j' : ZMod 4}, j ≠ j' → ((c, j) : Y.Dart) ≠ (c, j') := fun h e =>
    h (congrArg Prod.snd e)
  -- the arcs with the strand of the darts `0` and `2` pulled straight
  have hE : ∀ w, detach Y.edge (c, 0) (c, 2) w =
      Equiv.swap (c, 0) (f y.1, y.2) (Y.edge (Equiv.swap (c, 0) (f y.1, y.2) w)) := fun w => by
    simp only [detach, h2]
  have e3 : detach Y.edge (c, 0) (c, 2) (c, 3) = (f y.1, y.2) := by
    rw [hE, Equiv.swap_apply_of_ne_of_ne (nc (by decide)) (hnew y 3).symm, h3,
      Equiv.swap_apply_left]
  have e1 : detach Y.edge (c, 0) (c, 2) (c, 1) = (f (P.edge y).1, (P.edge y).2) := by
    rw [hE, Equiv.swap_apply_of_ne_of_ne (nc (by decide)) (hnew y 1).symm, h1,
      Equiv.swap_apply_of_ne_of_ne (hnew _ 0) fun e => hy (hold _ _ e)]
  refine ⟨?_, hinj, fun b => ⟨fun hb x => ?_, fun hb => ?_⟩, fun x i => ?_, fun x i => ?_⟩
  · rw [← hloops]
    have z1 : ¬ Y.straightened [] (c, 0) = (c, 2) := fun e =>
      absurd (congrArg Prod.snd (hcurl.symm.trans e)) (by decide : (3 : ZMod 4) ≠ 2)
    have z2 : ¬ detach (Y.straightened []) (c, 0) (c, 2) (c, 1) = (c, 3) := by
      show ¬ detach Y.edge (c, 0) (c, 2) (c, 1) = (c, 3)
      rw [e1]
      exact hnew _ 3
    simp only [closedStrands, if_neg z1, if_neg z2, add_zero]
  · rw [List.mem_singleton.1 hb]
    exact hne x
  · by_contra hbc
    obtain ⟨x, hx⟩ := hcover b fun e => hbc (List.mem_singleton.2 e)
    exact hb x hx
  · rw [add_zero, add_zero]
    show detach (detach Y.edge (c, 0) (c, 2)) (c, 1) (c, 3) (f (x, i).1, (x, i).2) = _
    generalize (x, i) = a
    show Equiv.swap (c, 1) (detach Y.edge (c, 0) (c, 2) (c, 3))
      (detach Y.edge (c, 0) (c, 2) (Equiv.swap (c, 1) (detach Y.edge (c, 0) (c, 2) (c, 3))
        (f a.1, a.2))) = _
    rw [e3]
    by_cases hay : a = y
    · rw [hay, Equiv.swap_apply_right, e1,
        Equiv.swap_apply_of_ne_of_ne (hnew _ 1) fun e => hy (hold _ _ e)]
    by_cases hay' : a = P.edge y
    · rw [hay', P.edge_edge, Equiv.swap_apply_of_ne_of_ne (hnew _ 1) (fun e => hy (hold _ _ e)),
        hE, Equiv.swap_apply_of_ne_of_ne (hnew _ 0) (fun e => hy (hold _ _ e)), ← h1,
        Y.edge_edge, Equiv.swap_apply_of_ne_of_ne (nc (by decide)) (hnew y 1).symm,
        Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne (hnew a 1) (fun e => hay (hold _ _ e)), hE,
      Equiv.swap_apply_of_ne_of_ne (hnew a 0) (fun e => hay (hold _ _ e)), hother a hay hay',
      Equiv.swap_apply_of_ne_of_ne (hnew _ 0) (fun e => hay' (by
        rw [← hold _ _ e, P.edge_edge])),
      Equiv.swap_apply_of_ne_of_ne (hnew _ 1) (fun e => hay' (by
        rw [← hold _ _ e, P.edge_edge]))]
  · rw [add_zero]
    exact hover (x, i)

end PD

/-- When no arc of a tangle diagram joins two ends, its numerator closure has the same components
without crossings. -/
theorem loops_numerator_of_ends {T : TangleB.PD 2 2}
    (g : Fin 2 ⊕ Fin 2 → Fin T.numCrossings × ZMod 4) (hg : ∀ e, T.edge (inr e) = inl (g e)) :
    (numerator T).loops = T.loops := by
  have hne : ∀ x y : Fin 2 ⊕ Fin 2, T.edge (inr x) ≠ inr y := by simp [hg]
  have h₂ : detach T.edge (inr endNW) (inr endNE) (inr endSW) = T.edge (inr endSW) :=
    detach_apply_of_ne_of_ne T.edge_edge (by simp) (by simp) (hne _ _) (hne _ _)
  show T.loops + _ + _ = _
  rw [h₂, if_neg (hne _ _), if_neg (hne _ _)]
  rfl

/-- When no arc of a tangle diagram joins two ends, a twist of its top ends is a curl of the
numerator closure: the closed diagram, with the directions at the two top ends exchanged, draws
the same link. -/
theorem exists_isDiagramOfSphere_vTwist (pos : Bool) {T : TangleB.PD 2 2}
    (g : Fin 2 ⊕ Fin 2 → Fin T.numCrossings × ZMod 4) (hg : ∀ e, T.edge (inr e) = inl (g e))
    {o : (numerator T).Orientation} {n : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : (numerator T).IsDiagramOfSphere o K) :
    ∃ (g' : Fin 2 ⊕ Fin 2 → Fin (vTwist pos T).numCrossings × ZMod 4)
      (o' : (numerator (vTwist pos T)).Orientation),
      (∀ e, (vTwist pos T).edge (inr e) = inl (g' e)) ∧
        (∀ e, o'.out (g' e) = xor (decide (e = endNW ∨ e = endNE)) (o.out (g e))) ∧
          (numerator (vTwist pos T)).IsDiagramOfSphere o' K := by
  obtain ⟨R, hR', hRslot, hRend, hRNW, hRNE, hD0', hD3'⟩ :=
    exists_thread_detach_detach_extendEdge (B := Fin 2 ⊕ Fin 2) T.edge_edge T.edge_ne
      (κ := fun i => 1 - i) (by decide) (by decide) (b₁ := endNW) (b₂ := endNE)
      (i₁ := (0 : ZMod 4)) (i₂ := (3 : ZMod 4)) (by decide) (by decide) (by decide)
  let T' := vTwist pos T
  let c : Fin T'.numCrossings := Fin.last T.numCrossings
  have hR : ∀ x, T'.edge (R x) = R (T.edge x) := hR'
  have hD0 : T'.edge (inl (c, 0)) = inr endNW := hD0'
  have hD3 : T'.edge (inl (c, 3)) = inr endNE := hD3'
  let g' : Fin 2 ⊕ Fin 2 → Fin T'.numCrossings × ZMod 4 := fun e =>
    if e = endNW then (c, 0) else if e = endNE then (c, 3) else ((g e).1.castSucc, (g e).2)
  have hg' : ∀ e, T'.edge (inr e) = inl (g' e) := by
    intro e
    by_cases h : e = endNW
    · subst h
      simp only [g', if_pos]
      exact (congrArg T'.edge hD0.symm).trans (T'.edge_edge _)
    by_cases h' : e = endNE
    · subst h'
      simp only [g', if_neg h, if_pos]
      exact (congrArg T'.edge hD3.symm).trans (T'.edge_edge _)
    simp only [g', if_neg h, if_neg h']
    have h1 : T'.edge (inr e) = R (T.edge (inr e)) :=
      (congrArg T'.edge (hRend e h h').symm).trans (hR (inr e))
    rw [hg e, hRslot] at h1
    exact h1
  let P := numerator T
  let Y := numerator T'
  -- the closed diagrams read off the arcs of the tangles
  have hPe : ∀ z, P.edge (Sum.elim id (fun e => g (RationalJones.closePair true e)) z) =
      Sum.elim id (fun e => g (RationalJones.closePair true e)) (T.edge z) :=
    RationalJones.numerator_edge g hg
  have hYe : ∀ z, Y.edge (Sum.elim id (fun e => g' (RationalJones.closePair true e)) z) =
      Sum.elim id (fun e => g' (RationalJones.closePair true e)) (T'.edge z) :=
    RationalJones.numerator_edge g' hg'
  have hends : ∀ e : Fin 2 ⊕ Fin 2, e = endSW ∨ e = endSE ∨ e = endNW ∨ e = endNE := by decide
  have hc1 : RationalJones.closePair true endNW = endNE ∧
      RationalJones.closePair true endNE = endNW ∧
      RationalJones.closePair true endSW = endSE ∧
      RationalJones.closePair true endSE = endSW := by decide
  have hslot : ∀ i : ZMod 4, R (inl ((g endNW).1, i)) = inl ((g endNW).1.castSucc, i) :=
    fun i => hRslot _ _
  have hPy : P.edge (g endNE) = g endNW :=
    (congrArg (fun e => P.edge (g e)) hc1.1.symm).trans
      ((hPe (inr endNW)).trans (congrArg _ (hg endNW)))
  have hY0 : Y.edge (c, 0) = (c, 3) :=
    ((hYe (inl (c, 0))).trans (congrArg _ hD0)).trans (congrArg g' hc1.1)
  have hYR : ∀ z, Y.edge (Sum.elim id (fun e => g' (RationalJones.closePair true e)) (R z)) =
      Sum.elim id (fun e => g' (RationalJones.closePair true e)) (R (T.edge z)) := fun z =>
    (hYe (R z)).trans (congrArg _ (hR z))
  have hY1 : Y.edge (c, 1) = ((g endNW).1.castSucc, (g endNW).2) := by
    have h := hYR (inr endNW)
    rw [hRNW, hg endNW, hRslot] at h
    exact h
  have hY2 : Y.edge (c, 2) = ((g endNE).1.castSucc, (g endNE).2) := by
    have h := hYR (inr endNE)
    rw [hRNE, hg endNE, hRslot] at h
    exact h
  have hYold : ∀ a : Fin T.numCrossings × ZMod 4, a ≠ g endNE → a ≠ g endNW →
      Y.edge (a.1.castSucc, a.2) = ((P.edge a).1.castSucc, (P.edge a).2) := by
    intro a ha ha'
    have h := hYR (inl a)
    rw [hRslot] at h
    refine h.trans (Eq.trans ?_
      (congrArg (fun d : Fin T.numCrossings × ZMod 4 => (d.1.castSucc, d.2)) (hPe (inl a))).symm)
    suffices ∀ w : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2), T.edge (inl a) = w →
        Sum.elim id (fun e => g' (RationalJones.closePair true e)) (R w) =
          ((Sum.elim id (fun e => g (RationalJones.closePair true e)) w).1.castSucc,
            (Sum.elim id (fun e => g (RationalJones.closePair true e)) w).2) from this _ rfl
    rintro (b | e) hz
    · exact (congrArg _ (hRslot b.1 b.2)).trans rfl
    · have hag : a = g e :=
        Sum.inl.inj ((T.edge_edge (inl a)).symm.trans ((congrArg T.edge hz).trans (hg e)))
      rcases hends e with rfl | rfl | rfl | rfl
      · exact (congrArg _ (hRend _ (by decide) (by decide))).trans rfl
      · exact (congrArg _ (hRend _ (by decide) (by decide))).trans rfl
      · exact absurd hag ha'
      · exact absurd hag ha
  have hloops : Y.loops = P.loops :=
    (loops_numerator_of_ends g' hg').trans (loops_numerator_of_ends g hg).symm
  have hover : ∀ a : P.Dart, Y.isOver (a.1.castSucc, a.2) = P.isOver a := by
    intro a
    show PD.overOfOdd T'.oddOver (a.1.castSucc, a.2) = PD.overOfOdd T.oddOver a
    exact congrArg (decide (a.2 = 1 ∨ a.2 = 3) == ·) (dif_pos a.1.isLt)
  have hE : Y.ErasesVia [c] P Fin.castSucc fun _ => 0 :=
    PD.erasesVia_of_curl_edges_last (y := g endNE) (Fin.castSucc_injective _)
      (fun x => (Fin.castSucc_lt_last x).ne)
      (fun b hb => ⟨b.castPred hb, Fin.castSucc_castPred b hb⟩) hloops hover hY0 hY2
      (hY1.trans (congrArg (fun d : Fin T.numCrossings × ZMod 4 => (d.1.castSucc, d.2)) hPy.symm))
      fun a h h' => hYold a h fun e => h' (e.trans hPy.symm)
  -- the directions
  let out : Fin T'.numCrossings × ZMod 4 → Bool := fun w =>
    Fin.lastCases (motive := fun _ => Bool)
      (if w.2 = 2 ∨ w.2 = 3 then o.out (g endNW) else !o.out (g endNW))
      (fun b => o.out (b, w.2)) w.1
  have hl : ∀ i, out (c, i) =
      if i = 2 ∨ i = 3 then o.out (g endNW) else !o.out (g endNW) :=
    fun i => Fin.lastCases_last
  have hs : ∀ b i, out (Fin.castSucc b, i) = o.out (b, i) := fun b i => Fin.lastCases_castSucc b
  have hNE : o.out (g endNE) = !o.out (g endNW) := by
    have h := o.out_edge (g endNE)
    exact Bool.not_inj (h.symm.trans ((congrArg o.out hPy).trans (Bool.not_not _).symm))
  have four : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hY3 : Y.edge (c, 3) = (c, 0) :=
    (congrArg Y.edge hY0.symm).trans (Y.edge_edge _)
  have hgold : ∀ a : Fin T.numCrossings × ZMod 4, a = g endNE →
      Y.edge (a.1.castSucc, a.2) = (c, 2) := fun a ha => by
    subst ha
    exact (congrArg Y.edge hY2.symm).trans (Y.edge_edge _)
  have hgold' : ∀ a : Fin T.numCrossings × ZMod 4, a = g endNW →
      Y.edge (a.1.castSucc, a.2) = (c, 1) := fun a ha => by
    subst ha
    exact (congrArg Y.edge hY1.symm).trans (Y.edge_edge _)
  have l0 : out (c, 0) = !o.out (g endNW) := (hl 0).trans (if_neg (by decide))
  have l1 : out (c, 1) = !o.out (g endNW) := (hl 1).trans (if_neg (by decide))
  have l2 : out (c, 2) = o.out (g endNW) := (hl 2).trans (if_pos (by decide))
  have l3 : out (c, 3) = o.out (g endNW) := (hl 3).trans (if_pos (by decide))
  have out_edge : ∀ w : Y.Dart, out (Y.edge w) = !out w := by
    have key : ∀ {u v A : Bool}, u = A → v = !A → u = !v := fun {u v A} h h' => by
      rw [h, h', Bool.not_not]
    have key' : ∀ {u v A : Bool}, u = (!A) → v = A → u = !v := fun {u v A} h h' => by rw [h, h']
    rintro ⟨b, i⟩
    induction b using Fin.lastCases with
    | last =>
      rcases four i with rfl | rfl | rfl | rfl
      · exact key ((congrArg out hY0).trans l3) l0
      · exact key ((congrArg out hY1).trans (hs _ _)) l1
      · exact key' (((congrArg out hY2).trans (hs _ _)).trans hNE) l2
      · exact key' ((congrArg out hY3).trans l0) l3
    | cast b =>
      by_cases h : ((b, i) : Fin T.numCrossings × ZMod 4) = g endNE
      · exact key ((congrArg out (hgold (b, i) h)).trans l2)
          ((hs b i).trans ((congrArg o.out h).trans hNE))
      by_cases h' : ((b, i) : Fin T.numCrossings × ZMod 4) = g endNW
      · exact key' ((congrArg out (hgold' (b, i) h')).trans l1)
          ((hs b i).trans (congrArg o.out h'))
      exact ((congrArg out (hYold (b, i) h h')).trans (hs _ _)).trans
        ((o.out_edge (b, i)).trans (congrArg (fun b => !b) (hs b i).symm))
  have out_opp : ∀ w : Y.Dart, out (Y.opp w) = !out w := by
    rintro ⟨b, i⟩
    induction b using Fin.lastCases with
    | last =>
      show out (c, i + 2) = !out (c, i)
      rcases four i with rfl | rfl | rfl | rfl <;> rw [hl, hl] <;> simp +decide
    | cast b =>
      show out (b.castSucc, i + 2) = !out (b.castSucc, i)
      rw [hs, hs]
      exact o.out_opp (b, i)
  let o' : Y.Orientation := ⟨out, out_edge, out_opp, fun i => o.loopDir (Fin.cast hloops i)⟩
  refine ⟨g', o', hg', fun e => ?_, ?_⟩
  · show out (g' e) = _
    rcases hends e with rfl | rfl | rfl | rfl
    · exact (hs _ _).trans (Bool.false_xor _).symm
    · exact (hs _ _).trans (Bool.false_xor _).symm
    · exact l0.trans (Bool.true_xor _).symm
    · exact (l3.trans ((Bool.not_not _).symm.trans (congrArg (fun b => !b) hNE.symm))).trans
        (Bool.true_xor _).symm
  -- the plane diagram
  obtain ⟨L, hL, D, ⟨comp, par, hm⟩, hD⟩ := hK
  let lab : Fin T'.numCrossings × ZMod 4 → Fin n := fun w =>
    Fin.lastCases (motive := fun _ => Fin n) (comp (g endNE)) (fun b => comp (b, w.2)) w.1
  have ll : ∀ i, lab (c, i) = comp (g endNE) := fun i => Fin.lastCases_last
  have ls : ∀ b i, lab (Fin.castSucc b, i) = comp (b, i) := fun b i => Fin.lastCases_castSucc b
  have hcy : comp (g endNW) = comp (g endNE) :=
    (congrArg comp hPy.symm).trans (hm.comp_edge _)
  have hlab : ∀ w : Y.Dart, lab (Y.edge w) = lab w := by
    rintro ⟨b, i⟩
    induction b using Fin.lastCases with
    | last =>
      rcases four i with rfl | rfl | rfl | rfl
      · exact ((congrArg lab hY0).trans (ll _)).trans (ll _).symm
      · exact ((congrArg lab hY1).trans ((ls _ _).trans hcy)).trans (ll _).symm
      · exact ((congrArg lab hY2).trans (ls _ _)).trans (ll _).symm
      · exact ((congrArg lab hY3).trans (ll _)).trans (ll _).symm
    | cast b =>
      by_cases h : ((b, i) : Fin T.numCrossings × ZMod 4) = g endNE
      · exact ((congrArg lab (hgold (b, i) h)).trans (ll _)).trans
          (((ls b i).trans (congrArg comp h)).symm)
      by_cases h' : ((b, i) : Fin T.numCrossings × ZMod 4) = g endNW
      · exact ((congrArg lab (hgold' (b, i) h')).trans (ll _)).trans
          ((((ls b i).trans (congrArg comp h')).trans hcy).symm)
      exact ((congrArg lab (hYold (b, i) h h')).trans (ls _ _)).trans
        ((hm.comp_edge (b, i)).trans (ls b i).symm)
  have hopp : ∀ w : Y.Dart, lab (Y.opp w) = lab w := by
    rintro ⟨b, i⟩
    induction b using Fin.lastCases with
    | last =>
      show lab (c, i + 2) = lab (c, i)
      rw [ll, ll]
    | cast b =>
      show lab (b.castSucc, i + 2) = lab (b.castSucc, i)
      rw [ls, ls]
      exact hm.comp_opp (b, i)
  obtain ⟨D', comp', par', hD', hm', -⟩ :=
    hm.exists_curl_of_labels (o' := o') hD (d := (c, (3 : ZMod 4))) hY3 (f := Fin.castSucc)
      (r := fun _ => 0) hE (fun z => by rw [add_zero]; exact hs _ _) hlab hopp
      (fun z => by rw [add_zero]; exact ls _ _)
      (fun h => absurd (hY1.symm.trans h) fun e =>
        (Fin.castSucc_lt_last (g endNW).1).ne (congrArg Prod.fst e))
  exact ⟨L, hL, D', ⟨comp', par', hm'⟩, hD'⟩

/-- Two twists of the top ends leave the link and the directions at all four ends. -/
theorem exists_isDiagramOfSphere_vTwist_twice (pos : Bool) {T : TangleB.PD 2 2}
    (g : Fin 2 ⊕ Fin 2 → Fin T.numCrossings × ZMod 4) (hg : ∀ e, T.edge (inr e) = inl (g e))
    {o : (numerator T).Orientation} {n : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : (numerator T).IsDiagramOfSphere o K) :
    ∃ (g' : Fin 2 ⊕ Fin 2 → Fin (vTwist pos (vTwist pos T)).numCrossings × ZMod 4)
      (o' : (numerator (vTwist pos (vTwist pos T))).Orientation),
      (∀ e, (vTwist pos (vTwist pos T)).edge (inr e) = inl (g' e)) ∧
        (∀ e, o'.out (g' e) = o.out (g e)) ∧
          (numerator (vTwist pos (vTwist pos T))).IsDiagramOfSphere o' K := by
  obtain ⟨g₁, o₁, h₁, hout₁, hK₁⟩ := exists_isDiagramOfSphere_vTwist pos g hg hK
  obtain ⟨g₂, o₂, h₂, hout₂, hK₂⟩ := exists_isDiagramOfSphere_vTwist pos g₁ h₁ hK₁
  refine ⟨g₂, o₂, h₂, fun e => ?_, hK₂⟩
  rw [hout₂, hout₁, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- A rational tangle whose value has numerator and denominator different from zero has a crossing
at each of its four ends. -/
theorem exists_ends_rationalTangle {l : List ℤ} (hp : (fraction l).1 ≠ 0)
    (hq : (fraction l).2 ≠ 0) :
    ∃ g : Fin 2 ⊕ Fin 2 → Fin (rationalTangle l).numCrossings × ZMod 4,
      ∀ e, (rationalTangle l).edge (inr e) = inl (g e) := by
  have h : ∀ e, ∃ d, (rationalTangle l).edge (inr e) = inl d := fun e => by
    rcases hz : (rationalTangle l).edge (inr e) with d | y
    · exact ⟨d, rfl⟩
    · rcases (rationalAux_arcs true l).2 e y hz with ⟨-, h⟩ | ⟨-, h⟩
      exacts [absurd h hp, absurd h hq]
  choose g hg using h
  exact ⟨g, hg⟩

/-- A tangle diagram with all its crossings switched. -/
def switchCrossings (T : TangleB.PD 2 2) : TangleB.PD 2 2 :=
  { T with oddOver := fun c => !T.oddOver c }

/-- Switching commutes with a twist of the top ends, the hand of which is reversed. -/
theorem vTwist_switchCrossings (pos : Bool) (T : TangleB.PD 2 2) :
    vTwist (!pos) (switchCrossings T) = switchCrossings (vTwist pos T) := by
  unfold vTwist addCrossing switchCrossings
  congr 1
  funext c
  simp only []
  split_ifs <;> rfl

/-- Switching commutes with a twist of the right ends, the hand of which is reversed. -/
theorem hTwist_switchCrossings (pos : Bool) (T : TangleB.PD 2 2) :
    hTwist (!pos) (switchCrossings T) = switchCrossings (hTwist pos T) := by
  unfold hTwist addCrossing switchCrossings
  congr 1
  funext c
  simp only []
  split_ifs <;> rfl

/-- Negating a continued fraction switches the crossings of its rational tangle. -/
theorem rationalAux_map_neg : ∀ (b : Bool) (l : List ℤ),
    rationalAux b (l.map Neg.neg) = switchCrossings (rationalAux b l)
  | true, [] => by
    show inftyTangle = switchCrossings inftyTangle
    unfold switchCrossings inftyTangle
    congr 1
    exact funext fun c => c.elim0
  | false, [] => by
    show zeroTangle = switchCrossings zeroTangle
    unfold switchCrossings zeroTangle
    congr 1
    exact funext fun c => c.elim0
  | true, a :: l => by
    show (hTwist (decide (0 < -a)))^[(-a).natAbs] (rationalAux false (l.map Neg.neg)) =
      switchCrossings ((hTwist (decide (0 < a)))^[a.natAbs] (rationalAux false l))
    rw [rationalAux_map_neg false l, Int.natAbs_neg]
    rcases eq_or_ne a 0 with rfl | ha
    · rfl
    rw [show decide (0 < -a) = !decide (0 < a) by
      by_cases h : 0 < a <;> simp [h] <;> omega]
    exact (Function.Semiconj.iterate_right
      (f := switchCrossings) (fun T => (hTwist_switchCrossings _ T).symm) _ _).symm
  | false, a :: l => by
    show (vTwist (decide (0 < -a)))^[(-a).natAbs] (rationalAux true (l.map Neg.neg)) =
      switchCrossings ((vTwist (decide (0 < a)))^[a.natAbs] (rationalAux true l))
    rw [rationalAux_map_neg true l, Int.natAbs_neg]
    rcases eq_or_ne a 0 with rfl | ha
    · rfl
    rw [show decide (0 < -a) = !decide (0 < a) by
      by_cases h : 0 < a <;> simp [h] <;> omega]
    exact (Function.Semiconj.iterate_right
      (f := switchCrossings) (fun T => (vTwist_switchCrossings _ T).symm) _ _).symm

/-- Switching all crossings mirrors the numerator closure. -/
theorem numerator_switchCrossings (T : TangleB.PD 2 2) :
    numerator (switchCrossings T) = (numerator T).mirror := by
  have h : (numerator (switchCrossings T)).isOver = fun d => !(numerator T).isOver d := by
    funext d
    show PD.overOfOdd (fun c => !T.oddOver c) d = !PD.overOfOdd T.oddOver d
    simp only [PD.overOfOdd]
    cases T.oddOver d.1 <;> simp
  unfold PD.mirror numerator closeUp switchCrossings
  congr 1

/-- Negating a continued fraction negates its value. -/
theorem fraction_map_neg : ∀ l : List ℤ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    fraction (l.map Neg.neg) = (ε * (fraction l).1, -(ε * (fraction l).2))
  | [] => ⟨1, Or.inl rfl, rfl⟩
  | a :: l => by
    obtain ⟨ε, hε, h⟩ := fraction_map_neg l
    refine ⟨-ε, hε.symm.imp (fun h => by rw [h, neg_neg]) (fun h => by rw [h]), ?_⟩
    simp only [List.map_cons, fraction, h]
    ext <;> ring

end Diagram
