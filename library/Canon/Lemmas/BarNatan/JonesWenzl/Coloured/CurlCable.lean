/-
The cut cable of a code with a curl.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlCode
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlSigns
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CutCableArcs
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.RefineHole
import Canon.Khovanov.ColouredHomology

/-!
# The cut cable of a code with a curl

With a negative curl on the component of the box `j` and the cut moved behind it, the cut cable
has a grid of `n j * n j` more crossings, and otherwise the holes, boxes and arcs of the cut
cable: it is the cut cable with a diagram of one box and this grid put into the box `j`.

## Main definitions and results

* `Diagram.PD.curlColour`: the numbers of the components of the code with the curl.
* `Diagram.PD.curlHole`: the holes of the cut cable with the curl.
* `Diagram.PD.cutCable_curlAt_pair_outer`,
  `Diagram.PD.cutCable_curlAt_pair_inner`: its arcs.
* `Diagram.PD.oddOver_curlHole_old`, `Diagram.PD.oddOver_curlHole_new`: the strands on top.
-/

open BarNatan BarNatan.ArcDiagram

namespace Diagram

namespace PD

variable {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i) (t : P.Dart ⊕ Fin P.loops)

/-- The components of the code with a curl, numbered as those of the code. -/
noncomputable def curlColour : (P.curlAt t).Component ≃ Fin k := (curlComponentEquiv t).trans e

variable {j : Fin k}

/-- The darts of the curl have the strands of the component of the box `j`. -/
theorem strandMult_curlAt_last' (hj : e (curlTarget t) = j) (i : ZMod 4) :
    (P.curlAt t).strandMult (colourMult (curlColour e t) n) (Fin.last P.numCrossings, i) = n j :=
  hj ▸ strandMult_curlAt_last t e n i

/-- The darts of the code keep their numbers of strands. -/
theorem strandMult_curlAt_liftDart' (d : P.Dart) :
    (P.curlAt t).strandMult (colourMult (curlColour e t) n) (liftDart d) =
      P.strandMult (colourMult e n) d :=
  strandMult_curlAt_liftDart t e n d

/-- A triple of the cable, in the cable of the code with the curl. -/
def liftTriple (x : P.Crossing × ℕ × ℕ) : (P.curlAt t).Crossing × ℕ × ℕ :=
  (x.1.castSucc, x.2)

/-- It names a crossing there. -/
theorem cableValid_liftTriple {x : P.Crossing × ℕ × ℕ} (h : P.CableValid (colourMult e n) x) :
    (P.curlAt t).CableValid (colourMult (curlColour e t) n) (liftTriple t x) :=
  ⟨h.1.trans_eq (strandMult_curlAt_liftDart' e n t (x.1, 1)).symm,
    h.2.trans_eq (strandMult_curlAt_liftDart' e n t (x.1, 0)).symm⟩

/-- The triples of the grid of the curl name crossings. -/
theorem cableValid_gridTriple (hj : e (curlTarget t) = j) (a b : Fin (n j)) :
    (P.curlAt t).CableValid (colourMult (curlColour e t) n)
      (Fin.last P.numCrossings, (a : ℕ), (b : ℕ)) :=
  ⟨a.isLt.trans_eq (hj ▸ (strandMult_curlAt_last t e n 1).symm),
    b.isLt.trans_eq (hj ▸ (strandMult_curlAt_last t e n 0).symm)⟩

/-- A crossing of the cable or of the grid, as one of the cable with the curl. -/
noncomputable def curlCableCrossing (hj : e (curlTarget t) = j) :
    (P.cable (colourMult e n)).Crossing ⊕ Fin (n j * n j) →
      ((P.curlAt t).cable (colourMult (curlColour e t) n)).Crossing
  | Sum.inl c => ((P.curlAt t).cableDart _ (liftTriple t (P.cableTriple (colourMult e n) c), 0)
      (cableValid_liftTriple e n t (P.cableTriple_valid _ c))).1
  | Sum.inr m => ((P.curlAt t).cableDart _
      ((Fin.last P.numCrossings, ((finProdFinEquiv.symm m).1 : ℕ),
        ((finProdFinEquiv.symm m).2 : ℕ)), 0) (cableValid_gridTriple e n t hj _ _)).1

/-- The crossings of the cable and of the grid are all those of the cable with the curl. -/
theorem bijective_curlCableCrossing (hj : e (curlTarget t) = j) :
    Function.Bijective (curlCableCrossing e n t hj) := by
  refine ⟨?_, fun x => ?_⟩
  · rintro (c | m) (c' | m') h <;>
      have h := congrArg ((P.curlAt t).cableTriple (colourMult (curlColour e t) n)) h <;>
      simp only [curlCableCrossing, cableTriple_cableDart, liftTriple, Prod.mk.injEq] at h
    · exact congrArg Sum.inl (P.cableTriple_injective _
        (Prod.ext (Fin.castSucc_injective _ h.1) h.2))
    · exact absurd h.1 (Fin.castSucc_ne_last _)
    · exact absurd h.1.symm (Fin.castSucc_ne_last _)
    · exact congrArg Sum.inr (finProdFinEquiv.symm.injective
        (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2)))
  · have hv := (P.curlAt t).cableTriple_valid (colourMult (curlColour e t) n) x
    suffices h : ∃ z, (P.curlAt t).cableTriple (colourMult (curlColour e t) n)
        (curlCableCrossing e n t hj z) =
          (P.curlAt t).cableTriple (colourMult (curlColour e t) n) x from
      h.imp fun z hz => (P.curlAt t).cableTriple_injective _ hz
    generalize (P.curlAt t).cableTriple (colourMult (curlColour e t) n) x = y at hv ⊢
    obtain ⟨c, a, b⟩ := y
    induction c using Fin.lastCases with
    | last =>
      have ha : a < n j := hv.1.trans_eq (hj ▸ strandMult_curlAt_last t e n 1)
      have hb : b < n j := hv.2.trans_eq (hj ▸ strandMult_curlAt_last t e n 0)
      refine ⟨Sum.inr (finProdFinEquiv (⟨a, ha⟩, ⟨b, hb⟩)), ?_⟩
      simp only [curlCableCrossing, cableTriple_cableDart, Equiv.symm_apply_apply]
    | cast c =>
      have hc : P.CableValid (colourMult e n) (c, a, b) :=
        ⟨hv.1.trans_eq (strandMult_curlAt_liftDart' e n t (c, 1)),
          hv.2.trans_eq (strandMult_curlAt_liftDart' e n t (c, 0))⟩
      refine ⟨Sum.inl (P.cableDart _ ((c, a, b), 0) hc).1, ?_⟩
      simp only [curlCableCrossing, cableTriple_cableDart, liftTriple]

/-- **The holes of the cut cable with the curl**: those of the cut cable and the grid. -/
noncomputable def curlHole (hj : e (curlTarget t) = j) :
    ((Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin k) ⊕ Fin (n j * n j)) ≃
      (Fin ((P.curlAt t).cable (colourMult (curlColour e t) n)).numCrossings ⊕ₗ Fin k) :=
  (Equiv.sumCongr ofLex (Equiv.refl _)).trans <| (Equiv.sumAssoc _ _ _).trans <|
    ((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans <| (Equiv.sumAssoc _ _ _).symm.trans <|
    ((Equiv.ofBijective _ (bijective_curlCableCrossing e n t hj)).sumCongr (Equiv.refl _)).trans
      toLex

/-- The holes keep their sizes. -/
theorem cutSizes_curlHole (hj : e (curlTarget t) = j) :
    ∀ x, cutSizes (fun _ => 4) n (curlHole e n t hj x) =
      refinedSizes (cutSizes (fun _ => 4) n) x
  | Sum.inl (Sum.inl _) => rfl
  | Sum.inl (Sum.inr _) => rfl
  | Sum.inr _ => rfl

/-- Where the points of the box lead: a bottom point into the first row of the grid, a top point
to the same point of the box above the grid. -/
def curlPin (N : ℕ) (q : Fin (N + N)) :
    Σ x : Fin (N * N + 1), Fin (slotSizes (N + N) x) :=
  Fin.addCases
    (fun b => ⟨(finProdFinEquiv ((⟨0, (Fin.pos b)⟩ : Fin N), b)).succ, (0 : Fin 4)⟩)
    (fun p => ⟨0, Fin.natAdd N p⟩) q

variable {n}

/-- The old crossings of the cable keep their strands on top. -/
theorem oddOver_curlHole_old (hj : e (curlTarget t) = j)
    (c : (P.cable (colourMult e n)).Crossing) :
    ((P.curlAt t).cable (colourMult (curlColour e t) n)).oddOver
        (curlCableCrossing e n t hj (Sum.inl c)) =
      (P.cable (colourMult e n)).oddOver c := by
  show (P.curlAt t).isOver (((P.curlAt t).cableTriple _ _).1, 1) =
    P.isOver ((P.cableTriple (colourMult e n) c).1, 1)
  rw [curlCableCrossing, cableTriple_cableDart]
  exact curlAt_isOver_liftDart t ((P.cableTriple (colourMult e n) c).1, 1)

/-- In the grid the strands through the odd darts are on top. -/
theorem oddOver_curlHole_new (hj : e (curlTarget t) = j) (m : Fin (n j * n j)) :
    ((P.curlAt t).cable (colourMult (curlColour e t) n)).oddOver
        (curlCableCrossing e n t hj (Sum.inr m)) = true := by
  show (P.curlAt t).isOver (((P.curlAt t).cableTriple _ _).1, 1) = true
  rw [curlCableCrossing, cableTriple_cableDart]
  exact (curlAt_isOver_last t 1).trans (by decide)


/-- The sides of the grids of the code keep their darts. -/
theorem cableEntry_curlAt_liftDart (d : P.Dart) (p : ℕ) :
    (P.curlAt t).cableEntry (colourMult (curlColour e t) n) (liftDart d) p =
      (liftTriple t (P.cableEntry (colourMult e n) d p).1,
        (P.cableEntry (colourMult e n) d p).2) := by
  obtain ⟨c, i⟩ := d
  have h0 := strandMult_curlAt_liftDart' e n t (c, 0)
  have h1 := strandMult_curlAt_liftDart' e n t (c, 1)
  simp only [liftDart] at h0 h1
  simp only [cableEntry, liftDart, h0, h1]
  split_ifs <;> rfl

/-- Triples are determined by their places in the cable with the curl. -/
theorem liftTriple_prod_injective {x y : (P.Crossing × ℕ × ℕ) × ZMod 4}
    (h : (liftTriple t x.1, x.2) = (liftTriple t y.1, y.2)) : x = y := by
  obtain ⟨⟨c, u⟩, i⟩ := x
  obtain ⟨⟨c', u'⟩, i'⟩ := y
  simp only [liftTriple, Prod.mk.injEq] at h
  obtain ⟨⟨hc, rfl⟩, rfl⟩ := h
  rw [Fin.castSucc_injective _ hc]

/-- An arc away from the curl is an arc of the code with the curl. -/
theorem edge_curlAt_liftDart {d : P.Dart}
    (h : ∀ a, t = Sum.inl a → d ≠ a ∧ d ≠ P.edge a) :
    (P.curlAt t).edge (liftDart d) = liftDart (P.edge d) := by
  cases t with
  | inl a => exact curlEdge_some_of_ne P.edge_edge a (h a rfl).1 (h a rfl).2
  | inr l => exact curlEdge_none_liftDart d

include hn in
/-- The arcs of the cable away from the curl are arcs of the cable with the curl. -/
theorem cableEdge_curlAt_liftTriple {x : (P.Crossing × ℕ × ℕ) × ZMod 4}
    (hx : P.CableValid (colourMult e n) x.1)
    (h : ∀ d p, p < P.strandMult (colourMult e n) d → x = P.cableEntry (colourMult e n) d p →
      ∀ a, t = Sum.inl a → d ≠ a ∧ d ≠ P.edge a) :
    (P.curlAt t).cableEdge (colourMult (curlColour e t) n) (liftTriple t x.1, x.2) =
      (liftTriple t (P.cableEdge (colourMult e n) x).1,
        (P.cableEdge (colourMult e n) x).2) := by
  by_cases hent : ∃ d p, p < P.strandMult (colourMult e n) d ∧
      x = P.cableEntry (colourMult e n) d p
  · obtain ⟨d, p, hp, rfl⟩ := hent
    rw [← cableEntry_curlAt_liftDart, cableEdge_cableEntry _ _ _ _ (inCable_colourMult _ n hn _)
        ((strandMult_curlAt_liftDart' e n t d).symm ▸ hp), cableExit_colourMult (hn := hn),
      edge_curlAt_liftDart t (h d p hp rfl), strandMult_curlAt_liftDart',
      cableEdge_cableEntry _ _ _ _ (inCable_colourMult _ n hn _) hp,
      cableExit_colourMult (hn := hn), cableEntry_curlAt_liftDart]
  · obtain ⟨⟨c, a, b⟩, i⟩ := x
    obtain ⟨ha, hb⟩ := hx
    dsimp only at ha hb
    have h0 : (P.curlAt t).strandMult (colourMult (curlColour e t) n) (c.castSucc, 0) =
        P.strandMult (colourMult e n) (c, 0) := strandMult_curlAt_liftDart' e n t (c, 0)
    have h1 : (P.curlAt t).strandMult (colourMult (curlColour e t) n) (c.castSucc, 1) =
        P.strandMult (colourMult e n) (c, 1) := strandMult_curlAt_liftDart' e n t (c, 1)
    have e2 := P.strandMult_two (colourMult e n) c
    have e3 := P.strandMult_three (colourMult e n) c
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    have h21 : (2 : ZMod 4) ≠ 1 := by decide
    have h30 : (3 : ZMod 4) ≠ 0 := by decide
    have h31 : (3 : ZMod 4) ≠ 1 := by decide
    have h32 : (3 : ZMod 4) ≠ 2 := by decide
    have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases hi i with rfl | rfl | rfl | rfl <;>
      simp only [cableEdge, liftTriple, h0, h1, h10, h20, h21, h30, h31, h32, if_true, if_false]
    · have : 0 < a := Nat.pos_of_ne_zero fun ha0 => hent ⟨(c, 0), b, hb, by
        simp [cableEntry, ha0]⟩
      simp [this]
    · have : b + 1 < P.strandMult (colourMult e n) (c, 0) := by
        by_contra hb0
        exact hent ⟨(c, 1), a, ha, by
          simp only [cableEntry, h10, if_false, if_true]
          exact Prod.ext (Prod.ext rfl (Prod.ext rfl (by simp; omega))) rfl⟩
      simp [this]
    · have : a + 1 < P.strandMult (colourMult e n) (c, 1) := by
        by_contra ha0
        exact hent ⟨(c, 2), P.strandMult (colourMult e n) (c, 0) - 1 - b, by omega, by
          simp only [cableEntry, h20, h21, if_false, if_true]
          exact Prod.ext (Prod.ext rfl (Prod.ext (by simp; omega) (by simp; omega))) rfl⟩
      simp [this]
    · have : 0 < b := Nat.pos_of_ne_zero fun hb0 => hent ⟨(c, 3),
        P.strandMult (colourMult e n) (c, 1) - 1 - a, by omega, by
          simp only [cableEntry, h30, h31, h32, if_false]
          exact Prod.ext (Prod.ext rfl (Prod.ext (by simp; omega) hb0)) rfl⟩
      simp [this]

/-- The points of the side `3` of the grid of the curl. -/
theorem cableEntry_curlExit (hj : e (curlTarget t) = j) (p : ℕ) :
    (P.curlAt t).cableEntry (colourMult (curlColour e t) n) (curlExit t) p =
      ((Fin.last P.numCrossings, n j - 1 - p, 0), 3) := by
  simp [cableEntry, curlExit, strandMult_curlAt_last' e n t hj,
    show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
    show (3 : ZMod 4) ≠ 2 by decide]

/-- The marked point of the cut cable with the curl at a dart of the grid. -/
noncomputable def gridEnd (hj : e (curlTarget t) = j) (a b : Fin (n j)) (i : ZMod 4) :
    ArcEnd (Fin ((P.curlAt t).cable (colourMult (curlColour e t) n)).numCrossings ⊕ₗ Fin k)
      (cutSizes (fun _ => 4) n) 0 :=
  cableEnd (curlColour e t) n ((Fin.last P.numCrossings, (a : ℕ), (b : ℕ)), i)
    (cableValid_gridTriple e n t hj a b)

/-- A dart of the cable stays. -/
theorem refineEnd_pinEnd_cableEnd (hj : e (curlTarget t) = j)
    {x : (P.Crossing × ℕ × ℕ) × ZMod 4} (hx : P.CableValid (colourMult e n) x.1) :
    refineEnd (curlHole e n t hj) (cutSizes_curlHole e n t hj)
        (pinEnd (i₀ := toLex (Sum.inr j)) (curlPin (n j)) (cableEnd e n x hx)) =
      cableEnd (curlColour e t) n (liftTriple t x.1, x.2) (cableValid_liftTriple e n t hx) := by
  have h : curlCableCrossing e n t hj (Sum.inl (P.cableDart (colourMult e n) x hx).1) =
      ((P.curlAt t).cableDart _ (liftTriple t x.1, x.2) (cableValid_liftTriple e n t hx)).1 :=
    cableTriple_injective _ _ <| by
      rw [curlCableCrossing, cableTriple_cableDart, cableTriple_cableDart, cableTriple_cableDart]
  exact (congrArg (fun c => (Sum.inr ⟨toLex (Sum.inl c), (x.2 : Fin 4)⟩ :
    ArcEnd (Fin ((P.curlAt t).cable (colourMult (curlColour e t) n)).numCrossings ⊕ₗ Fin k)
      (cutSizes (fun _ => 4) n) 0)) h :)

/-- Another box stays. -/
theorem refineEnd_pinEnd_cutBox (hj : e (curlTarget t) = j) {l : Fin k} (hl : l ≠ j)
    (q : Fin (n l + n l)) :
    refineEnd (curlHole e n t hj) (cutSizes_curlHole e n t hj)
        (pinEnd (i₀ := toLex (Sum.inr j)) (curlPin (n j)) (cutBox n (fun _ => 4) 0 l q)) =
      cutBox n (fun _ => 4) 0 l q := by
  exact congrArg (refineEnd _ _) (dif_neg fun h => hl (Sum.inr_injective (toLex.injective h)))

/-- A bottom point of the box leads into the first row of the grid. -/
theorem refineEnd_pinEnd_bottom (hj : e (curlTarget t) = j) (b : Fin (n j)) :
    refineEnd (curlHole e n t hj) (cutSizes_curlHole e n t hj)
        (pinEnd (i₀ := toLex (Sum.inr j)) (curlPin (n j))
          (cutBox n (fun _ => 4) 0 j (Fin.castAdd (n j) b))) =
      gridEnd e t hj ⟨0, Fin.pos b⟩ b 0 := by
  refine (congrArg (refineEnd _ _) ((dif_pos rfl).trans
    (congrArg slotEnd (Fin.addCases_left b)))).trans ?_
  refine congrArg Sum.inr (congrArg (fun c => (⟨toLex (Sum.inl c), (0 : Fin 4)⟩ :
    Σ i : Fin ((P.curlAt t).cable (colourMult (curlColour e t) n)).numCrossings ⊕ₗ Fin k,
      Fin (cutSizes (fun _ => 4) n i))) ?_)
  refine cableTriple_injective _ _ ?_
  simp [curlCableCrossing, cableTriple_cableDart, Nat.mod_eq_of_lt b.isLt]

/-- A top point of the box leads to the box above the grid. -/
theorem refineEnd_pinEnd_top (hj : e (curlTarget t) = j) (p : Fin (n j)) :
    refineEnd (curlHole e n t hj) (cutSizes_curlHole e n t hj)
        (pinEnd (i₀ := toLex (Sum.inr j)) (curlPin (n j))
          (cutBox n (fun _ => 4) 0 j (Fin.natAdd (n j) p))) =
      cutBox n (fun _ => 4) 0 j (Fin.natAdd (n j) p) := by
  exact (congrArg (refineEnd _ _) ((dif_pos rfl).trans
    (congrArg slotEnd (Fin.addCases_right p)))).trans rfl

/-- The box above the grid is the box. -/
theorem refineEnd_slotEnd_zero (hj : e (curlTarget t) = j) (q : Fin (n j + n j)) :
    refineEnd (curlHole e n t hj) (cutSizes_curlHole e n t hj)
        (slotEnd (k := 0) (ks := cutSizes (fun _ => 4) n) (i₀ := toLex (Sum.inr j))
          (⟨0, q⟩ : Σ x : Fin (n j * n j + 1), Fin (slotSizes (n j + n j) x))) =
      cutBox n (fun _ => 4) 0 j q :=
  rfl

/-- The crossings of the grid are those of the grid. -/
theorem refineEnd_slotEnd_succ (hj : e (curlTarget t) = j) (a b : Fin (n j)) (i : Fin 4) :
    refineEnd (curlHole e n t hj) (cutSizes_curlHole e n t hj)
        (slotEnd (k := 0) (ks := cutSizes (fun _ => 4) n) (i₀ := toLex (Sum.inr j))
          (⟨(finProdFinEquiv (a, b)).succ, i⟩ :
            Σ x : Fin (n j * n j + 1), Fin (slotSizes (n j + n j) x))) =
      gridEnd e t hj a b i := by
  have h : curlCableCrossing e n t hj (Sum.inr (finProdFinEquiv (a, b))) =
      ((P.curlAt t).cableDart _ ((Fin.last P.numCrossings, (a : ℕ), (b : ℕ)), (i : ZMod 4))
        (cableValid_gridTriple e n t hj a b)).1 :=
    cableTriple_injective _ _ <| by
      rw [curlCableCrossing, cableTriple_cableDart, cableTriple_cableDart,
        Equiv.symm_apply_apply]
  exact (congrArg (fun c => (Sum.inr ⟨toLex (Sum.inl c), i⟩ :
    ArcEnd (Fin ((P.curlAt t).cable (colourMult (curlColour e t) n)).numCrossings ⊕ₗ Fin k)
      (cutSizes (fun _ => 4) n) 0)) h :)

variable (cut : P.CutPoints o) (ht : ∀ a, t = Sum.inl a → o.out a = true)

/-- The cut points of the code with the curl: behind the curl, or those of the code. -/
theorem curlCutPoints_dart (q : Quotient (P.curlAt t).componentSetoid) :
    (curlCutPoints t cut ht).dart q = curlExit t ∨ ∃ p, Sum.inl p ≠ curlTarget t ∧
      (curlCutPoints t cut ht).dart q = liftDart (cut.dart p) := by
  simp only [curlCutPoints]
  split_ifs with h
  · exact Or.inl rfl
  · cases hc : curlComponent t (Sum.inl q) with
    | inl p => exact Or.inr ⟨p, fun hp => h (hc.trans hp), rfl⟩
    | inr i => exact Or.inl rfl

/-- The box `j` cuts behind the curl. -/
theorem exists_component_curlExit (hj : e (curlTarget t) = j) :
    ∃ q, (curlColour e t).symm j = Sum.inl q ∧ (curlCutPoints t cut ht).dart q = curlExit t := by
  refine ⟨Quotient.mk (P.curlAt t).componentSetoid (curlExit t),
    (Equiv.symm_apply_eq _).2 ?_, if_pos ?_⟩
  · exact ((congrArg e (curlComponentEquiv_curlExit t)).trans hj).symm
  · exact curlComponentEquiv_curlExit t

/-- The other boxes keep their cuts. -/
theorem exists_component_liftDart (hj : e (curlTarget t) = j) {l : Fin k} (hl : l ≠ j)
    {q : Quotient P.componentSetoid} (hq : e.symm l = Sum.inl q) :
    ∃ q', (curlColour e t).symm l = Sum.inl q' ∧
      (curlCutPoints t cut ht).dart q' = liftDart (cut.dart q) := by
  have hc : curlComponent t ((P.curlAt t).componentOf (liftDart (cut.dart q))) =
      (Sum.inl q : P.Component) := by
    rw [curlComponent_componentOf, curlDartComponent_liftDart, componentOf, cut.mk_dart]
  have hne : (Sum.inl q : P.Component) ≠ curlTarget t := fun h => hl (by
    rw [← e.apply_symm_apply l, hq, h, hj])
  refine ⟨Quotient.mk (P.curlAt t).componentSetoid (liftDart (cut.dart q)),
    (Equiv.symm_apply_eq _).2 ?_, ?_⟩
  · exact ((congrArg e hc).trans ((Equiv.symm_apply_eq e).1 hq).symm).symm
  · refine (if_neg fun h => hne (hc.symm.trans h)).trans ?_
    have hc' : curlComponent t (Sum.inl (Quotient.mk (P.curlAt t).componentSetoid
        (liftDart (cut.dart q)))) = Sum.inl q := hc
    rw [hc']
    rfl

include cut ht in
/-- A component without crossings away from the curl stays one. -/
theorem exists_loop_curlAt (hj : e (curlTarget t) = j) {l : Fin k} (hl : l ≠ j)
    {i : Fin P.loops} (hi : e.symm l = Sum.inr i) :
    ∃ i', (curlColour e t).symm l = Sum.inr i' := by
  cases h : ((curlColour e t).symm l : (P.curlAt t).Component) with
  | inr i' => exact ⟨i', rfl⟩
  | inl q =>
    exfalso
    have h' : curlDartComponent t ((curlCutPoints t cut ht).dart q) = (Sum.inr i : P.Component) :=
        by
      rw [← curlComponent_componentOf, componentOf, CutPoints.mk_dart,
        show (Sum.inl q : (P.curlAt t).Component) = (curlColour e t).symm l from h.symm, ← hi]
      simp only [curlColour, Equiv.symm_trans_apply]
      exact (curlComponentEquiv t).apply_symm_apply _
    rcases curlCutPoints_dart t cut ht q with hd | ⟨p, -, hd⟩ <;> rw [hd] at h'
    · refine hl ?_
      rw [← e.apply_symm_apply l, hi, ← h', ← hj]
      exact congrArg e (curlDartComponent_last t 3)
    · rw [curlDartComponent_liftDart] at h'
      exact Sum.inl_ne_inr h'

include hn in
/-- An arc of the grid off the box is an arc of the cable. -/
theorem cutCable_curlAt_pair_gridEnd (hj : e (curlTarget t) = j) (a b : Fin (n j))
    {i : ZMod 4}
    (h : ∀ p, p < n j →
      ((Fin.last P.numCrossings, (a : ℕ), (b : ℕ)), i) ≠
          (P.curlAt t).cableEntry (colourMult (curlColour e t) n) (curlExit t) p ∧
        (P.curlAt t).cableEdge (colourMult (curlColour e t) n)
            ((Fin.last P.numCrossings, (a : ℕ), (b : ℕ)), i) ≠
          (P.curlAt t).cableEntry (colourMult (curlColour e t) n) (curlExit t) p)
    (h' : ((P.curlAt t).cableEdge (colourMult (curlColour e t) n)
      ((Fin.last P.numCrossings, (a : ℕ), (b : ℕ)), i)).1.1 = Fin.last P.numCrossings) :
    (cutCable (curlColour e t) n hn (curlCutPoints t cut ht)).pair (gridEnd e t hj a b i) =
      cableEnd (curlColour e t) n ((P.curlAt t).cableEdge (colourMult (curlColour e t) n)
        ((Fin.last P.numCrossings, (a : ℕ), (b : ℕ)), i))
        ((P.curlAt t).cableEdge_valid _ _ (cableValid_gridTriple e n t hj a b)) := by
  refine cutCable_pair_cableEnd _ fun q p hp => ?_
  rcases curlCutPoints_dart t cut ht q with hd | ⟨q', -, hd⟩
  · rw [hd]
    rw [hd, curlExit, strandMult_curlAt_last' e n t hj] at hp
    exact h p hp
  · rw [hd, cableEntry_curlAt_liftDart]
    refine ⟨fun he => ?_, fun he => ?_⟩
    · exact (Fin.castSucc_ne_last _) (congrArg (fun x => x.1.1) he).symm
    · rw [he] at h'
      exact Fin.castSucc_ne_last _ h'

/-- **The arcs of the cut cable** lead on in the cut cable with the curl. -/
theorem cutCable_curlAt_pair_outer (hj : e (curlTarget t) = j)
    (hcut : ∀ a, t = Sum.inl a → ∃ q, cut.dart q = a)
    (x : ArcEnd (Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin k)
      (cutSizes (fun _ => 4) n) 0) :
    (cutCable (curlColour e t) n hn (curlCutPoints t cut ht)).pair
        (refineEnd (curlHole e n t hj) (cutSizes_curlHole e n t hj)
          (pinEnd (i₀ := toLex (Sum.inr j)) (curlPin (n j)) x)) =
      refineEnd (curlHole e n t hj) (cutSizes_curlHole e n t hj)
        (pinEnd (i₀ := toLex (Sum.inr j)) (curlPin (n j))
          ((cutCable e n hn cut).pair x)) := by
  let Φ := fun x => refineEnd (curlHole e n t hj) (cutSizes_curlHole e n t hj)
    (pinEnd (k := 0) (i₀ := toLex (Sum.inr j)) (curlPin (n j)) x)
  let T := cutCable (curlColour e t) n hn (curlCutPoints t cut ht)
  let D := cutCable e n hn cut
  change T.pair (Φ x) = Φ (D.pair x)
  have hback : ∀ {y}, T.pair (Φ y) = Φ (D.pair y) → T.pair (Φ (D.pair y)) = Φ (D.pair (D.pair y)) :=
    fun {y} h => by rw [D.pair_pair, ← h, T.pair_pair]
  have hbox : ∀ l q, T.pair (Φ (cutBox n (fun _ => 4) 0 l q)) =
      Φ (D.pair (cutBox n (fun _ => 4) 0 l q)) := by
    intro l q
    rcases hl : (e.symm l : Quotient P.componentSetoid ⊕ Fin P.loops) with c | i
    · by_cases hlj : l = j
      · subst hlj
        obtain ⟨q', hq', hd'⟩ := exists_component_curlExit e t cut ht hj
        obtain ⟨a, ha⟩ : ∃ a, t = Sum.inl a := by
          cases t with
          | inl a => exact ⟨a, rfl⟩
          | inr i => exact absurd ((congrArg e.symm hj).symm.trans
              (e.symm_apply_apply _)) (by rw [hl]; exact Sum.inl_ne_inr)
        obtain ⟨c', hc'⟩ := hcut a ha
        have hca : cut.dart c = a := by
          have h1 : (Sum.inl c : P.Component) = curlTarget t :=
            hl.symm.trans ((congrArg e.symm hj).symm.trans (e.symm_apply_apply _))
          rw [ha, curlTarget, Sum.elim_inl, ← hc', componentOf, cut.mk_dart] at h1
          rw [Sum.inl_injective h1, hc']
        have hm : P.strandMult (colourMult e n) a = n l := hca ▸ strandMult_cutDart e n cut hl
        rcases boxBottom_or_boxTop q with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · refine (congrArg T.pair (refineEnd_pinEnd_bottom e t hj p.rev)).trans
            (Eq.trans ?_ (congrArg Φ (cutCable_pair_boxBottom hl p)).symm)
          refine Eq.trans ?_ (refineEnd_pinEnd_cableEnd e t hj _).symm
          have hedge : (P.curlAt t).cableEdge (colourMult (curlColour e t) n)
              ((Fin.last P.numCrossings, 0, (p.rev : ℕ)), 0) =
                (liftTriple t (P.cableEntry (colourMult e n) a p).1,
                  (P.cableEntry (colourMult e n) a p).2) := by
            rw [← cableEntry_curlAt_liftDart]
            simp only [cableEdge, if_true, lt_irrefl, if_false, cableExit_colourMult (hn := hn),
              strandMult_curlAt_last' e n t hj]
            subst ha
            erw [curlEdge_some_last_zero a]
            congr 1
            simp
            omega
          have h0 : (P.curlAt t).cableEdge (colourMult (curlColour e t) n)
              ((Fin.last P.numCrossings, 0, (p.rev : ℕ)), 0) =
              (liftTriple t (P.cableEntry (colourMult e n) (cut.dart c) p).1,
                (P.cableEntry (colourMult e n) (cut.dart c) p).2) := by rw [hca, hedge]
          refine (cutCable_pair_cableEnd _ fun q₂ p₂ hp₂ => ?_).trans (cableEnd_congr h0)
          simp only [h0]
          rcases curlCutPoints_dart t cut ht q₂ with hd | ⟨q₃, hne, hd⟩
          · rw [hd, cableEntry_curlExit e t hj]
            exact ⟨fun he => (by decide : (0 : ZMod 4) ≠ 3) (congrArg Prod.snd he),
              fun he => Fin.castSucc_ne_last _ (congrArg (fun x => x.1.1) he)⟩
          · rw [hd, cableEntry_curlAt_liftDart]
            refine ⟨fun he => (Fin.castSucc_ne_last _) (congrArg (fun x => x.1.1) he).symm,
              fun he => ?_⟩
            have he' := liftTriple_prod_injective t he
            rw [hd, strandMult_curlAt_liftDart'] at hp₂
            obtain ⟨hdd, -⟩ := cableEntry_inj (by rw [hca, hm]; exact p.isLt) hp₂ he'
            refine hne ?_
            rw [← cut.mk_dart q₃, ← hdd, hca, ha]
            rfl
        · refine (congrArg T.pair (refineEnd_pinEnd_top e t hj p)).trans
            (Eq.trans ?_ (congrArg Φ (cutCable_pair_boxTop hl p)).symm)
          refine Eq.trans ?_ (refineEnd_pinEnd_cableEnd e t hj _).symm
          refine (cutCable_pair_boxTop hq' p).trans (cableEnd_congr ?_)
          rw [hd', cableEdge_cableEntry _ _ _ _ (inCable_colourMult _ n hn _)
              (by rw [curlExit, strandMult_curlAt_last' e n t hj]; exact p.isLt),
            cableExit_colourMult (hn := hn), hca,
            cableEdge_cableEntry _ _ _ _ (inCable_colourMult _ n hn _) (by rw [hm]; exact p.isLt),
            cableExit_colourMult (hn := hn), curlExit, strandMult_curlAt_last' e n t hj, hm,
            ← cableEntry_curlAt_liftDart]
          subst ha
          rw [show (P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 3) = _ from
            curlEdge_some_last_three P.edge_ne a]
      · obtain ⟨q', hq', hd'⟩ := exists_component_liftDart e t cut ht hj hlj hl
        rw [show Φ (cutBox n (fun _ => 4) 0 l q) = _ from refineEnd_pinEnd_cutBox e t hj hlj q]
        rcases boxBottom_or_boxTop q with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · refine Eq.trans ?_ (congrArg Φ (cutCable_pair_boxBottom hl p)).symm
          refine Eq.trans ?_ (refineEnd_pinEnd_cableEnd e t hj _).symm
          exact (cutCable_pair_boxBottom hq' p).trans
            (cableEnd_congr (by rw [hd', cableEntry_curlAt_liftDart]))
        · refine Eq.trans ?_ (congrArg Φ (cutCable_pair_boxTop hl p)).symm
          refine Eq.trans ?_ (refineEnd_pinEnd_cableEnd e t hj _).symm
          refine (cutCable_pair_boxTop hq' p).trans (cableEnd_congr ?_)
          rw [hd', cableEntry_curlAt_liftDart]
          refine cableEdge_curlAt_liftTriple e hn t (P.cableEntry_valid _ _ _
            (inCable_colourMult e n hn _) (p.isLt.trans_eq (strandMult_cutDart e n cut hl).symm))
            fun d p' hp' he a ha => ?_
          obtain ⟨rfl, -⟩ := cableEntry_inj (p.isLt.trans_eq (strandMult_cutDart e n cut hl).symm)
            hp' he
          have hne : P.componentOf (cut.dart c) ≠ curlTarget t := fun h => hlj (by
            rw [componentOf, cut.mk_dart] at h
            rw [← e.apply_symm_apply l, show e.symm l = Sum.inl c from hl, h, hj])
          rw [ha, curlTarget, Sum.elim_inl] at hne
          exact ⟨fun h => hne (congrArg _ h), fun h => hne (by rw [h, P.componentOf_edge_eq])⟩
    · refine Eq.trans ?_ (congrArg Φ (cutCable_pair_box_none hl q)).symm
      by_cases hlj : l = j
      · subst hlj
        obtain ⟨i₁, ht₁⟩ : ∃ i₁, t = Sum.inr i₁ := by
          cases t with
          | inl a => exact absurd ((congrArg e.symm hj).symm.trans
              (e.symm_apply_apply _)) (by rw [hl]; exact Sum.inr_ne_inl)
          | inr i₁ => exact ⟨i₁, rfl⟩
        obtain ⟨q', hq', hd'⟩ := exists_component_curlExit e t cut ht hj
        have htop : ∀ p : Fin (n l), T.pair (Φ (cutBox n (fun _ => 4) 0 l (boxTop p))) =
            Φ (cutBox n (fun _ => 4) 0 l (Fin.castAdd (n l) p.rev)) := by
          intro p
          refine (congrArg T.pair (refineEnd_pinEnd_top e t hj p)).trans
            (Eq.trans ?_ (refineEnd_pinEnd_bottom e t hj p.rev).symm)
          refine (cutCable_pair_boxTop hq' p).trans (cableEnd_congr ?_)
          rw [hd', cableEdge_cableEntry _ _ _ _ (inCable_colourMult _ n hn _)
              (by rw [curlExit, strandMult_curlAt_last' e n t hj]; exact p.isLt),
            cableExit_colourMult (hn := hn), curlExit, strandMult_curlAt_last' e n t hj]
          subst ht₁
          rw [show (P.curlAt (Sum.inr i₁)).edge (Fin.last P.numCrossings, 3) = _ from
            curlEdge_none_last 3, sub_self]
          simp [cableEntry, Fin.val_rev]
          omega
        have hrev : ∀ p : Fin (n l), (Fin.castAdd (n l) p.rev).rev = boxTop p := fun p =>
          Fin.ext (by simp [boxTop, Fin.val_rev]; omega)
        rcases boxBottom_or_boxTop q with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · rw [boxBottom, hrev, ← htop p, T.pair_pair]
        · rw [htop p, ← hrev p, Fin.rev_rev]
      · obtain ⟨i', hi'⟩ := exists_loop_curlAt e t cut ht hj hlj hl
        rw [show Φ (cutBox n (fun _ => 4) 0 l q) = _ from refineEnd_pinEnd_cutBox e t hj hlj q,
          show Φ (cutBox n (fun _ => 4) 0 l q.rev) = _ from
            refineEnd_pinEnd_cutBox e t hj hlj q.rev]
        exact cutCable_pair_box_none hi' q
  induction x using cut_cases with
  | box l q => exact hbox l q
  | old u =>
    rcases given_or_pair_given_or_not_cut (A := ArcDiagram.ofPD (P.cable (colourMult e n)))
      (cutBand e n hn cut) u with ⟨l, f, hf, p, rfl⟩ | ⟨l, f, hf, p, rfl⟩ | ⟨h1, h2⟩
    · rw [← cutPair_boxBottom (isParallel_cutBand e n hn cut).isCut hf p,
        ← FurtherNotions.CutCable.cutCable_pair]
      exact hback (hbox _ _)
    · rw [← cutPair_boxTop (isParallel_cutBand e n hn cut).isCut hf p,
        ← FurtherNotions.CutCable.cutCable_pair]
      exact hback (hbox _ _)
    · obtain ⟨z, hz, rfl⟩ := exists_eq_dartEnd_cableDart (e := e) (n := n) u
      have hcomp : ∀ q, e.symm (e (Sum.inl q)) = (Sum.inl q : P.Component) := fun q =>
        e.symm_apply_apply _
      have hno : ∀ (q : Quotient P.componentSetoid) (p : ℕ),
          p < P.strandMult (colourMult e n) (cut.dart q) →
          z ≠ P.cableEntry (colourMult e n) (cut.dart q) p ∧
            P.cableEdge (colourMult e n) z ≠ P.cableEntry (colourMult e n) (cut.dart q) p := by
        intro q p hp
        have hp' : p < n (e (Sum.inl q)) :=
          hp.trans_eq (strandMult_cutDart e n cut (hcomp q))
        have hb := cutPoint_of_eq_some (cutBand_eq_some (hn := hn) (cut := cut) (hcomp q))
          (⟨p, hp'⟩ : Fin _)
        refine ⟨fun he => h1 _ (hb.trans (congrArg some ?_)),
          fun he => h2 _ (hb.trans (congrArg some ?_))⟩
        · exact congrArg dartEnd (cableDart_inj.2 he.symm)
        · rw [ofPD_pair_dartEnd, cable_edge_cableDart]
          exact congrArg dartEnd (cableDart_inj.2 he.symm)
      have hside : ∀ d p, p < P.strandMult (colourMult e n) d →
          z = P.cableEntry (colourMult e n) d p →
          ∀ a, t = Sum.inl a → d ≠ a ∧ d ≠ P.edge a := by
        rintro d p hp rfl a ha
        obtain ⟨q, hq⟩ := hcut a ha
        refine ⟨fun h => ?_, fun h => ?_⟩
        · subst h
          exact (hno q p (hq ▸ hp)).1 (by rw [hq])
        · subst h
          have hmult : P.strandMult (colourMult e n) (P.edge a) =
              P.strandMult (colourMult e n) a := P.strandMult_edge _ a
          refine (hno q (P.strandMult (colourMult e n) (P.edge a) - 1 - p)
            (by rw [hq, hmult]; omega)).2 ?_
          rw [cableEdge_cableEntry _ _ _ _ (inCable_colourMult e n hn _) hp,
            cableExit_colourMult (hn := hn), P.edge_edge, hq]
      change T.pair (Φ (cableEnd e n z hz)) = Φ (D.pair (cableEnd e n z hz))
      rw [show D.pair (cableEnd e n z hz) = _ from cutCable_pair_cableEnd hz hno,
        show Φ (cableEnd e n z hz) = _ from refineEnd_pinEnd_cableEnd e t hj hz,
        show Φ (cableEnd e n _ _) = _ from refineEnd_pinEnd_cableEnd e t hj _]
      refine (cutCable_pair_cableEnd _ fun q p hp => ?_).trans
        (cableEnd_congr (cableEdge_curlAt_liftTriple e hn t hz hside))
      rw [cableEdge_curlAt_liftTriple e hn t hz hside]
      rcases curlCutPoints_dart t cut ht q with hd | ⟨q', -, hd⟩
      · rw [hd, cableEntry_curlExit e t hj]
        exact ⟨fun he => Fin.castSucc_ne_last _ (congrArg (fun x => x.1.1) he),
          fun he => Fin.castSucc_ne_last _ (congrArg (fun x => x.1.1) he)⟩
      · rw [hd, strandMult_curlAt_liftDart'] at hp
        rw [hd, cableEntry_curlAt_liftDart]
        exact ⟨fun he => (hno q' p hp).1 (liftTriple_prod_injective t he),
          fun he => (hno q' p hp).2 (liftTriple_prod_injective t he)⟩

/-- **The arcs of the grid of a curl** are in the cut cable with the curl. -/
theorem cutCable_curlAt_pair_inner (hj : e (curlTarget t) = j)
    (B : ArcDiagram (Fin (n j * n j + 1)) (slotSizes (n j + n j)) (n j + n j))
    (hpin : ∀ q, B.pair (Sum.inl q) = Sum.inr (curlPin (n j) q))
    (hbox : ∀ a : Fin (n j), B.pair (Sum.inr ⟨0, Fin.castAdd (n j) a⟩) =
      Sum.inr ⟨(finProdFinEquiv (a, (⟨0, Fin.pos a⟩ : Fin (n j)))).succ, (3 : Fin 4)⟩)
    (hcol : ∀ a a' b : Fin (n j), (a : ℕ) + 1 = a' →
      B.pair (Sum.inr ⟨(finProdFinEquiv (a, b)).succ, (2 : Fin 4)⟩) =
        Sum.inr ⟨(finProdFinEquiv (a', b)).succ, (0 : Fin 4)⟩)
    (hrow : ∀ a b b' : Fin (n j), (b : ℕ) + 1 = b' →
      B.pair (Sum.inr ⟨(finProdFinEquiv (a, b)).succ, (1 : Fin 4)⟩) =
        Sum.inr ⟨(finProdFinEquiv (a, b')).succ, (3 : Fin 4)⟩)
    (hturn : ∀ a b : Fin (n j), (a : ℕ) + 1 = n j →
      B.pair (Sum.inr ⟨(finProdFinEquiv (a, b)).succ, (2 : Fin 4)⟩) =
        Sum.inr ⟨(finProdFinEquiv (b, a)).succ, (1 : Fin 4)⟩)
    (y y') (hy : B.pair (Sum.inr y) = Sum.inr y') :
    (cutCable (curlColour e t) n hn (curlCutPoints t cut ht)).pair
        (refineEnd (curlHole e n t hj) (cutSizes_curlHole e n t hj)
          (slotEnd (i₀ := toLex (Sum.inr j)) y)) =
      refineEnd (curlHole e n t hj) (cutSizes_curlHole e n t hj)
        (slotEnd (i₀ := toLex (Sum.inr j)) y') := by
  let Ψ := fun y => refineEnd (curlHole e n t hj) (cutSizes_curlHole e n t hj)
    (slotEnd (k := 0) (ks := cutSizes (fun _ => 4) n) (i₀ := toLex (Sum.inr j))
      (y : Σ x : Fin (n j * n j + 1), Fin (slotSizes (n j + n j) x)))
  let T := cutCable (curlColour e t) n hn (curlCutPoints t cut ht)
  change T.pair (Ψ y) = Ψ y'
  -- it is enough to treat one end of each arc
  have back : ∀ {u v}, B.pair (Sum.inr u) = Sum.inr v → T.pair (Ψ u) = Ψ v →
      v = y → T.pair (Ψ y) = Ψ y' := by
    intro u v huv hT hv
    subst hv
    have hu : u = y' := Sum.inr_injective
      (((congrArg B.pair huv).symm.trans (B.pair_pair _)).symm.trans hy)
    rw [← hu, ← hT, T.pair_pair]
  have fwd : ∀ {u v}, B.pair (Sum.inr u) = Sum.inr v → T.pair (Ψ u) = Ψ v →
      u = y → T.pair (Ψ y) = Ψ y' := by
    intro u v huv hT hu
    subst hu
    rw [hT, show v = y' from Sum.inr_injective (huv.symm.trans hy)]
  have outer : ∀ q, y ≠ curlPin (n j) q := by
    intro q hq
    have h := congrArg B.pair (hpin q)
    rw [B.pair_pair, ← hq, hy] at h
    exact Sum.inl_ne_inr h
  obtain ⟨q₀, hq₀, hd₀⟩ := exists_component_curlExit e t cut ht hj
  have tbox : ∀ a : Fin (n j), T.pair (Ψ ⟨0, Fin.castAdd (n j) a⟩) =
      Ψ ⟨(finProdFinEquiv (a, (⟨0, Fin.pos a⟩ : Fin (n j)))).succ, (3 : Fin 4)⟩ := by
    intro a
    refine (congrArg T.pair (refineEnd_slotEnd_zero e t hj _)).trans
      (Eq.trans ?_ (refineEnd_slotEnd_succ e t hj _ _ _).symm)
    rw [show Fin.castAdd (n j) a = boxBottom a.rev by rw [boxBottom, Fin.rev_rev]]
    refine (cutCable_pair_boxBottom hq₀ a.rev).trans (cableEnd_congr ?_)
    rw [hd₀, cableEntry_curlExit e t hj]
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
    simp [Fin.val_rev]
    omega
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have hm := strandMult_curlAt_last' e n t hj
  have tcol : ∀ a a' b : Fin (n j), (a : ℕ) + 1 = a' →
      T.pair (Ψ ⟨(finProdFinEquiv (a, b)).succ, (2 : Fin 4)⟩) =
        Ψ ⟨(finProdFinEquiv (a', b)).succ, (0 : Fin 4)⟩ := by
    intro a a' b h
    refine (congrArg T.pair (refineEnd_slotEnd_succ e t hj _ _ _)).trans
      (Eq.trans ?_ (refineEnd_slotEnd_succ e t hj _ _ _).symm)
    have he : (P.curlAt t).cableEdge (colourMult (curlColour e t) n)
        ((Fin.last P.numCrossings, (a : ℕ), (b : ℕ)), (2 : ZMod 4)) =
          ((Fin.last P.numCrossings, (a' : ℕ), (b : ℕ)), 0) := by
      simp only [cableEdge, h20, h21, if_false, if_true, hm]
      rw [if_pos (h ▸ a'.isLt), h]
    refine (cutCable_curlAt_pair_gridEnd e hn t cut ht hj a b (i := 2) (fun p _ => ?_)
      (by rw [he])).trans (cableEnd_congr he)
    rw [he, cableEntry_curlExit e t hj]
    exact ⟨fun h' => (by decide : (2 : ZMod 4) ≠ 3) (congrArg Prod.snd h'),
      fun h' => (by decide : (0 : ZMod 4) ≠ 3) (congrArg Prod.snd h')⟩
  have trow : ∀ a b b' : Fin (n j), (b : ℕ) + 1 = b' →
      T.pair (Ψ ⟨(finProdFinEquiv (a, b)).succ, (1 : Fin 4)⟩) =
        Ψ ⟨(finProdFinEquiv (a, b')).succ, (3 : Fin 4)⟩ := by
    intro a b b' h
    refine (congrArg T.pair (refineEnd_slotEnd_succ e t hj _ _ _)).trans
      (Eq.trans ?_ (refineEnd_slotEnd_succ e t hj _ _ _).symm)
    have he : (P.curlAt t).cableEdge (colourMult (curlColour e t) n)
        ((Fin.last P.numCrossings, (a : ℕ), (b : ℕ)), (1 : ZMod 4)) =
          ((Fin.last P.numCrossings, (a : ℕ), (b' : ℕ)), 3) := by
      simp only [cableEdge, h10, if_false, if_true, hm]
      rw [if_pos (h ▸ b'.isLt), h]
    refine (cutCable_curlAt_pair_gridEnd e hn t cut ht hj a b (i := 1) (fun p _ => ?_)
      (by rw [he])).trans (cableEnd_congr he)
    rw [he, cableEntry_curlExit e t hj]
    exact ⟨fun h' => (by decide : (1 : ZMod 4) ≠ 3) (congrArg Prod.snd h'),
      fun h' => absurd (congrArg (fun x => x.1.2.2) h') (by simp; omega)⟩
  have tturn : ∀ a b : Fin (n j), (a : ℕ) + 1 = n j →
      T.pair (Ψ ⟨(finProdFinEquiv (a, b)).succ, (2 : Fin 4)⟩) =
        Ψ ⟨(finProdFinEquiv (b, a)).succ, (1 : Fin 4)⟩ := by
    intro a b h
    refine (congrArg T.pair (refineEnd_slotEnd_succ e t hj _ _ _)).trans
      (Eq.trans ?_ (refineEnd_slotEnd_succ e t hj _ _ _).symm)
    have he : (P.curlAt t).cableEdge (colourMult (curlColour e t) n)
        ((Fin.last P.numCrossings, (a : ℕ), (b : ℕ)), (2 : ZMod 4)) =
          ((Fin.last P.numCrossings, (b : ℕ), (a : ℕ)), 1) := by
      simp only [cableEdge, h20, h21, if_false, if_true, hm]
      rw [if_neg (by omega), cableExit_colourMult (hn := hn), hm,
        show (P.curlAt t).edge (Fin.last P.numCrossings, 2) = _ from curlEdge_last_two _]
      simp only [cableEntry, h10, if_false, if_true, hm]
      exact Prod.ext (Prod.ext rfl (Prod.ext (by simp; omega) (by simp; omega))) rfl
    refine (cutCable_curlAt_pair_gridEnd e hn t cut ht hj a b (i := 2) (fun p _ => ?_)
      (by rw [he])).trans (cableEnd_congr he)
    rw [he, cableEntry_curlExit e t hj]
    exact ⟨fun h' => (by decide : (2 : ZMod 4) ≠ 3) (congrArg Prod.snd h'),
      fun h' => (by decide : (1 : ZMod 4) ≠ 3) (congrArg Prod.snd h')⟩
  obtain ⟨x, p⟩ := y
  cases x using Fin.cases with
  | zero =>
    obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective (p : Fin (n j + n j))
    · exact fwd (hbox a) (tbox a) rfl
    · refine absurd ?_ (outer (Fin.natAdd (n j) a))
      rw [curlPin, Fin.addCases_right]
      rfl
  | succ m =>
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective m
    have hp : ∀ p : Fin 4, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by decide
    rcases hp p with rfl | rfl | rfl | rfl
    · rcases Nat.eq_zero_or_pos (a : ℕ) with ha | ha
      · refine absurd ?_ (outer (Fin.castAdd (n j) b))
        rw [curlPin, Fin.addCases_left, show (⟨0, Fin.pos b⟩ : Fin (n j)) = a from
          Fin.ext ha.symm]
      · have h : ((⟨(a : ℕ) - 1, by omega⟩ : Fin (n j)) : ℕ) + 1 = a := by simp; omega
        exact back (hcol _ a b h) (tcol _ a b h) rfl
    · by_cases hb : (b : ℕ) + 1 < n j
      · exact fwd (hrow a b ⟨(b : ℕ) + 1, hb⟩ rfl) (trow a b ⟨(b : ℕ) + 1, hb⟩ rfl) rfl
      · have h : (b : ℕ) + 1 = n j := by omega
        exact back (hturn b a h) (tturn b a h) rfl
    · by_cases ha : (a : ℕ) + 1 < n j
      · exact fwd (hcol a ⟨(a : ℕ) + 1, ha⟩ b rfl) (tcol a ⟨(a : ℕ) + 1, ha⟩ b rfl) rfl
      · exact fwd (hturn a b (by omega)) (tturn a b (by omega)) rfl
    · rcases Nat.eq_zero_or_pos (b : ℕ) with hb | hb
      · refine back (hbox a) (tbox a) ?_
        rw [show (⟨0, Fin.pos a⟩ : Fin (n j)) = b from Fin.ext hb.symm]
      · have h : ((⟨(b : ℕ) - 1, by omega⟩ : Fin (n j)) : ℕ) + 1 = b := by simp; omega
        exact back (hrow a _ b h) (trow a _ b h) rfl

/-- The cut cable with the curl has no closed arcs. -/
theorem loops_cutCable_curlAt :
    (cutCable (curlColour e t) n hn (curlCutPoints t cut ht)).loops = 0 := rfl

end PD

end Diagram
