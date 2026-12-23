/-
Colourings of sums, rows and closures of tangle diagrams.
-/
import Canon.Bridge.Proofs.Montesinos.TangleColouring
import Canon.Diagram.Montesinos

/-!
# Colourings of rows of rational tangles

A colouring of a sum of two tangle diagrams is a colouring of each summand, with equal colours at
the ends that are joined; one of the numerator closure is a colouring with equal colours at the
two top ends and at the two bottom ends.  So a colouring of a row of rational tangles is a family
of colourings of its tangles with matching pairs of colours at the cuts between them.

## Main definitions

* `Diagram.rowTangle`, `Diagram.rowDart`: the row and the darts of its tangles inside it.
* `Diagram.IsRowData`: matching colourings of the tangles of a row.

## Main results

* `Diagram.IsTangleColouring.exists_rowData`, `Diagram.IsRowData.exists_colouring`
* `Diagram.IsTangleColouring.exists_colouring_numerator`,
  `Diagram.exists_tangleColouring_of_numerator`
* `Diagram.loops_closedRow`
-/

noncomputable section

namespace Diagram

open Sum (inl inr)
open Canon (InvolutionClass)

variable {G : Type*} [Group G] {M : InvolutionClass G}

/-! ### Sums -/

section Sum

variable {S T : TangleB.PD 2 2}

/-- A colouring of a sum gives colourings of the summands with equal colours at the joined
ends. -/
theorem IsTangleColouring.exists_of_tangleSum
    {c : (Fin (S.numCrossings + T.numCrossings) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → G}
    (hc : IsTangleColouring M (tangleSum S T) c) :
    ∃ cS cT, IsTangleColouring M S cS ∧ IsTangleColouring M T cT ∧
      cS (inr endNE) = cT (inr endNW) ∧ cS (inr endSE) = cT (inr endSW) ∧
      c (inr endNW) = cS (inr endNW) ∧ c (inr endSW) = cS (inr endSW) ∧
      c (inr endNE) = cT (inr endNE) ∧ c (inr endSE) = cT (inr endSE) ∧
      (∀ k i, c (inl (Fin.castAdd _ k, i)) = cS (inl (k, i))) ∧
      ∀ k i, c (inl (Fin.natAdd _ k, i)) = cT (inl (k, i)) := by
  set e := Sum.map S.edge T.edge with he
  set e₁ := detach e (inl (inr endNE)) (inr (inr endNW)) with he₁
  set e₂ := detach e₁ (inl (inr endSE)) (inr (inr endSW)) with he₂
  have h2 : ∀ x, e (e x) = x := by rintro (x | x) <;> simp [he, S.edge_edge, T.edge_edge]
  have hne : ∀ x, e x ≠ x := by rintro (x | x) <;> simp [he, S.edge_ne, T.edge_ne]
  have h21 : ∀ x, e₁ (e₁ x) = x := detach_detach h2 _ _
  have h22 : ∀ x, e₂ (e₂ x) = x := detach_detach h21 _ _
  let f : S.Dart ⊕ T.Dart → G := fun y =>
    (sumProj S.numCrossings T.numCrossings y).elim (c (inr endSW)) c
  have hι : ∀ x, f (sumIncl _ _ x) = c x := fun x => by simp only [f, sumProj_sumIncl]; rfl
  have hjoin : ∀ y, (y = inl (inr endNE) ∨ y = inr (inr endNW) ∨ y = inl (inr endSE) ∨
      y = inr (inr endSW)) → f y = c (inr endSW) := by
    rintro y (rfl | rfl | rfl | rfl) <;> simp [f, sumProj]
  have hf : ∀ y, f (e₂ y) = f y := by
    intro y
    by_cases hy : y = inl (inr endNE) ∨ y = inr (inr endNW) ∨ y = inl (inr endSE) ∨
      y = inr (inr endSW)
    · rw [hjoin y hy]
      by_cases hy' : e₂ y = inl (inr endNE) ∨ e₂ y = inr (inr endNW) ∨ e₂ y = inl (inr endSE) ∨
          e₂ y = inr (inr endSW)
      · exact hjoin _ hy'
      · exfalso
        obtain ⟨x, hx⟩ := exists_sumIncl _ _ _ hy'
        obtain ⟨b', hb'⟩ := exists_detach_detach_sumIncl S T x
        have hy2 : y = sumIncl _ _ b' := (h22 y).symm.trans ((congrArg e₂ hx).trans hb')
        exact sumIncl_ne _ _ b' (hy2 ▸ hy)
    · obtain ⟨x, rfl⟩ := exists_sumIncl _ _ _ hy
      obtain ⟨b', hb'⟩ := exists_detach_detach_sumIncl S T x
      have hedge : (tangleSum S T).edge x = b' := pull_eq (sumProj_sumIncl _ _) hb'
      refine (congrArg f hb').trans ?_
      rw [hι, hι, ← hedge]
      exact hc.edge x
  obtain ⟨g₁, hg₁, hg₁j, hg₁off, hg₁r⟩ :=
    exists_extend_of_detach h21 (detach_ne hne _ _) (by simp) hf
  obtain ⟨g, hg, hgj, hgoff, hgr⟩ := exists_extend_of_detach h2 hne (by simp) hg₁
  have hmem : ∀ y, g y ∈ M.carrier := by
    intro y
    obtain ⟨z, hz⟩ := hgr y
    obtain ⟨z', hz'⟩ := hg₁r z
    rw [← hz, ← hz']
    show (sumProj _ _ z').elim _ c ∈ _
    rcases sumProj S.numCrossings T.numCrossings z' with _ | b
    · exact hc.mem _
    · exact hc.mem b
  have hoff : ∀ x, g (sumIncl _ _ x) = c x := fun x => by
    have h := sumIncl_ne S.numCrossings T.numCrossings x
    simp only [not_or] at h
    rw [hgoff _ h.1 h.2.1, hg₁off _ h.2.2.1 h.2.2.2, hι]
  have hS : ∀ k i, c (inl (Fin.castAdd _ k, i)) = g (inl (inl (k, i))) := fun k i => by
    rw [← hoff]; simp [sumIncl]
  have hT : ∀ k i, c (inl (Fin.natAdd _ k, i)) = g (inr (inl (k, i))) := fun k i => by
    rw [← hoff]; simp [sumIncl]
  refine ⟨g ∘ inl, g ∘ inr, ⟨fun x => hmem _, fun x => hg (inl x), fun k => ?_⟩,
    ⟨fun x => hmem _, fun x => hg (inr x), fun k => ?_⟩, hgj, ?_, ?_, ?_, ?_, ?_, hS, hT⟩
  · have := hc.crossing (Fin.castAdd _ k)
    simp only [tangleSum, Fin.val_castAdd, Fin.is_lt, dite_true, hS] at this
    exact this
  · have := hc.crossing (Fin.natAdd _ k)
    simp only [tangleSum, Fin.val_natAdd, hT] at this
    simpa using this
  · show g (inl (inr endSE)) = g (inr (inr endSW))
    rw [hgoff _ (by simp) (by simp), hgoff _ (by simp) (by simp)]
    exact hg₁j
  all_goals (rw [← hoff]; simp [sumIncl])

/-- Colourings of the summands with equal colours at the joined ends give one of the sum. -/
theorem IsTangleColouring.exists_tangleSum {cS : S.Dart → G} {cT : T.Dart → G}
    (hS : IsTangleColouring M S cS) (hT : IsTangleColouring M T cT)
    (hN : cS (inr endNE) = cT (inr endNW)) (hB : cS (inr endSE) = cT (inr endSW)) :
    ∃ c, IsTangleColouring M (tangleSum S T) c ∧
      c (inr endNW) = cS (inr endNW) ∧ c (inr endSW) = cS (inr endSW) ∧
      c (inr endNE) = cT (inr endNE) ∧ c (inr endSE) = cT (inr endSE) ∧
      (∀ k i, c (inl (Fin.castAdd _ k, i)) = cS (inl (k, i))) ∧
      ∀ k i, c (inl (Fin.natAdd _ k, i)) = cT (inl (k, i)) := by
  let c : (Fin (S.numCrossings + T.numCrossings) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → G :=
    Sum.elim cS cT ∘ sumIncl _ _
  have hcS : ∀ k i, c (inl (Fin.castAdd _ k, i)) = cS (inl (k, i)) := fun k i => by
    simp [c, sumIncl]
  have hcT : ∀ k i, c (inl (Fin.natAdd _ k, i)) = cT (inl (k, i)) := fun k i => by
    simp [c, sumIncl]
  refine ⟨c, ⟨fun x => ?_, fun x => ?_, fun k => ?_⟩, ?_, ?_, ?_, ?_, hcS, hcT⟩
  · show Sum.elim cS cT (sumIncl _ _ x) ∈ _
    rcases sumIncl S.numCrossings T.numCrossings x with z | z
    exacts [hS.mem z, hT.mem z]
  · obtain ⟨b', hb'⟩ := exists_detach_detach_sumIncl S T x
    rw [show (tangleSum S T).edge x = b' from pull_eq (sumProj_sumIncl _ _) hb']
    show Sum.elim cS cT (sumIncl _ _ b') = Sum.elim cS cT (sumIncl _ _ x)
    rw [← hb']
    have h2 : ∀ x, Sum.map S.edge T.edge (Sum.map S.edge T.edge x) = x := by
      rintro (x | x) <;> simp [S.edge_edge, T.edge_edge]
    exact apply_detach_eq (detach_detach h2 _ _)
      (apply_detach_eq h2 (by rintro (z | z); exacts [hS.edge z, hT.edge z]) hN) hB _
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [tangleSum, Fin.val_castAdd, Fin.is_lt, dite_true, hcS]
      exact hS.crossing k
    · simp only [tangleSum, Fin.val_natAdd, hcT]
      simpa using hT.crossing k
  all_goals rfl

/-- An arc from a left end of the first summand to a crossing stays one in the sum. -/
theorem edge_tangleSum_west {z : Fin 2 ⊕ Fin 2} (hz : z = endNW ∨ z = endSW)
    {d : Fin S.numCrossings × ZMod 4} (h : S.edge (inr z) = inl d) :
    (tangleSum S T).edge (inr z) = inl (Fin.castAdd T.numCrossings d.1, d.2) := by
  refine pull_eq (sumProj_sumIncl _ _) ?_
  have hι : sumIncl S.numCrossings T.numCrossings (inr z) = inl (inr z) := by
    rcases hz with rfl | rfl <;> simp [sumIncl]
  have hm : Sum.map S.edge T.edge (inl (inr z)) = inl (inl d) := congrArg inl h
  have h2 : ∀ y, Sum.map S.edge T.edge (Sum.map S.edge T.edge y) = y := by
    rintro (y | y) <;> simp [S.edge_edge, T.edge_edge]
  have hz1 : z ≠ endNE ∧ z ≠ endSE := by rcases hz with rfl | rfl <;> decide
  refine (congrArg (detach (detach (Sum.map S.edge T.edge)
    (inl (inr endNE)) (inr (inr endNW))) (inl (inr endSE)) (inr (inr endSW))) hι).trans ?_
  refine (detach_of_pair (detach_detach h2 _ _)
    (detach_of_pair h2 hm (by simp [hz1.1]) (by simp) (by simp) (by simp))
    (by simp [hz1.2]) (by simp) (by simp) (by simp)).trans ?_
  simp [sumIncl]

end Sum

/-! ### The numerator closure -/

section Numerator

variable {T : TangleB.PD 2 2}

/-- The turn of the slots at a crossing of the numerator closure. -/
theorem slotShift_numerator (k : Fin T.numCrossings) :
    (numerator T).slotShift k = if T.oddOver k then 0 else 1 := by
  show (if (numerator T).oddOver k then (0 : ZMod 4) else 1) = _
  rw [show (numerator T).oddOver k = T.oddOver k by
    show (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == T.oddOver k) = _
    simp]

/-- A colouring with equal colours at the top ends and at the bottom ends gives one of the
numerator closure. -/
theorem IsTangleColouring.exists_colouring_numerator {c : T.Dart → G}
    (hc : IsTangleColouring M T c) (hN : c (inr endNW) = c (inr endNE))
    (hS : c (inr endSW) = c (inr endSE)) :
    ∃ C : (numerator T).toUnoriented.Colouring M,
      ∀ d, C.slot ((numerator T).slotMap.symm d) = c (inl d) := by
  have hedge : ∀ d, c (inl ((numerator T).edge d)) = c (inl d) := by
    intro d
    have h := detach_detach_inl T (e₁ := endNW) (e₁' := endNE) (e₂ := endSW) (e₂' := endSE)
      (by decide) d
    refine (congrArg c h).symm.trans ?_
    exact apply_detach_eq (detach_detach T.edge_edge _ _)
      (apply_detach_eq T.edge_edge hc.edge hN) hS _
  refine ⟨⟨fun x => c (inl ((numerator T).slotMap x)), fun _ => c (inr endNW),
    fun x => hc.mem _, fun _ => hc.mem _, fun x => ?_, fun k => ?_, fun k => ?_⟩, fun d => ?_⟩
  · exact (congrArg (fun y => c (inl y)) ((numerator T).slotMap_edge_toUnoriented x)).trans
      (hedge _)
  · show c (inl (k, (1 : ZMod 4) + (numerator T).slotShift k)) =
      c (inl (k, (3 : ZMod 4) + (numerator T).slotShift k))
    erw [slotShift_numerator]
    exact (hc.crossing k).1.symm
  · show c (inl (k, (2 : ZMod 4) + (numerator T).slotShift k)) =
      c (inl (k, (1 : ZMod 4) + (numerator T).slotShift k)) *
        c (inl (k, (0 : ZMod 4) + (numerator T).slotShift k)) *
          c (inl (k, (1 : ZMod 4) + (numerator T).slotShift k))
    erw [slotShift_numerator, zero_add]
    exact (hc.crossing k).2
  · show c (inl ((numerator T).slotMap ((numerator T).slotMap.symm d))) = c (inl d)
    rw [Equiv.apply_symm_apply]

/-- A colouring of the numerator closure comes from one of the tangle with equal colours at the
top ends and at the bottom ends. -/
theorem exists_tangleColouring_of_numerator (C : (numerator T).toUnoriented.Colouring M)
    {x₀ : G} (hx₀ : x₀ ∈ M.carrier) :
    ∃ c, IsTangleColouring M T c ∧ c (inr endNW) = c (inr endNE) ∧
      c (inr endSW) = c (inr endSE) ∧
      ∀ d, C.slot ((numerator T).slotMap.symm d) = c (inl d) := by
  set e₁ := detach T.edge (inr endNW) (inr endNE) with he₁
  set e₂ := detach e₁ (inr endSW) (inr endSE) with he₂
  have h21 : ∀ x, e₁ (e₁ x) = x := detach_detach T.edge_edge _ _
  have h22 : ∀ x, e₂ (e₂ x) = x := detach_detach h21 _ _
  let f : T.Dart → G := Sum.elim (fun d => C.slot ((numerator T).slotMap.symm d)) fun _ => x₀
  have hinl : ∀ d, e₂ (inl d) = inl ((numerator T).edge d) := fun d =>
    detach_detach_inl T (e₁ := endNW) (e₁' := endNE) (e₂ := endSW) (e₂' := endSE) (by decide) d
  have hf : ∀ y, f (e₂ y) = f y := by
    rintro (d | z)
    · rw [hinl]
      show C.slot _ = C.slot _
      refine Eq.trans ?_ (C.slot_edge ((numerator T).slotMap.symm d))
      refine congrArg C.slot ((numerator T).slotMap.injective ?_)
      rw [Equiv.apply_symm_apply]
      exact ((numerator T).slotMap_edge_toUnoriented _).trans
        (congrArg (numerator T).edge ((numerator T).slotMap.apply_symm_apply d)) |>.symm
    · rcases h : e₂ (inr z) with d | z'
      · have := congrArg e₂ h
        rw [h22, hinl] at this
        exact absurd this (by simp)
      · rfl
  obtain ⟨g₁, hg₁, hg₁j, hg₁off, hg₁r⟩ :=
    exists_extend_of_detach h21 (detach_ne T.edge_ne _ _) (by simp) hf
  obtain ⟨g, hg, hgj, hgoff, hgr⟩ := exists_extend_of_detach T.edge_edge T.edge_ne (by simp) hg₁
  have hoff : ∀ d, g (inl d) = C.slot ((numerator T).slotMap.symm d) := fun d => by
    rw [hgoff _ (by simp) (by simp), hg₁off _ (by simp) (by simp)]
    rfl
  refine ⟨g, ⟨fun y => ?_, hg, fun k => ?_⟩, hgj, ?_, fun d => (hoff d).symm⟩
  · obtain ⟨z, hz⟩ := hgr y
    obtain ⟨z', hz'⟩ := hg₁r z
    rw [← hz, ← hz']
    rcases z' with d | z'
    exacts [C.slot_mem _, hx₀]
  · have hk : ∀ i, g (inl (k, i + (numerator T).slotShift k)) = C.slot (k, i) := fun i => by
      rw [hoff]
      exact congrArg C.slot ((numerator T).slotMap.symm_apply_apply (k, i))
    have h1 := ((hk 3).trans (C.slot_over k).symm).trans (hk 1).symm
    have h2 := ((hk 2).trans (C.slot_under k)).trans
      (congrArg₂ (fun a b => a * b * a) (hk 1).symm (hk 0).symm)
    simp only [slotShift_numerator, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  · rw [hgoff _ (by simp) (by simp), hgoff _ (by simp) (by simp)]
    exact hg₁j

end Numerator

/-! ### Rows -/

/-- The row of the rational tangles of a list of continued fractions. -/
def rowTangle (l : List (List ℤ)) : TangleB.PD 2 2 :=
  (l.map rationalTangle).foldr tangleSum zeroTangle

/-- A dart of a tangle of a row as a dart of the row. -/
def rowDart : ∀ (l : List (List ℤ)) (j : Fin l.length),
    Fin (rationalTangle l[j]).numCrossings × ZMod 4 → Fin (rowTangle l).numCrossings × ZMod 4
  | _ :: l, ⟨0, _⟩, d => (Fin.castAdd (rowTangle l).numCrossings d.1, d.2)
  | a :: l, ⟨j + 1, h⟩, d =>
      (Fin.natAdd (rationalTangle a).numCrossings
        (rowDart l ⟨j, Nat.lt_of_succ_lt_succ h⟩ d).1,
        (rowDart l ⟨j, Nat.lt_of_succ_lt_succ h⟩ d).2)

/-- Every dart of a row is a dart of one of its tangles. -/
theorem rowDart_surjective : ∀ (l : List (List ℤ))
    (d : Fin (rowTangle l).numCrossings × ZMod 4), ∃ j d', rowDart l j d' = d
  | [], d => d.1.elim0
  | a :: l, (k, i) => by
    refine Fin.addCases (fun k => ⟨⟨0, Nat.succ_pos _⟩, (k, i), rfl⟩) (fun k => ?_) k
    obtain ⟨j, d', hd⟩ := rowDart_surjective l (k, i)
    refine ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, d', ?_⟩
    show (Fin.natAdd _ (rowDart l j d').1, (rowDart l j d').2) = _
    rw [hd]
    rfl

/-- Colourings of the tangles of a row that match along the cuts, whose colours are the pairs
`P j`, the upper one first. -/
structure IsRowData (M : InvolutionClass G) (l : List (List ℤ)) (P : ℕ → G × G)
    (cs : ∀ j : Fin l.length, (rationalTangle l[j]).Dart → G) : Prop where
  mem : ∀ j ≤ l.length, (P j).1 ∈ M.carrier ∧ (P j).2 ∈ M.carrier
  colouring : ∀ j, IsTangleColouring M (rationalTangle l[j]) (cs j)
  west : ∀ j, cs j (inr endNW) = (P j).1 ∧ cs j (inr endSW) = (P j).2
  east : ∀ j, cs j (inr endNE) = (P (j + 1)).1 ∧ cs j (inr endSE) = (P (j + 1)).2

/-- The tangle without crossings that ends every row has equal colours at the two ends of each
arc, and any such colours. -/
theorem exists_colouring_zeroTangle {a b : G} (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    ∃ c, IsTangleColouring M zeroTangle c ∧ c (inr endNW) = a ∧ c (inr endSW) = b ∧
      c (inr endNE) = a ∧ c (inr endSE) = b := by
  refine ⟨Sum.elim (fun _ => a) (Sum.elim (fun _ => b) fun _ => a),
    ⟨?_, ?_, fun k => k.elim0⟩, rfl, rfl, rfl, rfl⟩
  · rintro (_ | _ | _) <;> assumption
  · rintro (⟨k, -⟩ | k | k)
    · exact k.elim0
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl

/-- A colouring of a row gives matching colourings of its tangles. -/
theorem IsTangleColouring.exists_rowData : ∀ (l : List (List ℤ)) {c : (rowTangle l).Dart → G},
    IsTangleColouring M (rowTangle l) c →
    ∃ P cs, IsRowData M l P cs ∧ (∀ j d, c (inl (rowDart l j d)) = cs j (inl d)) ∧
      c (inr endNW) = (P 0).1 ∧ c (inr endSW) = (P 0).2 ∧
      c (inr endNE) = (P l.length).1 ∧ c (inr endSE) = (P l.length).2
  | [], c, hc => by
    refine ⟨fun _ => (c (inr endNW), c (inr endSW)), fun j => j.elim0,
      ⟨fun _ _ => ⟨hc.mem _, hc.mem _⟩, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩,
      fun j => j.elim0, rfl, rfl, ?_, ?_⟩
    · exact hc.edge (inr endNW)
    · exact hc.edge (inr endSW)
  | a :: l, c, hc => by
    obtain ⟨cS, cT, hS, hT, hN, hB, e₁, e₂, e₃, e₄, hcS, hcT⟩ :=
      IsTangleColouring.exists_of_tangleSum (S := rationalTangle a) (T := rowTangle l) hc
    obtain ⟨P, cs, hd, hdart, f₁, f₂, f₃, f₄⟩ := IsTangleColouring.exists_rowData l hT
    refine ⟨fun
        | 0 => (cS (inr endNW), cS (inr endSW))
        | j + 1 => P j,
      fun
        | ⟨0, _⟩ => cS
        | ⟨j + 1, h⟩ => cs ⟨j, Nat.lt_of_succ_lt_succ h⟩,
      ⟨?_, ?_, ?_, ?_⟩, ?_, e₁, e₂, e₃.trans f₃, e₄.trans f₄⟩
    · rintro (_ | j) hj
      exacts [⟨hS.mem _, hS.mem _⟩, hd.mem j (Nat.le_of_succ_le_succ hj)]
    · rintro ⟨_ | j, h⟩
      exacts [hS, hd.colouring ⟨j, Nat.lt_of_succ_lt_succ h⟩]
    · rintro ⟨_ | j, h⟩
      exacts [⟨rfl, rfl⟩, hd.west ⟨j, Nat.lt_of_succ_lt_succ h⟩]
    · rintro ⟨_ | j, h⟩
      exacts [⟨hN.trans f₁, hB.trans f₂⟩, hd.east ⟨j, Nat.lt_of_succ_lt_succ h⟩]
    · rintro ⟨_ | j, h⟩ d
      exacts [hcS _ _, (hcT _ _).trans (hdart _ _)]

/-- Matching colourings of the tangles give a colouring of the row. -/
theorem IsRowData.exists_colouring : ∀ (l : List (List ℤ)) {P cs}, IsRowData M l P cs →
    ∃ c, IsTangleColouring M (rowTangle l) c ∧
      (∀ j d, c (inl (rowDart l j d)) = cs j (inl d)) ∧
      c (inr endNW) = (P 0).1 ∧ c (inr endSW) = (P 0).2 ∧
      c (inr endNE) = (P l.length).1 ∧ c (inr endSE) = (P l.length).2
  | [], P, cs, hd => by
    obtain ⟨c, hc, h₁, h₂, h₃, h₄⟩ := exists_colouring_zeroTangle (hd.mem 0 le_rfl).1
      (hd.mem 0 le_rfl).2
    exact ⟨c, hc, fun j => j.elim0, h₁, h₂, h₃, h₄⟩
  | a :: l, P, cs, hd => by
    obtain ⟨c, hc, hdart, f₁, f₂, f₃, f₄⟩ := IsRowData.exists_colouring l
      (P := fun j => P (j + 1)) (cs := fun j => cs ⟨j + 1, Nat.succ_lt_succ j.2⟩)
      ⟨fun j hj => hd.mem _ (Nat.succ_le_succ hj),
        fun j => hd.colouring ⟨j + 1, Nat.succ_lt_succ j.2⟩,
        fun j => hd.west ⟨j + 1, Nat.succ_lt_succ j.2⟩,
        fun j => hd.east ⟨j + 1, Nat.succ_lt_succ j.2⟩⟩
    obtain ⟨c', hc', e₁, e₂, e₃, e₄, hcS, hcT⟩ := IsTangleColouring.exists_tangleSum
      (S := rationalTangle a) (T := rowTangle l) (hd.colouring ⟨0, Nat.succ_pos _⟩) hc
      ((hd.east ⟨0, Nat.succ_pos _⟩).1.trans f₁.symm)
      ((hd.east ⟨0, Nat.succ_pos _⟩).2.trans f₂.symm)
    refine ⟨c', hc', ?_, e₁.trans (hd.west ⟨0, Nat.succ_pos _⟩).1,
      e₂.trans (hd.west ⟨0, Nat.succ_pos _⟩).2, e₃.trans f₃, e₄.trans f₄⟩
    rintro ⟨_ | j, h⟩ d
    exacts [hcS _ _, (hcT _ _).trans (hdart _ _)]

/-- When no tangle of a row has value `∞`, the row has no component without crossings; if the
first tangle moreover has a value different from `0`, nor has the closed row. -/
theorem loops_closedRow {a : List ℤ} {l : List (List ℤ)} (ha : (fraction a).1 ≠ 0)
    (hl : ∀ x ∈ a :: l, (fraction x).2 ≠ 0) : (closedRow (a :: l)).loops = 0 := by
  have hrow : ∀ m : List (List ℤ), (∀ x ∈ m, (fraction x).2 ≠ 0) → (rowTangle m).loops = 0 := by
    intro m hm
    induction m with
    | nil => rfl
    | cons x m ih =>
      show (rationalTangle x).loops + (rowTangle m).loops + ite _ 1 0 = 0
      rw [ih fun y hy => hm y (List.mem_cons_of_mem _ hy),
        show (rationalTangle x).loops = 0 from (rationalAux_arcs true x).1, if_neg]
      rintro ⟨h, -⟩
      rcases (rationalAux_arcs true x).2 endNE endSE h with ⟨h', -⟩ | ⟨-, h'⟩
      · revert h'; decide
      · exact hm x List.mem_cons_self h'
  have hdart : ∀ z, z = endNW ∨ z = endSW → ∃ d, (rowTangle (a :: l)).edge (inr z) = inl d := by
    intro z hz
    rcases hS : (rationalTangle a).edge (inr z) with d | z'
    · exact ⟨_, edge_tangleSum_west (T := rowTangle l) hz hS⟩
    · rcases (rationalAux_arcs true a).2 z z' hS with ⟨-, h⟩ | ⟨-, h⟩
      exacts [absurd h ha, absurd h (hl a List.mem_cons_self)]
  set T := rowTangle (a :: l) with hT
  obtain ⟨d₁, hd₁⟩ := hdart endNW (Or.inl rfl)
  obtain ⟨d₂, hd₂⟩ := hdart endSW (Or.inr rfl)
  show T.loops + ite (T.edge (inr endNW) = inr endNE) 1 0 +
    ite (detach T.edge (inr endNW) (inr endNE) (inr endSW) = inr endSE) 1 0 = 0
  have h₂ : detach T.edge (inr endNW) (inr endNE) (inr endSW) = inl d₂ :=
    (detach_apply_of_ne_of_ne T.edge_edge (by simp) (by simp) (by rw [hd₂]; simp)
      (by rw [hd₂]; simp)).trans hd₂
  rw [hrow _ hl, if_neg (by rw [hd₁]; simp), if_neg (by rw [h₂]; simp)]

end Diagram

end
