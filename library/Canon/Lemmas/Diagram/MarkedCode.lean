import Canon.Lemmas.Complexity.CoordinateBound
import Canon.Lemmas.Diagram.RecordCodeBounds
import Canon.Lemmas.Diagram.RecordCodeIso
import Canon.Lemmas.JonesCounting.PlatQuestion

/-!
# The marked word of an oriented diagram

The record word `Diagram.PD.recordCode` of an oriented diagram forgets the end from which the
four ends of each crossing are numbered and the directions of the components without crossings.
The marked word is the record word followed by three rows of bits: for each crossing whether its
first end lies on the over strand and whether the strand leaves there, and for each component
without crossings its direction.

## Main results

* `Diagram.PD.markedCode_injective`: the marked word is an injective code of all oriented
  diagrams;
* `Diagram.PD.exists_polynomial_length_markedCode_le`: its length is at most a polynomial in the
  number of crossings plus the number of components.
-/

namespace Complexity

open Computability

/-- The word of a list of numbers that are at most `B` has at most `B + 2` symbols for each
number of the list. -/
theorem length_natListCode_le_mul {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    (natListCode l).length ≤ l.length * (B + 2) := by
  induction l with
  | nil => simp [natListCode]
  | cons a l ih =>
    have ha : (binaryNat a).length ≤ B + 1 :=
      (length_binaryNat_le (Nat.lt_two_pow_self (n := a))).trans
        (Nat.succ_le_succ (h a List.mem_cons_self))
    have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e : natListCode (a :: l) = binaryNat a ++ [Γ'.comma] ++ natListCode l := rfl
    rw [e, List.length_append, List.length_append, List.length_singleton, List.length_cons,
      Nat.succ_mul]
    omega

end Complexity

namespace Diagram

namespace PD

open Computability Complexity

/-- The record word, the marks of the first end of each crossing and the directions of the
components without crossings determine an oriented diagram. -/
theorem sigma_eq_of_recordCode_eq_of_marks (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
    (h : D.recordCode o = D'.recordCode o')
    (hov : (List.ofFn fun c => D.isOver ((c, 0) : Fin D.numCrossings × ZMod 4)) =
      List.ofFn fun c => D'.isOver ((c, 0) : Fin D'.numCrossings × ZMod 4))
    (hout : (List.ofFn fun c => o.out ((c, 0) : Fin D.numCrossings × ZMod 4)) =
      List.ofFn fun c => o'.out ((c, 0) : Fin D'.numCrossings × ZMod 4))
    (hdir : List.ofFn o.loopDir = List.ofFn o'.loopDir) :
    (⟨D, o⟩ : Σ D : PD, D.Orientation) = ⟨D', o'⟩ := by
  have hlist := natListCode_inj.1 h
  obtain ⟨n', edge', e1', e2', ov', hr', l'⟩ := D'
  obtain ⟨hn, htail⟩ := List.cons.inj hlist
  change D.numCrossings = n' at hn
  subst hn
  obtain ⟨hrec, hzero⟩ := List.append_inj htail (by
    rw [List.length_flatMap, List.length_flatMap]
    simp [recordList])
  have hl : D.loops = l' := by simpa using congrArg List.length hzero
  subst hl
  -- the turn at each crossing between the two numberings of its ends
  obtain ⟨r, hE, hV, hO⟩ := exists_turn_of_recordList_eq D o edge' e1' e2' ov' hr' D.loops o'
    fun c => List.eq_of_flatMap_eq_of_length (k := 5) (fun _ => rfl) (fun _ => rfl) hrec c
      (List.mem_finRange c)
  -- the marks of the first ends leave no turn
  have hr : ∀ c, r c = 0 := by
    intro c
    have hv : ov' (c, r c) = ov' (c, 0) := by
      have h0 := (hV c 0).trans (congrFun (List.ofFn_injective hov) c)
      rwa [zero_add] at h0
    have ho : o'.out (c, r c) = o'.out (c, 0) := by
      have h0 := (hO c 0).trans (congrFun (List.ofFn_injective hout) c)
      rwa [zero_add] at h0
    have e2 : (1 : ZMod 4) + 1 = 2 := by decide
    have e3 : (2 : ZMod 4) + 1 = 3 := by decide
    have h1 : ov' (c, 1) = !ov' (c, 0) := by
      have h0 := hr' c 0
      rwa [zero_add] at h0
    have h2 : ov' (c, 2) = !ov' (c, 1) := by
      have h0 := hr' c 1
      rwa [e2] at h0
    have h3 : ov' (c, 3) = !ov' (c, 2) := by
      have h0 := hr' c 2
      rwa [e3] at h0
    have h4 : o'.out (c, 2) = !o'.out (c, 0) := by
      have h0 : o'.out (c, 0 + 2) = !o'.out (c, 0) := o'.out_opp (c, 0)
      rwa [zero_add] at h0
    have key : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases key (r c) with hk | hk | hk | hk
    · exact hk
    · rw [hk, h1] at hv
      exact absurd hv (by cases ov' (c, 0) <;> decide)
    · rw [hk, h4] at ho
      exact absurd ho (by cases o'.out (c, 0) <;> decide)
    · rw [hk, h3, h2, h1] at hv
      exact absurd hv (by cases ov' (c, 0) <;> decide)
  have hedge : D.edge = edge' := by
    funext d
    have h3 := hE d.1 d.2
    rw [hr, hr, add_zero, add_zero] at h3
    exact h3.symm
  have hover : D.isOver = ov' := by
    funext d
    have h3 := hV d.1 d.2
    rw [hr, add_zero] at h3
    exact h3.symm
  have hout' : o.out = o'.out := by
    funext d
    have h3 := hO d.1 d.2
    rw [hr, add_zero] at h3
    exact h3.symm
  have hdir' : o.loopDir = o'.loopDir := List.ofFn_injective hdir
  obtain ⟨n, edge, e1, e2, ov, hrot, l⟩ := D
  obtain rfl : edge = edge' := hedge
  obtain rfl : ov = ov' := hover
  obtain ⟨out, he, ho, dir⟩ := o
  obtain ⟨out', he', ho', dir'⟩ := o'
  obtain rfl : out = out' := hout'
  obtain rfl : dir = dir' := hdir'
  rfl

/-- **The marked word is an injective code of the oriented diagrams**: the record word followed
by the marks of the first end of each crossing (whether it lies on the over strand, and whether
the strand leaves there) and by the directions of the components without crossings. -/
theorem markedCode_injective :
    Function.Injective fun x : Σ D : PD, D.Orientation =>
      x.1.recordCode x.2 ++
        ((List.ofFn fun c => x.1.isOver ((c, 0) : Fin x.1.numCrossings × ZMod 4)) ++
          (List.ofFn fun c => x.2.out ((c, 0) : Fin x.1.numCrossings × ZMod 4)) ++
          List.ofFn x.2.loopDir).map Γ'.bit := by
  rintro ⟨D, o⟩ ⟨D', o'⟩ h
  dsimp only at h
  have hcode : D.recordCode o = D'.recordCode o' :=
    JonesCounting.natListCode_eq_of_append_map_bit_eq h
  have hn : D.numCrossings = D'.numCrossings := (List.cons.inj (natListCode_inj.1 hcode)).1
  rw [hcode] at h
  have hbits := List.map_injective_iff.2 (fun _ _ hab => Γ'.bit.inj hab)
    (List.append_cancel_left h)
  obtain ⟨hAB, hC⟩ := List.append_inj hbits (by simp [hn])
  obtain ⟨hA, hB⟩ := List.append_inj hAB (by simp [hn])
  exact sigma_eq_of_recordCode_eq_of_marks D D' o o' hcode hA hB hC

/-- The record word of an oriented diagram with `n` crossings and `f` components without
crossings has at most `(5 n + 1) (2 n + 2) + 2 f` symbols. -/
theorem length_recordCode_le_mul (D : PD) (o : D.Orientation) :
    (D.recordCode o).length ≤
      (5 * D.numCrossings + 1) * (2 * D.numCrossings + 2) + 2 * D.loops := by
  have hsplit : D.recordCode o =
      natListCode (D.numCrossings :: (List.finRange D.numCrossings).flatMap (D.recordList o)) ++
        natListCode (List.replicate D.loops 0) := by
    unfold recordCode natListCode
    rw [← List.flatMap_append, List.cons_append]
  have h1 := length_natListCode_le_mul
    (l := D.numCrossings :: (List.finRange D.numCrossings).flatMap (D.recordList o))
    (B := 2 * D.numCrossings) fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 hx
        exact le_two_mul_of_mem_recordList D o c hc
  have h2 := length_natListCode_le_mul (l := List.replicate D.loops 0) (B := 0)
    fun x hx => (List.eq_of_mem_replicate hx).le
  have hlen : ((List.finRange D.numCrossings).flatMap (D.recordList o)).length =
      5 * D.numCrossings := by
    simp [List.length_flatMap, recordList, Nat.mul_comm]
  rw [List.length_cons, hlen] at h1
  rw [List.length_replicate] at h2
  rw [hsplit, List.length_append]
  omega

/-- **The length of the marked word** of an oriented diagram is at most a polynomial in the
number of crossings plus the number of components. -/
theorem exists_polynomial_length_markedCode_le :
    ∃ q : Polynomial ℕ, ∀ (D : PD) (o : D.Orientation),
      (D.recordCode o ++
        ((List.ofFn fun c => D.isOver ((c, 0) : Fin D.numCrossings × ZMod 4)) ++
          (List.ofFn fun c => o.out ((c, 0) : Fin D.numCrossings × ZMod 4)) ++
          List.ofFn o.loopDir).map Γ'.bit).length ≤
        q.eval (D.numCrossings + D.numComponentsB) := by
  refine ⟨13 * (Polynomial.X + 1) ^ 2, fun D o => ?_⟩
  have h1 := length_recordCode_le_mul D o
  have h2 : D.loops ≤ D.numComponentsB := Nat.le_add_left _ _
  have h3 : (D.recordCode o ++
      ((List.ofFn fun c => D.isOver ((c, 0) : Fin D.numCrossings × ZMod 4)) ++
        (List.ofFn fun c => o.out ((c, 0) : Fin D.numCrossings × ZMod 4)) ++
        List.ofFn o.loopDir).map Γ'.bit).length ≤ 13 * (D.numCrossings + D.loops + 1) ^ 2 := by
    simp only [List.length_append, List.length_map, List.length_ofFn]
    nlinarith
  have h4 : 13 * (D.numCrossings + D.loops + 1) ^ 2 ≤
      13 * (D.numCrossings + D.numComponentsB + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  simpa using h3.trans h4

end PD

end Diagram
