/-
The product of the transitions around an edge.
-/
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.EdgePlane
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Transition
import Canon.Lemmas.Hyperbolic.SiteCells.Linked

/-!
# Around an edge

Starting from a positive tetrahedron and crossing the faces of two colours in turn, the
directions of the vertices of these colours in the plane orthogonal to the edge turn in one
sense. The tetrahedra do not overlap, so when the sequence first returns they have turned once,
and the product of the transitions is the sign of one more than the number of double steps.

## Main results

* `FiniteTypeFoundations.SpinLift.edgeLoop_eq_sgn`
-/

noncomputable section

open Complex ComplexConjugate
open Hyperbolic.SiteCells Hyperbolic.SiteCells.Sites

namespace FiniteTypeFoundations.SpinLift

variable {ι : Type*} {S : Sites ι} (C : S.Centres)

/-- Two steps around an edge. -/
def edgeStep (k l : Fin 4) (T : S.Tetrahedron) : S.Tetrahedron :=
  Tetrahedron.neighbour C (Tetrahedron.neighbour C T k) l

/-- The product of the transitions of some double steps around an edge. -/
def edgeLoop (k l : Fin 4) (T : S.Tetrahedron) : ℕ → Cl
  | 0 => 1
  | r + 1 => transition C (Tetrahedron.neighbour C ((edgeStep C k l)^[r] T) k) l *
      transition C ((edgeStep C k l)^[r] T) k * edgeLoop k l T r

/-- The colours of the places of an edge word. -/
theorem edgeWord_spec : ∀ k l : Fin 4, k < l →
    IsValidWord (edgeWord k l) ∧ IsValidWord (edgeWord k l ++ [2]) ∧
    (wordPerm (edgeWord k l) 2).rev = l ∧ (wordPerm (edgeWord k l) 3).rev = k ∧
    (wordPerm (edgeWord k l) 0).rev ≠ k ∧ (wordPerm (edgeWord k l) 0).rev ≠ l ∧
    (wordPerm (edgeWord k l) 1).rev ≠ k ∧ (wordPerm (edgeWord k l) 1).rev ≠ l ∧
    (wordPerm (edgeWord k l ++ [2]) 3).rev = l := by
  decide

/-- The turn from one point of the circle to another with positive imaginary quotient. -/
theorem arg_mem_Ioo {z : ℂ} (h : 0 < z.im) : 0 < z.arg ∧ z.arg < Real.pi := by
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 h.le) fun e => ?_, arg_lt_pi_iff.2 (Or.inr h.ne')⟩
  rw [eq_comm, arg_eq_zero_iff] at e
  exact h.ne' e.2

/-- A point of the circle turns into another by the argument of their quotient. -/
theorem dirExp_add_arg {θ : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    dirExp (θ + (conj (dirExp θ) * z).arg) = z := by
  have hn : ‖conj (dirExp θ) * z‖ = 1 := by rw [norm_mul, norm_conj, norm_dirExp, hz, one_mul]
  have h := norm_mul_exp_arg_mul_I (conj (dirExp θ) * z)
  rw [hn, Complex.ofReal_one, one_mul] at h
  rw [dirExp_add, show dirExp (conj (dirExp θ) * z).arg = conj (dirExp θ) * z from h, ← mul_assoc,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_dirExp]
  simp

/-- The imaginary quotient of normalised numbers. -/
theorem im_conj_mul_normalize_pos {z w : ℂ} (h : 0 < (conj z * w).im) :
    0 < (conj (z / ‖z‖) * (w / ‖w‖)).im := by
  have hz : 0 < ‖z‖ := norm_pos_iff.2 fun e => by simp [e] at h
  have hw : 0 < ‖w‖ := norm_pos_iff.2 fun e => by simp [e] at h
  rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul, Complex.div_ofReal_im]
  exact div_pos h (mul_pos hz hw)

/-- A point inside a sector of the circle has positive coordinates. -/
theorem pos_of_dirExp_eq {α β y p q : ℝ} (h1 : α < y) (h2 : y < β) (h3 : β < α + Real.pi)
    (h : dirExp y = (p : ℂ) * dirExp α + (q : ℂ) * dirExp β) : 0 < p ∧ 0 < q := by
  have s1 : 0 < Real.sin (y - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s2 : 0 < Real.sin (β - y) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s3 : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have key : ∀ γ, Real.sin (y - γ) = p * Real.sin (α - γ) + q * Real.sin (β - γ) := fun γ => by
    have e := congrArg (fun z => (conj (dirExp γ) * z).im) h
    simp only [mul_add, Complex.add_im, mul_left_comm (conj (dirExp γ)), Complex.im_ofReal_mul,
      im_conj_mul_dirExp] at e
    exact e
  have e1 := key α
  have e2 := key β
  rw [sub_self, Real.sin_zero, mul_zero, zero_add] at e1
  rw [sub_self, Real.sin_zero, mul_zero, add_zero, ← neg_sub β y, ← neg_sub β α, Real.sin_neg,
    Real.sin_neg] at e2
  constructor <;> by_contra hh <;> nlinarith

/-- A nonzero number as its length times its direction. -/
theorem norm_mul_div_norm {z : ℂ} (hz : z ≠ 0) : (‖z‖ : ℂ) * (z / ‖z‖) = z := by
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))]

/-- The tetrahedra reached by double steps. -/
abbrev edgePoint (k l : Fin 4) (T₀ : S.Tetrahedron) (r : ℕ) : S.Tetrahedron :=
  (edgeStep C k l)^[r] T₀

/-- The tetrahedra between two double steps. -/
abbrev edgeMid (k l : Fin 4) (T₀ : S.Tetrahedron) (r : ℕ) : S.Tetrahedron :=
  Tetrahedron.neighbour C (edgePoint C k l T₀ r) k

/-- The next double step crosses the face of the second colour. -/
theorem edgePoint_succ (k l : Fin 4) (T₀ : S.Tetrahedron) (r : ℕ) :
    edgePoint C k l T₀ (r + 1) = Tetrahedron.neighbour C (edgeMid C k l T₀ r) l :=
  Function.iterate_succ_apply' _ _ _

/-- The orientations alternate. -/
theorem orientation_edgePoint {k l : Fin 4} {T₀ : S.Tetrahedron} (hor : T₀.orientation C = 1) :
    ∀ r, (edgePoint C k l T₀ r).orientation C = 1 ∧ (edgeMid C k l T₀ r).orientation C = -1 := by
  intro r
  have hQ : ∀ r, (edgePoint C k l T₀ r).orientation C = 1 →
      (edgeMid C k l T₀ r).orientation C = -1 := fun r h => by
    rw [edgeMid, Tetrahedron.orientation_neighbour C (Tetrahedron.neighbour_ne C _ k)
      fun j hj => Tetrahedron.neighbour_vertex C _ hj, h]
  induction r with
  | zero => exact ⟨hor, hQ 0 hor⟩
  | succ r ih =>
    have h1 : (edgePoint C k l T₀ (r + 1)).orientation C = 1 := by
      rw [edgePoint_succ, Tetrahedron.orientation_neighbour C (Tetrahedron.neighbour_ne C _ l)
        fun j hj => Tetrahedron.neighbour_vertex C _ hj, ih.2]
      rfl
    exact ⟨h1, hQ _ h1⟩

/-- The reordered centres and those with the last two exchanged are good. -/
theorem isGood_edgeOrder {k l : Fin 4} (hkl : k < l) (U : S.Tetrahedron) :
    IsGood (edgeOrder C k l U) ∧ IsGood (edgeOrder C k l U ∘ adjacentSwap 2) := by
  obtain ⟨ha, hb, -⟩ := edgeWord_spec k l hkl
  refine ⟨by simpa [edgeOrder] using ha.along (isBase_centres C U) (edgeWord k l).length, ?_⟩
  have := hb.along (isBase_centres C U) (edgeWord k l ++ [2]).length
  rw [List.take_length, wordPerm_append] at this
  simpa [edgeOrder, wordPerm, Equiv.Perm.coe_mul, Function.comp_assoc] using this

/-- The exchanged last two of four. -/
theorem comp_adjacentSwap_two (v : Fin 4 → Space) :
    (v ∘ adjacentSwap 2) 0 = v 0 ∧ (v ∘ adjacentSwap 2) 1 = v 1 ∧
      (v ∘ adjacentSwap 2) 2 = v 3 ∧ (v ∘ adjacentSwap 2) 3 = v 2 :=
  ⟨congrArg v (by decide), congrArg v (by decide), congrArg v (by decide), congrArg v (by decide)⟩

/-- The angles of the rays of a sequence of double steps around an edge. -/
structure IsFan (k l : Fin 4) (T₀ : S.Tetrahedron) (a b : Space) (θ : ℕ → ℝ) : Prop where
  plane : IsEdgePlane a b (edgeOrder C k l T₀ 0) (edgeOrder C k l T₀ 1)
  first : ∀ r i, i = 0 ∨ i = 1 →
    edgeOrder C k l (edgePoint C k l T₀ r) i = edgeOrder C k l T₀ i ∧
      edgeOrder C k l (edgeMid C k l T₀ r) i = edgeOrder C k l T₀ i
  point_two : ∀ r, planeCoord a b (edgeOrder C k l (edgePoint C k l T₀ r) 2) ≠ 0 ∧
    planeCoord a b (edgeOrder C k l (edgePoint C k l T₀ r) 2) /
      ‖planeCoord a b (edgeOrder C k l (edgePoint C k l T₀ r) 2)‖ = dirExp (θ (2 * r + 1))
  point_three : ∀ r, planeCoord a b (edgeOrder C k l (edgePoint C k l T₀ r) 3) ≠ 0 ∧
    planeCoord a b (edgeOrder C k l (edgePoint C k l T₀ r) 3) /
      ‖planeCoord a b (edgeOrder C k l (edgePoint C k l T₀ r) 3)‖ = dirExp (θ (2 * r))
  mid_two : ∀ r, planeCoord a b (edgeOrder C k l (edgeMid C k l T₀ r) 2) =
    planeCoord a b (edgeOrder C k l (edgePoint C k l T₀ r) 2)
  mid_three : ∀ r, planeCoord a b (edgeOrder C k l (edgeMid C k l T₀ r) 3) =
    planeCoord a b (edgeOrder C k l (edgePoint C k l T₀ (r + 1)) 3)
  gap : ∀ n, θ n < θ (n + 1) ∧ θ (n + 1) < θ n + Real.pi

/-- **The rays around an edge turn in one sense.** -/
theorem exists_fan {k l : Fin 4} (hkl : k < l) (T₀ : S.Tetrahedron) :
    ∃ a b θ, IsFan C k l T₀ a b θ := by
  obtain ⟨-, -, hl, hk, h0k, h0l, h1k, h1l, -⟩ := edgeWord_spec k l hkl
  set σ := wordPerm (edgeWord k l)
  set P := edgePoint C k l T₀
  set Q := edgeMid C k l T₀
  set v := fun U : S.Tetrahedron => edgeOrder C k l U with hvdef
  have hvapply : ∀ U i, v U i = C.centre (U.vertex (σ i).rev) := fun U i => rfl
  have hkeep : ∀ U j, (j = k ∨ j = l) → ∀ i, (i = 0 ∨ i = 1) →
      v (Tetrahedron.neighbour C U j) i = v U i := by
    intro U j hj i hi
    refine congrArg C.centre (Tetrahedron.neighbour_vertex C U ?_)
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> assumption
  have hfirst : ∀ r i, (i = 0 ∨ i = 1) → v (P r) i = v T₀ i ∧ v (Q r) i = v T₀ i := by
    intro r i hi
    induction r with
    | zero => exact ⟨rfl, hkeep _ k (Or.inl rfl) i hi⟩
    | succ r ih =>
      have h1 : v (P (r + 1)) i = v T₀ i :=
        (congrArg (v · i) (edgePoint_succ C k l T₀ r)).trans
          ((hkeep _ l (Or.inr rfl) i hi).trans ih.2)
      exact ⟨h1, (hkeep _ k (Or.inl rfl) i hi).trans h1⟩
  obtain ⟨hplane, hneg0⟩ := exists_edgePlane (isGood_edgeOrder C hkl T₀).1
  set a := frame (edgeOrder C k l T₀) 2
  set b := -frame (edgeOrder C k l T₀) 3
  set co := planeCoord a b
  set K : ℕ → ℂ := fun r => co (v (P r) 3) with hKdef
  set L : ℕ → ℂ := fun r => co (v (P r) 2) with hLdef
  have hQ2 : ∀ r, co (v (Q r) 2) = L r := fun r => by
    simp only [hLdef, hvapply, hl, Q, edgeMid, P, Tetrahedron.neighbour_vertex C _ hkl.ne']
  have hQ3 : ∀ r, co (v (Q r) 3) = K (r + 1) := fun r => by
    simp only [hKdef, hvapply, hk, P, Q, edgePoint_succ, Tetrahedron.neighbour_vertex C _ hkl.ne]
  have hflip : ∀ (U : S.Tetrahedron), (∀ i, i = 0 ∨ i = 1 → v U i = v T₀ i) → ∀ j j',
      (j = k ∧ j' = l ∨ j = l ∧ j' = k) →
      0 < (conj (co (C.centre (U.vertex j))) * co (C.centre (U.vertex j'))).im →
      0 < (conj (co (C.centre (U.vertex j'))) *
        co (C.centre ((Tetrahedron.neighbour C U j).vertex j))).im := by
    intro U hU j j' hj hpos
    obtain ⟨β, hβ, hsum⟩ := exists_neighbour_coefficients C U j
    have hne : j ≠ j' := by
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hkl.ne, hkl.ne']
    have hzero : ∀ i, i ≠ k → i ≠ l → co (C.centre (U.vertex i)) = 0 := fun i hik hil => by
      obtain ⟨i', rfl⟩ : ∃ i', (σ i').rev = i := ⟨σ.symm i.rev, by simp⟩
      rw [← hvapply]
      rcases (show ∀ i : Fin 4, i ≠ 3 → i ≠ 2 → i = 0 ∨ i = 1 by decide) i'
        (fun e => hik (e ▸ hk)) (fun e => hil (e ▸ hl)) with rfl | rfl
      · rw [hU 0 (Or.inl rfl)]; exact hplane.coord_left
      · rw [hU 1 (Or.inr rfl)]; exact hplane.coord_right
    have e : co (C.centre ((Tetrahedron.neighbour C U j).vertex j)) =
        β j • co (C.centre (U.vertex j)) + β j' • co (C.centre (U.vertex j')) := by
      rw [hsum, map_sum, Finset.sum_eq_add j j' hne (fun i _ hi => by
        rw [map_smul, hzero i (by rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
          (by rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto), smul_zero]) (by simp) (by simp),
        map_smul, map_smul]
    rw [e]
    have key : ∀ (z w : ℂ) (p q : ℝ), (conj w * (p • z + q • w)).im = -p * (conj z * w).im :=
      fun z w p q => by simp; ring
    rw [key]
    nlinarith
  have hturn : ∀ r, 0 < (conj (K r) * L r).im ∧ 0 < (conj (L r) * K (r + 1)).im := by
    have hbase : 0 < (conj (K 0) * L 0).im := by
      have : (conj (L 0) * K 0).im < 0 := hneg0
      have e : (conj (K 0) * L 0).im = -(conj (L 0) * K 0).im := by simp; ring
      linarith
    have hstep : ∀ r, 0 < (conj (K r) * L r).im → 0 < (conj (L r) * K (r + 1)).im := fun r h => by
      have := hflip (P r) (fun i hi => (hfirst r i hi).1) k l (Or.inl ⟨rfl, rfl⟩)
        (by simpa only [hKdef, hLdef, hvapply, hk, hl] using h)
      rw [← hQ3 r, hvapply, hk]
      simpa only [hLdef, hvapply, hl] using this
    intro r
    induction r with
    | zero => exact ⟨hbase, hstep 0 hbase⟩
    | succ r ih =>
      have h1 : 0 < (conj (K (r + 1)) * L (r + 1)).im := by
        have := hflip (Q r) (fun i hi => (hfirst r i hi).2) l k (Or.inr ⟨rfl, rfl⟩) (by
          have h := ih.2
          rw [← hQ3 r, ← hQ2 r, hvapply, hvapply, hk, hl] at h
          exact h)
        rw [← hQ3 r, hvapply, hk]
        simpa only [hLdef, hvapply, hl, P, Q, edgePoint_succ] using this
      exact ⟨h1, hstep _ h1⟩
  set ζ : ℕ → ℂ := fun n => if Even n then K (n / 2) / ‖K (n / 2)‖ else L (n / 2) / ‖L (n / 2)‖
    with hζdef
  have hζK : ∀ r, ζ (2 * r) = K r / ‖K r‖ := fun r => by simp [hζdef]
  have hζL : ∀ r, ζ (2 * r + 1) = L r / ‖L r‖ := fun r => by
    simp [hζdef, Nat.add_div_of_dvd_right]
  have hKne : ∀ r, K r ≠ 0 := fun r e => by have := (hturn r).1; simp [e] at this
  have hLne : ∀ r, L r ≠ 0 := fun r e => by have := (hturn r).1; simp [e] at this
  have hζn : ∀ n, ‖ζ n‖ = 1 := fun n => by
    rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
    · rw [hζK, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.2 (hKne r))]
    · rw [hζL, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.2 (hLne r))]
  have hζturn : ∀ n, 0 < (conj (ζ n) * ζ (n + 1)).im := fun n => by
    rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
    · rw [hζK, hζL]
      exact im_conj_mul_normalize_pos (hturn r).1
    · rw [hζL, show 2 * r + 1 + 1 = 2 * (r + 1) by ring, hζK]
      exact im_conj_mul_normalize_pos (hturn r).2
  set θ : ℕ → ℝ := fun n => (ζ 0).arg + ∑ j ∈ Finset.range n, (conj (ζ j) * ζ (j + 1)).arg with hθ
  have hθsucc : ∀ n, θ (n + 1) = θ n + (conj (ζ n) * ζ (n + 1)).arg := fun n => by
    simp only [hθ, Finset.sum_range_succ]; ring
  have hexp : ∀ n, dirExp (θ n) = ζ n := by
    intro n
    induction n with
    | zero =>
      have h := norm_mul_exp_arg_mul_I (ζ 0)
      rw [hζn, Complex.ofReal_one, one_mul] at h
      simpa [hθ, dirExp] using h
    | succ n ih => rw [hθsucc, ← ih]; exact dirExp_add_arg (hζn _)
  refine ⟨a, b, θ, ⟨hplane, hfirst, fun r => ⟨hLne r, ?_⟩, fun r => ⟨hKne r, ?_⟩, hQ2, hQ3,
    fun n => ?_⟩⟩
  · rw [hexp, hζL]
  · rw [hexp, hζK]
  · have := arg_mem_Ioo (hζturn n)
    rw [hθsucc]
    constructor <;> linarith

/-- Two tetrahedra through an edge that hold one direction in the plane share an interior point. -/
theorem eq_of_common_direction [DecidableEq ι] {k l : Fin 4} {T U : S.Tetrahedron}
    (h0 : edgeOrder C k l U 0 = edgeOrder C k l T 0)
    (h1 : edgeOrder C k l U 1 = edgeOrder C k l T 1)
    {c d : Fin 4 → ℝ} (hc2 : 0 < c 2) (hc3 : 0 < c 3) (hd2 : 0 < d 2) (hd3 : 0 < d 3)
    (h : ∑ i, c i • edgeOrder C k l T i = ∑ i, d i • edgeOrder C k l U i) : U = T := by
  set σ := wordPerm (edgeWord k l)
  set Λ := |c 0| + |c 1| + |d 0| + |d 1| + 1
  set x := ∑ i, c i • edgeOrder C k l T i
  have hrep : ∀ (U' : S.Tetrahedron) (e : Fin 4 → ℝ), 0 < e 2 → 0 < e 3 → -Λ < e 0 → -Λ < e 1 →
      edgeOrder C k l U' 0 = edgeOrder C k l T 0 → edgeOrder C k l U' 1 = edgeOrder C k l T 1 →
      ∑ i, e i • edgeOrder C k l U' i = x →
      ∃ u, C.IsRep U'.cells u (x + Λ • (edgeOrder C k l T 0 + edgeOrder C k l T 1)) ∧
        x + Λ • (edgeOrder C k l T 0 + edgeOrder C k l T 1) ∈ future := by
    intro U' e h2 h3 h0 h1 e0 e1 he
    let e' : Fin 4 → ℝ := fun i => e i + ![Λ, Λ, 0, 0] i
    have hall : ∀ j, 0 < e' j := fun j =>
      match j with
      | 0 => show 0 < e 0 + Λ by linarith
      | 1 => show 0 < e 1 + Λ by linarith
      | 2 => show 0 < e 2 + 0 by linarith
      | 3 => show 0 < e 3 + 0 by linarith
    have hpos : ∀ i : Fin 4, 0 < e' (σ.symm i.rev) := fun i => hall _
    obtain ⟨hf, u, hu⟩ := U'.isRep_positive C hpos
    have hs : ∑ i : Fin 4, e' (σ.symm i.rev) • C.centre (U'.vertex i) =
        x + Λ • (edgeOrder C k l T 0 + edgeOrder C k l T 1) := by
      rw [Fintype.sum_equiv (Fin.revPerm.trans σ.symm)
        (fun i : Fin 4 => e' (σ.symm i.rev) • C.centre (U'.vertex i))
        (fun j => e' j • edgeOrder C k l U' j) fun i => by simp [edgeOrder, centres, σ]]
      rw [← he, ← e0, ← e1]
      simp [Fin.sum_univ_four, e', add_smul, smul_add]
      abel
    rw [hs] at hu hf
    exact ⟨u, hu, hf⟩
  obtain ⟨u, hu, hf⟩ := hrep T c hc2 hc3
    (by linarith [neg_abs_le (c 0), abs_nonneg (c 1), abs_nonneg (d 0), abs_nonneg (d 1)])
    (by linarith [neg_abs_le (c 1), abs_nonneg (c 0), abs_nonneg (d 0), abs_nonneg (d 1)])
    rfl rfl rfl
  obtain ⟨u', hu', -⟩ := hrep U d hd2 hd3
    (by linarith [neg_abs_le (d 0), abs_nonneg (c 1), abs_nonneg (c 0), abs_nonneg (d 1)])
    (by linarith [neg_abs_le (d 1), abs_nonneg (c 0), abs_nonneg (c 1), abs_nonneg (d 0)])
    h0 h1 h.symm
  exact Tetrahedron.eq_of_cells_eq C (hu'.unique hu hf).1

namespace IsFan

variable {C} {k l : Fin 4} (hkl : k < l) {T₀ : S.Tetrahedron} {a b : Space} {θ : ℕ → ℝ}
  (hF : IsFan C k l T₀ a b θ)
include hkl hF

/-- A direction strictly inside a sector is a combination with positive last coefficients. -/
theorem exists_coordinates (n : ℕ) {y : ℝ} (h1 : θ n < y) (h2 : y < θ (n + 1)) :
    ∃ c : Fin 4 → ℝ, 0 < c 2 ∧ 0 < c 3 ∧
      ∑ i, c i • edgeOrder C k l
        (if Even n then edgePoint C k l T₀ (n / 2) else edgeMid C k l T₀ (n / 2)) i =
        planeVec a b (dirExp y) := by
  set U := if Even n then edgePoint C k l T₀ (n / 2) else edgeMid C k l T₀ (n / 2)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (show planeVec a b (dirExp y) ∈ Submodule.span ℝ (Set.range (edgeOrder C k l U)) by
      rw [(isGood_edgeOrder C hkl U).1.linearIndependent.span_eq_top_of_card_eq_finrank
        (by rw [Fintype.card_fin, finrank_space])]
      exact Submodule.mem_top)
  refine ⟨c, ?_⟩
  have h01 : ∀ i, i = 0 ∨ i = 1 → edgeOrder C k l U i = edgeOrder C k l T₀ i := fun i hi => by
    simp only [U]
    split
    exacts [(hF.first _ i hi).1, (hF.first _ i hi).2]
  have e := congrArg (planeCoord a b) hc
  rw [map_sum, Fin.sum_univ_four, map_smul, map_smul, map_smul, map_smul, h01 0 (Or.inl rfl),
    h01 1 (Or.inr rfl), hF.plane.coord_left, hF.plane.coord_right, smul_zero, smul_zero, zero_add,
    zero_add, hF.plane.isPlane.planeCoord_planeVec, Complex.real_smul, Complex.real_smul] at e
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  · have hU : U = edgePoint C k l T₀ r := by simp [U]
    obtain ⟨n2, d2⟩ := hF.point_two r
    obtain ⟨n3, d3⟩ := hF.point_three r
    rw [hU, ← norm_mul_div_norm n2, ← norm_mul_div_norm n3, d2, d3, ← mul_assoc, ← mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, add_comm] at e
    obtain ⟨p, q⟩ := pos_of_dirExp_eq h1 h2 (hF.gap _).2 e.symm
    exact ⟨pos_of_mul_pos_left q (norm_nonneg _), pos_of_mul_pos_left p (norm_nonneg _), hc⟩
  · have hU : U = edgeMid C k l T₀ r := by simp [U, Nat.add_div_of_dvd_right]
    obtain ⟨n2, d2⟩ := hF.point_two r
    obtain ⟨n3, d3⟩ := hF.point_three (r + 1)
    rw [hU, hF.mid_two, hF.mid_three, ← norm_mul_div_norm n2, ← norm_mul_div_norm n3, d2, d3,
      ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      show 2 * (r + 1) = 2 * r + 1 + 1 by ring] at e
    obtain ⟨p, q⟩ := pos_of_dirExp_eq h1 h2 (hF.gap _).2 e.symm
    exact ⟨pos_of_mul_pos_left p (norm_nonneg _), pos_of_mul_pos_left q (norm_nonneg _), hc⟩

/-- **The rays turn once before the first return.** -/
theorem turn_once [DecidableEq ι] (hor : T₀.orientation C = 1) {m : ℕ} (hm : 0 < m)
    (hclose : edgePoint C k l T₀ m = T₀)
    (hmin : ∀ r, 0 < r → r < m → edgePoint C k l T₀ r ≠ T₀) :
    θ (2 * m + 1) = θ 1 + 2 * Real.pi := by
  have hmono : StrictMono θ := strictMono_nat_of_lt_succ fun n => (hF.gap n).1
  have hK : dirExp (θ (2 * m)) = dirExp (θ 0) := by
    have h := (hF.point_three m).2
    rw [hclose] at h
    exact h.symm.trans (hF.point_three 0).2
  have hL : dirExp (θ (2 * m + 1)) = dirExp (θ 1) := by
    have h := (hF.point_two m).2
    rw [hclose] at h
    exact h.symm.trans (hF.point_two 0).2
  have hmod : ∀ x y : ℝ, dirExp x = dirExp y → ∃ W : ℤ, x = y + W * (2 * Real.pi) := fun x y h => by
    rw [dirExp, dirExp, Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨W, hW⟩ := h
    exact ⟨W, by simpa using congrArg Complex.im hW⟩
  obtain ⟨W, hW⟩ := hmod _ _ hK
  obtain ⟨W', hW'⟩ := hmod _ _ hL
  have hW1 : (1 : ℤ) ≤ W := by
    have h := hmono (show 0 < 2 * m by omega)
    by_contra hn
    have : (W : ℝ) ≤ 0 := by exact_mod_cast (by omega : W ≤ 0)
    nlinarith [Real.pi_pos]
  have g0 := hF.gap 0
  have gm := hF.gap (2 * m)
  have hWW' : W' = W := by
    have h1 : (W' : ℝ) < W + 1 := by nlinarith [Real.pi_pos]
    have h2 : (W : ℝ) < W' + 1 := by nlinarith [Real.pi_pos]
    have h1' : W' < W + 1 := by exact_mod_cast h1
    have h2' : W < W' + 1 := by exact_mod_cast h2
    omega
  by_contra hne
  have h2 : (2 : ℝ) ≤ W := by
    have : (W : ℤ) ≠ 1 := fun e => hne (by rw [hW', hWW', e]; push_cast; ring)
    exact_mod_cast (by omega : (2 : ℤ) ≤ W)
  obtain ⟨x, hx, hxn⟩ : ∃ x ∈ Set.Ioo (θ 0) (θ 1),
      x ∉ (fun n => θ n - 2 * Real.pi) '' Set.Iic (2 * m) :=
    ((Set.Ioo_infinite g0.1).sdiff ((Set.finite_Iic (2 * m)).image _)).nonempty
  classical
  have htop : x + 2 * Real.pi < θ (2 * m) := by nlinarith [hx.2, Real.pi_pos]
  have hex : ∃ n, x + 2 * Real.pi < θ n := ⟨_, htop⟩
  have hfm : Nat.find hex ≤ 2 * m := Nat.find_min' hex htop
  have h0 : 0 < Nat.find hex := Nat.pos_of_ne_zero fun e => by
    have := Nat.find_spec hex
    rw [e] at this
    linarith [hx.1, Real.pi_pos]
  set n := Nat.find hex - 1 with hn
  have hn1 : θ n < x + 2 * Real.pi := by
    refine lt_of_le_of_ne (not_lt.1 (Nat.find_min hex (by omega : n < Nat.find hex))) fun e =>
      hxn ⟨n, Set.mem_Iic.2 (by omega), ?_⟩
    simp only [e]
    ring
  have hn2 : x + 2 * Real.pi < θ (n + 1) := by
    rw [hn, Nat.sub_add_cancel h0]
    exact Nat.find_spec hex
  have hn0 : n ≠ 0 := fun e => by
    rw [e] at hn2
    linarith [hx.1, g0.2, Real.pi_pos]
  obtain ⟨c, hc2, hc3, hc⟩ := hF.exists_coordinates hkl 0 hx.1 hx.2
  obtain ⟨d, hd2, hd3, hd⟩ := hF.exists_coordinates hkl n hn1 hn2
  have hper : dirExp (x + 2 * Real.pi) = dirExp x := by
    rw [dirExp, dirExp, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  simp only [Even.zero, if_true, Nat.zero_div] at hc
  rw [hper, ← hc] at hd
  rcases Nat.even_or_odd' n with ⟨r, hr | hr⟩
  · simp only [hr, even_two_mul, if_true, Nat.mul_div_cancel_left r two_pos] at hd
    exact hmin r (by omega) (by omega) (eq_of_common_direction C (hF.first r 0 (Or.inl rfl)).1
      (hF.first r 1 (Or.inr rfl)).1 hc2 hc3 hd2 hd3 hd.symm)
  · simp only [hr, Nat.not_even_two_mul_add_one, if_false,
      show (2 * r + 1) / 2 = r by omega] at hd
    have e := eq_of_common_direction C (hF.first r 0 (Or.inl rfl)).2
      (hF.first r 1 (Or.inr rfl)).2 hc2 hc3 hd2 hd3 hd.symm
    have := (orientation_edgePoint C (k := k) (l := l) hor r).2
    rw [e] at this
    exact absurd (hor.symm.trans this) (by decide)

/-- The vector of the exchange of the last two is the direction of a chord. -/
theorem normal_eq {U : S.Tetrahedron} (h0 : edgeOrder C k l U 0 = edgeOrder C k l T₀ 0)
    (h1 : edgeOrder C k l U 1 = edgeOrder C k l T₀ 1) :
    normal (edgeOrder C k l U) 2 = planeVec a b
      ((planeCoord a b (edgeOrder C k l U 2) / ‖planeCoord a b (edgeOrder C k l U 2)‖ -
          planeCoord a b (edgeOrder C k l U 3) / ‖planeCoord a b (edgeOrder C k l U 3)‖) /
        ‖planeCoord a b (edgeOrder C k l U 2) / ‖planeCoord a b (edgeOrder C k l U 2)‖ -
          planeCoord a b (edgeOrder C k l U 3) / ‖planeCoord a b (edgeOrder C k l U 3)‖‖) := by
  obtain ⟨hg, hg'⟩ := isGood_edgeOrder C hkl U
  obtain ⟨s0, s1, s2, -⟩ := comp_adjacentSwap_two (edgeOrder C k l U)
  have e := (hF.plane.frame_two hg h0 h1).2
  have e' := (hF.plane.frame_two hg' (s0.trans h0) (s1.trans h1)).2
  rw [s2] at e'
  show unitSpace (frame _ 2 - frame (edgeOrder C k l U ∘ adjacentSwap 2) 2) = _
  have hsub : ∀ z w : ℂ, planeVec a b z - planeVec a b w = planeVec a b (z - w) := fun z w => by
    simp [planeVec, sub_smul]
    abel
  rw [e, e', hsub, hF.plane.isPlane.unitSpace_planeVec]

/-- **The vectors of a double step.** -/
theorem step_eq (hor : T₀.orientation C = 1) (r : ℕ) :
    vec (normal (edgeOrder C k l (edgePoint C k l T₀ (r + 1))) 2) *
        vec (faceNormal C (edgeMid C k l T₀ r) l) *
        vec (normal (edgeOrder C k l (edgeMid C k l T₀ r)) 2) *
        vec (faceNormal C (edgePoint C k l T₀ r) k) =
      hF.plane.isPlane.spinor (dirExp ((θ (2 * r + 1) - θ (2 * r + 3)) / 2)) := by
  obtain ⟨hu, hu', hwa, -, hwb', hperm, -, -⟩ := edgeWords_spec k l hkl
  obtain ⟨hor1, hor2⟩ := orientation_edgePoint C (k := k) (l := l) hor r
  have q0 := hF.first r 0 (Or.inl rfl)
  have q1 := hF.first r 1 (Or.inr rfl)
  have q0' := hF.first (r + 1) 0 (Or.inl rfl)
  have q1' := hF.first (r + 1) 1 (Or.inr rfl)
  have hlt := fun n => (hF.gap n).2
  have n3 : normal (edgeOrder C k l (edgePoint C k l T₀ (r + 1))) 2 =
      planeVec a b (I * dirExp ((θ (2 * r + 2) + θ (2 * r + 3)) / 2)) := by
    rw [hF.normal_eq hkl q0'.1 q1'.1, (hF.point_two _).2, (hF.point_three _).2,
      show 2 * (r + 1) = 2 * r + 2 by ring, show 2 * r + 2 + 1 = 2 * r + 3 by ring]
    refine congrArg _ (normalize_exp_sub_exp (hF.gap _).1 ?_)
    linarith [hlt (2 * r + 2), Real.pi_pos]
  have n2 : normal (edgeOrder C k l (edgeMid C k l T₀ r)) 2 =
      planeVec a b (-(I * dirExp ((θ (2 * r + 1) + θ (2 * r + 2)) / 2))) := by
    rw [hF.normal_eq hkl q0.2 q1.2, hF.mid_two, hF.mid_three, (hF.point_two _).2,
      (hF.point_three _).2, show 2 * (r + 1) = 2 * r + 2 by ring,
      ← neg_sub (dirExp (θ (2 * r + 2))), norm_neg, neg_div]
    refine congrArg _ (congrArg Neg.neg (normalize_exp_sub_exp (hF.gap _).1 ?_))
    linarith [hlt (2 * r + 1), Real.pi_pos]
  have himneg : ∀ (z w : ℂ) (α β : ℝ), z / ‖z‖ = dirExp α → w / ‖w‖ = dirExp β → z ≠ 0 → w ≠ 0 →
      β < α → α < β + Real.pi → (conj z * w).im < 0 := fun z w α β hz hw hz0 hw0 h1 h2 => by
    rw [← norm_mul_div_norm hz0, ← norm_mul_div_norm hw0, hz, hw, map_mul, Complex.conj_ofReal,
      mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.im_ofReal_mul, im_conj_mul_dirExp]
    exact mul_neg_of_pos_of_neg (by positivity)
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
  have ν1 : faceNormal C (edgePoint C k l T₀ r) k =
      planeVec a b (I * dirExp (θ (2 * r + 1))) := by
    rw [(transition_eq C _ hu hwa).2, hor1]
    show (-((1 : ℤ) : ℝ)) • frame (edgeOrder C k l (edgePoint C k l T₀ r)) 3 = _
    rw [hF.plane.frame_three (isGood_edgeOrder C hkl _).1 q0.1 q1.1
      (himneg _ _ _ _ (hF.point_two r).2 (hF.point_three r).2 (hF.point_two r).1
        (hF.point_three r).1 (hF.gap _).1 (hlt _)), (hF.point_two r).2]
    simp [planeVec, smul_add, smul_smul]
  obtain ⟨s0, s1, s2, s3⟩ := comp_adjacentSwap_two (edgeOrder C k l (edgeMid C k l T₀ r))
  have ν2 : faceNormal C (edgeMid C k l T₀ r) l =
      planeVec a b (-(I * dirExp (θ (2 * r + 2)))) := by
    rw [(transition_eq C _ hu' hwb').2, hor2, ← hperm, wordPerm_append,
      Equiv.Perm.coe_mul, ← Function.comp_assoc]
    show (-((-1 : ℤ) : ℝ)) •
      frame (edgeOrder C k l (edgeMid C k l T₀ r) ∘ adjacentSwap 2) 3 = _
    rw [hF.plane.frame_three (isGood_edgeOrder C hkl _).2 (s0.trans q0.2) (s1.trans q1.2) (by
        rw [s2, s3, hF.mid_two, hF.mid_three]
        exact himneg _ _ _ _ (hF.point_three (r + 1)).2 (hF.point_two r).2
          (hF.point_three (r + 1)).1 (hF.point_two r).1
          (by rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring]; exact (hF.gap _).1)
          (by rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring]; exact hlt _)),
      s2, hF.mid_three, (hF.point_three _).2, show 2 * (r + 1) = 2 * r + 2 by ring]
    simp [planeVec]
  rw [n3, n2, ν1, ν2, hF.plane.isPlane.vec_planeVec_mul, mul_assoc,
    hF.plane.isPlane.vec_planeVec_mul, ← map_mul]
  congr 1
  rw [show (θ (2 * r + 1) - θ (2 * r + 3)) / 2 =
    -((θ (2 * r + 2) + θ (2 * r + 3)) / 2) + θ (2 * r + 2) +
      (-((θ (2 * r + 1) + θ (2 * r + 2)) / 2) + θ (2 * r + 1)) by ring, dirExp_add, dirExp_add,
    dirExp_add]
  simp only [map_mul, map_neg, Complex.conj_I, conj_dirExp]
  linear_combination (dirExp (-((θ (2 * r + 2) + θ (2 * r + 3)) / 2)) * dirExp (θ (2 * r + 2)) *
    (dirExp (-((θ (2 * r + 1) + θ (2 * r + 2)) / 2)) * dirExp (θ (2 * r + 1)))) *
      (I * I - 1) * Complex.I_mul_I

end IsFan

/-- **The product of the transitions around an edge.** -/
theorem edgeLoop_eq_sgn [DecidableEq ι] {k l : Fin 4} (hkl : k < l) {T₀ : S.Tetrahedron}
    (hor : T₀.orientation C = 1) {m : ℕ} (hm : 0 < m) (hclose : (edgeStep C k l)^[m] T₀ = T₀)
    (hmin : ∀ r, 0 < r → r < m → (edgeStep C k l)^[r] T₀ ≠ T₀) :
    edgeLoop C k l T₀ m = sgn ((m : ZMod 2) + 1) • 1 := by
  obtain ⟨a, b, θ, hF⟩ := exists_fan C hkl T₀
  obtain ⟨ha, -⟩ := edgeWord_spec k l hkl
  set A : S.Tetrahedron → Cl := fun U => wordProd (edgeWord k l) (centres C U)
  set A' : S.Tetrahedron → Cl := fun U => wordInv (edgeWord k l) (centres C U)
  have hA : ∀ U, A U * A' U = 1 ∧ A' U * A U = 1 := fun U =>
    wordProd_mul_wordInv (ha.along (isBase_centres C U))
  have hprod : ∀ r, edgeLoop C k l T₀ r = sgn (r : ZMod 2) • (A' (edgePoint C k l T₀ r) *
      hF.plane.isPlane.spinor (dirExp ((θ 1 - θ (2 * r + 1)) / 2)) * A T₀) := by
    intro r
    induction r with
    | zero =>
      show (1 : Cl) = _
      simp [sgn, dirExp, (hA T₀).2, edgePoint]
    | succ r ih =>
      rw [edgeLoop, ih, transition_mul_transition_of_edge C hkl]
      show -(A' (Tetrahedron.neighbour C (edgeMid C k l T₀ r) l) *
        (vec (normal (edgeOrder C k l (Tetrahedron.neighbour C (edgeMid C k l T₀ r) l)) 2) *
          vec (faceNormal C (edgeMid C k l T₀ r) l) *
          vec (normal (edgeOrder C k l (edgeMid C k l T₀ r)) 2) *
          vec (faceNormal C (edgePoint C k l T₀ r) k)) * A (edgePoint C k l T₀ r)) * _ = _
      rw [← edgePoint_succ, hF.step_eq hkl hor, mul_smul_comm, Nat.cast_succ, sgn_add, mul_smul]
      refine congrArg _ ?_
      rw [show sgn (1 : ZMod 2) = -1 from if_neg one_ne_zero, neg_one_smul, neg_mul]
      refine congrArg Neg.neg ?_
      simp only [mul_assoc]
      rw [← mul_assoc (A _), (hA _).1, one_mul, ← mul_assoc (hF.plane.isPlane.spinor _),
        ← map_mul, ← dirExp_add]
      rw [show (θ (2 * r + 1) - θ (2 * r + 3)) / 2 + (θ 1 - θ (2 * r + 1)) / 2 =
        (θ 1 - θ (2 * (r + 1) + 1)) / 2 by ring_nf]
  have hexpπ : dirExp (-Real.pi) = -1 := by
    rw [dirExp, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hprod, hF.turn_once hkl hor hm hclose hmin,
    show (θ 1 - (θ 1 + 2 * Real.pi)) / 2 = -Real.pi by ring, hexpπ,
    show edgePoint C k l T₀ m = T₀ from hclose, map_neg, map_one, mul_neg, mul_one, neg_mul,
    (hA T₀).2, sgn_add, mul_smul]
  simp [sgn]

end FiniteTypeFoundations.SpinLift

end
