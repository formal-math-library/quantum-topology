/-
The smallest pictures with named darts: arcs without crossings, and one crossing.
-/
import Canon.Lemmas.Checks.PlanarTangleCode.Drawn
import Canon.Lemmas.Tangle.MarkedExamples

/-!
# Strands, caps, cups and crossings with named darts

Vertical strands, a cap, a cup and a crossing are drawn with any names of their darts.  For the
crossing one position is drawn, with both strands directed upwards; the others are obtained from it
by bending a strand to the left and another one to the right.

## Main results

* `Checks.PlanarTangleCode.isDrawn_strands`: vertical strands.
* `Checks.PlanarTangleCode.isDrawn_cup`, `Checks.PlanarTangleCode.isDrawn_cap`: one arc.
* `Checks.PlanarTangleCode.isDrawn_crossing`: one crossing.
-/

open Set TangleB Sum

namespace Checks.PlanarTangleCode

variable {a b k n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
  {out front : Fin n × ZMod 4 → Bool}

/-! ### Arcs without crossings -/

/-- The name of an end of an arc, from the names of the starting points. -/
def arcName (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (x : Fin k → Fin n × ZMod 4)
    (e : Fin k × Bool) : Fin n × ZMod 4 :=
  if e.2 then edge (x e.1) else x e.1

/-- The code of arcs without crossings, from a list of their ends. -/
def arcsCode (e : Fin a ⊕ Fin b ≃ Fin k × Bool) : RawPD a b where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0) fun p => inr (e.symm ((e p).1, !(e p).2))
  edge_edge := by
    rintro (x | p)
    · exact x.1.elim0
    · simp
  edge_ne := by
    rintro (x | p) h
    · exact x.1.elim0
    · have h1 : ((e p).1, !(e p).2) = e p := (Equiv.symm_apply_eq e).1 (inr_injective h)
      have h2 : (!(e p).2) = (e p).2 := congrArg Prod.snd h1
      exact Bool.not_ne_self _ h2
  oddOver := fun x => x.elim0
  loops := 0

/-- The arcs run from their starting points to their final points. -/
def arcsOrientation (e : Fin a ⊕ Fin b ≃ Fin k × Bool) : (arcsCode e).Orientation where
  out := Sum.elim (fun x => x.1.elim0) fun p => !(e p).2
  out_edge := by
    rintro (x | p)
    · exact x.1.elim0
    · simp [arcsCode]
  out_opp := fun x => x.1.elim0
  loopDir := fun x => x.elim0

/-- Arcs in the plane `y = 0` have a diagram without crossings. -/
theorem generic_of_plane {T : TangleB k 0} (h : ∀ i t, (T.arc i t).2.1 = 0) :
    T.HasGenericProjection ∧ T.crossings = ∅ := by
  have hp : ∀ p ∈ T.carrier, p.2.1 = 0 := by
    rintro p (hp | hp)
    · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
      exact h i t
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0
  refine ⟨hasGenericProjection_of_planar hp ?_, crossings_eq_empty_of_planar hp⟩
  rintro x (⟨i, t, ht, rfl⟩ | ⟨j, -⟩)
  · refine ⟨?_, T.arc_deriv_ne_zero i t ht⟩
    rw [Curve.deriv_snd_fst (((T.arc_contDiff i).differentiable (by simp)) t),
      funext fun s => h i s]
    exact deriv_const t 0
  · exact j.elim0

/-- **Arcs without crossings** are drawn with any names of their starting points. -/
theorem isDrawn_of_arcs (hee : ∀ x, edge (edge x) = x) (hout : ∀ x, out (edge x) = !out x)
    {T : TangleB k 0} (hT : ∀ i t, (T.arc i t).2.1 = 0)
    (e : Fin a ⊕ Fin b ≃ Fin k × Bool) (h₀ : ∀ i, (T.endPoint (e (inl i))).2.2 = 0)
    (h₁ : ∀ i, (T.endPoint (e (inr i))).2.2 = T.height)
    (m₀ : StrictMono fun i => (T.endPoint (e (inl i))).1)
    (m₁ : StrictMono fun i => (T.endPoint (e (inr i))).1) {x : Fin k → Fin n × ZMod 4}
    (hx : ∀ i, out (x i) = true) :
    IsDrawn edge out front [] (List.ofFn fun i => arcName edge x (e (inl i)))
      (List.ofFn fun i => arcName edge x (e (inr i))) := by
  obtain ⟨hT, hc⟩ := generic_of_plane hT
  refine ⟨a, b, k, 0, arcsCode e, arcsOrientation e,
    Sum.elim (fun x => x.1.elim0) fun p => arcName edge x (e p), T, ⟨?_, ?_, fun c => c.elim0,
      fun c => c.elim0⟩, ⟨hT, Sum.elim (fun x => x.1.elim0) fun p => inl (e p).1,
      Sum.elim (fun x => x.1.elim0) fun p => if (e p).2 then 1 else 0, fun x => x.1.elim0, ?_,
      fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_, ?_, m₀, ?_, ?_, m₁, ?_, ?_, ?_⟩,
    rfl, rfl, rfl⟩
  · rintro (x | p)
    · exact x.1.elim0
    · show arcName edge x (e (e.symm ((e p).1, !(e p).2))) = edge (arcName edge x (e p))
      rw [e.apply_symm_apply]
      cases h : (e p).2 <;> simp [arcName, h, hee]
  · rintro (x | p)
    · exact x.1.elim0
    · show (!(e p).2) = out (arcName edge x (e p))
      cases h : (e p).2 <;> simp [arcName, h, hout, hx]
  · rintro (x | p)
    · exact x.1.elim0
    · show (if (e p).2 then (1 : ℝ) else 0) ∈ _
      split_ifs <;> simp
  · rw [hc]
    exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun x hx => absurd hx (notMem_empty x)⟩
  · exact fun i => ⟨e (inl i), rfl, rfl, rfl, h₀ i⟩
  · intro q hq
    rcases h : e.symm q with i | i
    · exact ⟨i, congrArg T.endPoint ((e.symm_apply_eq.1 h).symm)⟩
    · have := h₁ i
      rw [← e.symm_apply_eq.1 h, hq] at this
      exact absurd this T.height_pos.ne
  · exact fun i => ⟨e (inr i), rfl, rfl, rfl, h₁ i⟩
  · intro q hq
    rcases h : e.symm q with i | i
    · have := h₀ i
      rw [← e.symm_apply_eq.1 h, hq] at this
      exact absurd this T.height_pos.ne'
    · exact ⟨i, congrArg T.endPoint ((e.symm_apply_eq.1 h).symm)⟩
  · rintro (x | p) hp
    · exact x.1.elim0
    · have h2 : (!(e p).2) = true := hp
      have hp' : (e p).2 = false := by simpa using h2
      refine ⟨1, one_pos, ?_, ?_, fun θ _ => by rw [hc]; exact notMem_empty _⟩
      · show (inl (e (e.symm ((e p).1, !(e p).2))).1 : Fin k ⊕ Fin 0) = inl (e p).1
        rw [e.apply_symm_apply]
      · show (if (e (e.symm ((e p).1, !(e p).2))).2 then (1 : ℝ) else 0) =
          (if (e p).2 then (1 : ℝ) else 0) + 1
        rw [e.apply_symm_apply, hp']
        simp
  · exact (Nat.card_of_isEmpty).symm

/-- No strand at all. -/
theorem isDrawn_nil (hee : ∀ x, edge (edge x) = x) (hout : ∀ x, out (edge x) = !out x) :
    IsDrawn edge out front [] [] [] :=
  isDrawn_of_arcs hee hout (a := 0) (b := 0) (k := 0) (T := strands [])
    (fun i => i.elim0) (Equiv.equivOfIsEmpty _ _) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (x := fun i => i.elim0)
    fun i => i.elim0

/-- The end with the name `y` or its partner at which an arc with these names starts. -/
theorem out_start (hout : ∀ x, out (edge x) = !out x) (y : Fin n × ZMod 4) :
    out (if out y then y else edge y) = true := by
  cases h : out y <;> simp [h, hout]

/-- The names of the two ends of an arc, one of which is named `y`. -/
theorem arcName_start (hee : ∀ x, edge (edge x) = x) (y : Fin n × ZMod 4) (i : Fin 1) (s : Bool) :
    arcName edge (fun _ : Fin 1 => if out y then y else edge y) (i, s) =
      if s = out y then edge y else y := by
  cases s <;> cases out y <;> simp [arcName, hee]

/-- A vertical strand. -/
theorem isDrawn_strand (hee : ∀ x, edge (edge x) = x) (hout : ∀ x, out (edge x) = !out x)
    (y : Fin n × ZMod 4) : IsDrawn edge out front [] [edge y] [y] := by
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 1 × Bool :=
    { toFun := Sum.elim (fun i => (i, out y)) fun i => (i, !out y)
      invFun := fun x => if x.2 = out y then inl x.1 else inr x.1
      left_inv := by
        generalize out y = s
        revert s
        decide
      right_inv := by
        generalize out y = s
        revert s
        decide }
  have key := isDrawn_of_arcs (front := front) hee hout (T := strands [out y])
    (fun _ _ => rfl) e ?_ ?_ ?_ ?_ (x := fun _ => if out y then y else edge y)
    fun _ => out_start hout y
  · simpa [e, arcName_start hee] using key
  · intro i
    obtain rfl := Subsingleton.elim i 0
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (strands_arc_bottom [out y] 0)
  · intro i
    obtain rfl := Subsingleton.elim i 0
    have h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (strands_arc_top [out y] 0)
    refine Eq.trans ?_ h
    show ((strands [out y]).arc 0 (if (!out y) = true then 1 else 0)).2.2 =
      ((strands [out y]).arc 0 (if out y = true then 0 else 1)).2.2
    cases out y <;> rfl
  · exact fun i j h => absurd h (by simp [Subsingleton.elim i j])
  · exact fun i j h => absurd h (by simp [Subsingleton.elim i j])

/-- Vertical strands side by side. -/
theorem isDrawn_strands (hee : ∀ x, edge (edge x) = x) (hout : ∀ x, out (edge x) = !out x)
    (L : List (Fin n × ZMod 4)) : IsDrawn edge out front [] (L.map edge) L := by
  induction L with
  | nil => exact isDrawn_nil hee hout
  | cons y L ih => exact (isDrawn_strand hee hout y).beside ih

/-- An arc with both ends on the top line. -/
theorem isDrawn_cup (hee : ∀ x, edge (edge x) = x) (hout : ∀ x, out (edge x) = !out x)
    (y : Fin n × ZMod 4) : IsDrawn edge out front [] [] [y, edge y] := by
  let e : Fin 0 ⊕ Fin 2 ≃ Fin 1 × Bool :=
    { toFun := Sum.elim (fun i => i.elim0) fun i => (0, if i = 0 then !out y else out y)
      invFun := fun x => inr (if x.2 = out y then 1 else 0)
      left_inv := by
        generalize out y = s
        revert s
        decide
      right_inv := by
        generalize out y = s
        revert s
        decide }
  have hend : ∀ i : Fin 2, (cup (out y)).endPoint (0, if i = 0 then !out y else out y) =
      (1 / 2 + ((i : ℕ) : ℝ), 0, 1) := by
    intro i
    show Curve.directed (out y) (Curve.bendArc (1 / 2) 1 true) _ = _
    generalize out y = s
    fin_cases i <;> cases s <;> simp [Curve.directed, Curve.bendArc_zero, Curve.bendArc_one]
  have key := isDrawn_of_arcs (front := front) hee hout (T := cup (out y)) (fun _ _ => rfl) e
    ?_ ?_ ?_ ?_ (x := fun _ => if out y then y else edge y) fun _ => out_start hout y
  · simpa [e, arcName_start hee] using key
  · exact fun i => i.elim0
  · exact fun i => congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hend i)
  · exact fun i => i.elim0
  · intro i j hij
    show ((cup (out y)).endPoint (0, if i = 0 then !out y else out y)).1 <
      ((cup (out y)).endPoint (0, if j = 0 then !out y else out y)).1
    rw [hend, hend]
    simpa using hij

/-- An arc with both ends on the bottom line. -/
theorem isDrawn_cap (hee : ∀ x, edge (edge x) = x) (hout : ∀ x, out (edge x) = !out x)
    (y : Fin n × ZMod 4) : IsDrawn edge out front [] [y, edge y] [] := by
  let e : Fin 2 ⊕ Fin 0 ≃ Fin 1 × Bool :=
    { toFun := Sum.elim (fun i => (0, if i = 0 then !out y else out y)) fun i => i.elim0
      invFun := fun x => inl (if x.2 = out y then 1 else 0)
      left_inv := by
        generalize out y = s
        revert s
        decide
      right_inv := by
        generalize out y = s
        revert s
        decide }
  have hend : ∀ i : Fin 2, (cap (out y)).endPoint (0, if i = 0 then !out y else out y) =
      (1 / 2 + ((i : ℕ) : ℝ), 0, 0) := by
    intro i
    show Curve.directed (out y) (Curve.bendArc (1 / 2) 1 false) _ = _
    generalize out y = s
    fin_cases i <;> cases s <;> simp [Curve.directed, Curve.bendArc_zero, Curve.bendArc_one]
  have key := isDrawn_of_arcs (front := front) hee hout (T := cap (out y)) (fun _ _ => rfl) e
    ?_ ?_ ?_ ?_ (x := fun _ => if out y then y else edge y) fun _ => out_start hout y
  · simpa [e, arcName_start hee] using key
  · exact fun i => congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hend i)
  · exact fun i => i.elim0
  · intro i j hij
    show ((cap (out y)).endPoint (0, if i = 0 then !out y else out y)).1 <
      ((cap (out y)).endPoint (0, if j = 0 then !out y else out y)).1
    rw [hend, hend]
    simpa using hij
  · exact fun i => i.elim0

/-! ### A crossing -/

/-- The code of one crossing; its darts `0`, `1`, `2`, `3` lead to the lower left, the lower right,
the upper right and the upper left end point. -/
def crossCode (s : Bool) : RawPD 2 2 where
  numCrossings := 1
  edge
    | inl (_, 0) => inr (inl 0)
    | inl (_, 1) => inr (inl 1)
    | inl (_, 2) => inr (inr 1)
    | inl (_, 3) => inr (inr 0)
    | inr (inl 0) => inl (0, 0)
    | inr (inl 1) => inl (0, 1)
    | inr (inr 1) => inl (0, 2)
    | inr (inr 0) => inl (0, 3)
  edge_edge := by decide
  edge_ne := by decide
  oddOver _ := s
  loops := 0

/-- Both strands of the crossing run upwards. -/
def crossOrientation (s : Bool) : (crossCode s).Orientation where
  out
    | inl (_, j) => decide (j = 2 ∨ j = 3)
    | inr (inl _) => true
    | inr (inr _) => false
  out_edge := by
    show ∀ d : (Fin 1 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2), _
    decide +revert
  out_opp := by
    show ∀ x : Fin 1 × ZMod 4, _
    decide +revert
  loopDir := fun x => x.elim0

/-- The names of the darts of a crossing, from the name `(c, i)` of its dart `0`. -/
def crossName (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (c : Fin n) (i : ZMod 4) :
    (Fin 1 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Fin n × ZMod 4
  | inl (_, j) => (c, i + j)
  | inr (inl 0) => edge (c, i)
  | inr (inl 1) => edge (c, i + 1)
  | inr (inr 0) => edge (c, i + 3)
  | inr (inr 1) => edge (c, i + 2)

/-- The strands on which the darts of the crossing sit. -/
def crossComp : (Fin 1 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Fin 2 ⊕ Fin 0
  | inl (_, j) => inl (if j = 0 ∨ j = 2 then 0 else 1)
  | inr (inl j) => inl j
  | inr (inr j) => inl j.rev

/-- The heights at which they sit. -/
noncomputable def crossPar : (Fin 1 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ℝ
  | inl _ => 1 / 2
  | inr (inl _) => 0
  | inr (inr _) => 1

/-- The elementary crossing has one crossing. -/
theorem crossings_crossing_up (s : Bool) : (crossing s true true).crossings = {(1, 1 / 2)} := by
  ext x
  rw [(crossing_isGraphOf s).mem_crossings, mem_singleton_iff]
  refine ⟨fun ⟨i, j, hij, _, hi, hj⟩ => ?_, ?_⟩
  · have ht := (crossingX_eq_iff hij).1 (hi.trans hj.symm)
    exact Prod.ext (by rw [← hi, ht, crossingX_half]) ht
  · rintro rfl
    exact ⟨0, 1, by decide, by norm_num, crossingX_half 0, crossingX_half 1⟩

/-- A crossing with both strands directed upwards. -/
theorem isDrawn_crossing_up (hee : ∀ x, edge (edge x) = x) (hout : ∀ x, out (edge x) = !out x)
    {c : Fin n} (hopp : ∀ i, out (c, i + 2) = !out (c, i)) {i : ZMod 4}
    (h₀ : out (c, i) = false) (h₁ : out (c, i + 1) = false) :
    IsDrawn edge out front [c] [edge (c, i), edge (c, i + 1)]
      [edge (c, i + 3), edge (c, i + 2)] := by
  have h₂ : out (c, i + 2) = true := by rw [hopp, h₀]; rfl
  have h₃ : out (c, i + 3) = true := by
    rw [show i + 3 = i + 1 + 2 by ring, hopp, h₁]
    rfl
  set s := front (c, i + 1) with hs
  have hT : ∀ (j : Fin 2) (t : ℝ), (crossing (!s) true true).arc j t =
      (crossingX j t, crossingY (crossSign !s) j t, t) := crossing_isGraphOf _
  have hx : crossingX 0 0 = 1 / 2 ∧ crossingX 1 0 = 3 / 2 ∧ crossingX 0 1 = 3 / 2 ∧
      crossingX 1 1 = 1 / 2 := by
    have e0 : Curve.smoothStep 0 = 0 := Curve.smoothStep_of_le (by norm_num)
    have e1 : Curve.smoothStep 1 = 1 := Curve.smoothStep_of_ge (by norm_num)
    simp only [crossingX, e0, e1]
    norm_num
  refine ⟨2, 2, 2, 0, crossCode s, crossOrientation s, crossName edge c i,
    crossing (!s) true true, ⟨?_, ?_, ?_, ?_⟩, ⟨hasGenericProjection_crossing_directed _ _ _,
      crossComp, crossPar, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro (⟨x, j⟩ | j | j)
    · fin_cases j
      · exact congrArg (fun k => edge (c, k)) (add_zero i).symm
      all_goals rfl
    · fin_cases j
      · exact (congrArg (fun k => (c, k)) (add_zero i)).trans (hee _).symm
      · exact (hee _).symm
    · fin_cases j
      all_goals exact (hee _).symm
  · rintro (⟨x, j⟩ | j | j)
    · fin_cases j
      · exact (h₀ ▸ congrArg (fun k => out (c, k)) (add_zero i)).symm
      · exact h₁.symm
      · exact h₂.symm
      · exact h₃.symm
    · fin_cases j
      · exact ((hout _).trans (congrArg _ h₀)).symm
      · exact ((hout _).trans (congrArg _ h₁)).symm
    · fin_cases j
      · exact ((hout _).trans (congrArg _ h₃)).symm
      · exact ((hout _).trans (congrArg _ h₂)).symm
  · intro x j
    simp [crossName]
  · exact fun _ => rfl
  · rintro ⟨x, j⟩
    refine ⟨?_, rfl⟩
    fin_cases j <;> rfl
  · rintro (x | j | j)
    · show (1 / 2 : ℝ) ∈ _
      norm_num
    · show (0 : ℝ) ∈ _
      norm_num
    · show (1 : ℝ) ∈ _
      norm_num
  · intro x
    show (crossing (!s) true true).arc 0 (1 / 2) ≠ (crossing (!s) true true).arc 1 (1 / 2) ∧
      proj ((crossing (!s) true true).arc 0 (1 / 2)) =
        proj ((crossing (!s) true true).arc 1 (1 / 2))
    rw [crossing_arc_zero_half, crossing_arc_one_half]
    refine ⟨fun e => crossSign_ne_neg (!s) ?_, rfl⟩
    have e' : crossSign (!s) / 4 = -crossSign (!s) / 4 :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    linarith
  · intro x
    show s = true ↔ InFront ((crossing (!s) true true).arc 1 (1 / 2))
      ((crossing (!s) true true).arc 0 (1 / 2))
    rw [crossing_arc_zero_half, crossing_arc_one_half]
    cases s <;> norm_num [InFront, proj, crossSign]
  · intro x
    refine iff_of_true rfl ?_
    show 0 < det2 (proj (deriv ((crossing (!s) true true).arc 0) (1 / 2)))
      (proj (deriv ((crossing (!s) true true).arc 1) (1 / 2)))
    rw [deriv_crossing_arc_zero_half, deriv_crossing_arc_one_half]
    norm_num [proj, det2]
  · rw [crossings_crossing_up]
    have e : proj ((crossing (!s) true true).arc 0 (1 / 2)) = (1, 1 / 2) := by
      rw [crossing_arc_zero_half]
      rfl
    exact ⟨fun _ _ => e, fun x _ y _ _ => Subsingleton.elim (α := Fin 1) x y,
      fun y hy => ⟨(0 : Fin 1), mem_univ _, e.trans hy.symm⟩⟩
  · exact fun j => ⟨(j, false), rfl, rfl, rfl, by rw [endPoint_false, hT]⟩
  · intro p q hpq
    have hp : p = 0 := by omega
    have hq : q = 1 := by omega
    subst hp hq
    show ((crossing (!s) true true).arc 0 0).1 < ((crossing (!s) true true).arc 1 0).1
    rw [hT, hT, hx.1, hx.2.1]
    norm_num
  · rintro ⟨j, b⟩ hj
    cases b
    · exact ⟨j, rfl⟩
    · rw [endPoint_true, hT] at hj
      exact absurd hj one_ne_zero
  · exact fun j => ⟨(j.rev, true), rfl, rfl, rfl, by rw [endPoint_true, hT]; rfl⟩
  · intro p q hpq
    have hp : p = 0 := by omega
    have hq : q = 1 := by omega
    subst hp hq
    show ((crossing (!s) true true).arc 1 1).1 < ((crossing (!s) true true).arc 0 1).1
    rw [hT, hT, hx.2.2.1, hx.2.2.2]
    norm_num
  · rintro ⟨j, b⟩ hj
    cases b
    · rw [endPoint_false, hT] at hj
      exact absurd hj zero_ne_one
    · exact ⟨j.rev, congrArg (fun q => (crossing (!s) true true).arc q 1) (Fin.rev_rev j)⟩
  · have hcr : ∀ (q : Fin 2) (t : ℝ), t ≠ 1 / 2 →
        proj ((crossing (!s) true true).arc q t) ∉ (crossing (!s) true true).crossings := by
      intro q t ht h
      rw [crossings_crossing_up, hT] at h
      exact ht (congrArg Prod.snd h)
    rintro (⟨x, j⟩ | j | j) hd
    · have hj : j = 2 ∨ j = 3 := of_decide_eq_true hd
      rcases hj with rfl | rfl
      all_goals
        refine ⟨1 / 2, by norm_num, rfl, ?_, fun θ hθ => hcr _ _ ?_⟩
        · show (1 : ℝ) = 1 / 2 + 1 / 2
          norm_num
        · show (1 / 2 + θ : ℝ) ≠ 1 / 2
          linarith [hθ.1]
    · refine ⟨1 / 2, by norm_num, ?_, ?_, fun θ hθ => hcr j (0 + θ) ?_⟩
      · fin_cases j <;> rfl
      · show crossPar ((crossCode s).edge (inr (inl j))) = 0 + 1 / 2
        fin_cases j <;> simp [crossCode, crossPar]
      · intro h
        linarith [hθ.2]
    · exact absurd hd Bool.false_ne_true
  · exact (Nat.card_of_isEmpty).symm
  · rfl
  · rfl
  · rfl

/-- **A crossing**, its lower left dart being any of the four. -/
theorem isDrawn_crossing (hee : ∀ x, edge (edge x) = x) (hout : ∀ x, out (edge x) = !out x)
    {c : Fin n} (hopp : ∀ i, out (c, i + 2) = !out (c, i)) (i : ZMod 4) :
    IsDrawn edge out front [c] [edge (c, i), edge (c, i + 1)]
      [edge (c, i + 3), edge (c, i + 2)] := by
  obtain ⟨j, h₀, h₁⟩ : ∃ j, out (c, j) = false ∧ out (c, j + 1) = false := by
    have e2 := hopp 0
    have e3 := hopp 1
    cases h0 : out (c, 0) <;> cases h1 : out (c, 1) <;> rw [h0] at e2 <;> rw [h1] at e3
    exacts [⟨0, h0, h1⟩, ⟨3, e3, h0⟩, ⟨1, h1, e2⟩, ⟨2, e2, e3⟩]
  have key : ∀ m : ℕ, IsDrawn edge out front [c] [edge (c, j + m), edge (c, j + m + 1)]
      [edge (c, j + m + 3), edge (c, j + m + 2)] := by
    intro m
    induction m with
    | zero => simpa using isDrawn_crossing_up (front := front) hee hout hopp h₀ h₁
    | succ m ih =>
      have e1 : j + ((m + 1 : ℕ) : ZMod 4) = j + m + 1 := by push_cast; ring
      have e2 : j + (m : ZMod 4) + 1 + 1 = j + m + 2 := by ring
      have e3 : j + (m : ZMod 4) + 1 + 2 = j + m + 3 := by ring
      have e4 : j + (m : ZMod 4) + 1 + 3 = j + m := by
        rw [add_assoc, show (1 + 3 : ZMod 4) = 0 by decide, add_zero]
      rw [e1, e2, e3, e4]
      generalize j + (m : ZMod 4) = i at ih ⊢
      have strand := isDrawn_strand (front := front) hee hout
      have l₁ := (isDrawn_cup (front := front) hee hout (edge (c, i))).beside
        ((strand (c, i + 1)).beside (strand (c, i + 2)))
      have l₂ := (strand (edge (c, i))).beside (ih.beside (strand (c, i + 2)))
      have l₃ := (strand (edge (c, i))).beside ((strand (edge (c, i + 3))).beside
        (isDrawn_cap (front := front) hee hout (c, i + 2)))
      simp only [hee, List.nil_append, List.append_nil, List.cons_append] at l₁ l₂ l₃
      have l₁₂ := l₁.stack hee hout (cs₂ := [c]) (by simpa [hee] using l₂)
      exact l₁₂.stack hee hout (cs₂ := []) (by simpa [hee] using l₃)
  have := key (i - j).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

end Checks.PlanarTangleCode
