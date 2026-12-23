/-
The graph planar algebra in the basis with half of the marked points below.
-/
import Canon.PlanarAlgebra.GraphPlanarAlgebra
import Canon.PlanarAlgebra.Shaded.Subfactor

/-!
# Elementary tangles in the graph planar algebra

Jones and Penneys draw the discs of a tangle with half of the marked points on the top and half on
the bottom, and compute the elementary tangles in the basis of loops.  The discs of
`BipartiteMultigraph.planarAlgebra` have all their points on the top.  The two bases differ by the
factor `(λ(base) / λ(middle)) ^ (1 / 2)`.  Here four elementary tangles are computed in the
rescaled basis, for every finite graph and all positive weights; the coefficients are those of the
source.

A function on the loops of one length is read as a function on all rows, zero off the loops.

## Main results

* `Checks.HalfTop.coeff_incl`, `Checks.HalfTop.coeff_addFirst`: a strand on the right, or on the
  left, of a disc adds an edge which is run through back and forth, without a factor.
* `Checks.HalfTop.coeff_closeLast`, `Checks.HalfTop.coeff_closeFirst`: closing the last, or the
  first, strand of a disc removes such an edge, and the factor is the weight of the vertex inside
  over that of the vertex outside.
-/

open ShadedPlanar BipartiteMultigraph

namespace Checks.HalfTop

universe u

variable {V : Type u} [Fintype V] {G : BipartiteMultigraph V} (lam : V → ℝ)

/-- The coefficient of a function on the loops of length `2 * n` at a loop, in the basis with half
of the points on the bottom: the loop is rescaled by the square root of the weight of its base over
that of its middle vertex. -/
noncomputable def coeff {s : Bool} {n : ℕ} (f : G.Loop (s, n) → ℂ) (r : G.Row) : ℂ :=
  (Real.sqrt (lam r.1 / lam (vertexAt r n)) : ℂ) * extend f r

omit [Fintype V] in
/-- The extension by zero of a function on loops has the value of the function at each loop. -/
theorem extend_of_isLoop {c : Colour} (f : G.Loop c → ℂ) {r : G.Row} (h : G.IsLoop c r) :
    extend f r = f ⟨r, h⟩ :=
  dif_pos h

omit [Fintype V] in
/-- The square roots of the quotients `λ(a) / λ(b)` and `λ(b) / λ(c)` of positive weights multiply
to that of `λ(a) / λ(c)`. -/
theorem sqrt_div_mul_sqrt_div (hlam : IsSpinVector lam) (a b c : V) :
    (Real.sqrt (lam a / lam b) : ℂ) * (Real.sqrt (lam b / lam c) : ℂ) =
      (Real.sqrt (lam a / lam c) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_pos (hlam a) (hlam b)).le,
    div_mul_div_cancel₀ (hlam b).ne']

omit [Fintype V] in
/-- The square root of the quotient `λ(a) / λ(b)` of positive weights has this quotient as its
square. -/
theorem sqrt_mul_sqrt_div (hlam : IsSpinVector lam) (a b : V) :
    (Real.sqrt (lam a / lam b) : ℂ) * (Real.sqrt (lam a / lam b) : ℂ) = (lam a / lam b : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_pos (hlam a) (hlam b)).le, Complex.ofReal_div]

omit [Fintype V] in
/-- The vertex after a list of edges of a path. -/
theorem vertexAt_append_cons (v : V) (α : List G.Dart) (d : G.Dart) (β : List G.Dart) :
    vertexAt (v, α ++ d :: β) (α.length + 1) = d.dst := by
  simp [vertexAt, List.take_append]

omit [Fintype V] in
/-- In a path the vertex before an edge is the source of the edge. -/
theorem vertexAt_of_isPath {v w : V} {α : List G.Dart} {d : G.Dart} {β : List G.Dart}
    (h : IsPath v (α ++ d :: β) w) : vertexAt (v, α ++ d :: β) α.length = d.src := by
  induction α generalizing v with
  | nil => exact h.1.symm
  | cons c α ih =>
    rw [← ih h.2]
    rcases α with - | ⟨a, α⟩ <;> simp [vertexAt, List.getLast?_cons]

omit [Fintype V] in
/-- The vertex after all edges of a path is its end. -/
theorem vertexAt_length_of_isPath {v w : V} {l : List G.Dart} (h : IsPath v l w) :
    vertexAt (v, l) l.length = w := by
  induction l generalizing v with
  | nil => exact h
  | cons d l ih =>
    rw [← ih h.2]
    cases l <;> simp [vertexAt, List.getLast?_cons]

omit [Fintype V] in
/-- The vertices of a path do not change when its first edge is left out. -/
theorem vertexAt_cons_append (v : V) (d : G.Dart) (γ : List G.Dart) (e : G.Dart) {n : ℕ}
    (hn : n ≤ γ.length) : vertexAt (v, d :: γ ++ [e]) (n + 1) = vertexAt (d.dst, γ) n := by
  have h : (d :: γ ++ [e]).take (n + 1) = d :: γ.take n := by
    rw [List.cons_append, List.take_succ_cons, List.take_append_of_le_length hn]
  simp only [vertexAt, h, List.getLast?_cons]
  cases (γ.take n).getLast? <;> rfl

/-- The state sum of one disc with all its strands going straight up. -/
theorem stateSum_disc {c : Colour} (x : G.Loop c → ℂ) {r : G.Row} (hr : r.2.length = 2 * c.2) :
    stateSum (X := fun _ : Unit => c) lam (fun _ => x) [Slice.disc 0 ()] r = extend x r := by
  obtain ⟨v, l⟩ := r
  simp [stateSum, sliceStep, vertexAt, hr.symm]

open Classical in
/-- **A strand on the right of a disc** doubles an edge in the middle of the loop, without a
factor. -/
theorem coeff_incl (hlam : IsSpinVector lam) {s : Bool} {n : ℕ} (x : G.Loop (s, n) → ℂ) {v : V}
    {α β : List G.Dart} {d e : G.Dart} (hα : α.length = n)
    (h : G.IsLoop (s, n + 1) (v, α ++ d :: e :: β)) :
    coeff lam ((G.planarAlgebra lam hlam).incl x) (v, α ++ d :: e :: β) =
      if e = d.rev then coeff lam x (v, α ++ β) else 0 := by
  have hl : (α ++ β).length = 2 * n := by
    have := h.2.1
    simp at this ⊢
    omega
  have h1 : (G.planarAlgebra lam hlam).incl x ⟨_, h⟩ =
      if e = d.rev then (Real.sqrt (lam d.dst / lam d.src) : ℂ) * extend x (v, α ++ β) else 0 := by
    show stateSum (X := fun _ : Unit => ((s, n) : Colour)) lam (fun _ => x)
      [Slice.disc 0 (), Slice.min n] (v, α ++ d :: e :: β) = _
    rw [← stateSum_disc (c := (s, n)) lam x hl]
    simp only [stateSum, List.foldl_cons, List.foldl_nil]
    generalize sliceStep lam _ (Slice.disc 0 ()) _ = Ψ
    simp [sliceStep, ← hα]
  have h2 : vertexAt (v, α ++ d :: e :: β) (n + 1) = d.dst :=
    hα ▸ vertexAt_append_cons v α d (e :: β)
  have h3 : vertexAt (v, α ++ β) n = d.src := by
    rw [← vertexAt_of_isPath h.2.2]
    simp [vertexAt, hα.symm]
  rw [coeff, extend_of_isLoop _ h, h1, mul_ite, mul_zero, ← mul_assoc, h2,
    sqrt_div_mul_sqrt_div lam hlam, coeff, h3]

/-- The tangle which closes the last strand of a disc on its right. -/
def closeLast (s : Bool) (n : ℕ) : Picture (fun _ : Unit => ((s, n + 1) : Colour)) (s, n) where
  word := [Slice.disc 0 (), Slice.max n]
  valid := ⟨⟨Nat.le_refl 0, by simp [shade]⟩,
    by simp [Slice.Fits, Slice.inp, Slice.out]; omega,
    by simp [Valid, Slice.inp, Slice.out]; omega⟩
  nodup := by simp [discs_cons, discs_nil, Slice.name?]
  mem _ := by simp [discs_cons, Slice.name?]

/-- **Closing the last strand of a disc** removes an edge which is run through back and forth in
the middle of the loop, with the weight of the vertex inside over that outside as factor. -/
theorem coeff_closeLast (hlam : IsSpinVector lam) {s : Bool} {n : ℕ} (x : G.Loop (s, n + 1) → ℂ)
    {v u : V} {α β : List G.Dart} (hα : α.length = n) (h : G.IsLoop (s, n) (v, α ++ β))
    (hu : vertexAt (v, α ++ β) n = u) :
    coeff lam ((G.planarAlgebra lam hlam).act (closeLast s n) fun _ => x) (v, α ++ β) =
      ∑ e : Σ w : V, Fin (G.adj u w), (lam e.1 / lam u : ℂ) *
        coeff lam x (v, α ++ ⟨u, e.1, e.2⟩ :: Dart.rev ⟨u, e.1, e.2⟩ :: β) := by
  have hl : (α ++ β).length = 2 * n := h.2.1
  have h1 : (G.planarAlgebra lam hlam).act (closeLast s n) (fun _ => x) ⟨_, h⟩ =
      ∑ e : Σ w : V, Fin (G.adj u w), (Real.sqrt (lam e.1 / lam u) : ℂ) *
        extend x (v, α ++ ⟨u, e.1, e.2⟩ :: Dart.rev ⟨u, e.1, e.2⟩ :: β) := by
    show stateSum (X := fun _ : Unit => ((s, n + 1) : Colour)) lam (fun _ => x)
      [Slice.disc 0 (), Slice.max n] (v, α ++ β) = _
    simp only [stateSum, List.foldl_cons, List.foldl_nil]
    have hΨ := fun r hr => stateSum_disc (c := (s, n + 1)) lam x (r := r) hr
    simp only [stateSum, List.foldl_cons, List.foldl_nil] at hΨ
    generalize sliceStep lam _ (Slice.disc 0 ()) _ = Ψ at hΨ ⊢
    subst hu
    simp only [sliceStep]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hΨ _ (by simp at hl ⊢; omega)]
    simp [← hα]
  have h2 : ∀ e : Σ w : V, Fin (G.adj u w),
      vertexAt (v, α ++ (⟨u, e.1, e.2⟩ : G.Dart) :: Dart.rev ⟨u, e.1, e.2⟩ :: β) (n + 1) = e.1 :=
    fun e => hα ▸ vertexAt_append_cons v α _ _
  rw [coeff, extend_of_isLoop _ h, h1, hu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [coeff, h2, ← sqrt_div_mul_sqrt_div lam hlam v e.1 u, ← sqrt_mul_sqrt_div lam hlam e.1 u]
  ring

/-- The tangle which adds a strand on the left of a disc: the distinguished interval of the disc
lies between its first point and this strand. -/
def addFirst (s : Bool) (n : ℕ) : Picture (fun _ : Unit => ((!s, n) : Colour)) (s, n + 1) where
  word := [Slice.min 0, Slice.disc 1 ()]
  valid := ⟨Nat.le_refl 0, ⟨by simp [Slice.inp, Slice.out], by simp [shade]⟩,
    by simp [Valid, Slice.inp, Slice.out]; omega⟩
  nodup := by simp [discs_cons, discs_nil, Slice.name?]
  mem _ := by simp [discs_cons, Slice.name?]

open Classical in
/-- The state sum of a disc with one strand around it. -/
theorem stateSum_min_disc {c : Colour} (x : G.Loop c → ℂ) {v : V} {γ : List G.Dart} (d e : G.Dart)
    (hγ : γ.length = 2 * c.2) :
    stateSum (X := fun _ : Unit => c) lam (fun _ => x) [Slice.min 0, Slice.disc 1 ()]
      (v, d :: γ ++ [e]) =
      extend x (d.dst, γ) * if e = d.rev then (Real.sqrt (lam d.dst / lam d.src) : ℂ) else 0 := by
  simp [stateSum, sliceStep, vertexAt, ← hγ, Nat.add_comm 1]

open Classical in
/-- **A strand on the left of a disc** adds one edge, run through back and forth, at the ends of
the loop, without a factor. -/
theorem coeff_addFirst (hlam : IsSpinVector lam) {s : Bool} {n : ℕ} (x : G.Loop (!s, n) → ℂ)
    {v : V} {γ : List G.Dart} {d e : G.Dart} (h : G.IsLoop (s, n + 1) (v, d :: γ ++ [e])) :
    coeff lam ((G.planarAlgebra lam hlam).act (addFirst s n) fun _ => x) (v, d :: γ ++ [e]) =
      if e = d.rev then coeff lam x (d.dst, γ) else 0 := by
  have hl : γ.length = 2 * n := by
    have := h.2.1
    simp at this
    omega
  have h1 : (G.planarAlgebra lam hlam).act (addFirst s n) (fun _ => x) ⟨_, h⟩ =
      extend x (d.dst, γ) * if e = d.rev then (Real.sqrt (lam d.dst / lam d.src) : ℂ) else 0 :=
    stateSum_min_disc lam x d e hl
  have h2 := vertexAt_cons_append v d γ e (n := n) (by omega)
  have h3 : v = d.src := h.2.2.1.symm
  rw [coeff, extend_of_isLoop _ h, h1, h2, coeff]
  dsimp only
  rw [h3]
  split_ifs
  · rw [← sqrt_div_mul_sqrt_div lam hlam d.dst d.src (vertexAt (d.dst, γ) n)]
    ring
  · rw [mul_zero, mul_zero]

/-- The tangle which closes the first strand of a disc on its left. -/
def closeFirst (s : Bool) (n : ℕ) : Picture (fun _ : Unit => ((!s, n + 1) : Colour)) (s, n) where
  word := [Slice.min 0, Slice.disc 1 (), Slice.max 0, Slice.max (2 * n)]
  valid := ⟨Nat.le_refl 0, ⟨by simp [Slice.inp, Slice.out], by simp [shade]⟩,
    by simp [Slice.Fits, Slice.inp, Slice.out],
    by simp [Slice.Fits, Slice.inp, Slice.out]; omega,
    by simp [Valid, Slice.inp, Slice.out]; omega⟩
  nodup := by simp [discs_cons, discs_nil, Slice.name?]
  mem _ := by simp [discs_cons, Slice.name?]

/-- **Closing the first strand of a disc** removes the first and the last edge of a loop when they
are one edge, with the weight of the base of the loop over that of the new base as factor. -/
theorem coeff_closeFirst (hlam : IsSpinVector lam) {s : Bool} {n : ℕ} (x : G.Loop (!s, n + 1) → ℂ)
    {v : V} {γ : List G.Dart} (h : G.IsLoop (s, n) (v, γ)) :
    coeff lam ((G.planarAlgebra lam hlam).act (closeFirst s n) fun _ => x) (v, γ) =
      ∑ e : Σ w : V, Fin (G.adj v w), (lam e.1 / lam v : ℂ) *
        coeff lam x (e.1, Dart.rev ⟨v, e.1, e.2⟩ :: γ ++ [⟨v, e.1, e.2⟩]) := by
  have hl : γ.length = 2 * n := h.2.1
  have h1 : (G.planarAlgebra lam hlam).act (closeFirst s n) (fun _ => x) ⟨_, h⟩ =
      ∑ e : Σ w : V, Fin (G.adj v w), (lam e.1 / lam v : ℂ) *
        (Real.sqrt (lam e.1 / lam v) : ℂ) *
          extend x (e.1, Dart.rev ⟨v, e.1, e.2⟩ :: γ ++ [⟨v, e.1, e.2⟩]) := by
    -- a loop ends at its base
    have hv : vertexAt (v, γ) (2 * n) = v := hl ▸ vertexAt_length_of_isPath h.2.2
    have key : ∀ e : Σ w : V, Fin (G.adj v w), ∑ f : Σ w : V, Fin (G.adj v w),
        (Real.sqrt (lam f.1 / lam v) : ℂ) *
          stateSum (X := fun _ : Unit => ((!s, n + 1) : Colour)) lam (fun _ => x)
            [Slice.min 0, Slice.disc 1 ()] (v, (⟨v, f.1, f.2⟩ : G.Dart) ::
              (Dart.rev ⟨v, f.1, f.2⟩ :: γ ++ [⟨v, e.1, e.2⟩]) ++ [Dart.rev ⟨v, e.1, e.2⟩]) =
        (Real.sqrt (lam e.1 / lam v) : ℂ) * ((Real.sqrt (lam e.1 / lam v) : ℂ) *
          extend x (e.1, Dart.rev ⟨v, e.1, e.2⟩ :: γ ++ [⟨v, e.1, e.2⟩])) := by
      intro e
      rw [Finset.sum_eq_single e]
      · rw [stateSum_min_disc lam x _ _ (by simp; omega), if_pos rfl]
        ring
      · intro f _ hf
        rw [stateSum_min_disc lam x _ _ (by simp; omega), if_neg, mul_zero, mul_zero]
        intro h'
        have h2 := congrArg Dart.rev h'
        rw [Dart.rev_rev, Dart.rev_rev, Dart.mk.injEq] at h2
        exact hf (Sigma.ext h2.2.1 h2.2.2).symm
      · simp
    let X : Unit → Colour := fun _ => (!s, n + 1)
    show sliceStep (X := X) lam (fun _ => x) (Slice.max (2 * n))
      (sliceStep (X := X) lam (fun _ => x) (Slice.max 0)
        (stateSum (X := X) lam (fun _ => x) [Slice.min 0, Slice.disc 1 ()])) (v, γ) = _
    generalize stateSum lam _ [Slice.min 0, Slice.disc 1 ()] = Ψ at key ⊢
    simp only [sliceStep]
    rw [hv]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hv0 : ∀ l, vertexAt (G := G) (v, l) 0 = v := fun _ => rfl
    rw [hv0, List.take_of_length_le hl.le, List.drop_eq_nil_of_le hl.le, List.append_nil,
      List.take_zero, List.drop_zero, ← sqrt_mul_sqrt_div lam hlam e.1 v, mul_assoc,
      mul_assoc, ← key e]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  have h2 : ∀ e : Σ w : V, Fin (G.adj v w),
      vertexAt (e.1, Dart.rev (⟨v, e.1, e.2⟩ : G.Dart) :: γ ++ [⟨v, e.1, e.2⟩]) (n + 1) =
        vertexAt (v, γ) n := fun e =>
    vertexAt_cons_append _ _ _ _ (by omega)
  rw [coeff, extend_of_isLoop _ h, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [coeff, h2, ← sqrt_div_mul_sqrt_div lam hlam e.1 v (vertexAt (v, γ) n)]
  ring

end Checks.HalfTop
