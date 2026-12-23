import Canon.Lemmas.DrinfeldCategory.AssociatorEval

/-!
# Consequences of the pentagon equation alone

Let `φ` be a group-like series in two letters that satisfies the pentagon equation in the algebra
of horizontal chord diagrams on four strands. Following Furusho, its values at commuting pairs
are `1`, its value does not change when an element that commutes with both arguments is added
to one of them, and the two-cycle relation `φ(b, a) φ(a, b) = 1` holds.

## Main results

* `Associator.eval_eq_one_of_commute`, `Associator.eval_shift_left`,
  `Associator.eval_shift_right`: commuting summands.
* `Associator.eval_mul_eval_swap`: the two-cycle relation.
* `Associator.pentagon_of_perm`: the pentagon equation at four strands in any order.
-/

open PowerSeries ChordDiagram

namespace Associator

section

variable {k : Type*} [CommRing k] {S : Type*} [Ring S] [Algebra k S]
  {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
  (hP : eval Φ (HorizontalAlgebra.chord k (0 : Fin 4) 1 (by decide))
        (HorizontalAlgebra.chord k (1 : Fin 4) 2 (by decide) +
          HorizontalAlgebra.chord k (1 : Fin 4) 3 (by decide)) *
      eval Φ (HorizontalAlgebra.chord k (0 : Fin 4) 2 (by decide) +
          HorizontalAlgebra.chord k (1 : Fin 4) 2 (by decide))
        (HorizontalAlgebra.chord k (2 : Fin 4) 3 (by decide)) =
    eval Φ (HorizontalAlgebra.chord k (1 : Fin 4) 2 (by decide))
        (HorizontalAlgebra.chord k (2 : Fin 4) 3 (by decide)) *
      eval Φ (HorizontalAlgebra.chord k (0 : Fin 4) 1 (by decide) +
          HorizontalAlgebra.chord k (0 : Fin 4) 2 (by decide))
        (HorizontalAlgebra.chord k (1 : Fin 4) 3 (by decide) +
          HorizontalAlgebra.chord k (2 : Fin 4) 3 (by decide)) *
      eval Φ (HorizontalAlgebra.chord k (0 : Fin 4) 1 (by decide))
        (HorizontalAlgebra.chord k (1 : Fin 4) 2 (by decide)))

/-- An algebra map sends the value of a series at two elements to its value at their images. -/
theorem map_eval_pair {T : Type*} [Ring T] [Algebra k T] (f : S →ₐ[k] T)
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (a b : S) :
    PowerSeries.map f.toRingHom (eval Φ a b) = eval Φ (f a) (f b) := by
  ext d
  rw [coeff_map, coeff_eval, coeff_eval]
  have h : f.comp (FreeAlgebra.lift k ![a, b]) = FreeAlgebra.lift k ![f a, f b] :=
    FreeAlgebra.hom_ext (funext fun i => by fin_cases i <;> simp)
  exact AlgHom.congr_fun h _

include hP

/-- The pentagon equation holds for every family of elements with the infinitesimal braid
relations. -/
theorem pentagon_of_family (u : Fin 4 → Fin 4 → S) (hsymm : ∀ i j, u i j = u j i)
    (h4T : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → u i j * (u i l + u j l) = (u i l + u j l) * u i j)
    (hcomm : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      u i j * u l m = u l m * u i j) :
    eval Φ (u 0 1) (u 1 2 + u 1 3) * eval Φ (u 0 2 + u 1 2) (u 2 3) =
      eval Φ (u 1 2) (u 2 3) * eval Φ (u 0 1 + u 0 2) (u 1 3 + u 2 3) *
        eval Φ (u 0 1) (u 1 2) := by
  have h := congrArg
    (PowerSeries.map (HorizontalAlgebra.liftFamily (k := k) u hsymm h4T hcomm).toRingHom) hP
  simpa only [map_mul, map_eval_pair, map_add, HorizontalAlgebra.liftFamily_chord] using h

/-- The pentagon equation with the four strands in the order `p 0, p 1, p 2, p 3`. -/
theorem pentagon_of_perm (u : Fin 4 → Fin 4 → S) (hsymm : ∀ i j, u i j = u j i)
    (h4T : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → u i j * (u i l + u j l) = (u i l + u j l) * u i j)
    (hcomm : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      u i j * u l m = u l m * u i j) (p : Fin 4 → Fin 4) (hp : Function.Injective p) :
    eval Φ (u (p 0) (p 1)) (u (p 1) (p 2) + u (p 1) (p 3)) *
        eval Φ (u (p 0) (p 2) + u (p 1) (p 2)) (u (p 2) (p 3)) =
      eval Φ (u (p 1) (p 2)) (u (p 2) (p 3)) *
        eval Φ (u (p 0) (p 1) + u (p 0) (p 2)) (u (p 1) (p 3) + u (p 2) (p 3)) *
        eval Φ (u (p 0) (p 1)) (u (p 1) (p 2)) :=
  pentagon_of_family hP (fun i j => u (p i) (p j)) (fun _ _ => hsymm _ _)
    (fun _ _ _ h1 h2 h3 => h4T _ _ _ (hp.ne h1) (hp.ne h2) (hp.ne h3))
    (fun _ _ _ _ h1 h2 h3 h4 h5 h6 =>
      hcomm _ _ _ _ (hp.ne h1) (hp.ne h2) (hp.ne h3) (hp.ne h4) (hp.ne h5) (hp.ne h6))

variable (hG : IsGroupLike Φ)
include hG

/-- The value at `(w, 0)` is `1`: the pentagon at one chord between the first two strands. -/
theorem eval_self_zero (w : S) : eval Φ w 0 = 1 := by
  let u : Fin 4 → Fin 4 → S := fun i j => if s(i, j) = s((0 : Fin 4), 1) then w else 0
  have h := pentagon_of_family hP u
    (fun i j => by simp only [u, Sym2.eq_swap (a := i) (b := j)])
    (fun i j l _ _ _ => by
      simp only [u]
      split_ifs <;> simp_all [mul_add, add_mul])
    (fun i j l m _ _ _ _ _ _ => by simp only [u]; split_ifs <;> simp_all)
  simp [u, eval_zero_zero hG.component_zero] at h
  refine eq_one_of_eq_mul_self ?_ h
  rw [coeff_eval, hG.component_zero, map_one]

/-- The value at `(0, w)` is `1`: the pentagon at one chord between the last two strands. -/
theorem eval_zero_self (w : S) : eval Φ 0 w = 1 := by
  let u : Fin 4 → Fin 4 → S := fun i j => if s(i, j) = s((2 : Fin 4), 3) then w else 0
  have h := pentagon_of_family hP u
    (fun i j => by simp only [u, Sym2.eq_swap (a := i) (b := j)])
    (fun i j l _ _ _ => by
      simp only [u]
      split_ifs <;> simp_all [mul_add, add_mul])
    (fun i j l m _ _ _ _ _ _ => by simp only [u]; split_ifs <;> simp_all)
  simp [u, eval_zero_zero hG.component_zero] at h
  refine eq_one_of_eq_mul_self ?_ h
  rw [coeff_eval, hG.component_zero, map_one]

/-- The value at a commuting pair is `1`. -/
theorem eval_eq_one_of_commute {a b : S} (h : Commute a b) : eval Φ a b = 1 := by
  have h' := hG.eval_add_add (x := a) (y := 0) (w := 0) (w' := b) (Commute.zero_right a) h
    (Commute.zero_left 0) (Commute.zero_left b)
  rwa [add_zero, zero_add, eval_self_zero hP hG, eval_zero_self hP hG, one_mul] at h'

/-- Adding to the first argument an element that commutes with both changes nothing. -/
theorem eval_shift_left {a b c : S} (ha : Commute a c) (hb : Commute b c) :
    eval Φ (a + c) b = eval Φ a b := by
  have h' := hG.eval_add_add (x := a) (y := b) (w := c) (w' := 0) ha (Commute.zero_right a) hb
    (Commute.zero_right b)
  rwa [add_zero, eval_self_zero hP hG, mul_one] at h'

/-- Adding to the second argument an element that commutes with both changes nothing. -/
theorem eval_shift_right {a b c : S} (ha : Commute a c) (hb : Commute b c) :
    eval Φ a (b + c) = eval Φ a b := by
  have h' := hG.eval_add_add (x := a) (y := b) (w := 0) (w' := c) (Commute.zero_right a) ha
    (Commute.zero_right b) hb
  rwa [add_zero, eval_zero_self hP hG, mul_one] at h'

/-- The two-cycle relation: the pentagon at the family `t₁₂ = t₃₄ = a`, `t₁₄ = t₂₃ = b`,
`t₁₃ = t₂₄ = -a - b`. -/
theorem eval_mul_eval_swap (a b : S) : eval Φ b a * eval Φ a b = 1 := by
  let c : S := -a - b
  let u : Fin 4 → Fin 4 → S := ![![0, a, c, b], ![a, 0, b, c], ![c, b, 0, a], ![b, c, a, 0]]
  have h := pentagon_of_family hP u
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
    (fun i j l hij hil hjl => by
      have hs : u i l + u j l = -(u i j) := by
        fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all [u, c] <;> abel
      rw [hs, mul_neg, neg_mul])
    (fun i j l m hij hlm h1 h2 h3 h4 => by
      have hs : u l m = u i j := by
        fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> simp_all [u]
      rw [hs])
  have e1 : b + c = -a := by simp only [c]; abel
  have e2 : a + c = -b := by simp only [c]; abel
  simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  rw [e1, e2, add_comm c b, e1, add_comm c a, e2,
    eval_eq_one_of_commute hP hG ((Commute.refl a).neg_right),
    eval_eq_one_of_commute hP hG ((Commute.refl a).neg_left),
    eval_eq_one_of_commute hP hG (Commute.refl (-b))] at h
  simpa using h.symm

/-- A group-like pentagon solution has no term of degree one. -/
theorem component_one_eq_zero :
    GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) 1 Φ = 0 := by
  let A := FreeAlgebra.ι k (0 : Fin 2)
  let B := FreeAlgebra.ι k (1 : Fin 2)
  have key : ∀ q ∈ FreeAlgebra.gradedPart k (Fin 2) 1,
      FreeAlgebra.lift k ![A, 0] q + FreeAlgebra.lift k ![0, B] q = q := by
    intro q hq
    rw [FreeAlgebra.gradedPart, pow_one] at hq
    induction hq using Submodule.span_induction with
    | mem q hq => obtain ⟨i, rfl⟩ := hq; fin_cases i <;> simp [A, B]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, add_add_add_comm, hx, hy]
    | smul r x _ hx => rw [map_smul, map_smul, ← smul_add, hx]
  have h1 := congrArg (coeff 1) (eval_self_zero hP hG A)
  have h2 := congrArg (coeff 1) (eval_zero_self hP hG B)
  rw [coeff_eval, coeff_one, if_neg one_ne_zero] at h1 h2
  rw [← key _ (GradedCompletion.component_mem 1 Φ), h1, h2, add_zero]

end

end Associator
