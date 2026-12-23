import Canon.Lemmas.KashiwaraVergne.LieShuffle
import Canon.Lemmas.KashiwaraVergne.AssExtend
import Canon.Lemmas.KashiwaraVergne.TanExp
import Canon.Lemmas.KashiwaraVergne.Tder

/-!
# Tangential derivations whose exponential keeps the Lie series

A tangential automorphism of the completed free Lie algebra is the exponential of the derivation
`x_k ↦ [x_k, a_k]` of a tuple of Lie series `a_1, …, a_n`. This file shows that it makes no
difference to allow all tuples of noncommutative series whose exponential keeps the Lie series.

## Main results

* `ComplementaryLemmas.TangentialAutomorphisms.exists_mem_lie_commutator_eq`: a Lie series that is the
  commutator of a letter with some series is the commutator of this letter with a Lie series.
* `ComplementaryLemmas.TangentialAutomorphisms.tupleDer_mem_lie_of_tanExp_mem_lie`: a tangential derivation
  keeps the Lie series if its exponential does.
* `ComplementaryLemmas.TangentialAutomorphisms.exists_mem_tder_tanExp_eq`: a tuple of series whose
  exponential keeps the Lie series has the exponential of a tuple in `tder_n`.
-/

namespace ComplementaryLemmas.TangentialAutomorphisms

open KV Ass

variable {K : Type*} [Field K] {X : Type*}

/-- The sum of the differences of two functions over a list. -/
private theorem sum_map_sub (f g : List X → K) (L : List (List X)) :
    (L.map fun l => f l - g l).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- Sums over the shuffles of two nonempty words, by the first letters. -/
private theorem sum_shuffles_cons (f : List X → K) (y : X) (u : List X) (z : X) (v : List X) :
    ((shuffles (y :: u) (z :: v)).map f).sum =
      ((shuffles u (z :: v)).map fun w => f (y :: w)).sum +
        ((shuffles (y :: u) v).map fun w => f (z :: w)).sum := by
  rw [shuffles_cons_cons, List.map_append, List.sum_append, List.map_map, List.map_map]
  rfl

/-- Sums over the shuffles of two words do not depend on the order of the words. -/
private theorem sum_shuffles_comm (f : List X → K) (u v : List X) :
    ((shuffles u v).map f).sum = ((shuffles v u).map f).sum := by
  induction u generalizing f v with
  | nil => rw [shuffles_nil_left, shuffles_nil_right]
  | cons y u ihu =>
    induction v generalizing f with
    | nil => rw [shuffles_nil_left, shuffles_nil_right]
    | cons z v ihv => rw [sum_shuffles_cons, sum_shuffles_cons, ihu, ihv, add_comm]

/-- Sums over the shuffles of two nonempty words, by the last letters. -/
private theorem sum_shuffles_concat (f : List X → K) (u : List X) (a : X) (v : List X) (b : X) :
    ((shuffles (u ++ [a]) (v ++ [b])).map f).sum =
      ((shuffles u (v ++ [b])).map fun w => f (w ++ [a])).sum +
        ((shuffles (u ++ [a]) v).map fun w => f (w ++ [b])).sum := by
  induction u generalizing f v with
  | nil =>
    induction v generalizing f with
    | nil => simp [sum_shuffles_cons, shuffles_nil_left, shuffles_nil_right, add_comm]
    | cons z v ihv =>
      have h := ihv fun w => f (z :: w)
      simp only [List.nil_append, List.cons_append, sum_shuffles_cons, shuffles_nil_left,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h ⊢
      rw [h]
      ring
  | cons y u ihu =>
    induction v generalizing f with
    | nil =>
      have h := ihu (fun w => f (y :: w)) []
      simp only [List.nil_append, List.cons_append, sum_shuffles_cons, shuffles_nil_right,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h ⊢
      rw [h]
      ring
    | cons z v ihv =>
      have h := ihu (fun w => f (y :: w)) (z :: v)
      have h' := ihv fun w => f (z :: w)
      simp only [List.cons_append, sum_shuffles_cons] at h h' ⊢
      rw [h, h']
      ring

variable [CharZero K]

/-- The shuffle relation for the commutator of a letter `x` with a series `w`, if the commutator is
a Lie series: it relates sums of coefficients of `w` over shuffles with one letter `x` less. -/
private theorem sum_shuffles_of_commutator_mem_lie [DecidableEq X] {x : X} {w : Ass K X}
    (h : gen x * w - w * gen x ∈ lie K X) {y : X} {u u' : List X} {a : X} (hu : y :: u = u' ++ [a])
    {z : X} {v v' : List X} {b : X} (hv : z :: v = v' ++ [b]) :
    (if y = x then ((shuffles u (z :: v)).map fun l => coeff l w).sum else 0) +
        (if z = x then ((shuffles (y :: u) v).map fun l => coeff l w).sum else 0) =
      (if a = x then ((shuffles u' (z :: v)).map fun l => coeff l w).sum else 0) +
        if b = x then ((shuffles (y :: u) v').map fun l => coeff l w).sum else 0 := by
  have h1 := mem_lie_iff_sum_coeff_shuffles.mp h (y :: u) (z :: v)
  rw [if_neg (List.cons_ne_nil z v), if_neg (List.cons_ne_nil y u), add_zero] at h1
  simp only [map_sub] at h1
  rw [sum_map_sub, sub_eq_zero] at h1
  have hl : ((shuffles (y :: u) (z :: v)).map fun l => coeff l (gen x * w)).sum =
      (if y = x then ((shuffles u (z :: v)).map fun l => coeff l w).sum else 0) +
        if z = x then ((shuffles (y :: u) v).map fun l => coeff l w).sum else 0 := by
    rw [sum_shuffles_cons]
    congr 1
    · split_ifs with hy <;> simp [coeff_gen_mul, hy]
    · split_ifs with hz <;> simp [coeff_gen_mul, hz]
  have hr : ((shuffles (y :: u) (z :: v)).map fun l => coeff l (w * gen x)).sum =
      (if a = x then ((shuffles u' (z :: v)).map fun l => coeff l w).sum else 0) +
        if b = x then ((shuffles (y :: u) v').map fun l => coeff l w).sum else 0 := by
    rw [hu, hv, sum_shuffles_concat]
    congr 1
    · split_ifs with ha <;> simp [coeff_mul_gen, ha]
    · split_ifs with hb <;> simp [coeff_mul_gen, hb]
  rw [← hl, ← hr, h1]

/-- If the commutator of a letter `x` with a series `w` is a Lie series, the coefficients of `w` add
up to zero over the shuffles of a word that contains another letter with a nonempty word. -/
private theorem sum_shuffles_eq_zero [DecidableEq X] {x : X} {w : Ass K X}
    (h : gen x * w - w * gen x ∈ lie K X) (N : ℕ) : ∀ v : List X, v ≠ [] → v.length ≤ N →
      ∀ u : List X, (∃ y ∈ u, y ≠ x) → ((shuffles u v).map fun l => coeff l w).sum = 0 := by
  induction N with
  | zero => exact fun v hv hN => absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp hN)) hv
  | succ N ih =>
    intro v hv hN u hu
    suffices S : ∀ j : ℕ,
        ((shuffles (List.replicate j x ++ u) v).map fun l => coeff l w).sum = 0 by simpa using S 0
    obtain ⟨z, v₁, rfl⟩ := List.exists_cons_of_ne_nil hv
    obtain ⟨v₂, b, hb⟩ : ∃ v₂ b, z :: v₁ = v₂ ++ [b] :=
      ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil z v₁)).symm⟩
    have hlen : v₂.length = v₁.length := by
      have := congrArg List.length hb
      simpa using this.symm
    induction u using List.reverseRecOn with
    | nil => simp at hu
    | append_singleton p a ihp =>
      intro j
      have e := sum_shuffles_of_commutator_mem_lie h
        (show x :: (List.replicate j x ++ (p ++ [a])) = x :: (List.replicate j x ++ p) ++ [a] by
          simp) hb
      have hx : ∃ y ∈ x :: (List.replicate j x ++ (p ++ [a])), y ≠ x :=
        hu.imp fun y hy => ⟨by simp_all, hy.2⟩
      have ev : (if z = x then ((shuffles (x :: (List.replicate j x ++ (p ++ [a]))) v₁).map
            fun l => coeff l w).sum else 0) =
          if b = x then ((shuffles (x :: (List.replicate j x ++ (p ++ [a]))) v₂).map
            fun l => coeff l w).sum else 0 := by
        rcases eq_or_ne v₁ [] with h₁ | h₁
        · have h₂ : v₂ = [] := List.length_eq_zero_iff.mp (hlen.trans (by rw [h₁]; rfl))
          subst h₁ h₂
          rw [List.cons.inj (hb.trans (List.nil_append _)) |>.1]
        · have h₂ : v₂ ≠ [] := fun h₂ => h₁ (List.length_eq_zero_iff.mp (by rw [← hlen, h₂]; rfl))
          have h₃ : v₁.length ≤ N := Nat.le_of_succ_le_succ hN
          rw [ih v₁ h₁ h₃ _ hx, ih v₂ h₂ (hlen.le.trans h₃) _ hx, ite_self, ite_self]
      rw [if_pos rfl, ev, add_left_inj] at e
      rw [e]
      split_ifs with ha
      · exact ihp (by subst ha; simpa using hu) (j + 1)
      · rfl

omit [CharZero K] in
/-- The shuffles of two powers of a letter are powers of the letter. -/
private theorem eq_of_mem_shuffles {x : X} {u v : List X} (hu : ∀ y ∈ u, y = x)
    (hv : ∀ y ∈ v, y = x) : ∀ l ∈ shuffles u v, ∀ y ∈ l, y = x := by
  induction u generalizing v with
  | nil =>
    intro l hl
    rw [shuffles_nil_left, List.mem_singleton] at hl
    rwa [hl]
  | cons a u ihu =>
    induction v with
    | nil =>
      intro l hl
      rw [shuffles_nil_right, List.mem_singleton] at hl
      rwa [hl]
    | cons b v ihv =>
      intro l hl y hy
      rw [shuffles_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hl
      rcases hl with ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩ <;> rcases List.mem_cons.mp hy with rfl | hy
      · exact hu _ List.mem_cons_self
      · exact ihu (fun y hy => hu y (List.mem_cons_of_mem _ hy)) hv l' hl' y hy
      · exact hv _ List.mem_cons_self
      · exact ihv (fun y hy => hv y (List.mem_cons_of_mem _ hy)) l' hl' y hy

/-- A series without powers of the letter `x` whose commutator with `x` is a Lie series is a Lie
series itself. -/
theorem mem_lie_of_commutator_mem_lie {x : X} {w : Ass K X}
    (h : gen x * w - w * gen x ∈ lie K X) (hw : ∀ l : List X, (∀ y ∈ l, y = x) → coeff l w = 0) :
    w ∈ lie K X := by
  classical
  refine mem_lie_iff_sum_coeff_shuffles.mpr fun u v => ?_
  have h0 : coeff [] w = 0 := hw [] fun y hy => absurd hy List.not_mem_nil
  rcases eq_or_ne u [] with rfl | hu
  · rcases eq_or_ne v [] with rfl | hv
    · simp [shuffles_nil_left, h0]
    · simp [shuffles_nil_left, hv]
  rcases eq_or_ne v [] with rfl | hv
  · simp [shuffles_nil_right, hu]
  rw [if_neg hu, if_neg hv, add_zero]
  by_cases hux : ∃ y ∈ u, y ≠ x
  · exact sum_shuffles_eq_zero h _ v hv le_rfl u hux
  by_cases hvx : ∃ y ∈ v, y ≠ x
  · rw [sum_shuffles_comm]
    exact sum_shuffles_eq_zero h _ u hu le_rfl v hvx
  push Not at hux hvx
  refine List.sum_eq_zero fun c hc => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
  exact hw l (eq_of_mem_shuffles hux hvx l hl)

/-- If the commutator of a letter `x` with a series `w` is a Lie series, it is the commutator of `x`
with a Lie series. -/
theorem exists_mem_lie_commutator_eq {x : X} {w : Ass K X}
    (h : gen x * w - w * gen x ∈ lie K X) :
    ∃ v ∈ lie K X, gen x * v - v * gen x = gen x * w - w * gen x := by
  classical
  let P : Ass K X := Ass.sum fun k => coeff (List.replicate k x) w • gen x ^ k
  have hP : ∀ l : List X, coeff l P = if l = List.replicate l.length x then coeff l w else 0 := by
    intro l
    rw [coeff_sum, Finset.sum_eq_single l.length]
    · rw [map_smul, coeff_gen_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs with hl
      · rw [← hl]
      · rfl
    · intro k _ hk
      rw [map_smul, coeff_gen_pow, if_neg, smul_zero]
      exact fun hl => hk (by rw [hl, List.length_replicate])
    · exact fun hl => absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hl
  have hP0 : ∀ l : List X, (∃ y ∈ l, y ≠ x) → coeff l P = 0 := by
    rintro l ⟨y, hy, hyx⟩
    rw [hP, if_neg fun hl => hyx (List.eq_of_mem_replicate (hl ▸ hy))]
  have hc : gen x * P = P * gen x := by
    refine Ass.ext fun l => ?_
    by_cases hl : ∀ y ∈ l, y = x
    · rw [List.eq_replicate_iff.mpr ⟨rfl, hl⟩]
      cases l.length with
      | zero => rw [coeff_gen_mul, coeff_mul_gen]; rfl
      | succ k =>
        have h1 : coeff (List.replicate (k + 1) x) (gen x * P) = coeff (List.replicate k x) P := by
          simp [coeff_gen_mul, List.replicate_succ]
        have h2 : coeff (List.replicate (k + 1) x) (P * gen x) = coeff (List.replicate k x) P := by
          simp [coeff_mul_gen, List.replicate_succ']
        rw [h1, h2]
    · push Not at hl
      have h1 : coeff l (gen x * P) = 0 := by
        rw [coeff_gen_mul]
        cases l with
        | nil => rfl
        | cons y t =>
          refine ite_eq_right_iff.mpr fun hy => hP0 t ?_
          obtain ⟨z, hz, hzx⟩ := hl
          rcases List.mem_cons.mp hz with rfl | hz
          · exact absurd (Option.some.inj hy) hzx
          · exact ⟨z, hz, hzx⟩
      have h2 : coeff l (P * gen x) = 0 := by
        rw [coeff_mul_gen]
        induction l using List.reverseRecOn with
        | nil => rfl
        | append_singleton t y _ =>
          rw [List.getLast?_concat, List.dropLast_concat]
          refine ite_eq_right_iff.mpr fun hy => hP0 t ?_
          obtain ⟨z, hz, hzx⟩ := hl
          rcases List.mem_append.mp hz with hz | hz
          · exact ⟨z, hz, hzx⟩
          · exact absurd ((List.mem_singleton.mp hz).trans (Option.some.inj hy)) hzx
      rw [h1, h2]
  refine ⟨w - P, mem_lie_of_commutator_mem_lie (x := x) ?_ fun l hl => ?_, ?_⟩
  · rw [mul_sub, sub_mul, hc, sub_sub_sub_cancel_right]
    exact h
  · rw [map_sub, hP, if_pos (List.eq_replicate_iff.mpr ⟨rfl, hl⟩), sub_self]
  · rw [mul_sub, sub_mul, hc, sub_sub_sub_cancel_right]

omit [CharZero K] in
/-- A sum over a list of sums over a finite set. -/
private theorem sum_map_finsetSum {ι : Type*} (s : Finset ι) (F : ι → List X → K)
    (L : List (List X)) :
    (L.map fun l => ∑ k ∈ s, F k l).sum = ∑ k ∈ s, (L.map (F k)).sum := by
  induction L with
  | nil => simp
  | cons l L ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

variable {n : ℕ} {a : Fin n → Ass K (Fin n)}

/-- If `exp u` keeps the Lie series, so do the `exp (m u)` for natural numbers `m`. -/
private theorem tanExp_natCast_smul_mem_lie
    (ha : ∀ f ∈ lie K (Fin n), tanExp a f ∈ lie K (Fin n)) (m : ℕ) :
    ∀ f ∈ lie K (Fin n), tanExp ((m : K) • a) f ∈ lie K (Fin n) := by
  induction m with
  | zero => exact fun f hf => by rwa [Nat.cast_zero, zero_smul, tanExp_zero]
  | succ m ih =>
    intro f hf
    rw [Nat.cast_succ, add_smul, one_smul, tanExp_add_of_commute _ _ (by
      rw [tupleDer_smul]
      exact (Commute.refl (tupleDer a)).smul_left _)]
    exact ih _ (ha f hf)

/-- If `exp u` keeps the Lie series, so does `u`: the coefficients of `exp (m u) f` are polynomials
in the natural number `m`, and `u f` is the linear term. -/
theorem tupleDer_mem_lie_of_tanExp_mem_lie
    (ha : ∀ f ∈ lie K (Fin n), tanExp a f ∈ lie K (Fin n)) {f : Ass K (Fin n)}
    (hf : f ∈ lie K (Fin n)) : tupleDer a f ∈ lie K (Fin n) := by
  have h0 : coeff [] (tupleDer a f) = 0 :=
    mem_degreeGE_one_iff.mp (tupleDer_mem_degreeGE_succ a (m := 0) (by
      rw [mem_degreeGE_iff]; intro d hd; omega))
  refine mem_lie_iff_sum_coeff_shuffles.mpr fun u v => ?_
  rcases eq_or_ne u [] with rfl | hu
  · rcases eq_or_ne v [] with rfl | hv
    · simp [shuffles_nil_left, h0]
    · simp [shuffles_nil_left, hv]
  rcases eq_or_ne v [] with rfl | hv
  · simp [shuffles_nil_right, hu]
  rw [if_neg hu, if_neg hv, add_zero]
  let P : Polynomial K := ∑ k ∈ Finset.range (u.length + v.length + 1),
    Polynomial.C ((k.factorial : K)⁻¹ *
      ((shuffles u v).map fun l => coeff l ((tupleDer a ^ k) f)).sum) * Polynomial.X ^ k
  have hP : ∀ m : ℕ, P.eval (m : K) = 0 := by
    intro m
    have h1 := mem_lie_iff_sum_coeff_shuffles.mp (tanExp_natCast_smul_mem_lie ha m f hf) u v
    rw [if_neg hu, if_neg hv, add_zero] at h1
    rw [← h1, List.map_congr_left (g := fun l => ∑ k ∈ Finset.range (u.length + v.length + 1),
      (k.factorial : K)⁻¹ * (m : K) ^ k * coeff l ((tupleDer a ^ k) f)) fun l hl => by
        rw [coeff_tanExp, length_of_mem_shuffles u v l hl]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [tupleDer_smul, smul_pow, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_assoc],
      sum_map_finsetSum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [List.sum_map_mul_left, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  have hP0 : P = 0 := by
    exact Polynomial.eq_zero_of_infinite_isRoot P
      (Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : K)) Nat.cast_injective hP)
  have h2 : P.coeff 1 = 0 := by rw [hP0, Polynomial.coeff_zero]
  have h3 : 1 ∈ Finset.range (u.length + v.length + 1) := by
    have := List.length_pos_of_ne_nil hu
    rw [Finset.mem_range]
    omega
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at h2
  rw [Finset.sum_ite_eq, if_pos h3] at h2
  simpa using h2

/-- A tuple of series whose exponential keeps the Lie series has the exponential of a tuple in
`tder_n`. -/
theorem exists_mem_tder_tanExp_eq (ha : ∀ f ∈ lie K (Fin n), tanExp a f ∈ lie K (Fin n)) :
    ∃ b ∈ tder K n, tanExp b = tanExp a := by
  have h : ∀ k, gen k * a k - a k * gen k ∈ lie K (Fin n) := fun k => by
    rw [← tupleDer_gen]
    exact tupleDer_mem_lie_of_tanExp_mem_lie ha (gen_mem_lie k)
  choose v hv hva using fun k => exists_mem_lie_commutator_eq (h k)
  obtain ⟨b, hb, hbv⟩ := exists_mem_tder_tupleDer_eq hv
  have hva' : tupleDer v = tupleDer a :=
    tupleDer_unique a _ (tupleDer_mul v) fun k => by rw [tupleDer_gen, hva]
  exact ⟨b, hb, by rw [tanExp, hbv, hva', ← tanExp]⟩

end ComplementaryLemmas.TangentialAutomorphisms
