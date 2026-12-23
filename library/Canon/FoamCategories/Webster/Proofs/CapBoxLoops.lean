import Canon.FoamCategories.Webster.Proofs.CapBox

/-!
# The loops of a cap in the frames of its box

A slide across the box and the chain of crossings in the relations of a cap agree on the
arrangements between the red ends, once both are cut off at the other side: the further terms of
the chain leave a strand of the box outside. These terms are also killed below a diagram that is
inserted at the maximum.

## Main statements

* `FloerLinks.Webster.capIdem_mul_chainFromLeft`,
  `FloerLinks.Webster.capIdem_mul_chainFromRight`: the chains are the slides.
* `FloerLinks.Webster.insertDiagram_mul_sub_mem`: below an inserted diagram only the
  arrangements between the red ends matter.
-/

noncomputable section

universe u v

namespace KLR.StendhalTriple

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- A black strand with exactly the first `c` red strands on its left. -/
theorem blackPos_eq_add (s : StendhalTriple lam ν) {b : Fin (Multiset.card ν)} {c : ℕ}
    (hcl : c ≤ l) (hlow : ∀ r : Fin l, (r : ℕ) < c → (s.kappa r : ℕ) ≤ b)
    (hhigh : ∀ r : Fin l, c ≤ (r : ℕ) → (b : ℕ) < s.kappa r) :
    blackPos s.kappa b = b + c := by
  have hk : kappaCount s.kappa b = c := by
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · have hc : c < l := lt_of_lt_of_le h (kappaCount_le _ _)
      have := (kappa_le_iff s.kappa b ⟨c, hc⟩).2 h
      have := hhigh ⟨c, hc⟩ le_rfl
      omega
    · have hc : c - 1 < l := by omega
      have := (kappa_le_iff s.kappa b ⟨c - 1, hc⟩).1 (hlow _ (by simp only; omega))
      simp only at this
      omega
  rw [blackPos, hk]

end KLR.StendhalTriple

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open KLRAlgebra (lo hi)
open Canon.Stendhal (Placement)
open FloerLinks.Webster.Stendhal (insertBox frame frameKilled HasFrameLoops slide slideBack)

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k}

section Generators

variable {n : ℕ} {lam : Fin n → I → ℕ} {ν : Multiset I} {s t : StendhalTriple lam ν}

omit [Fintype I] [DecidableEq I] in
/-- The crossings of a red strand connect nothing else. -/
theorem idem_mul_redAt_mul_idem_eq_zero {r : Fin n} (h₁ : ¬s.Step r t) (h₂ : ¬t.Step r s) :
    TensorProductAlgebra.idem Q lam t * redAt Q lam r * TensorProductAlgebra.idem Q lam s = 0 := by
  classical
  rw [redAt, finsum_eq_sum_of_fintype]
  refine ((congrArg (· * _) (Finset.mul_sum _ _ _)).trans (Finset.sum_mul _ _ _)).trans
    (Finset.sum_eq_zero fun u _ => ?_)
  obtain ⟨⟨a, b⟩, hab⟩ := u
  rw [← TensorProductAlgebra.mk_idem, ← TensorProductAlgebra.mk_idem, ← map_add, ← map_mul,
    ← map_mul, mul_add, add_mul, ← StendhalAlgebra.idem_mul_up_mul_idem Q lam hab,
    ← StendhalAlgebra.idem_mul_down_mul_idem Q lam hab]
  have key : ∀ {c d : StendhalTriple lam ν} (y : StendhalAlgebra Q lam ν), t ≠ c ∨ d ≠ s →
      StendhalAlgebra.idem Q lam t * (StendhalAlgebra.idem Q lam c * y *
        StendhalAlgebra.idem Q lam d) * StendhalAlgebra.idem Q lam s = 0 := by
    intro c d y h
    rcases h with hc | hd
    · rw [← mul_assoc, ← mul_assoc, StendhalAlgebra.idem_mul_idem_of_ne Q lam hc, zero_mul,
        zero_mul, zero_mul]
    · rw [mul_assoc, mul_assoc (StendhalAlgebra.idem Q lam c * y),
        StendhalAlgebra.idem_mul_idem_of_ne Q lam hd, mul_zero, mul_zero]
  rw [key _ ?_, key _ ?_, add_zero, map_zero]
  · by_contra hc
    simp only [ne_eq, not_or, not_not] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact h₂ hab
  · by_contra hc
    simp only [ne_eq, not_or, not_not] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact h₁ hab

omit [Fintype I] [DecidableEq I] in
/-- Crossings of black strands keep the red strands. -/
theorem idem_mul_crossAt_mul_idem_eq_zero (b : ℕ) (h : t.kappa ≠ s.kappa) :
    TensorProductAlgebra.idem Q lam t * crossAt Q lam b * TensorProductAlgebra.idem Q lam s =
      0 := by
  classical
  unfold crossAt
  split_ifs with hb
  swap
  · rw [mul_zero, zero_mul]
  rw [finsum_eq_sum_of_fintype]
  refine ((congrArg (· * _) (Finset.mul_sum _ _ _)).trans (Finset.sum_mul _ _ _)).trans
    (Finset.sum_eq_zero fun u _ => ?_)
  rw [← TensorProductAlgebra.mk_idem, ← TensorProductAlgebra.mk_idem, ← map_mul, ← map_mul,
    ← StendhalAlgebra.idem_mul_cross_mul_idem, ← mul_assoc, ← mul_assoc]
  by_cases hu : u.1 = s
  · rw [StendhalAlgebra.idem_mul_idem_of_ne Q lam, zero_mul, zero_mul, zero_mul, map_zero]
    exact fun e => h (by rw [e, swap_kappa, hu])
  · rw [mul_assoc, StendhalAlgebra.idem_mul_idem_of_ne Q lam hu, mul_zero, map_zero]

/-- An element that does not connect arrangements that differ at a red strand. -/
def KeepsKappa (r : Fin n) (z : TensorProductAlgebra Q lam ν) : Prop :=
  ∀ a b : StendhalTriple lam ν, a.kappa r ≠ b.kappa r →
    TensorProductAlgebra.idem Q lam a * z * TensorProductAlgebra.idem Q lam b = 0

omit [Fintype I] [DecidableEq I] in
/-- Products keep the red strand. -/
theorem KeepsKappa.mul {r : Fin n} {y z : TensorProductAlgebra Q lam ν} (hy : KeepsKappa r y)
    (hz : KeepsKappa r z) : KeepsKappa r (y * z) := by
  intro a b hab
  have h : TensorProductAlgebra.idem Q lam a * (y * z) * TensorProductAlgebra.idem Q lam b =
      ∑ c, TensorProductAlgebra.idem Q lam a * y * TensorProductAlgebra.idem Q lam c *
        (TensorProductAlgebra.idem Q lam c * z * TensorProductAlgebra.idem Q lam b) := by
    conv_lhs => rw [← mul_one y, ← TensorProductAlgebra.sum_idem Q lam (ν := ν)]
    refine ((congrArg (fun e => TensorProductAlgebra.idem Q lam a * (e * z) * _)
      (Finset.mul_sum _ _ _)).trans ((congrArg (fun e => TensorProductAlgebra.idem Q lam a * e * _)
      (Finset.sum_mul _ _ _)).trans ((congrArg (· * _) (Finset.mul_sum _ _ _)).trans
      (Finset.sum_mul _ _ _)))).trans (Finset.sum_congr rfl fun c _ => ?_)
    conv_lhs => rw [← TensorProductAlgebra.idem_mul_idem Q lam c]
    simp only [mul_assoc]
  rw [h]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : a.kappa r = c.kappa r
  · rw [hz c b (hc ▸ hab), mul_zero]
  · rw [hy a c hc, zero_mul]

omit [Fintype I] [DecidableEq I] in
/-- The unit keeps the red strand. -/
theorem keepsKappa_one (r : Fin n) : KeepsKappa r (1 : TensorProductAlgebra Q lam ν) :=
  fun a b h => by
    rw [mul_one, TensorProductAlgebra.idem_mul_idem_of_ne Q lam fun e => h (by rw [e])]

omit [Fintype I] [DecidableEq I] in
/-- Chains of crossings of black strands keep the red strands. -/
theorem keepsKappa_prod_crossAt (r : Fin n) (L : List ℕ) :
    KeepsKappa r (L.map fun i => (crossAt Q lam i : TensorProductAlgebra Q lam ν)).prod := by
  induction L with
  | nil => exact keepsKappa_one r
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    exact KeepsKappa.mul
      (fun a b h => idem_mul_crossAt_mul_idem_eq_zero i fun e => h (by rw [e])) ih

omit [Fintype I] [DecidableEq I] in
/-- The crossings of another red strand keep the red strand. -/
theorem keepsKappa_redAt {r r' : Fin n} (h : r ≠ r') :
    KeepsKappa r (redAt Q lam r' : TensorProductAlgebra Q lam ν) := fun _ _ hab =>
  idem_mul_redAt_mul_idem_eq_zero (fun hs => hab (hs.2.2 r h))
    fun hs => hab (hs.2.2 r h).symm

omit [Fintype I] [DecidableEq I] in
/-- Above a step only the step is seen, if the other side is cut off. -/
theorem mul_redAt_mul_idem_up {r : Fin n} (h : s.Step r t) {z : TensorProductAlgebra Q lam ν}
    (hz : ∀ a : StendhalTriple lam ν, (s.kappa r : ℕ) = a.kappa r + 1 →
      z * TensorProductAlgebra.idem Q lam a = 0) :
    z * redAt Q lam r * TensorProductAlgebra.idem Q lam s =
      z * TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h) := by
  classical
  conv_lhs => rw [← mul_one z, ← TensorProductAlgebra.sum_idem Q lam (ν := ν)]
  refine ((congrArg (fun e => e * redAt Q lam r * _) (Finset.mul_sum _ _ _)).trans
    ((congrArg (· * _) (Finset.sum_mul _ _ _)).trans (Finset.sum_mul _ _ _))).trans ?_
  rw [Finset.sum_eq_single t]
  · rw [mul_assoc, mul_assoc, ← mul_assoc (TensorProductAlgebra.idem Q lam t),
      (idem_mul_redAt_mul_idem_eq h).1]
  · intro a _ ha
    by_cases h' : a.Step r s
    · rw [hz a h'.2.1, zero_mul, zero_mul]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (TensorProductAlgebra.idem Q lam a),
        idem_mul_redAt_mul_idem_eq_zero (fun hs => ha (hs.unique h)) h', mul_zero]
  · simp

omit [Fintype I] [DecidableEq I] in
/-- Below a step only the step is seen, if the other side is cut off. -/
theorem mul_redAt_mul_idem_down {r : Fin n} (h : s.Step r t) {z : TensorProductAlgebra Q lam ν}
    (hz : ∀ a : StendhalTriple lam ν, (a.kappa r : ℕ) = t.kappa r + 1 →
      z * TensorProductAlgebra.idem Q lam a = 0) :
    z * redAt Q lam r * TensorProductAlgebra.idem Q lam t =
      z * TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h) := by
  classical
  conv_lhs => rw [← mul_one z, ← TensorProductAlgebra.sum_idem Q lam (ν := ν)]
  refine ((congrArg (fun e => e * redAt Q lam r * _) (Finset.mul_sum _ _ _)).trans
    ((congrArg (· * _) (Finset.sum_mul _ _ _)).trans (Finset.sum_mul _ _ _))).trans ?_
  rw [Finset.sum_eq_single s]
  · rw [mul_assoc, mul_assoc, ← mul_assoc (TensorProductAlgebra.idem Q lam s),
      (idem_mul_redAt_mul_idem_eq h).2]
  · intro a _ ha
    by_cases h' : t.Step r a
    · rw [hz a h'.2.1, zero_mul, zero_mul]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (TensorProductAlgebra.idem Q lam a),
        idem_mul_redAt_mul_idem_eq_zero h' (fun hs => ha (hs.unique_left h)), mul_zero]
  · simp

end Generators

variable (Q) (D : ℕ) (w : List I)
  {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I} {μ g : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) (hg : Finsupp.toMultiset g = capContent C w lamPlus j)
  (hQ : IsParameterPolynomials C Q)

variable {C Q D w}

omit [DecidableEq I] [Fintype I] in
/-- A crossing of neighbouring black strands is the crossing of their positions. -/
theorem toBelow_tau_mul_idem_cross
    {T : StendhalTriple lamPlus (ν + capContent C w lamPlus j)}
    {b : Fin (Multiset.card (ν + capContent C w lamPlus j) - 1)} (h : T.Adjacent b) {q : ℕ}
    (hq : blackPos T.kappa (lo b) = q) :
    toBelow C Q w lamPlus j hν hg hQ (Canon.StendhalAlgebra.tau _ lamPlus (μ + g) q) *
        TensorProductAlgebra.idem Q lamPlus T =
      TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.cross Q lamPlus b T h) := by
  rw [toBelow_apply, StendhalAlgebra.ofOther_tau, ← TensorProductAlgebra.mk_idem, ← map_mul,
    StendhalAlgebra.tauPos_mul_idem, StendhalAlgebra.tauAt_cross Q h hq]

omit [DecidableEq I] [Fintype I] in
/-- A step to the left is the crossing at the red strand. -/
theorem toBelow_tau_mul_idem_up
    {T T' : StendhalTriple lamPlus (ν + capContent C w lamPlus j)} {r : Fin (l + 2)}
    (h : T.Step r T') {q : ℕ} (hq : redPos T.kappa r = q) :
    toBelow C Q w lamPlus j hν hg hQ (Canon.StendhalAlgebra.tau _ lamPlus (μ + g) q) *
        TensorProductAlgebra.idem Q lamPlus T =
      TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.up Q lamPlus h) := by
  rw [toBelow_apply, StendhalAlgebra.ofOther_tau, ← TensorProductAlgebra.mk_idem, ← map_mul,
    StendhalAlgebra.tauPos_mul_idem, StendhalAlgebra.tauAt_up Q h hq]

omit [DecidableEq I] [Fintype I] in
/-- A step to the right is the crossing at the place of the red strand after it. -/
theorem toBelow_tau_mul_idem_down
    {T T' : StendhalTriple lamPlus (ν + capContent C w lamPlus j)} {r : Fin (l + 2)}
    (h : T.Step r T') {q : ℕ} (hq : redPos T.kappa r = q) :
    toBelow C Q w lamPlus j hν hg hQ (Canon.StendhalAlgebra.tau _ lamPlus (μ + g) q) *
        TensorProductAlgebra.idem Q lamPlus T' =
      TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.down Q lamPlus h) := by
  rw [toBelow_apply, StendhalAlgebra.ofOther_tau, ← TensorProductAlgebra.mk_idem, ← map_mul,
    StendhalAlgebra.tauPos_mul_idem, StendhalAlgebra.tauAt_down Q h hq]

omit [DecidableEq I] [Fintype I] in
/-- A chain that takes a strand to the front of neighbours is a slide. -/
theorem prod_crossAt_mul_idem : ∀ (m : ℕ)
    (T : StendhalTriple lamPlus (ν + capContent C w lamPlus j)) {a q : ℕ},
    a + m < Multiset.card (ν + capContent C w lamPlus j) →
    (∀ b, a ≤ (b : Fin _).val → b.val ≤ a + m → blackPos T.kappa b + a = q + b) →
    ∃ T' : StendhalTriple lamPlus (ν + capContent C w lamPlus j), T'.kappa = T.kappa ∧
      ((List.range m).map fun i => crossAt Q lamPlus (a + i)).prod *
          TensorProductAlgebra.idem Q lamPlus T =
        toBelow C Q w lamPlus j hν hg hQ (slide _ lamPlus (μ + g) q m) *
          TensorProductAlgebra.idem Q lamPlus T ∧
      toBelow C Q w lamPlus j hν hg hQ (slide _ lamPlus (μ + g) q m) *
          TensorProductAlgebra.idem Q lamPlus T =
        TensorProductAlgebra.idem Q lamPlus T' *
          (toBelow C Q w lamPlus j hν hg hQ (slide _ lamPlus (μ + g) q m) *
            TensorProductAlgebra.idem Q lamPlus T)
  | 0, T, a, q, _, _ => by
    refine ⟨T, rfl, ?_, ?_⟩ <;>
      simp [slide, TensorProductAlgebra.idem_mul_idem]
  | m + 1, T, a, q, ha, hT => by
    let b : Fin (Multiset.card (ν + capContent C w lamPlus j) - 1) := ⟨a + m, by omega⟩
    have vlo : (lo b : Fin _).val = a + m := KLRAlgebra.lo_val b
    have vhi : (hi b : Fin _).val = a + m + 1 := KLRAlgebra.hi_val b
    have hlo := hT (lo b) (by omega) (by omega)
    have hhi := hT (hi b) (by omega) (by omega)
    have hadj : T.Adjacent b := (adjacent_iff _ _).2 (by omega)
    obtain ⟨T', hk, h1, h2⟩ := prod_crossAt_mul_idem m (T.swap b) (a := a) (q := q) (by omega)
      fun c hc hc' => by rw [swap_kappa]; exact hT c hc (by omega)
    refine ⟨T', hk.trans (swap_kappa _ _), ?_⟩
    have hmid : toBelow C Q w lamPlus j hν hg hQ (slide _ lamPlus (μ + g) q (m + 1)) *
        TensorProductAlgebra.idem Q lamPlus T =
        toBelow C Q w lamPlus j hν hg hQ (slide _ lamPlus (μ + g) q m) *
          TensorProductAlgebra.idem Q lamPlus (T.swap b) *
          TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.cross Q lamPlus b T hadj) := by
      rw [slide, map_mul, mul_assoc,
        toBelow_tau_mul_idem_cross hν hg hQ hadj (q := q + m) (by omega),
        mul_assoc _ (TensorProductAlgebra.idem Q lamPlus (T.swap b)),
        ← TensorProductAlgebra.mk_idem, ← map_mul (TensorProductAlgebra.mk Q lamPlus),
        StendhalAlgebra.idem_mul_cross]
    constructor
    · rw [hmid, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, mul_assoc,
        show a + m = (b : ℕ) from rfl, crossAt_mul_idem_eq hadj, ← h1,
        mul_assoc _ (TensorProductAlgebra.idem Q lamPlus (T.swap b)),
        ← TensorProductAlgebra.mk_idem, ← map_mul (TensorProductAlgebra.mk Q lamPlus),
        StendhalAlgebra.idem_mul_cross]
    · rw [hmid, h2]
      simp only [← mul_assoc, TensorProductAlgebra.idem_mul_idem]

omit [DecidableEq I] [Fintype I] in
/-- A chain that takes a strand behind neighbours is a slide back. -/
theorem prod_reverse_crossAt_mul_idem : ∀ (m : ℕ)
    (T : StendhalTriple lamPlus (ν + capContent C w lamPlus j)) {a q : ℕ},
    a + m < Multiset.card (ν + capContent C w lamPlus j) →
    (∀ b, a ≤ (b : Fin _).val → b.val ≤ a + m → blackPos T.kappa b + a = q + b) →
    ∃ T' : StendhalTriple lamPlus (ν + capContent C w lamPlus j), T'.kappa = T.kappa ∧
      ((List.range m).reverse.map fun i => crossAt Q lamPlus (a + i)).prod *
          TensorProductAlgebra.idem Q lamPlus T =
        toBelow C Q w lamPlus j hν hg hQ (slideBack _ lamPlus (μ + g) q m) *
          TensorProductAlgebra.idem Q lamPlus T ∧
      toBelow C Q w lamPlus j hν hg hQ (slideBack _ lamPlus (μ + g) q m) *
          TensorProductAlgebra.idem Q lamPlus T =
        TensorProductAlgebra.idem Q lamPlus T' *
          (toBelow C Q w lamPlus j hν hg hQ (slideBack _ lamPlus (μ + g) q m) *
            TensorProductAlgebra.idem Q lamPlus T)
  | 0, T, a, q, _, _ => by
    refine ⟨T, rfl, ?_, ?_⟩ <;>
      simp [slideBack, TensorProductAlgebra.idem_mul_idem]
  | m + 1, T, a, q, ha, hT => by
    let b : Fin (Multiset.card (ν + capContent C w lamPlus j) - 1) := ⟨a + m, by omega⟩
    obtain ⟨T', hk, h1, h2⟩ := prod_reverse_crossAt_mul_idem m T (a := a) (q := q) (by omega)
      fun c hc hc' => hT c hc (by omega)
    have vlo : (lo b : Fin _).val = a + m := KLRAlgebra.lo_val b
    have vhi : (hi b : Fin _).val = a + m + 1 := KLRAlgebra.hi_val b
    have hlo := hT (lo b) (by omega) (by omega)
    have hhi := hT (hi b) (by omega) (by omega)
    have hadj : T'.Adjacent b := (adjacent_iff _ _).2 (by rw [hk]; omega)
    refine ⟨T'.swap b, (swap_kappa _ _).trans hk, ?_⟩
    have hmid : toBelow C Q w lamPlus j hν hg hQ (slideBack _ lamPlus (μ + g) q (m + 1)) *
        TensorProductAlgebra.idem Q lamPlus T =
        TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.cross Q lamPlus b T' hadj) *
          (toBelow C Q w lamPlus j hν hg hQ (slideBack _ lamPlus (μ + g) q m) *
            TensorProductAlgebra.idem Q lamPlus T) := by
      rw [slideBack, map_mul, mul_assoc, h2, ← mul_assoc,
        toBelow_tau_mul_idem_cross hν hg hQ hadj (q := q + m)
          (by rw [hk]; omega), ← h2]
    constructor
    · rw [hmid, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.prod_cons, mul_assoc, h1, h2, ← mul_assoc,
        show a + m = (b : ℕ) from rfl, crossAt_mul_idem_eq hadj, ← h2]
    · have key : TensorProductAlgebra.idem Q lamPlus (T'.swap b) *
          TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.cross Q lamPlus b T' hadj) =
          TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.cross Q lamPlus b T' hadj) := by
        rw [← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.idem_mul_cross]
      rw [hmid, ← mul_assoc (TensorProductAlgebra.idem Q lamPlus (T'.swap b)), key]

variable {x y : CapPlace lamPlus j ν}

omit [Fintype I] [DecidableEq I] in
/-- What keeps a red strand cannot reach what is cut off there. -/
theorem KeepsKappa.mul_mul_idem_eq_zero {n : ℕ} {lam : Fin n → I → ℕ} {N : Multiset I}
    {r : Fin n} {e z : TensorProductAlgebra Q lam N} (hz : KeepsKappa r z)
    {A : StendhalTriple lam N}
    (he : ∀ U : StendhalTriple lam N, U.kappa r = A.kappa r →
      e * TensorProductAlgebra.idem Q lam U = 0) :
    e * z * TensorProductAlgebra.idem Q lam A = 0 := by
  conv_lhs => rw [← mul_one e, ← TensorProductAlgebra.sum_idem Q lam (ν := N)]
  refine ((congrArg (fun e' => e' * z * _) (Finset.mul_sum _ _ _)).trans
    ((congrArg (· * _) (Finset.sum_mul _ _ _)).trans (Finset.sum_mul _ _ _))).trans
    (Finset.sum_eq_zero fun U _ => ?_)
  by_cases hU : U.kappa r = A.kappa r
  · rw [he U hU, zero_mul, zero_mul]
  · rw [mul_assoc, mul_assoc, ← mul_assoc (TensorProductAlgebra.idem Q lam U), hz U A hU,
      mul_zero]

omit [Fintype I] [DecidableEq I] in
/-- The red strands below a cap, for an arrangement between the red ends. -/
theorem insertTriple_kappa_middle (x : CapPlace lamPlus j ν)
    (s : {s : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j) //
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card (capContent C w lamPlus j)}) :
    (∀ r : Fin (l + 2), (r : ℕ) < j →
      ∃ m : Fin l, (m : ℕ) < j ∧ ((insertTriple x s.1).kappa r : ℕ) = x.triple.kappa m) ∧
    ((insertTriple x s.1).kappa j.castSucc : ℕ) = x.pos ∧
    ((insertTriple x s.1).kappa j.succ : ℕ) =
      x.pos + Multiset.card (capContent C w lamPlus j) ∧
    ∀ r : Fin (l + 2), (j : ℕ) + 2 ≤ r →
      ∃ m : Fin l, (j : ℕ) ≤ m ∧ ((insertTriple x s.1).kappa r : ℕ) =
        x.triple.kappa m + Multiset.card (capContent C w lamPlus j) := by
  refine ⟨fun r hr => ⟨⟨r, by omega⟩, hr, dif_pos hr⟩, ?_, ?_,
    fun r hr => ⟨⟨r - 2, by omega⟩, by simp only; omega, ?_⟩⟩
  · show insertKappa x s.1 _ = _
    rw [insertKappa, dif_neg (by simp), dif_pos (by simp), show (⟨_, _⟩ : Fin 2) = 0 from
      Fin.ext (by simp), s.2.1, add_zero]
  · show insertKappa x s.1 _ = _
    rw [insertKappa, dif_neg (by simp), dif_pos (by simp), show (⟨_, _⟩ : Fin 2) = 1 from
      Fin.ext (by simp), s.2.2]
  · show insertKappa x s.1 _ = _
    rw [insertKappa, dif_neg (by omega), dif_neg (by omega)]

omit [Fintype I] [DecidableEq I] in
/-- Only arrangements between the red ends reach the box. -/
theorem capIdem_mul_idem_eq_zero (x : CapPlace lamPlus j ν)
    {A : StendhalTriple lamPlus (ν + capContent C w lamPlus j)}
    (h : (A.kappa j.castSucc : ℕ) ≠ x.pos ∨
      (A.kappa j.succ : ℕ) ≠ x.pos + Multiset.card (capContent C w lamPlus j)) :
    capIdem C Q w x * TensorProductAlgebra.idem Q lamPlus A = 0 := by
  classical
  rw [capIdem, finsum_eq_sum_of_fintype]
  refine (Finset.sum_mul _ _ _).trans (Finset.sum_eq_zero fun s _ => ?_)
  refine TensorProductAlgebra.idem_mul_idem_of_ne Q lamPlus fun e => ?_
  obtain ⟨-, h0, h1, -⟩ := insertTriple_kappa_middle x s
  rw [e] at h0 h1
  exact h.elim (· h0) (· h1)

omit [Fintype I] [DecidableEq I] in
/-- The arrangements between the red ends are those of the box. -/
theorem capIdem_mul_idem_insertTriple (x : CapPlace lamPlus j ν)
    (s : {s : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j) //
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card (capContent C w lamPlus j)}) :
    capIdem C Q w x * TensorProductAlgebra.idem Q lamPlus (insertTriple x s.1) =
      TensorProductAlgebra.idem Q lamPlus (insertTriple x s.1) := by
  classical
  rw [capIdem, finsum_eq_sum_of_fintype]
  refine (Finset.sum_mul _ _ _).trans ?_
  rw [Finset.sum_eq_single s]
  · exact TensorProductAlgebra.idem_mul_idem Q lamPlus _
  · intro u _ hu
    refine TensorProductAlgebra.idem_mul_idem_of_ne Q lamPlus fun e => hu (Subtype.ext ?_)
    have hw := congrArg StendhalTriple.word e
    rw [word_insertTriple, word_insertTriple, List.append_assoc, List.append_assoc] at hw
    exact word_injective (List.append_cancel_right (List.append_cancel_left hw))
  · simp

omit [DecidableEq I] [Fintype I] in
include hν in
/-- The strand that passes under the cap stands in the gap. -/
theorem getElem?_toTriple_passes (ht : x.triple = y.triple) {b : Fin (Multiset.card ν)}
    (hp : x.Passes y b) :
    (x.triple.toTriple hν).1[x.pos + j]? = some (some (x.triple.seq b)) := by
  obtain ⟨h0, h1⟩ := hp
  have hb : blackPos x.triple.kappa b = x.pos + j := by
    rw [blackPos_eq_add (c := j) _ (Nat.le_of_lt_succ j.isLt)
      (fun r hr => (kappa_le_pos x hr).trans_eq h0) (fun r hr => ?_), h0]
    have := pos_le_kappa y hr
    rw [← ht] at this
    omega
  rw [toTriple_val, ← hb, getElem?_blackPos]

omit [Fintype I] [DecidableEq I] in
/-- The chain from the left, cut off above, is the slide. -/
theorem capIdem_mul_chainFromLeft (ht : x.triple = y.triple) {b : Fin (Multiset.card ν)}
    (hp : x.Passes y b) :
    capIdem C Q w y * chainFromLeft C Q w x =
      toBelow C Q w lamPlus j hν hg hQ
          (slide _ lamPlus (μ + g) (x.pos + j) (Canon.KLR.size g + 2)) * capIdem C Q w x := by
  classical
  obtain ⟨h0, h1⟩ := id hp
  set n := Multiset.card (capContent C w lamPlus j) with hn
  have hsize : Canon.KLR.size g = n := by rw [Canon.KLR.size, hg]
  have hcard : Multiset.card (ν + capContent C w lamPlus j) = Multiset.card ν + n :=
    Multiset.card_add _ _
  have hgap' : (x.triple.toTriple hν).IsGap j (x.pos + j + 1) := by
    rw [ht, Nat.add_right_comm, show x.pos + 1 = y.pos by omega]
    exact isGap_pos_add hν y
  rw [chainFromLeft]
  conv_lhs => rw [capIdem.eq_def C Q w x, finsum_eq_sum_of_fintype]
  conv_rhs => rw [capIdem.eq_def C Q w x, finsum_eq_sum_of_fintype]
  refine ((congrArg (capIdem C Q w y * ·) (Finset.mul_sum _ _ _)).trans
    (Finset.mul_sum _ _ _)).trans ((Finset.sum_congr rfl fun s _ => ?_).trans
    (Finset.mul_sum _ _ _).symm)
  set T0 := insertTriple x s.1 with hT0
  obtain ⟨klow, kc, ks, khigh⟩ := insertTriple_kappa_middle x s
  rw [← hT0] at klow kc ks khigh
  rw [← hn] at ks khigh
  have hlow : ∀ r : Fin (l + 2), (r : ℕ) < j → (T0.kappa r : ℕ) ≤ x.pos := fun r hr => by
    obtain ⟨m, hm, e⟩ := klow r hr
    rw [e]
    exact kappa_le_pos x hm
  have hhigh : ∀ r : Fin (l + 2), (j : ℕ) + 2 ≤ r → x.pos + n < T0.kappa r := fun r hr => by
    obtain ⟨m, hm, e⟩ := khigh r hr
    have := pos_le_kappa y hm
    rw [← ht] at this
    omega
  have hbn : x.pos + n < Multiset.card (ν + capContent C w lamPlus j) := by
    have := b.isLt; omega
  have hcases : ∀ r : Fin (l + 2), (r : ℕ) < j ∨ r = j.castSucc ∨ r = j.succ ∨
      (j : ℕ) + 2 ≤ r := fun r => by
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
  have hpos0 : blackPos T0.kappa ⟨x.pos + n, hbn⟩ = redPos T0.kappa j.succ + 1 := by
    rw [blackPos_eq_add (c := j + 2) _ (by omega) (fun r hr => ?_) (fun r hr => ?_)]
    · simp only [redPos, ks, Fin.val_succ]; omega
    · rcases hcases r with h | rfl | rfl | h
      · have := hlow r h; simp only; omega
      · simp only; omega
      · simp only; omega
      · omega
    · simpa using hhigh r hr
  obtain ⟨T', hs, -⟩ := exists_step_of_pos T0 hpos0
  have kc' : (T'.kappa j.castSucc : ℕ) = x.pos := by
    rw [hs.2.2 _ (by simp [Fin.ext_iff]), kc]
  have ks' : (T'.kappa j.succ : ℕ) = x.pos + n + 1 := by rw [hs.2.1, ks]
  have hlow' : ∀ r : Fin (l + 2), (r : ℕ) < j + 1 → (T'.kappa r : ℕ) ≤ x.pos := fun r hr => by
    rw [hs.2.2 r (by rintro rfl; simp at hr)]
    rcases hcases r with h | rfl | rfl | h
    · exact hlow r h
    · exact kc.le
    · simp at hr
    · omega
  have hhigh' : ∀ r : Fin (l + 2), (j : ℕ) + 1 ≤ r → x.pos + n < T'.kappa r := fun r hr => by
    rcases hcases r with h | rfl | rfl | h
    · omega
    · simp at hr
    · omega
    · rw [hs.2.2 r (by rintro rfl; simp at h)]; exact hhigh r h
  have hblack : ∀ B : Fin (Multiset.card (ν + capContent C w lamPlus j)), x.pos ≤ (B : ℕ) →
      (B : ℕ) ≤ x.pos + n → blackPos T'.kappa B = B + ((j : ℕ) + 1) := fun B hB hB' =>
    blackPos_eq_add _ (by omega) (fun r hr => (hlow' r hr).trans hB)
      (fun r hr => lt_of_le_of_lt hB' (hhigh' r hr))
  obtain ⟨T'', hk, hprod, hend⟩ := prod_crossAt_mul_idem hν hg hQ n T' (a := x.pos)
    (q := x.pos + j + 1) hbn fun B hB hB' => by rw [hblack B hB hB']; omega
  have hpos1 : blackPos T''.kappa ⟨x.pos, by omega⟩ = redPos T''.kappa j.castSucc + 1 := by
    rw [hk, hblack _ le_rfl (by simp)]
    simp only [redPos, kc', Fin.val_castSucc]
    omega
  obtain ⟨U, hu, -⟩ := exists_step_of_pos T'' hpos1
  have hq0 : redPos T''.kappa j.castSucc = x.pos + j := by
    simp only [redPos, hk, kc', Fin.val_castSucc]
  have hq1 : redPos T0.kappa j.succ = x.pos + j + 1 + n := by
    simp only [redPos, ks, Fin.val_succ]; omega
  -- only the step is seen at the first crossing
  have e1 := mul_redAt_mul_idem_up (z := capIdem C Q w y *
      (redAt Q lamPlus j.castSucc *
        ((List.range n).map fun i => crossAt Q lamPlus (x.pos + i)).prod)) hs
    fun A hA => ((keepsKappa_redAt (r := j.succ) (r' := j.castSucc)
      (by simp [Fin.ext_iff])).mul (by
      simpa [List.map_map, Function.comp_def] using
        keepsKappa_prod_crossAt (Q := Q) j.succ ((List.range n).map fun i => x.pos + i))
      ).mul_mul_idem_eq_zero fun V hV => capIdem_mul_idem_eq_zero y (.inr (by
        have := congrArg Fin.val hV; omega))
  -- only the step is seen at the last crossing
  have e2 := mul_redAt_mul_idem_up (z := capIdem C Q w y) hu fun A hA =>
    capIdem_mul_idem_eq_zero y (.inl (by rw [hk, kc'] at hA; omega))
  have hlast := toBelow_tau_mul_idem_up hν hg hQ hs hq1
  have hfirst := toBelow_tau_mul_idem_up hν hg hQ hu hq0
  have habs : TensorProductAlgebra.idem Q lamPlus T' *
      TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.up Q lamPlus hs) =
      TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.up Q lamPlus hs) := by
    rw [← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.idem_mul_up]
  have hslide : toBelow C Q w lamPlus j hν hg hQ
      (slide _ lamPlus (μ + g) (x.pos + j) (n + 2)) =
      toBelow C Q w lamPlus j hν hg hQ (Canon.StendhalAlgebra.tau _ lamPlus (μ + g) (x.pos + j)) *
        (toBelow C Q w lamPlus j hν hg hQ (slide _ lamPlus (μ + g) (x.pos + j + 1) n) *
          toBelow C Q w lamPlus j hν hg hQ
            (Canon.StendhalAlgebra.tau _ lamPlus (μ + g) (x.pos + j + 1 + n))) := by
    have k1 : slide hQ.toOther lamPlus (μ + g) (x.pos + j) 1 =
        Canon.StendhalAlgebra.tau hQ.toOther lamPlus (μ + g) (x.pos + j) := one_mul _
    have k2 : slide hQ.toOther lamPlus (μ + g) (x.pos + j + 1) (n + 1) =
        slide hQ.toOther lamPlus (μ + g) (x.pos + j + 1) n *
          Canon.StendhalAlgebra.tau hQ.toOther lamPlus (μ + g) (x.pos + j + 1 + n) := rfl
    rw [show n + 2 = 1 + (n + 1) by omega, Stendhal.slide_add, k1, k2, map_mul, map_mul]
  have hframe : toBelow C Q w lamPlus j hν hg hQ
        (slide _ lamPlus (μ + g) (x.pos + j) (Canon.KLR.size g + 2)) *
        TensorProductAlgebra.idem Q lamPlus T0 =
      TensorProductAlgebra.idem Q lamPlus (insertTriple y s.1) *
        toBelow C Q w lamPlus j hν hg hQ
          (slide _ lamPlus (μ + g) (x.pos + j) (Canon.KLR.size g + 2)) := by
    have := congrArg (toBelow C Q w lamPlus j hν hg hQ)
      (Stendhal.slide_mul_idem_frame (P := hQ.toOther) (Λ := lamPlus) (isGap_pos_add hν x)
        hgap' (getElem?_toTriple_passes hν ht hp) (s.1.toTriple hg))
    rw [map_mul, map_mul, toBelow_idem, Stendhal.idem_frame] at this
    rw [this, ← toBelow_idem hν hg hQ y, Stendhal.idem_frame, ← ht,
      show y.pos + (j : ℕ) = x.pos + j + 1 by omega]
  calc _ = capIdem C Q w y * (redAt Q lamPlus j.castSucc *
          ((List.range n).map fun i => crossAt Q lamPlus (x.pos + i)).prod) *
          redAt Q lamPlus j.succ * TensorProductAlgebra.idem Q lamPlus T0 := by
        simp only [mul_assoc]; rfl
    _ = capIdem C Q w y * redAt Q lamPlus j.castSucc *
          (((List.range n).map fun i => crossAt Q lamPlus (x.pos + i)).prod *
            TensorProductAlgebra.idem Q lamPlus T') *
          TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.up Q lamPlus hs) := by
        rw [e1]
        conv_lhs => rw [← habs]
        simp only [mul_assoc]
    _ = capIdem C Q w y * redAt Q lamPlus j.castSucc * TensorProductAlgebra.idem Q lamPlus T'' *
          (toBelow C Q w lamPlus j hν hg hQ (slide _ lamPlus (μ + g) (x.pos + j + 1) n) *
            TensorProductAlgebra.idem Q lamPlus T') *
          TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.up Q lamPlus hs) := by
        conv_lhs => rw [hprod, hend]
        simp only [mul_assoc]
    _ = capIdem C Q w y * (toBelow C Q w lamPlus j hν hg hQ
          (slide _ lamPlus (μ + g) (x.pos + j) (Canon.KLR.size g + 2)) *
            TensorProductAlgebra.idem Q lamPlus T0) := by
        rw [e2, ← hfirst]
        conv_rhs => rw [hsize, hslide, mul_assoc _ _ (TensorProductAlgebra.idem Q lamPlus T0),
          mul_assoc _ _ (TensorProductAlgebra.idem Q lamPlus T0), hlast, ← habs,
          ← mul_assoc _ _ (TensorProductAlgebra.mk Q lamPlus _), hend]
        simp only [mul_assoc]
    _ = _ := by rw [hframe, ← mul_assoc, capIdem_mul_idem_insertTriple, ← hframe]

omit [Fintype I] [DecidableEq I] in
/-- The chain from the right, cut off above, is the slide back. -/
theorem capIdem_mul_chainFromRight (ht : x.triple = y.triple) {b : Fin (Multiset.card ν)}
    (hp : x.Passes y b) :
    capIdem C Q w x * chainFromRight C Q w x y =
      toBelow C Q w lamPlus j hν hg hQ
          (slideBack _ lamPlus (μ + g) (x.pos + j) (Canon.KLR.size g + 2)) * capIdem C Q w y := by
  classical
  obtain ⟨h0, h1⟩ := id hp
  set n := Multiset.card (capContent C w lamPlus j) with hn
  have hsize : Canon.KLR.size g = n := by rw [Canon.KLR.size, hg]
  have hcard : Multiset.card (ν + capContent C w lamPlus j) = Multiset.card ν + n :=
    Multiset.card_add _ _
  have hgap' : (x.triple.toTriple hν).IsGap j (x.pos + j + 1) := by
    rw [ht, Nat.add_right_comm, show x.pos + 1 = y.pos by omega]
    exact isGap_pos_add hν y
  rw [chainFromRight]
  conv_lhs => rw [capIdem.eq_def C Q w y, finsum_eq_sum_of_fintype]
  conv_rhs => rw [capIdem.eq_def C Q w y, finsum_eq_sum_of_fintype]
  refine ((congrArg (capIdem C Q w x * ·) (Finset.mul_sum _ _ _)).trans
    (Finset.mul_sum _ _ _)).trans ((Finset.sum_congr rfl fun s _ => ?_).trans
    (Finset.mul_sum _ _ _).symm)
  set T1 := insertTriple y s.1 with hT1
  obtain ⟨klow, kc, ks, khigh⟩ := insertTriple_kappa_middle y s
  rw [← hT1] at klow kc ks khigh
  rw [← hn] at ks khigh
  have hlow : ∀ r : Fin (l + 2), (r : ℕ) < j → (T1.kappa r : ℕ) ≤ x.pos := fun r hr => by
    obtain ⟨m, hm, e⟩ := klow r hr
    have := kappa_le_pos x hm
    rw [ht] at this
    omega
  have hhigh : ∀ r : Fin (l + 2), (j : ℕ) + 2 ≤ r → x.pos + n < T1.kappa r := fun r hr => by
    obtain ⟨m, hm, e⟩ := khigh r hr
    have := pos_le_kappa y hm
    omega
  have hbn : x.pos + n < Multiset.card (ν + capContent C w lamPlus j) := by
    have := b.isLt; omega
  have hcases : ∀ r : Fin (l + 2), (r : ℕ) < j ∨ r = j.castSucc ∨ r = j.succ ∨
      (j : ℕ) + 2 ≤ r := fun r => by
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
  have hpos1 : redPos T1.kappa j.castSucc = blackPos T1.kappa ⟨x.pos, by omega⟩ + 1 := by
    rw [blackPos_eq_add (c := j) _ (by omega) (fun r hr => hlow r hr) (fun r hr => ?_)]
    · simp only [redPos, kc, Fin.val_castSucc]; omega
    · rcases hcases r with h | rfl | rfl | h
      · omega
      · simp only; omega
      · simp only; omega
      · have := hhigh r h; simp only; omega
  obtain ⟨T', hs, -⟩ := exists_step_to_of_pos T1 hpos1
  have kc' : (T'.kappa j.castSucc : ℕ) = x.pos := by
    have := hs.2.1; omega
  have ks' : (T'.kappa j.succ : ℕ) = x.pos + n + 1 := by
    rw [← hs.2.2 _ (by simp [Fin.ext_iff]), ks]; omega
  have hlow' : ∀ r : Fin (l + 2), (r : ℕ) < j + 1 → (T'.kappa r : ℕ) ≤ x.pos := fun r hr => by
    rcases hcases r with h | rfl | rfl | h
    · rw [← hs.2.2 r (by rintro rfl; simp at h)]; exact hlow r h
    · exact kc'.le
    · simp at hr
    · omega
  have hhigh' : ∀ r : Fin (l + 2), (j : ℕ) + 1 ≤ r → x.pos + n < T'.kappa r := fun r hr => by
    rcases hcases r with h | rfl | rfl | h
    · omega
    · simp at hr
    · omega
    · rw [← hs.2.2 r (by rintro rfl; simp at h)]; exact hhigh r h
  have hblack : ∀ B : Fin (Multiset.card (ν + capContent C w lamPlus j)), x.pos ≤ (B : ℕ) →
      (B : ℕ) ≤ x.pos + n → blackPos T'.kappa B = B + ((j : ℕ) + 1) := fun B hB hB' =>
    blackPos_eq_add _ (by omega) (fun r hr => (hlow' r hr).trans hB)
      (fun r hr => lt_of_le_of_lt hB' (hhigh' r hr))
  obtain ⟨T'', hk, hprod, hend⟩ := prod_reverse_crossAt_mul_idem hν hg hQ n T' (a := x.pos)
    (q := x.pos + j + 1) hbn fun B hB hB' => by rw [hblack B hB hB']; omega
  have hpos2 : redPos T''.kappa j.succ = blackPos T''.kappa ⟨x.pos + n, hbn⟩ + 1 := by
    rw [hk, hblack _ (by simp) le_rfl]
    simp only [redPos, ks', Fin.val_succ]
    omega
  obtain ⟨U, hu, -⟩ := exists_step_to_of_pos T'' hpos2
  have hq0 : redPos T'.kappa j.castSucc = x.pos + j := by
    simp only [redPos, kc', Fin.val_castSucc]
  have hq1 : redPos U.kappa j.succ = x.pos + j + 1 + n := by
    have := hu.2.1
    rw [hk] at this
    simp only [redPos, Fin.val_succ]
    omega
  -- only the step is seen at the first crossing
  have e1 := mul_redAt_mul_idem_down (z := capIdem C Q w x *
      (redAt Q lamPlus j.succ *
        ((List.range n).reverse.map fun i => crossAt Q lamPlus (x.pos + i)).prod)) hs
    fun A hA => ((keepsKappa_redAt (r := j.castSucc) (r' := j.succ)
      (by simp [Fin.ext_iff])).mul (by
      simpa [List.map_map, Function.comp_def] using
        keepsKappa_prod_crossAt (Q := Q) j.castSucc
          ((List.range n).reverse.map fun i => x.pos + i))
      ).mul_mul_idem_eq_zero fun V hV => capIdem_mul_idem_eq_zero x (.inl (by
        have := congrArg Fin.val hV; omega))
  -- only the step is seen at the last crossing
  have e2 := mul_redAt_mul_idem_down (z := capIdem C Q w x) hu fun A hA =>
    capIdem_mul_idem_eq_zero x (.inr (by rw [hk, ks'] at hA; omega))
  have hlast := toBelow_tau_mul_idem_down hν hg hQ hu hq1
  have hfirst := toBelow_tau_mul_idem_down hν hg hQ hs hq0
  have habs : TensorProductAlgebra.idem Q lamPlus T' *
      TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.down Q lamPlus hs) =
      TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.down Q lamPlus hs) := by
    rw [← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.idem_mul_down]
  have hslide : toBelow C Q w lamPlus j hν hg hQ
      (slideBack _ lamPlus (μ + g) (x.pos + j) (n + 2)) =
      toBelow C Q w lamPlus j hν hg hQ
          (Canon.StendhalAlgebra.tau _ lamPlus (μ + g) (x.pos + j + 1 + n)) *
        toBelow C Q w lamPlus j hν hg hQ (slideBack _ lamPlus (μ + g) (x.pos + j + 1) n) *
          toBelow C Q w lamPlus j hν hg hQ
            (Canon.StendhalAlgebra.tau _ lamPlus (μ + g) (x.pos + j)) := by
    have k1 : slideBack hQ.toOther lamPlus (μ + g) (x.pos + j) 1 =
        Canon.StendhalAlgebra.tau hQ.toOther lamPlus (μ + g) (x.pos + j) := mul_one _
    have k2 : slideBack hQ.toOther lamPlus (μ + g) (x.pos + j + 1) (n + 1) =
        Canon.StendhalAlgebra.tau hQ.toOther lamPlus (μ + g) (x.pos + j + 1 + n) *
          slideBack hQ.toOther lamPlus (μ + g) (x.pos + j + 1) n := rfl
    rw [show n + 2 = 1 + (n + 1) by omega, Stendhal.slideBack_add, k1, k2, map_mul, map_mul]
  have hframe : toBelow C Q w lamPlus j hν hg hQ
        (slideBack _ lamPlus (μ + g) (x.pos + j) (Canon.KLR.size g + 2)) *
        TensorProductAlgebra.idem Q lamPlus T1 =
      TensorProductAlgebra.idem Q lamPlus (insertTriple x s.1) *
        toBelow C Q w lamPlus j hν hg hQ
          (slideBack _ lamPlus (μ + g) (x.pos + j) (Canon.KLR.size g + 2)) := by
    have := congrArg (toBelow C Q w lamPlus j hν hg hQ)
      (Stendhal.slideBack_mul_idem_frame (P := hQ.toOther) (Λ := lamPlus)
        (isGap_pos_add hν x) hgap' (getElem?_toTriple_passes hν ht hp) (s.1.toTriple hg))
    rw [map_mul, map_mul, toBelow_idem, Stendhal.idem_frame] at this
    rw [← this, ← toBelow_idem hν hg hQ y, Stendhal.idem_frame, ← ht,
      show y.pos + (j : ℕ) = x.pos + j + 1 by omega]
  calc _ = capIdem C Q w x * (redAt Q lamPlus j.succ *
          ((List.range n).reverse.map fun i => crossAt Q lamPlus (x.pos + i)).prod) *
          redAt Q lamPlus j.castSucc * TensorProductAlgebra.idem Q lamPlus T1 := by
        simp only [mul_assoc]; rfl
    _ = capIdem C Q w x * redAt Q lamPlus j.succ *
          (((List.range n).reverse.map fun i => crossAt Q lamPlus (x.pos + i)).prod *
            TensorProductAlgebra.idem Q lamPlus T') *
          TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.down Q lamPlus hs) := by
        rw [e1]
        conv_lhs => rw [← habs]
        simp only [mul_assoc]
    _ = capIdem C Q w x * redAt Q lamPlus j.succ * TensorProductAlgebra.idem Q lamPlus T'' *
          (toBelow C Q w lamPlus j hν hg hQ (slideBack _ lamPlus (μ + g) (x.pos + j + 1) n) *
            TensorProductAlgebra.idem Q lamPlus T') *
          TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.down Q lamPlus hs) := by
        conv_lhs => rw [hprod, hend]
        simp only [mul_assoc]
    _ = capIdem C Q w x * (toBelow C Q w lamPlus j hν hg hQ
          (slideBack _ lamPlus (μ + g) (x.pos + j) (Canon.KLR.size g + 2)) *
            TensorProductAlgebra.idem Q lamPlus T1) := by
        rw [e2, ← hlast]
        conv_rhs => rw [hsize, hslide, mul_assoc _ _ (TensorProductAlgebra.idem Q lamPlus T1),
          hfirst, ← habs, mul_assoc, ← mul_assoc _ _ (TensorProductAlgebra.mk Q lamPlus _), hend]
        simp only [mul_assoc]
    _ = _ := by rw [hframe, ← mul_assoc, capIdem_mul_idem_insertTriple, ← hframe]

omit [Fintype I] [DecidableEq I] in
include hν hg hQ in
/-- Below a diagram inserted at a maximum only the arrangements between the red ends matter. -/
theorem insertDiagram_mul_sub_mem [Fact (IsParameterPolynomials C Q)]
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j)))
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    insertDiagram x v * z - insertDiagram x v * (capIdem C Q w x * z) ∈
      boxKilled C Q D w x := by
  classical
  set Bel := toBelow C Q w lamPlus j hν hg hQ
  set π := frame lamPlus g (isGap_pos_add hν x)
  set U := Bel (π.unit hQ.toOther) with hU
  have h1 : insertDiagram x v * (1 - U) ∈ boxKilled C Q D w x := by
    rw [mul_sub, mul_one, (insertDiagram_mul_toBelow_unit hν hg hQ x v).2.eq,
      ← one_mul (insertDiagram x v), ← mul_assoc, ← sub_mul, ← hU, mul_one, ← op_smul_eq_mul]
    exact Submodule.smul_mem _ _ (one_sub_toBelow_unit_mem hν hg hQ x)
  let S : Finset (StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j)) :=
    Finset.univ.filter fun s => ¬((s.kappa 0 : ℕ) = 0 ∧
      (s.kappa 1 : ℕ) = Multiset.card (capContent C w lamPlus j))
  have hR : StendhalAlgebra.toOther hQ (capPair lamPlus j) hg
      (StendhalAlgebra.mk Q _ v * ∑ s ∈ S, StendhalAlgebra.idem Q _ s) ∈
      boxRelations C Q D w lamPlus j hg hQ := by
    rw [toOther_mem_boxRelations_iff, map_mul, TensorProductAlgebra.flip_mul, map_sum, map_sum]
    refine (congrArg (· ∈ _) (Finset.sum_mul _ _ _)).mpr (sum_mem fun s hs => ?_)
    rw [TensorProductAlgebra.mk_idem, TensorProductAlgebra.flip_idem]
    exact idem_mul_mem_span_killed_of_not_middle (Finset.mem_filter.1 hs).2 _
  have hdec : U - capIdem C Q w x =
      Bel (π.hom hQ.toOther (StendhalAlgebra.toOther hQ _ hg
        (∑ s ∈ S, StendhalAlgebra.idem Q _ s))) := by
    have hM : capIdem C Q w x = ∑ s ∈ Sᶜ,
        TensorProductAlgebra.idem Q lamPlus (insertTriple x s) := by
      rw [capIdem, finsum_eq_sum_of_fintype]
      refine (Finset.sum_subtype _ (fun s => ?_)
        (fun s => TensorProductAlgebra.idem Q lamPlus (insertTriple x s))).symm
      simp [S]
    have hsum : U = ∑ s, TensorProductAlgebra.idem Q lamPlus (insertTriple x s) := by
      rw [hU, ← Placement.sum_idem, map_sum,
        ← (tripleEquiv (lam := capPair lamPlus j) hg).sum_comp]
      exact Finset.sum_congr rfl fun s _ => toBelow_idem hν hg hQ x s
    rw [map_sum, map_sum, map_sum, hsum, hM, ← Finset.sum_add_sum_compl S, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun s _ => by
      rw [StendhalAlgebra.toOther_idem, Placement.hom_e, toBelow_idem]
  have h2 : insertDiagram x v * (U - capIdem C Q w x) ∈ boxKilled C Q D w x := by
    have e : U * (U - capIdem C Q w x) = U - capIdem C Q w x := by
      rw [hdec, hU, ← map_mul, ← Placement.hom_one, ← map_mul (π.hom _), one_mul]
    rw [← e, ← mul_assoc, (insertDiagram_mul_toBelow_unit hν hg hQ x v).1, hdec, ← map_mul,
      ← map_mul (π.hom _), ← map_mul]
    exact toBelow_mem_boxKilled hν hg hQ x (Submodule.mem_sup_left
      (Submodule.subset_span ⟨1, .inr ⟨_, hR, (mul_one _).symm⟩⟩))
  have := Submodule.smul_mem _ (op z) (add_mem h1 h2)
  rwa [op_smul_eq_mul, ← mul_add, sub_add_sub_cancel, mul_sub, mul_one, sub_mul,
    mul_assoc] at this

end FloerLinks.Webster

end
