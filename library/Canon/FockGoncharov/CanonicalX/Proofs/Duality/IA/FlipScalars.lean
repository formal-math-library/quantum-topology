import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IA.FlipOrbits

/-!
# The scalars of the curves under a flip

The scalars that the passages of all the curves of an `A`-point collect at a flip multiply to the
change of the monomial of its coordinates.

## Main results

* `prod_crossWeight`: the product of the scalars.
* `prod_xFlip_zpow_tropAFlip`: the monomial in the two charts.
-/

namespace ConjectureProofs.FGDuality.IA

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

section FlipTrace

variable {K : Type*} [Field K]

/-- The product of the scalar multiples `c i • (G i * M i * (G (i + 1))⁻¹)`, `i < m`, of
conjugates by invertible matrices telescopes: it is the product of the scalars times
`G 0 * (M 0 * ⋯ * M (m - 1)) * (G m)⁻¹`. -/
theorem prod_map_smul_conj (c : ℕ → K) (G M : ℕ → Matrix (Fin 2) (Fin 2) K) (m : ℕ)
    (hG : ∀ i, IsUnit (G i).det) :
    ((List.range m).map fun i => c i • (G i * M i * (G (i + 1))⁻¹)).prod =
      ((List.range m).map c).prod • (G 0 * ((List.range m).map M).prod * (G m)⁻¹) := by
  induction m with
  | zero => simp [Matrix.mul_nonsing_inv _ (hG 0)]
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, ih]
    rw [smul_mul_smul_comm]
    congr 1
    calc G 0 * ((List.range m).map M).prod * (G m)⁻¹ * (G m * M m * (G (m + 1))⁻¹)
        = G 0 * ((List.range m).map M).prod * ((G m)⁻¹ * G m) * M m * (G (m + 1))⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = G 0 * (((List.range m).map M).prod * M m) * (G (m + 1))⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ (hG m), Matrix.mul_one, Matrix.mul_assoc (G 0)]

/-- The powers of a conjugate `G * P * G⁻¹` by an invertible matrix are the conjugates of the
powers of `P`. -/
theorem conj_nonsing_inv_pow (G P : Matrix (Fin 2) (Fin 2) K) (hG : IsUnit G.det) (n : ℕ) :
    (G * P * G⁻¹) ^ n = G * P ^ n * G⁻¹ := by
  induction n with
  | zero => simp [Matrix.mul_nonsing_inv _ hG]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc G * P ^ n * G⁻¹ * (G * P * G⁻¹) = G * P ^ n * (G⁻¹ * G) * P * G⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = G * (P ^ n * P) * G⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hG, Matrix.mul_one, Matrix.mul_assoc G]

/-- **Telescoping.** If every matrix `M i` is replaced by a scalar multiple of its
conjugate `G i * M i * (G (i + 1))⁻¹` by invertible matrices, and the last of the matrices `G`
is the first, the traces of the powers of the product are multiplied by the powers of the
product of the scalars. -/
theorem trace_pow_prod_conj (c : ℕ → K) (G M : ℕ → Matrix (Fin 2) (Fin 2) K) (m : ℕ)
    (hG : ∀ i, IsUnit (G i).det) (hm : G m = G 0) (n : ℕ) :
    Matrix.trace (((List.range m).map fun i => c i • (G i * M i * (G (i + 1))⁻¹)).prod ^ n) =
      ((List.range m).map c).prod ^ n * Matrix.trace (((List.range m).map M).prod ^ n) := by
  rw [prod_map_smul_conj c G M m hG, hm, smul_pow, conj_nonsing_inv_pow _ _ (hG 0),
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ (hG 0),
    Matrix.one_mul]

end FlipTrace

section FlipScalars

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)
  {K : Type*} [Field K]

/-- The scalar of a path that enters the quadrilateral of the edge `k` along the oriented edge
`d` and leaves it along the oriented edge `e`: with the ends `(k, false), p, q` and
`(k, true), r, s` at the two vertices of `k`, it is `(1 + (x k)⁻¹)⁻¹` when the path crosses
between the sides `p` and `r`, `1 + x k` when it crosses between the sides `q` and `s`, and `1`
otherwise. -/
def crossScalar (x : E → K) (d e : E × Bool) : K :=
  if (otherEnd d = Γ.rot (k, false) ∧ e = Γ.rot (k, true)) ∨
      (otherEnd d = Γ.rot (k, true) ∧ e = Γ.rot (k, false)) then (1 + (x k)⁻¹)⁻¹
  else if (otherEnd d = Γ.rot (Γ.rot (k, false)) ∧ e = Γ.rot (Γ.rot (k, true))) ∨
      (otherEnd d = Γ.rot (Γ.rot (k, true)) ∧ e = Γ.rot (Γ.rot (k, false))) then 1 + x k
  else 1

omit [Fintype E] in
/-- The scalar of a crossing is the same for the path run backwards. -/
theorem crossScalar_otherEnd (hk : ¬ Γ.IsLoop k) (x : E → K) (d e : E × Bool) :
    crossScalar Γ k x (otherEnd e) (otherEnd d) = crossScalar Γ k x d e := by
  -- the hypothesis `hk` is not needed: the two conditions are symmetric in the two ends
  have _ := hk
  unfold crossScalar
  rw [otherEnd_otherEnd_eq]
  exact if_congr (by tauto) rfl (if_congr (by tauto) rfl rfl)

variable {Γ}

omit [Fintype E] in
/-- The scalar of two paths before and after the flip that correspond as `FlipPass` lists is the
scalar of the crossing from their first oriented edge to their last. -/
theorem flipScalar_eq_crossScalar_of_flipPass (hk : ¬ Γ.IsLoop k) (x : E → K)
    {d e : E × Bool} {ρ ρ' : List (E × Bool)} (h : FlipPass Γ k d e ρ ρ') :
    flipScalar Γ k x d ρ ρ' = crossScalar Γ k x d e := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -, -⟩ := ends_ne Γ k hk
  cases h
  case away hd hp hq hr hs he => simp [flipScalar, crossScalar, hp, hq, hr, hs]
  case pq h => simp [flipScalar, crossScalar, h, hpq, hpq.symm, hpr, hps, hqr, hqs]
  case ps h => simp [flipScalar, crossScalar, h, hpq, hpr, hps, hps.symm, hqs.symm, hrs.symm]
  case pr h => simp [flipScalar, crossScalar, h, hpr, hpr.symm]
  case qp h => simp [flipScalar, crossScalar, h, hpq, hpq.symm, hpr, hps, hqr, hqs]
  case qs h => simp [flipScalar, crossScalar, h, hpq.symm, hps.symm, hqr, hqs, hqs.symm, hrs.symm]
  case qr h => simp [flipScalar, crossScalar, h, hpq.symm, hpr.symm, hqr, hqr.symm, hqs, hrs]
  case rs h =>
    simp [flipScalar, crossScalar, h, hpr.symm, hps.symm, hqr.symm, hqs.symm, hrs, hrs.symm]
  case rq h => simp [flipScalar, crossScalar, h, hpq.symm, hpr.symm, hqr, hqr.symm, hqs, hrs]
  case rp h => simp [flipScalar, crossScalar, h, hpr, hpr.symm]
  case sr h =>
    simp [flipScalar, crossScalar, h, hpr.symm, hps.symm, hqr.symm, hqs.symm, hrs, hrs.symm]
  case sq h => simp [flipScalar, crossScalar, h, hpq.symm, hps.symm, hqr, hqs, hqs.symm, hrs.symm]
  case sp h => simp [flipScalar, crossScalar, h, hpq, hpr, hps, hps.symm, hqs.symm, hrs.symm]

/-- The scalar of the monodromies of a pass before and after the flip is the scalar
of its crossing. -/
theorem flipScalar_passDarts (l : ATropicalPoint Γ) (hk : ¬ Γ.IsLoop k) (x : E → K)
    {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) (hsk : s.1.1 ≠ k) :
    flipScalar Γ k x s.1 (passDarts l k s) (passDarts (flipped l k) k s) =
      crossScalar Γ k x s.1 (nextOff l k s).1 :=
  flipScalar_eq_crossScalar_of_flipPass k hk x (flipPass_passDarts l k hk hs hsk).1

/-- The strand that precedes a strand on its curve. -/
def pred (l : ATropicalPoint Γ) (t : (E × Bool) × ℕ) : (E × Bool) × ℕ :=
  srev l (l.next (srev l t))

/-- The strand that precedes a strand is a strand, and the strand follows it. -/
theorem next_pred (l : ATropicalPoint Γ) {t : (E × Bool) × ℕ} (ht : t ∈ l.strands) :
    pred l t ∈ l.strands ∧ l.next (pred l t) = t ∧ pred l (l.next t) = t := by
  have h1 := srev_mem_strands l ht
  refine ⟨srev_mem_strands l (next_mem_strands l h1), ?_, ?_⟩
  · unfold pred
    rw [next_srev_next l h1, srev_srev l ht]
  · unfold pred
    rw [next_srev_next l ht, srev_srev l ht]

/-- The strand that precedes a strand is the strand reached from it one step before it
returns to itself. -/
theorem pred_eq_iterate (l : ATropicalPoint Γ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands)
    {P : ℕ} (h : l.next^[P + 1] s = s) : pred l s = l.next^[P] s := by
  obtain ⟨h1, h2, -⟩ := next_pred l hs
  refine next_injOn l (Finset.mem_coe.2 h1) (Finset.mem_coe.2 (iterate_mem_strands l P hs)) ?_
  rw [h2, ← Function.iterate_succ_apply' l.next P s, h]

/-- The product of the values of a function along the list of the first `n` numbers is its
product over the finite set of these numbers. -/
theorem prod_map_range_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.prod_range_succ, Finset.prod_range_succ, ih]

/-- The weight of a strand for the flip at `k`: the scalar of the crossing for a strand along
`k` in the direction `(k, false)` of a curve that crosses the quadrilateral, `1` for all other
strands. -/
def crossWeight (l : ATropicalPoint Γ) (x : E → K) (t : (E × Bool) × ℕ) : K :=
  if t.1 = (k, false) then crossScalar Γ k x (pred l t).1 (l.next t).1 else 1

/-- The product of a function around the curve of the reverse of a strand is the
product around the curve of the strand of the function of the reversed strands. -/
theorem orbitProd_srev (l : ATropicalPoint Γ) {M : Type*} [CommMonoid M]
    (φ : (E × Bool) × ℕ → M) {a : (E × Bool) × ℕ} (ha : a ∈ l.strands) :
    orbitProd l φ (srev l a) = orbitProd l (fun t => φ (srev l t)) a := by
  obtain ⟨P, hP, h, hmin⟩ := exists_period l ha
  obtain ⟨h', hmin'⟩ := period_srev l ha h hmin
  have hlen : (l.route a).length = P + 1 := by
    rw [route_eq_map l hP h hmin, List.length_map, List.length_range]
  have hlen' : (l.route (srev l a)).length = P + 1 := by
    rw [route_eq_map l hP h' hmin', List.length_map, List.length_range]
  unfold orbitProd
  rw [hlen, hlen', prod_map_range_eq_prod_range, prod_map_range_eq_prod_range,
    Finset.prod_range_succ', Finset.prod_range_succ' _ P]
  congr 1
  rw [← Finset.prod_range_reflect (fun j => φ (srev l (l.next^[j + 1] a))) P]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [iterate_srev_of_iterate_eq l ha h (Nat.succ_le_succ hi.le)]
  have h1 : P + 1 - (i + 1) = P - 1 - i + 1 := by omega
  rw [h1]

/-- The weight of a strand for the flip depends only on its closed path. -/
theorem crossWeight_eq_of_route_eq (l : ATropicalPoint Γ) (x : E → K)
    {s t : (E × Bool) × ℕ} (hs : s ∈ l.strands) (ht : t ∈ l.strands)
    (h : l.route s = l.route t) : crossWeight k l x s = crossWeight k l x t := by
  obtain ⟨P, hP, hp, hmin⟩ := exists_period l hs
  obtain ⟨Q, hQ, hq, hmin'⟩ := exists_period l ht
  have hPQ : P = Q := by
    have h1 := congrArg List.length h
    rw [route_eq_map l hP hp hmin, route_eq_map l hQ hq hmin', List.length_map,
      List.length_map, List.length_range, List.length_range] at h1
    exact Nat.succ_injective h1
  subst hPQ
  have h1 := fst_iterate_eq_of_route_eq l hs ht h 1
  rw [Function.iterate_one] at h1
  unfold crossWeight
  rw [fst_eq_of_route_eq l hs ht h, pred_eq_iterate l hs hp, pred_eq_iterate l ht hq,
    fst_iterate_eq_of_route_eq l hs ht h P, h1]

omit [Fintype E] in
/-- The scalar of a crossing is `1` for a path that turns at a vertex, when `k` is not a loop:
a crossing leaves the quadrilateral of `k` at the vertex where it did not enter. -/
theorem crossScalar_left_right (hk : ¬ Γ.IsLoop k) (x : E → K) (d : E × Bool) :
    crossScalar Γ k x d (Γ.left d) = 1 ∧ crossScalar Γ k x d (Γ.right d) = 1 := by
  obtain ⟨⟨-, -, h3, h4, -, -⟩, ⟨-, -, -, h10⟩, ⟨-, h12, -, -⟩⟩ := ends_ne Γ k hk
  have hl : Γ.rot (Γ.left d) = otherEnd d := (left_eq_iff Γ _ _).1 rfl
  have hr : Γ.right d = Γ.rot (otherEnd d) := right_apply Γ d
  constructor
  · unfold crossScalar
    rw [if_neg, if_neg]
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [h, h', Γ.rot_rot_rot] at hl
        exact h12 hl
      · rw [h, h', Γ.rot_rot_rot] at hl
        exact h10 hl
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [h, h'] at hl
        exact h3 hl.symm
      · rw [h, h'] at hl
        exact h4 hl
  · unfold crossScalar
    rw [if_neg, if_neg]
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [h, h', Γ.rot_rot_rot] at hr
        exact h10 hr.symm
      · rw [h, h', Γ.rot_rot_rot] at hr
        exact h12 hr.symm
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [h, h'] at hr
        exact h4 hr.symm
      · rw [h, h'] at hr
        exact h3 hr

/-- A strand along an edge other than `k` and its reverse have weight `1` for the flip at
`k`. -/
theorem crossWeight_mul_srev_of_fst_ne (l : ATropicalPoint Γ) (x : E → K)
    {b : (E × Bool) × ℕ} (hbk : b.1.1 ≠ k) :
    crossWeight k l x b * crossWeight k l x (srev l b) = 1 := by
  have h1 : crossWeight k l x b = 1 := if_neg fun h => hbk (congrArg Prod.fst h)
  have h2 : crossWeight k l x (srev l b) = 1 :=
    if_neg fun h => hbk (congrArg Prod.fst h : (otherEnd b.1).1 = k)
  rw [h1, h2, one_mul]

/-- The weights of a strand along `k` and of its reverse multiply to the scalar of the crossing
from the strand before it to the strand after it. -/
theorem crossWeight_next_mul_srev (l : ATropicalPoint Γ) (hk : ¬ Γ.IsLoop k) (x : E → K)
    {b : (E × Bool) × ℕ} (hb : b ∈ l.strands) (h : (l.next b).1.1 = k) :
    crossWeight k l x (l.next b) * crossWeight k l x (srev l (l.next b)) =
      crossScalar Γ k x b.1 (l.next (l.next b)).1 := by
  have ht : l.next b ∈ l.strands := next_mem_strands l hb
  obtain ⟨-, -, hpred⟩ := next_pred l hb
  have hfst : (l.next b).1 = (k, (l.next b).1.2) := Prod.ext h rfl
  cases hc : (l.next b).1.2 with
  | false =>
    rw [hc] at hfst
    have h1 : crossWeight k l x (l.next b) =
        crossScalar Γ k x (pred l (l.next b)).1 (l.next (l.next b)).1 := if_pos hfst
    have h2 : crossWeight k l x (srev l (l.next b)) = 1 := by
      refine if_neg fun h' => ?_
      have h3 : otherEnd (l.next b).1 = (k, false) := h'
      rw [hfst] at h3
      exact Bool.noConfusion (congrArg Prod.snd h3 : true = false)
    rw [h1, h2, mul_one, hpred]
  | true =>
    rw [hc] at hfst
    have h1 : crossWeight k l x (l.next b) = 1 := by
      refine if_neg fun h' => ?_
      rw [hfst] at h'
      exact Bool.noConfusion (congrArg Prod.snd h' : true = false)
    have h3 : (srev l (l.next b)).1 = (k, false) := by
      show otherEnd (l.next b).1 = (k, false)
      rw [hfst]
      rfl
    have h2 : crossWeight k l x (srev l (l.next b)) =
        crossScalar Γ k x (pred l (srev l (l.next b))).1 (l.next (srev l (l.next b))).1 :=
      if_pos h3
    have h4 : pred l (srev l (l.next b)) = srev l (l.next (l.next b)) := by
      unfold pred
      rw [srev_srev l ht]
    rw [h1, h2, one_mul, h4, next_srev_next l hb]
    exact crossScalar_otherEnd Γ k hk x b.1 (l.next (l.next b)).1

/-- The scalar of the crossing of a pass from a strand off `k` is the product of the weights of
the strands of the pass and of their reverses. -/
theorem prod_passStrands_crossWeight (l : ATropicalPoint Γ) (hk : ¬ Γ.IsLoop k) (x : E → K)
    {b : (E × Bool) × ℕ} (hb : b ∈ l.strands) (hbk : b.1.1 ≠ k) :
    ((passStrands l k b).map fun t => crossWeight k l x t * crossWeight k l x (srev l t)).prod =
      crossScalar Γ k x b.1 (nextOff l k b).1 := by
  by_cases h : (l.next b).1.1 = k
  · have hp : passStrands l k b = [b, l.next b] := if_pos h
    have hn : nextOff l k b = l.next (l.next b) := if_pos h
    rw [hp, hn, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one, crossWeight_mul_srev_of_fst_ne k l x hbk, one_mul]
    exact crossWeight_next_mul_srev k l hk x hb h
  · have hp : passStrands l k b = [b] := if_neg h
    have hn : nextOff l k b = l.next b := if_neg h
    rw [hp, hn, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      crossWeight_mul_srev_of_fst_ne k l x hbk]
    have hturn : (l.next b).1 = Γ.left b.1 ∨ (l.next b).1 = Γ.right b.1 := by
      unfold ATropicalPoint.next
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hturn with h' | h'
    · rw [h']
      exact (crossScalar_left_right k hk x b.1).1.symm
    · rw [h']
      exact (crossScalar_left_right k hk x b.1).2.symm

/-- **The scalars of the passes of a curve and the weights of its strands.** For a
strand `a` off `k`, the product of the scalars of the crossings of the passes of the curve of
`a` is the product of the weights of the strands of the curve in both directions. -/
theorem prod_crossScalar_eq (l : ATropicalPoint Γ) (hk : ¬ Γ.IsLoop k) (x : E → K)
    {a : (E × Bool) × ℕ} (ha : a ∈ l.strands) (hak : a.1.1 ≠ k) :
    ((List.range (Function.minimalPeriod (nextOff l k) a)).map fun i =>
        crossScalar Γ k x ((nextOff l k)^[i] a).1 ((nextOff l k)^[i + 1] a).1).prod =
      orbitProd l (crossWeight k l x) a * orbitProd l (crossWeight k l x) (srev l a) := by
  have hmul : orbitProd l (crossWeight k l x) a *
      orbitProd l (fun t => crossWeight k l x (srev l t)) a =
      orbitProd l (fun t => crossWeight k l x t * crossWeight k l x (srev l t)) a := by
    unfold orbitProd
    rw [← List.prod_map_mul]
  rw [orbitProd_srev l _ ha, hmul, orbitProd_eq_prod l k _ hk ha hak]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Function.iterate_succ_apply']
  exact (prod_passStrands_crossWeight k l hk x (nextOff_iterate_mem_strands l k i ha)
    (fst_nextOff_iterate_ne l k hk i hak)).symm

/-- The product over the positions below `W` of a weight that is `c` on the positions from `a`
up to `b` and `1` elsewhere is `c ^ (b - a)`. -/
theorem prod_range_ite_and {M : Type*} [CommMonoid M] (c : M) (a : ℕ) {b W : ℕ}
    (hb : b ≤ W) :
    ∏ j ∈ Finset.range W, (if a ≤ j ∧ j < b then c else 1) = c ^ (b - a) := by
  have h : (Finset.range W).filter (fun j => a ≤ j ∧ j < b) = Finset.Ico a b := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, h, Nat.card_Ico]

/-- The product over the positions below `W` of a weight that is `A` on the positions from `n`
up to `m`, `B` on the positions from `m` up to `n`, and `1` elsewhere. -/
theorem prod_range_ite_ite {M : Type*} [CommMonoid M] (A B : M) {m n W : ℕ} (hm : m ≤ W)
    (hn : n ≤ W) :
    ∏ j ∈ Finset.range W, (if n ≤ j ∧ j < m then A else if m ≤ j ∧ j < n then B else 1) =
      A ^ (m - n) * B ^ (n - m) := by
  rcases le_total m n with h | h
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, one_mul, ← prod_range_ite_and B m hn]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [if_neg (by omega)]
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, mul_one, ← prod_range_ite_and A n hm]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h1 : n ≤ j ∧ j < m
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1, if_neg (by omega)]

/-- The strand that precedes the strand that follows a strand is the strand itself. -/
theorem pred_next_of_mem (l : ATropicalPoint Γ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    pred l (l.next s) = s := by
  unfold pred
  rw [next_srev_next l hs, srev_srev l hs]

/-- The strand that precedes the strand in position `j` along `(k, false)`: with the ends
`(k, false), p, q` at the vertex, it arrives at `p` when `j` is below the number of strands that
arrive at `p` and turn left, and at `q` otherwise. -/
theorem fst_pred_mk (l : ATropicalPoint Γ) {j : ℕ} (hj : j < l.width (k, false)) :
    (pred l ((k, false), j)).1 =
      if j < l.bundle (otherEnd (Γ.rot (k, false))) then otherEnd (Γ.rot (k, false))
      else otherEnd (Γ.rot (Γ.rot (k, false))) := by
  have hu : Γ.rot (Γ.rot (Γ.rot (k, false))) = (k, false) := Γ.rot_rot_rot _
  have hwu := width_eq_bundle_add_bundle l ((k, false) : E × Bool)
  have hwq := width_eq_bundle_add_bundle l (Γ.rot (Γ.rot (k, false)))
  rw [hu] at hwq
  by_cases h : j < l.bundle (otherEnd (Γ.rot (k, false)))
  · rw [if_pos h]
    have hn : l.next (otherEnd (Γ.rot (k, false)), j) = ((k, false), j) :=
      (next_of_rot l (x := (k, false)) rfl rfl j).trans (if_pos h)
    have hmem : (otherEnd (Γ.rot (k, false)), j) ∈ l.strands := by
      rw [mem_strands]
      have hw : l.width (otherEnd (Γ.rot (k, false))) =
          l.bundle (otherEnd (Γ.rot (k, false))) + _ := rfl
      show j < l.width (otherEnd (Γ.rot (k, false)))
      omega
    have hp := pred_next_of_mem l hmem
    rw [hn] at hp
    rw [hp]
  · rw [if_neg h]
    have hwq' : l.width (otherEnd (Γ.rot (Γ.rot (k, false)))) =
        l.width (Γ.rot (Γ.rot (k, false))) := width_otherEnd l _
    have hn : l.next (otherEnd (Γ.rot (Γ.rot (k, false))),
        j + l.bundle (otherEnd (Γ.rot (Γ.rot (k, false)))) -
          l.bundle (otherEnd (Γ.rot (k, false)))) = ((k, false), j) := by
      refine (next_of_rot l (x := Γ.rot (k, false)) rfl hu _).trans ?_
      rw [if_neg (by omega)]
      refine Prod.ext rfl ?_
      show l.width (k, false) + (j + l.bundle (otherEnd (Γ.rot (Γ.rot (k, false)))) -
        l.bundle (otherEnd (Γ.rot (k, false)))) - l.width (Γ.rot (Γ.rot (k, false))) = j
      omega
    have hmem : (otherEnd (Γ.rot (Γ.rot (k, false))),
        j + l.bundle (otherEnd (Γ.rot (Γ.rot (k, false)))) -
          l.bundle (otherEnd (Γ.rot (k, false)))) ∈ l.strands := by
      rw [mem_strands]
      show j + l.bundle (otherEnd (Γ.rot (Γ.rot (k, false)))) -
        l.bundle (otherEnd (Γ.rot (k, false))) < l.width (otherEnd (Γ.rot (Γ.rot (k, false))))
      omega
    have hp := pred_next_of_mem l hmem
    rw [hn] at hp
    rw [hp]

/-- The strand that follows the strand in position `j` along `(k, false)`: with the ends
`(k, true), r, s` at the far vertex, it runs along `s` when `j` is below the number of strands
that turn left, and along `r` otherwise. -/
theorem fst_next_mk (l : ATropicalPoint Γ) (j : ℕ) :
    (l.next ((k, false), j)).1 =
      if j < l.bundle (k, false) then Γ.rot (Γ.rot (k, true)) else Γ.rot (k, true) := by
  have h : l.next ((k, false), j) =
      if j < l.bundle (k, false) then (Γ.rot (Γ.rot (k, true)), j)
      else (Γ.rot (k, true), l.width (Γ.rot (k, true)) + j - l.width (k, true)) :=
    next_of_rot l (x := Γ.rot (Γ.rot (k, true))) (y := (k, true)) (Γ.rot_rot_rot _) rfl j
  rw [h]
  split_ifs <;> rfl

/-- The weight of the strand in position `j` along `(k, false)`: with the ends
`(k, false), p, q` at the vertex, it is `(1 + (x k)⁻¹)⁻¹` from the number of strands that turn
left after `(k, false)` up to the number of those that arrive at `p` and turn left, `1 + x k`
from the second number up to the first, and `1` in the other positions. -/
theorem crossWeight_mk (l : ATropicalPoint Γ) (hk : ¬ Γ.IsLoop k) (x : E → K) {j : ℕ}
    (hj : j < l.width (k, false)) :
    crossWeight k l x ((k, false), j) =
      if l.bundle (k, false) ≤ j ∧ j < l.bundle (otherEnd (Γ.rot (k, false))) then
        (1 + (x k)⁻¹)⁻¹
      else if l.bundle (otherEnd (Γ.rot (k, false))) ≤ j ∧ j < l.bundle (k, false) then 1 + x k
      else 1 := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -, -⟩ := ends_ne Γ k hk
  unfold crossWeight crossScalar
  rw [if_pos rfl, fst_pred_mk k l hj, fst_next_mk k l j]
  by_cases h1 : j < l.bundle (otherEnd (Γ.rot (k, false))) <;>
    by_cases h2 : j < l.bundle (k, false)
  · have e1 : ¬ (l.bundle (k, false) ≤ j ∧ j < l.bundle (otherEnd (Γ.rot (k, false)))) := by
      omega
    have e2 : ¬ (l.bundle (otherEnd (Γ.rot (k, false))) ≤ j ∧ j < l.bundle (k, false)) := by
      omega
    rw [if_pos h1, if_pos h2, otherEnd_otherEnd_eq, if_neg e1, if_neg e2]
    simp [hpq, hpr, hps, hrs.symm]
  · have e1 : l.bundle (k, false) ≤ j ∧ j < l.bundle (otherEnd (Γ.rot (k, false))) := by
      omega
    rw [if_pos h1, if_neg h2, otherEnd_otherEnd_eq, if_pos e1]
    simp
  · have e1 : ¬ (l.bundle (k, false) ≤ j ∧ j < l.bundle (otherEnd (Γ.rot (k, false)))) := by
      omega
    have e2 : l.bundle (otherEnd (Γ.rot (k, false))) ≤ j ∧ j < l.bundle (k, false) := by
      omega
    rw [if_neg h1, if_pos h2, otherEnd_otherEnd_eq, if_neg e1, if_pos e2]
    simp [hpq.symm, hqr]
  · have e1 : ¬ (l.bundle (k, false) ≤ j ∧ j < l.bundle (otherEnd (Γ.rot (k, false)))) := by
      omega
    have e2 : ¬ (l.bundle (otherEnd (Γ.rot (k, false))) ≤ j ∧ j < l.bundle (k, false)) := by
      omega
    rw [if_neg h1, if_neg h2, otherEnd_otherEnd_eq, if_neg e1, if_neg e2]
    simp [hpq.symm, hqr, hqs, hrs]

/-- **The number of curves that cross the quadrilateral.** The product of the weights
of all the strands: with the ends `(k, false), p, q` and `(k, true), r, s` at the two vertices
of `k` and the coordinates `a` of the tropical point, `a p + a r - a q - a s` curves cross
between the sides `p` and `r` when this number is positive, and its negative is the number of
curves that cross between `q` and `s` otherwise. -/
theorem prod_crossWeight (l : ATropicalPoint Γ) (hk : ¬ Γ.IsLoop k) (x : E → K) :
    ∏ t ∈ l.strands, crossWeight k l x t =
      (1 + (x k)⁻¹)⁻¹ ^ (l.coord (Γ.rot (k, false)).1 + l.coord (Γ.rot (k, true)).1 -
          l.coord (Γ.rot (Γ.rot (k, false))).1 - l.coord (Γ.rot (Γ.rot (k, true))).1).toNat *
        (1 + x k) ^ (l.coord (Γ.rot (Γ.rot (k, false))).1 +
          l.coord (Γ.rot (Γ.rot (k, true))).1 - l.coord (Γ.rot (k, false)).1 -
          l.coord (Γ.rot (k, true)).1).toNat := by
  have hsub : (Finset.range (l.width (k, false))).image (Prod.mk ((k, false) : E × Bool)) ⊆
      l.strands := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
    exact (mem_strands l _).2 (Finset.mem_range.1 hj)
  have hm : l.bundle (otherEnd (Γ.rot (k, false))) ≤ l.width (k, false) := by
    have h := width_eq_bundle_add_bundle l ((k, false) : E × Bool)
    omega
  have hn : l.bundle (k, false) ≤ l.width (k, false) := Nat.le_add_right _ _
  have hb1 := bundle_of_rot l (x := (k, false)) (y := Γ.rot (k, false)) rfl rfl
  have hb2 : (l.bundle (k, false) : ℤ) = _ :=
    bundle_of_rot l (x := Γ.rot (Γ.rot (k, true))) (y := (k, true)) (Γ.rot_rot_rot _) rfl
  have hlw : l.loopWeight (Γ.rot (Γ.rot (k, true))) = l.loopWeight (k, false) := by
    rw [← (left_ends Γ k).1]
    exact loopWeight_eq_of_hole_eq l (hole_left_eq Γ _)
  have hc1 : l.coord ((k, false) : E × Bool).1 = l.coord k := rfl
  have hc2 : l.coord ((k, true) : E × Bool).1 = l.coord k := rfl
  rw [hlw, hc2] at hb2
  rw [hc1] at hb1
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_image fun a _ b _ h => (Prod.mk.inj h).2,
      Finset.prod_congr rfl fun j hj => crossWeight_mk k l hk x (Finset.mem_range.1 hj),
      prod_range_ite_ite _ _ hm hn]
    congr 2 <;> omega
  · intro t ht ht'
    unfold crossWeight
    rw [if_neg]
    intro h
    refine ht' (Finset.mem_image.2 ⟨t.2, Finset.mem_range.2 ?_, by rw [← h]⟩)
    rw [← h]
    exact (mem_strands l t).1 ht

variable (Γ)

/-- The product over all edges of the powers of a factor that only one edge carries is the power
of the factor at that edge. -/
theorem prod_ite_eq_zpow (c : E) (u : K) (a : E → ℤ) :
    ∏ e, (if c = e then u else 1) ^ a e = u ^ a c := by
  have h : ∀ e, (if c = e then u else 1) ^ a e = if c = e then u ^ a e else 1 := by
    intro e
    split_ifs
    · rfl
    · exact one_zpow _
  simp only [h]
  rw [Finset.prod_ite_eq]
  simp

/-- The two factors of a flip multiply to the coordinate of the flipped edge. -/
theorem one_add_mul_inv_one_add_inv {X : K} (hX : X ≠ 0) (hX1 : 1 + X ≠ 0) :
    (1 + X) * (1 + X⁻¹)⁻¹ = X := by
  have h : 1 + X⁻¹ = (1 + X) * X⁻¹ := by
    rw [add_mul, one_mul, mul_inv_cancel₀ hX, add_comm]
  rw [h, mul_inv, inv_inv, mul_comm (1 + X)⁻¹, ← mul_assoc, mul_comm (1 + X), mul_assoc,
    mul_inv_cancel₀ hX1, mul_one]

/-- The powers of the coordinate of the flipped edge and of the two factors of the flip cancel:
the monomial identity behind the flip of the canonical function. -/
theorem inv_zpow_max_mul_eq_one {X : K} (hX : X ≠ 0) (hX1 : 1 + X ≠ 0) (A B : ℤ) :
    X⁻¹ ^ max A B * ((1 + X) ^ A * (1 + X⁻¹)⁻¹ ^ B) *
        ((1 + X⁻¹)⁻¹ ^ (A - B).toNat * (1 + X) ^ (B - A).toNat) = 1 := by
  have hW : (1 + X) * (1 + X⁻¹)⁻¹ = X := one_add_mul_inv_one_add_inv hX hX1
  have hW0 : (1 + X⁻¹)⁻¹ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hW
    exact hX hW.symm
  generalize (1 + X⁻¹)⁻¹ = W at hW hW0 ⊢
  rcases le_total B A with h | h
  · have h1 : (1 + X) ^ A * W ^ B * W ^ (A - B) = ((1 + X) * W) ^ A := by
      rw [mul_zpow, mul_assoc, ← zpow_add₀ hW0, add_sub_cancel]
    rw [max_eq_left h, Int.toNat_of_nonpos (by omega : B - A ≤ 0), pow_zero, mul_one,
      ← zpow_natCast W, Int.toNat_of_nonneg (by omega : 0 ≤ A - B), mul_assoc, h1, hW,
      ← mul_zpow, inv_mul_cancel₀ hX, one_zpow]
  · have h1 : (1 + X) ^ A * W ^ B * (1 + X) ^ (B - A) = ((1 + X) * W) ^ B := by
      rw [mul_zpow, mul_right_comm, ← zpow_add₀ hX1, add_sub_cancel]
    rw [max_eq_right h, Int.toNat_of_nonpos (by omega : A - B ≤ 0), pow_zero, one_mul,
      ← zpow_natCast (1 + X), Int.toNat_of_nonneg (by omega : 0 ≤ B - A), mul_assoc, h1, hW,
      ← mul_zpow, inv_mul_cancel₀ hX, one_zpow]

/-- **The monomial of the canonical function before and after the flip.** -/
theorem prod_xFlip_zpow_tropAFlip (hk : ¬ Γ.IsLoop k) (x : E → K) (hx : ∀ e, x e ≠ 0)
    (hx1 : 1 + x k ≠ 0) (a : E → ℤ) :
    (∏ e, xFlip Γ k x e ^ tropAFlip Γ k a e) *
        ((1 + (x k)⁻¹)⁻¹ ^ (a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1 -
            a (Γ.rot (Γ.rot (k, false))).1 - a (Γ.rot (Γ.rot (k, true))).1).toNat *
          (1 + x k) ^ (a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1 -
            a (Γ.rot (k, false)).1 - a (Γ.rot (k, true)).1).toNat) =
      ∏ e, x e ^ a e := by
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k hk
  have hW : (1 + x k) * (1 + (x k)⁻¹)⁻¹ = x k := one_add_mul_inv_one_add_inv (hx k) hx1
  have hW0 : (1 + (x k)⁻¹)⁻¹ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hW
    exact hx k hW.symm
  -- the factor of an edge, written so that it makes sense at `k` as well
  let g : E → K := fun e =>
    x e ^ a e *
      ((if (Γ.rot (k, false)).1 = e then 1 + x k else 1) ^ a e *
        (if (Γ.rot (k, true)).1 = e then 1 + x k else 1) ^ a e) *
      ((if (Γ.rot (Γ.rot (k, false))).1 = e then (1 + (x k)⁻¹)⁻¹ else 1) ^ a e *
        (if (Γ.rot (Γ.rot (k, true))).1 = e then (1 + (x k)⁻¹)⁻¹ else 1) ^ a e)
  have hg : ∀ e, e ≠ k → xFlip Γ k x e ^ tropAFlip Γ k a e = g e := by
    intro e he
    rw [tropAFlip_of_ne Γ k a e he]
    simp only [xFlip, if_neg hk, if_neg he, g]
    rw [mul_zpow, mul_zpow, mul_zpow, mul_zpow]
  have hgk : g k = x k ^ a k := by
    simp only [g, if_neg hp, if_neg hq, if_neg hr, if_neg hs, one_zpow, mul_one]
  have hfk : xFlip Γ k x k ^ tropAFlip Γ k a k =
      (x k)⁻¹ ^ max (a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1)
        (a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1) * g k := by
    rw [xFlip_self Γ k hk, tropAFlip_self Γ k hk, hgk, zpow_sub₀ (inv_ne_zero (hx k)),
      div_eq_mul_inv, inv_zpow (x k) (a k), inv_inv]
  have hprod : ∏ e, xFlip Γ k x e ^ tropAFlip Γ k a e =
      (x k)⁻¹ ^ max (a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1)
        (a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1) * ∏ e, g e := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ k), hfk, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun e he => hg e (Finset.ne_of_mem_erase he)
  have hgprod : ∏ e, g e = (∏ e, x e ^ a e) *
      ((1 + x k) ^ (a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1) *
        (1 + (x k)⁻¹)⁻¹ ^ (a (Γ.rot (Γ.rot (k, false))).1 +
          a (Γ.rot (Γ.rot (k, true))).1)) := by
    simp only [g, Finset.prod_mul_distrib, prod_ite_eq_zpow]
    rw [zpow_add₀ hx1, zpow_add₀ hW0, mul_assoc]
  have hcancel := inv_zpow_max_mul_eq_one (hx k) hx1
    (a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1)
    (a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1)
  rw [hprod, hgprod]
  rw [show a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1 -
        a (Γ.rot (Γ.rot (k, false))).1 - a (Γ.rot (Γ.rot (k, true))).1 =
      a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1 -
        (a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1) by ring,
    show a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1 -
        a (Γ.rot (k, false)).1 - a (Γ.rot (k, true)).1 =
      a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1 -
        (a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1) by ring]
  rw [mul_left_comm _ (∏ e, x e ^ a e), mul_assoc, hcancel, mul_one]

end FlipScalars

end ConjectureProofs.FGDuality.IA
