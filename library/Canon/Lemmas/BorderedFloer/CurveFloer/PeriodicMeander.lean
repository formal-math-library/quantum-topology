/-
The homology of the lunes of a periodic meander.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.PeriodicComplex
import Canon.Lemmas.BorderedFloer.CurveFloer.PerturbationIdentity
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Parity

/-!
# Periodic meanders

A periodic meander crosses the axis at times `t` in `ℤ`, the steps from an even time above and
those from an odd time below, and moves one period along the axis in `n` times.  A block is one
period between two upper cuts; a set `s` of it lies to the left of a lower cut.  Lunes from a point
run in time in a direction fixed by the parity of the point and the side of the lune, so the chains
of the perturbation identity do so too.  Hence on the points of odd time of `s` going round a
period raises the time, and the homology of the twisted complex is twice the kernel of `1 + M`.

## Main definitions

* `BorderedFloer.CurveFloer.RunsAlternately`: entries running forwards from even times.

## Main results

* `BorderedFloer.CurveFloer.exists_homotopy_of_meanderMatrix`: a block is acyclic.
* `BorderedFloer.CurveFloer.card_odd_add_one_eq`: the signed count at a lower cut is one.
* `BorderedFloer.CurveFloer.finrank_ker_periodicMeander`: the homology of a periodic meander.
-/

open Matrix Module
open scoped Kronecker

namespace BorderedFloer.CurveFloer

variable {ι m : Type*} [Fintype ι] [Fintype m]

/-- Every nonzero entry changes the parity of the time, and runs forwards in time from an even
time and backwards from an odd one. -/
def RunsAlternately (t : ι → ℤ) (M : Matrix ι ι (ZMod 2)) : Prop :=
  ∀ x y, M x y ≠ 0 → (Even (t y) ↔ ¬ Even (t x)) ∧
    (Even (t x) → t x < t y) ∧ (¬ Even (t x) → t y < t x)

/-- Every nonzero entry changes the parity of the time. -/
def ChangesParity (t : ι → ℤ) (M : Matrix ι ι (ZMod 2)) : Prop :=
  ∀ x y, M x y ≠ 0 → (Even (t y) ↔ ¬ Even (t x))

variable {t : ι → ℤ} {h X M N : Matrix ι ι (ZMod 2)}

omit [Fintype ι] in
/-- Sums keep changing the parity. -/
theorem ChangesParity.add (hM : ChangesParity t M) (hN : ChangesParity t N) :
    ChangesParity t (M + N) := fun x y hxy => by
  by_cases h0 : M x y = 0
  · exact hN x y (by simpa [h0] using hxy)
  · exact hM x y h0

/-- A product of three matrices that change the parity changes it. -/
theorem ChangesParity.mul₃ (hh : ChangesParity t h) (hX : ChangesParity t X)
    (hM : ChangesParity t M) : ChangesParity t (h * X * M) := fun x y hxy => by
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hw)
  have h1 := hh x z (left_ne_zero_of_mul hz)
  have h2 := hX z w (right_ne_zero_of_mul hz)
  have h3 := hM w y (right_ne_zero_of_mul hw)
  tauto

omit [Fintype ι] in
/-- Entries with a direction change the parity. -/
theorem RunsAlternately.changesParity (hM : RunsAlternately t M) : ChangesParity t M :=
  fun x y hxy => (hM x y hxy).1

/-- An arc above, a lune below and a chain again run in one direction. -/
theorem RunsAlternately.mul₃ (hh : RunsAlternately t h)
    (hX : RunsAlternately (fun x => t x + 1) X) (hM : RunsAlternately t M) :
    RunsAlternately t (h * X * M) := fun x y hxy => by
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hw)
  obtain ⟨p₁, f₁, b₁⟩ := hh x z (left_ne_zero_of_mul hz)
  obtain ⟨p₂, f₂, b₂⟩ := hX z w (right_ne_zero_of_mul hz)
  obtain ⟨p₃, f₃, b₃⟩ := hM w y (right_ne_zero_of_mul hw)
  simp only [Int.even_add_one] at p₂ f₂ b₂
  by_cases hx : Even (t x)
  · have hz : ¬ Even (t z) := fun hz => p₁.1 hz hx
    have hw : Even (t w) := not_not.1 fun hw => p₂.1 hw hz
    have := f₁ hx
    have := f₂ hz
    have := f₃ hw
    exact ⟨iff_of_false (fun hy => p₃.1 hy hw) (not_not.2 hx), fun _ => by omega,
      fun hn => absurd hx hn⟩
  · have hz : Even (t z) := p₁.2 hx
    have hw : ¬ Even (t w) := p₂.2 (not_not.2 hz)
    have := b₁ hx
    have := b₂ (not_not.2 hz)
    have := b₃ hw
    exact ⟨iff_of_true (p₃.2 hw) hx, fun hn => absurd hn hx, fun _ => by omega⟩

variable [LinearOrder ι]

/-- Chains of reversed arcs and lunes run in one direction. -/
theorem RunsAlternately.chainSum (hh : RunsAlternately t h)
    (hX : RunsAlternately (fun x => t x + 1) X) :
    RunsAlternately t (CurveFloer.chainSum h X) := by
  have key : ∀ k, RunsAlternately t ((h * X) ^ k * h) := fun k => by
    induction k with
    | zero => simpa using hh
    | succ k ih => rw [pow_succ', mul_assoc]; exact hh.mul₃ hX ih
  intro x y hxy
  rw [CurveFloer.chainSum, Finset.sum_mul, Matrix.sum_apply] at hxy
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  exact key k x y hk

omit [Fintype ι] [LinearOrder ι] in
/-- The arcs read backwards run as the arcs do. -/
theorem runsAlternately_transpose {R : Matrix ι ι (ZMod 2)}
    (hR : ∀ x y, R x y ≠ 0 → (Even (t x) → t y = t x + 1) ∧ (¬ Even (t x) → t y = t x - 1)) :
    RunsAlternately t R ∧ RunsAlternately t Rᵀ := by
  refine ⟨fun x y hxy => ?_, fun y x hxy => ?_⟩ <;>
  · obtain ⟨hf, hb⟩ := hR x y hxy
    by_cases hx : Even (t x)
    · rw [hf hx, Int.even_add_one]
      exact ⟨by tauto, fun _ => by first | omega | tauto, fun _ => by first | omega | tauto⟩
    · rw [hb hx, Int.even_sub_one]
      exact ⟨by tauto, fun _ => by first | omega | tauto, fun _ => by first | omega | tauto⟩

/-- The differential of a block changes the parity. -/
theorem changesParity_meanderMatrix {R : Matrix ι ι (ZMod 2)}
    (hR : RunsAlternately t R) (hh : RunsAlternately t Rᵀ)
    (hX : RunsAlternately (fun x => t x + 1) X) : ChangesParity t (meanderMatrix R X) := by
  have hK := (hh.chainSum hX).changesParity
  have hX' : ChangesParity t X := fun x y hxy => by
    have := hX.changesParity x y hxy
    simp only [Int.even_add_one] at this
    tauto
  have hR' := hR.changesParity
  have hG : ChangesParity t (sideMatrix R X) := by
    rw [sideMatrix_eq]
    exact ((hR'.add (hK.mul₃ hX' hR')).add (hR'.mul₃ hX' hK)).add
      ((hK.mul₃ hX' hR').mul₃ hX' hK)
  refine ChangesParity.add (fun x y hxy => hG x y fun h0 => hxy ?_) hX'
  simp [upperPart, h0]

/-- **A block between two cuts is acyclic**: the chains contract it. -/
theorem exists_homotopy_of_meanderMatrix {a b : Finset ι} {R d : Matrix ι ι (ZMod 2)}
    (hR : IsMatching a b ∅ R) (huniv : a ∪ b = Finset.univ)
    (hd : meanderMatrix R (lowerPart d) = d) (hsq : d * d = 0) :
    d * chainSum Rᵀ (lowerPart d) + chainSum Rᵀ (lowerPart d) * d = 1 := by
  have hp : (proj (a ∪ b ∪ ∅) : Matrix ι ι (ZMod 2)) = 1 := by
    ext i j
    simp [huniv, proj, Matrix.diagonal_apply, Matrix.one_apply]
  have hlow : IsLower (lowerPart d) := fun i j hij => by simp [lowerPart, not_lt.2 hij]
  have h2 := (hR.perturbation (lowerPart d) hlow (by rw [hp, one_mul]) (by rw [hp, mul_one])).2
  rw [hd, hsq, hp] at h2
  simpa [proj_empty, show lowerPart (0 : Matrix ι ι (ZMod 2)) = 0 by ext; simp [lowerPart]] using h2

omit [LinearOrder ι] [Fintype m] in
/-- A homotopy of a reindexed matrix gives one of the matrix. -/
theorem exists_homotopy_of_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (e : κ ≃ ι) {d : Matrix κ κ (ZMod 2)} {K : Matrix ι ι (ZMod 2)}
    (h : reindex e e d * K + K * reindex e e d = 1) :
    d * K.submatrix e e + K.submatrix e e * d = 1 := by
  have h' := congrArg (fun M : Matrix ι ι (ZMod 2) => M.submatrix e e) h
  simp only [Matrix.submatrix_add, Matrix.submatrix_one_equiv, Pi.add_apply] at h'
  rw [← Matrix.submatrix_mul_equiv _ _ _ e, ← Matrix.submatrix_mul_equiv _ _ _ e,
    show (reindex e e d).submatrix e e = d by simp [reindex_apply]] at h'
  exact h'

omit [Fintype ι] [LinearOrder ι] [Fintype m] in
/-- **The signed count at a lower cut is one**: in a period of a walk whose even steps keep the
period `F` of the upper cuts and whose odd steps keep the period `G` of the lower cuts, one more
even time than odd time lies between the two cuts. -/
theorem sum_alternating_eq_one {F G : ℤ → ℤ} {p : ℕ} (hF : ∀ k, F (2 * k) = F (2 * k + 1))
    (hG : ∀ k, G (2 * k + 1) = G (2 * k + 2)) (hper : G (2 * p) = G 0 + 1) :
    ∑ k ∈ Finset.range p,
      ((F (2 * k) - G (2 * k)) - (F (2 * k + 1) - G (2 * k + 1))) = 1 := by
  have key : ∀ q : ℕ, ∑ k ∈ Finset.range q,
      ((F (2 * k) - G (2 * k)) - (F (2 * k + 1) - G (2 * k + 1))) = G (2 * q) - G 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ, ih, hF, Nat.cast_succ, show 2 * ((q : ℤ) + 1) = 2 * q + 2 by ring,
        ← hG]
      ring
  rw [key, hper]
  ring

omit [Fintype m] in
/-- **One more even time than odd time before the lower cut**, for points numbered by their times
in one period. -/
theorem card_odd_add_one_eq {F G : ℤ → ℤ} {p : ℕ} (hF : ∀ k, F (2 * k) = F (2 * k + 1))
    (hG : ∀ k, G (2 * k + 1) = G (2 * k + 2)) (hper : ∀ k, G (k + 2 * p) = G k + 1)
    (hFper : ∀ k, F (k + 2 * p) = F k + 1) (ht : Function.Bijective fun x => (t x : ZMod (2 * p)))
    {s : Finset ι} (hs : ∀ x, F (t x) - G (t x) = if x ∈ s then 1 else 0) :
    (s.filter fun x => ¬ Even (t x)).card + 1 = (s.filter fun x => Even (t x)).card := by
  classical
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have := hper 0
    simp at this
  have : NeZero (2 * p) := ⟨by omega⟩
  -- the difference and the parity depend only on the time modulo the period
  let D : ℤ → ℤ := fun k => (F k - G k) * if Even k then 1 else -1
  have hstep : ∀ k, D (k + 2 * p) = D k := fun k => by
    simp only [D, hper, hFper, Int.even_add, show Even (2 * (p : ℤ)) from even_two_mul _, iff_true]
    ring
  have hmul : ∀ (q : ℕ) (k : ℤ), D (k + 2 * p * q) = D k := fun q k => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.cast_succ, show k + 2 * (p : ℤ) * (q + 1) = k + 2 * p * q + 2 * p by ring, hstep, ih]
  have hmod : ∀ k : ℤ, D ((k : ZMod (2 * p)).val : ℤ) = D k := fun k => by
    rw [ZMod.val_intCast, Int.emod_def, Nat.cast_mul, Nat.cast_ofNat]
    rcases Int.eq_nat_or_neg (k / (2 * p)) with ⟨q, hq | hq⟩ <;> rw [hq]
    · rw [← hmul q (k - _)]
      congr 1
      ring
    · rw [← hmul q k]
      congr 1
      ring
  have h1 : ∑ x, D (t x) = ∑ k ∈ Finset.range (2 * p), D k :=
    Finset.sum_nbij (fun x => (t x : ZMod (2 * p)).val)
      (fun x _ => Finset.mem_range.2 (ZMod.val_lt _))
      ((ZMod.val_injective _).comp ht.1).injOn
      (fun k hk => by
        obtain ⟨x, hx⟩ := ht.2 (k : ZMod (2 * p))
        refine ⟨x, Finset.mem_univ _, ?_⟩
        show (t x : ZMod (2 * p)).val = k
        rw [show (t x : ZMod (2 * p)) = k from hx,
          ZMod.val_cast_of_lt (Finset.mem_range.1 hk)])
      fun x _ => (hmod (t x)).symm
  have h2 : ∀ q : ℕ, ∑ k ∈ Finset.range (2 * q), D k = ∑ k ∈ Finset.range q,
      ((F (2 * k) - G (2 * k)) - (F (2 * k + 1) - G (2 * k + 1))) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have e₀ : Even (2 * (q : ℤ)) := even_two_mul _
      have e₁ : ¬ Even (2 * (q : ℤ) + 1) := by simp [parity_simps]
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      push_cast
      simp only [D, if_pos e₀, if_neg e₁]
      ring
  have h3 : ∑ x, D (t x) =
      ((s.filter fun x => Even (t x)).card : ℤ) - (s.filter fun x => ¬ Even (t x)).card := by
    rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib,
      ← Finset.sum_subset (Finset.subset_univ s) fun x _ hx => by simp only [D, hs, hx]; simp]
    exact Finset.sum_congr rfl fun x hx => by
      by_cases h : Even (t x) <;> simp only [D, hs, hx, h] <;> simp
  rw [h1, h2, sum_alternating_eq_one hF hG (by simpa using hper 0)] at h3
  omega

/-- **The homology of a periodic meander.**  The block `d₀` between two upper cuts is the
differential of its upper arcs `R`, the entries `d₁` go to the period before, both from the points
`s` left of the lower cut only, and the block between two lower cuts is acyclic.  Then the twisted
complex has twice as much homology as `1 + M` has kernel. -/
theorem finrank_ker_periodicMeander [DecidableEq m] {n : ℤ} (hn : 0 < n)
    {a b s : Finset ι} {R d₀ d₁ K' : Matrix ι ι (ZMod 2)}
    (hR : IsMatching a b ∅ R) (huniv : a ∪ b = Finset.univ)
    (hd : meanderMatrix R (lowerPart d₀) = d₀)
    (hRt : ∀ x y, R x y ≠ 0 → (Even (t x) → t y = t x + 1) ∧ (¬ Even (t x) → t y = t x - 1))
    (hXt : RunsAlternately (fun x => t x + 1) (lowerPart d₀))
    (hcut₀ : ∀ x y, x ∉ s → y ∈ s → d₀ x y = 0)
    (hcut₁ : ∀ x y, d₁ x y ≠ 0 → x ∈ s ∧ y ∉ s)
    (hd₁t : ∀ x y, d₁ x y ≠ 0 → (Even (t y) ↔ ¬ Even (t x)) ∧ (¬ Even (t x) → t x < t y - n))
    (h00 : d₀ * d₀ = 0) (h01 : d₀ * d₁ + d₁ * d₀ = 0)
    (hlower : (Matrix.of fun x y => if x ∈ s ∧ y ∉ s then d₁ x y else d₀ x y) * K' +
      K' * (Matrix.of fun x y => if x ∈ s ∧ y ∉ s then d₁ x y else d₀ x y) = 1)
    (hcard : (s.filter fun x => ¬ Even (t x)).card + 1 = (s.filter fun x => Even (t x)).card)
    (M : Matrix m m (ZMod 2)) :
    let d := (d₀ ⊗ₖ (1 : Matrix m m (ZMod 2)) + d₁ ⊗ₖ M).vecMulLinear
    finrank (ZMod 2) (LinearMap.ker d) = finrank (ZMod 2) (LinearMap.range d) +
      2 * finrank (ZMod 2) (LinearMap.ker (1 + M).vecMulLinear) := by
  classical
  intro d
  obtain ⟨hRr, hRT⟩ := runsAlternately_transpose hRt
  have hpar : ChangesParity t d₀ := hd ▸ changesParity_meanderMatrix hRr hRT hXt
  obtain ⟨K, hKdef⟩ : ∃ K, K = chainSum Rᵀ (lowerPart d₀) := ⟨_, rfl⟩
  have hKt : RunsAlternately t K := hKdef ▸ hRT.chainSum hXt
  have hK : d₀ * K + K * d₀ = 1 := hKdef ▸ exists_homotopy_of_meanderMatrix hR huniv hd h00
  let e : {x // x ∈ s} ⊕ {x // x ∉ s} ≃ ι := Equiv.sumCompl fun x => x ∈ s
  let A : Matrix {x // x ∈ s} {x // x ∈ s} (ZMod 2) := d₀.submatrix (↑) (↑)
  let B : Matrix {x // x ∉ s} {x // x ∉ s} (ZMod 2) := d₀.submatrix (↑) (↑)
  let u : Matrix {x // x ∈ s} {x // x ∉ s} (ZMod 2) := d₀.submatrix (↑) (↑)
  let v : Matrix {x // x ∈ s} {x // x ∉ s} (ZMod 2) := d₁.submatrix (↑) (↑)
  have e₀ : d₀.submatrix e e = fromBlocks A u 0 B := Matrix.ext fun i j => by
    rcases i with i | i <;> rcases j with j | j <;> try (simp [e, A, B, u]; done)
    simpa [e] using hcut₀ _ _ i.2 j.2
  have e₁ : d₁.submatrix e e = fromBlocks 0 v 0 0 := Matrix.ext fun i j => by
    rcases i with i | i <;> rcases j with j | j <;> simp [e, v] <;>
      by_contra hne <;> obtain ⟨hi, hj⟩ := hcut₁ _ _ hne
    · exact hj j.2
    · exact i.2 hi
    · exact i.2 hi
  have e' : (Matrix.of fun x y => if x ∈ s ∧ y ∉ s then d₁ x y else d₀ x y).submatrix e e =
      fromBlocks A v 0 B := Matrix.ext fun i j => by
    rcases i with i | i <;> rcases j with j | j <;> try (simp [e, A, B, v, i.2, j.2]; done)
    simpa [e, i.2] using hcut₀ _ _ i.2 j.2
  have hmul : ∀ P P' : Matrix ι ι (ZMod 2),
      (P * P').submatrix e e = P.submatrix e e * P'.submatrix e e := fun P P' =>
    (Matrix.submatrix_mul_equiv P P' e e e).symm
  have hsplit : ∀ P P' : Matrix ι ι (ZMod 2), P * P' + P' * P = 1 →
      P.submatrix e e * P'.submatrix e e + P'.submatrix e e * P.submatrix e e = 1 := by
    intro P P' hPP
    rw [← hmul, ← hmul, ← Matrix.submatrix_one_equiv e, ← hPP]
    rfl
  have hA2 : fromBlocks A u 0 B * fromBlocks A u 0 B = 0 := by
    rw [← e₀, ← hmul, h00]
    rfl
  have hAv : fromBlocks A u 0 B * fromBlocks 0 v 0 0 + fromBlocks 0 v 0 0 * fromBlocks A u 0 B =
      0 := by
    rw [← e₀, ← e₁, ← hmul, ← hmul]
    show (d₀ * d₁ + d₁ * d₀).submatrix e e = 0
    rw [h01]
    rfl
  simp only [fromBlocks_multiply, fromBlocks_add, ← fromBlocks_zero, fromBlocks_inj,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hA2 hAv
  obtain ⟨hA, hu, -, hB⟩ := hA2
  have hu' : A * u = u * B := by
    rw [eq_neg_iff_add_eq_zero.2 hu, ZModModule.neg_eq_self]
  have hv' : A * v = v * B := by
    rw [eq_neg_iff_add_eq_zero.2 hAv.2.1, ZModModule.neg_eq_self]
  have hup := hsplit _ _ hK
  rw [e₀] at hup
  have hlow := hsplit _ _ hlower
  rw [e'] at hlow
  have hline := finrank_ker_eq_range_add_one (P := fun x : {x // x ∈ s} => ¬ Even (t x))
    (fun i j hij => by have := hpar _ _ hij; tauto) hA
    (fun q hqP hq => exists_eq_of_parity hup hlow hu' hv' (t := fun x : {x // x ∈ s} => t x)
      (fun i j hij hi => by
        obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
        obtain ⟨pz, fz⟩ := hd₁t _ _ (left_ne_zero_of_mul hz : d₁ (i : ι) (z : ι) ≠ 0)
        obtain ⟨pj, fj, -⟩ := hKt _ _ (right_ne_zero_of_mul hz : K (z : ι) (j : ι) ≠ 0)
        have := fz hi
        have := fj (by tauto)
        exact ⟨by tauto, by omega⟩) hqP hq)
    (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      simp only [not_not]
      convert hcard.symm using 1
      · refine Finset.card_nbij Subtype.val ?_ Subtype.val_injective.injOn ?_
        · exact fun x hx => Finset.mem_filter.2 ⟨x.2, (Finset.mem_filter.1 hx).2⟩
        · exact fun x hx => ⟨⟨x, (Finset.mem_filter.1 hx).1⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩, rfl⟩
      · refine congrArg (· + 1) (Finset.card_nbij Subtype.val ?_ Subtype.val_injective.injOn ?_)
        · exact fun x hx => Finset.mem_filter.2 ⟨x.2, (Finset.mem_filter.1 hx).2⟩
        · exact fun x hx => ⟨⟨x, (Finset.mem_filter.1 hx).1⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩, rfl⟩)
  let f : (({x // x ∈ s} ⊕ {x // x ∉ s}) × m → ZMod 2) ≃ₗ[ZMod 2] (ι × m → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (e.prodCongr (Equiv.refl m)).symm
  let d' := (fromBlocks A u 0 B ⊗ₖ (1 : Matrix m m (ZMod 2)) +
    fromBlocks (0 : Matrix _ _ (ZMod 2)) v 0 0 ⊗ₖ M).vecMulLinear
  have hd' : d ∘ₗ f.toLinearMap = f.toLinearMap ∘ₗ d' := LinearMap.ext fun z => funext fun p => by
    simp only [d, d', ← e₀, ← e₁, f, LinearMap.comp_apply, LinearEquiv.coe_coe,
      vecMulLinear_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    exact (Fintype.sum_equiv (e.prodCongr (Equiv.refl m)) _ _ fun q => by
      simp [Prod.map, Matrix.one_apply]).symm
  have hr : finrank (ZMod 2) (LinearMap.range d) = finrank (ZMod 2) (LinearMap.range d') := by
    rw [← LinearMap.range_comp_of_range_eq_top d f.range, hd', LinearMap.range_comp,
      LinearEquiv.finrank_map_eq]
  have hkey : finrank (ZMod 2) (LinearMap.ker d') = finrank (ZMod 2) (LinearMap.range d') +
      2 * finrank (ZMod 2) (LinearMap.ker (1 + M).vecMulLinear) :=
    finrank_ker_periodic_kronecker hA hB hu' hv' hup hlow hline M
  have h1 := d.finrank_range_add_finrank_ker
  have h2 := d'.finrank_range_add_finrank_ker
  rw [f.finrank_eq] at h2
  omega

end BorderedFloer.CurveFloer
