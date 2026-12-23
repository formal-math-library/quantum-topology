import Canon.Lemmas.Cluster.LaurentPhenomenon.Pattern
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Three mutations in the directions `i, j, i`

The algebraic core of the Laurent phenomenon. After the mutations at `i`, `j`, `i` every variable
is a Laurent polynomial in the first seed, and there is a functional on exponents for which the
variable created by the first mutation is homogeneous while the product of the variables changed
by all three has a unit as its top component. Hence the two are coprime.

* `Cluster.LaurentPhenomenon.Seed.exists_coprime_of_three_steps`: the statement just described.
-/

namespace Cluster

namespace LaurentPhenomenon

open AddMonoidAlgebra

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {P : Type*} [CommGroup P] {A : Type*} [CommRing A]

omit [Fintype n] [Fintype m] in
/-- The opposite data of valid data are valid. -/
theorem Data.Valid.op {D : Data n m P} (hD : D.Valid) : D.op.Valid := by
  have key : ∀ (w : List n) (col : n → n ⊕ m → ℤ), w.foldl mutCol (-col) = -w.foldl mutCol col := by
    intro w
    induction w with
    | nil => exact fun _ => rfl
    | cons k w ih =>
      intro col
      rw [List.foldl_cons, List.foldl_cons, ← ih]
      congr 1
      funext j l
      simp only [mutCol, Pi.neg_apply]
      split_ifs
      · rfl
      · rfl
      · rw [neg_neg, neg_neg]
        ring
  intro w
  have h := hD w
  rw [show D.op.col = -D.col from rfl, key]
  refine ⟨fun j => by simp [h.diag], fun i j => ?_⟩
  have := h.sign j i
  simp only [Pi.neg_apply]
  omega

omit [Fintype n] [Fintype m] [CommGroup P] in
/-- The entry `(j, i)` of the principal part vanishes with the entry `(i, j)`. -/
theorem Data.Valid.col_eq_zero {D : Data n m P} (hD : D.Valid) {i j : n}
    (h : D.col j (Sum.inl i) = 0) : D.col i (Sum.inl j) = 0 := by
  have h1 := hD.signRule.sign i j
  have h2 := hD.signRule.sign j i
  omega

omit [Fintype n] [Fintype m] [CommGroup P] in
/-- The entries `(j, i)` and `(i, j)` of the principal part have opposite signs. -/
theorem Data.Valid.col_pos {D : Data n m P} (hD : D.Valid) {i j : n}
    (h : D.col j (Sum.inl i) < 0) : 0 < D.col i (Sum.inl j) :=
  (hD.signRule.sign i j).1 h

omit [Fintype m] [DecidableEq m] [CommGroup P] in
/-- Two columns are told apart by a functional. -/
theorem Data.Indep.exists_functional {D : Data n m P} (hi : D.Indep) {i j : n} (hij : i ≠ j) :
    ∃ φ : (n ⊕ m → ℤ) →+ ℤ, φ (D.col i) = 0 ∧ 0 < φ (D.col j) := by
  obtain ⟨p, q, hpq⟩ : ∃ p q : n ⊕ m, D.col i p * D.col j q - D.col i q * D.col j p ≠ 0 := by
    by_contra h
    push Not at h
    have hu : ∀ p, D.col i p = 0 := by
      intro p
      have hc := hi (fun k => if k = i then D.col j p else if k = j then -D.col i p else 0)
        fun l => by
          rw [Finset.sum_eq_add_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hij
            (fun k _ hk => by simp [hk.1, hk.2])]
          simp only [if_true, if_neg hij.symm]
          linarith [h p l]
      simpa [hij.symm] using congrFun hc j
    have hc := hi (Pi.single i 1) fun l => by
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp), hu, mul_zero]
    simpa using congrFun hc i
  have key : ∃ φ : (n ⊕ m → ℤ) →+ ℤ, φ (D.col i) = 0 ∧ φ (D.col j) ≠ 0 :=
    ⟨AddMonoidHom.mk' (fun g => D.col i p * g q - D.col i q * g p)
      (fun a b => by simp only [Pi.add_apply]; ring), by
      change D.col i p * D.col i q - D.col i q * D.col i p = 0
      ring, hpq⟩
  obtain ⟨φ, h0, h1⟩ := key
  rcases lt_or_gt_of_ne h1 with h | h
  · exact ⟨-φ, by simp [h0], by simpa using h⟩
  · exact ⟨φ, h0, h⟩

variable {K : Type*} [Field K] {R : CoeffRule P A} {f : A →+* K}

/-- A monomial at the mutated seed with a natural exponent of the new variable is a Laurent
polynomial at the old seed. -/
theorem Seed.IsStep.ev_single {k : n} {S S' : Seed n m P K} (h : S.IsStep R f k S')
    (g : n ⊕ m → ℤ) (a : A) (e : ℕ) (hg : g (Sum.inl k) = e) :
    S'.ev f (single g a) =
      S.ev f (single (Function.update g (Sum.inl k) 0) a * newVar R S.D k ^ e) := by
  have e1 : single g a = single (Function.update g (Sum.inl k) 0) a *
      single (Pi.single (Sum.inl k) 1) (1 : A) ^ e := by
    rw [single_pow, one_pow, single_mul_single, mul_one]
    congr 1
    funext l
    by_cases hl : l = Sum.inl k <;> simp [hl, hg]
  rw [e1, map_mul, map_pow, map_mul, map_pow, S'.ev_single_single, h.new]
  congr 1
  refine Seed.ev_congr f h.others fun b hb => ?_
  have := homog_single (coord (Sum.inl k)) (Function.update g (Sum.inl k) 0) a b hb
  simpa [coord] using this

/-- What the proof of the Laurent phenomenon needs of the seed reached by three mutations:
a functional `φ`, for which the first new variable is homogeneous, and a Laurent polynomial `c`
with unit top component such that every variable `x` of the last seed, and `x⁻¹ * c`, are Laurent
polynomials in the first seed. -/
def Seed.CoprimeBound (R : CoeffRule P A) (f : A →+* K) (i : n) (S S₃ : Seed n m P K) : Prop :=
  ∃ (φ : (n ⊕ m → ℤ) →+ ℤ) (a : ℤ) (c : AddMonoidAlgebra A (n ⊕ m → ℤ)),
    Homog φ a (newVar R S.D i) ∧ TopUnit φ c ∧
      ∀ l, (S₃.X l : K) ∈ (S.ev f).range ∧
        ((S₃.X l)⁻¹ : Kˣ) * S.ev f c ∈ (S.ev f).range

/-- The case of two labels that are not joined. -/
theorem Seed.coprimeBound_of_eq_zero {i j : n} (hij : i ≠ j) {S S₁ S₂ S₃ : Seed n m P K}
    (hD : S.D.Valid) (hi : S.D.Indep) (h₁ : S.IsStep R f i S₁) (h₂ : S₁.IsStep R f j S₂)
    (h₃ : S₂.IsStep R f i S₃) (h0 : S.D.col j (Sum.inl i) = 0) : S.CoprimeBound R f i S₃ := by
  obtain ⟨φ, hφi, hφj⟩ := hi.exists_functional hij
  have h0' := hD.col_eq_zero h0
  have hsplit : ∀ v : n ⊕ m → ℤ, φ (posPart' v) = φ (posPart' (-v)) + φ v := fun v => by
    rw [← φ.map_add]
    congr 1
    conv_rhs => arg 2; rw [← posPart'_sub v]
    abel
  have hp : Homog φ (φ (posPart' (-S.D.col i)) + φ (-Pi.single (Sum.inl i) 1))
      (newVar R S.D i) := by
    refine Homog.mul (Homog.add ?_ (homog_single _ _ _)) (homog_single _ _ _)
    have h := homog_single φ (posPart' (S.D.col i))
      (R.ψ (S.D.y i * (R.h (S.D.y i))⁻¹) : A)
    rwa [hsplit, hφi, add_zero] at h
  have hc : TopUnit φ (newVar R S.D j) := by
    refine TopUnit.mul ⟨posPart' (S.D.col j), R.ψ (S.D.y j * (R.h (S.D.y j))⁻¹),
      single (posPart' (-S.D.col j)) (R.ψ (R.h (S.D.y j))⁻¹ : A), ?_, rfl⟩
      (topUnit_single _ 1)
    exact (homog_single φ _ _).supportedLT (by rw [hsplit (S.D.col j)]; omega)
  have hy₁ : S₁.D.y j = S.D.y j := by simp [h₁.data, Data.mut, hij.symm, h0]
  have hcol₁ : S₁.D.col j = S.D.col j := by
    funext l
    by_cases hl : l = Sum.inl i <;> simp [h₁.data, Data.mut, mutCol, hij.symm, hl, h0]
  have hx₂ : (S₂.X (Sum.inl j) : K) = S.ev f (newVar R S.D j) := by
    have hnv : newVar R S₁.D j = newVar R S.D j := by rw [newVar, newVar, hy₁, hcol₁]
    rw [h₂.new, hnv]
    refine Seed.ev_congr f h₁.others ?_
    have h := (homog_binom R (S.D.y j) h0).mul (homog_single (coord (Sum.inl i))
      (-Pi.single (Sum.inl j) 1 : n ⊕ m → ℤ) (1 : A))
    simpa [newVar, coord, hij] using h
  have hx₃ : S₃.X (Sum.inl i) = S.X (Sum.inl i) := by
    have hy₂ : S₂.D.y i = (S.D.y i)⁻¹ := by
      simp [h₂.data, h₁.data, Data.mut, mutCol, hij, h0']
    have hcol₂ : S₂.D.col i = -S.D.col i := by
      funext l
      by_cases hl : l = Sum.inl j
      · simp [h₂.data, h₁.data, Data.mut, mutCol, hij, hl, h0']
      · simp [h₂.data, h₁.data, Data.mut, mutCol, hij, hl, h0']
    have e1 := h₃.mul_eq
    rw [hy₂, hcol₂, binom_op, h₂.others _ (by simpa using hij),
      Seed.ev_congr f h₂.others (homog_binom R _ h0'),
      Seed.ev_congr f h₁.others (homog_binom R _ (hD.diag i)), ← h₁.mul_eq, mul_comm] at e1
    exact Units.ext (mul_right_cancel₀ (Units.ne_zero _) e1)
  refine ⟨φ, _, newVar R S.D j, hp, hc, fun l => ?_⟩
  by_cases hlj : l = Sum.inl j
  · have hx₃j : (S₃.X l : K) = S.ev f (newVar R S.D j) := by
      rw [hlj, h₃.others _ (by simpa using hij.symm), hx₂]
    refine ⟨⟨_, hx₃j.symm⟩, 1, ?_⟩
    rw [map_one, ← hx₃j, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  · have hx₃l : S₃.X l = S.X l := by
      by_cases hli : l = Sum.inl i
      · rw [hli, hx₃]
      · rw [h₃.others l hli, h₂.others l hlj, h₁.others l hli]
    rw [hx₃l]
    exact ⟨⟨_, S.ev_single_single f l⟩, single (-Pi.single l 1) 1 * newVar R S.D j, by
      rw [map_mul, S.ev_single_neg_single]⟩

/-- The case of two joined labels with one choice of the sign. -/
theorem Seed.coprimeBound_of_neg {i j : n} (hij : i ≠ j) {S S₁ S₂ S₃ : Seed n m P K}
    (hD : S.D.Valid) (h₁ : S.IsStep R f i S₁) (h₂ : S₁.IsStep R f j S₂)
    (h₃ : S₂.IsStep R f i S₃) (hneg : S.D.col j (Sum.inl i) < 0) :
    S.CoprimeBound R f i S₃ := by
  classical
  set p := newVar R S.D i with hpdef
  have hp : Homog (coord (Sum.inl i)) (-1) p := homog_newVar R hD i
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, S.D.col j (Sum.inl i) = -(c₀ + 1) :=
    ⟨(-S.D.col j (Sum.inl i) - 1).toNat, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, S.D.col i (Sum.inl j) = d + 1 :=
    ⟨(S.D.col i (Sum.inl j) - 1).toNat, by have := hD.col_pos hneg; omega⟩
  -- the data after one mutation
  set v₁ := S₁.D.col j with hv₁def
  set y₁ := S₁.D.y j with hy₁def
  have hv₁i : v₁ (Sum.inl i) = c₀ + 1 := by
    simp [hv₁def, h₁.data, Data.mut, mutCol, hij.symm, hc₀]
  have hv₁j : v₁ (Sum.inl j) = 0 := (h₁.data ▸ hD.mut R i).diag j
  -- the second new variable
  set g₁ : n ⊕ m → ℤ := posPart' (-v₁) - Pi.single (Sum.inl j) 1 with hg₁
  set g₂ : n ⊕ m → ℤ :=
    Function.update (posPart' v₁) (Sum.inl i) 0 - Pi.single (Sum.inl j) 1 with hg₂
  set q₁ : Aˣ := R.ψ (R.h y₁)⁻¹ with hq₁
  set q₂ : Aˣ := R.ψ (y₁ * (R.h y₁)⁻¹) with hq₂
  set T : AddMonoidAlgebra A (n ⊕ m → ℤ) :=
    single g₁ (q₁ : A) + single g₂ (q₂ : A) * p ^ (c₀ + 1) with hTdef
  have hne : (Sum.inl i : n ⊕ m) ≠ Sum.inl j := by simpa using hij
  have hg₁i : g₁ (Sum.inl i) = 0 := by
    simp [hg₁, posPart', hv₁i, Pi.single_eq_of_ne hne]
  have hg₂i : g₂ (Sum.inl i) = 0 := by simp [hg₂, Pi.single_eq_of_ne hne]
  have hx₂ : (S₂.X (Sum.inl j) : K) = S.ev f T := by
    rw [h₂.new, newVar, binom, ← hv₁def, ← hy₁def, add_mul, single_mul_single,
      single_mul_single, mul_one, mul_one, map_add, ← sub_eq_add_neg, ← sub_eq_add_neg,
      h₁.ev_single (posPart' v₁ - Pi.single (Sum.inl j) 1) _ (c₀ + 1) (by
        simp [posPart', hv₁i, Pi.single_eq_of_ne hne]; omega),
      h₁.ev_single (posPart' (-v₁) - Pi.single (Sum.inl j) 1) _ 0 (by simpa [hg₁] using hg₁i),
      pow_zero, mul_one, ← map_add, hTdef, add_comm]
    congr 4
    · funext l
      by_cases hl : l = Sum.inl i
      · subst hl
        simp [hg₁i]
      · simp [hg₁, hl]
    · funext l
      by_cases hl : l = Sum.inl i
      · subst hl
        simp [hg₂i]
      · simp [hg₂, hl]
  have hrest : Homog (coord (Sum.inl i)) (-(c₀ + 1 : ℤ)) (single g₂ (q₂ : A) * p ^ (c₀ + 1)) := by
    have h := (homog_single (coord (Sum.inl i)) g₂ (q₂ : A)).mul (hp.pow (c₀ + 1))
    simpa [coord, hg₂i] using h
  have hT : TopUnit (coord (Sum.inl i)) T :=
    ⟨g₁, q₁, _, hrest.supportedLT (by simp [coord, hg₁i]; omega), rfl⟩
  -- the data after two mutations
  set v₂ := S₂.D.col i with hv₂def
  set y₂ := S₂.D.y i with hy₂def
  have hb₁ : S₁.D.col i (Sum.inl j) = -(d + 1 : ℤ) := by
    simp [h₁.data, Data.mut, mutCol, hd]
  have hy₂ : y₂ = (S.D.y i)⁻¹ * R.h y₁ ^ (d + 1) := by
    rw [hy₂def, h₂.data]
    simp only [Data.mut, if_neg hij, hb₁, ← hy₁def]
    rw [max_eq_right (by omega), zpow_zero, mul_one, neg_neg,
      show ((d : ℤ) + 1) = ((d + 1 : ℕ) : ℤ) by simp, zpow_natCast, h₁.data]
    simp [Data.mut]
  have hv₂j : v₂ (Sum.inl j) = d + 1 := by
    simp [hv₂def, h₂.data, Data.mut, mutCol, hij, hb₁]
  have hv₂ : ∀ l, l ≠ Sum.inl j →
      v₂ l = -S.D.col i l - max (-v₁ l) 0 * (d + 1 : ℤ) := by
    intro l hl
    have e : S₁.D.col i l = -S.D.col i l := by simp [h₁.data, Data.mut, mutCol]
    rw [hv₂def, h₂.data]
    simp only [Data.mut, mutCol, if_neg hij, if_neg hl, hb₁, e, ← hv₁def]
    rw [max_eq_right (show -((d : ℤ) + 1) ≤ 0 by omega),
      max_eq_left (show 0 ≤ -(-((d : ℤ) + 1)) by omega)]
    ring
  have hv₂i : v₂ (Sum.inl i) = 0 := by
    rw [hv₂ _ hne, hD.diag, hv₁i, max_eq_right (by omega)]
    ring
  -- the third new variable, times the first
  set g₃ : n ⊕ m → ℤ := Function.update (posPart' v₂) (Sum.inl j) 0 with hg₃
  set q₃ : Aˣ := R.ψ (y₂ * (R.h y₂)⁻¹) with hq₃
  set G₀ : n ⊕ m → ℤ :=
    posPart' (-v₂) - S.D.col i - posPart' (-S.D.col i) + Pi.single (Sum.inl i) 1 with hG₀
  set W : AddMonoidAlgebra A (n ⊕ m → ℤ) :=
    ∑ x ∈ Finset.range (d + 1), T ^ x * single g₁ (q₁ : A) ^ (d + 1 - 1 - x) with hW
  set E : AddMonoidAlgebra A (n ⊕ m → ℤ) :=
    single G₀ ((R.ψ ((R.h y₂)⁻¹ * (S.D.y i)⁻¹ * R.h (S.D.y i)) : Aˣ) : A) +
      single g₃ (q₃ : A) * (single g₂ (q₂ : A) * p ^ c₀ * W) with hEdef
  have hTpow : T ^ (d + 1) =
      single g₁ (q₁ : A) ^ (d + 1) + p * (single g₂ (q₂ : A) * p ^ c₀ * W) := by
    have h := geom_sum₂_mul T (single g₁ (q₁ : A)) (d + 1)
    rw [← hW, show T - single g₁ (q₁ : A) = single g₂ (q₂ : A) * p ^ (c₀ + 1) by
      rw [hTdef]; ring] at h
    rw [eq_add_of_sub_eq' h.symm]
    ring
  have hfirst : single g₃ (q₃ : A) * single g₁ (q₁ : A) ^ (d + 1) +
        single (posPart' (-v₂)) (R.ψ (R.h y₂)⁻¹ : A) =
      p * single G₀ ((R.ψ ((R.h y₂)⁻¹ * (S.D.y i)⁻¹ * R.h (S.D.y i)) : Aˣ) : A) := by
    have hexp : g₃ + (d + 1) • g₁ = posPart' (-v₂) + -S.D.col i := by
      funext l
      by_cases hl : l = Sum.inl j
      · subst hl
        simp [hg₃, hg₁, posPart', hv₁j, hv₂j, hd]
      · have h1 := hv₂ l hl
        simp [hg₃, hg₁, posPart', hl]
        have h2 : max (v₂ l) 0 - max (-v₂ l) 0 = v₂ l := by omega
        linear_combination h2 + h1
    have hcoef : (q₃ : A) * (q₁ : A) ^ (d + 1) =
        (R.ψ ((R.h y₂)⁻¹ * (S.D.y i)⁻¹) : A) := by
      rw [hq₃, hq₁, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← map_pow, ← map_mul, hy₂]
      congr 2
      rw [inv_pow, mul_comm _ (R.h _)⁻¹, mul_assoc, mul_inv_cancel_right]
    rw [single_pow, single_mul_single, hexp, hcoef, hpdef, newVar, binom_eq]
    simp only [mul_add, add_mul, mul_one, single_mul_single, ← Units.val_mul, ← map_mul]
    congr 1
    · congr 1
      · rw [hG₀]; abel
      · congr 2
        exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
    · congr 1
      · rw [hG₀]; abel
      · congr 2
        exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
  have hx₃ : (S₃.X (Sum.inl i) : K) = S.ev f E := by
    have hpne : (S₁.X (Sum.inl i) : K) ≠ 0 := Units.ne_zero _
    have hh : ∀ r : AddMonoidAlgebra A (n ⊕ m → ℤ), Homog (coord (Sum.inl i)) 0 r →
        S₁.ev f r = S.ev f r := fun r hr => Seed.ev_congr f h₁.others hr
    have e1 := h₃.mul_eq
    rw [h₂.others _ hne, ← hv₂def, ← hy₂def, binom, map_add,
      h₂.ev_single (posPart' v₂) _ (d + 1) (by simp [posPart', hv₂j]; omega),
      h₂.ev_single (posPart' (-v₂)) _ 0 (by simp [posPart', hv₂j]), pow_zero, mul_one,
      map_mul, map_pow, ← h₂.new, hx₂] at e1
    have hupd : Function.update (posPart' (-v₂)) (Sum.inl j) 0 = posPart' (-v₂) := by
      funext l
      by_cases hl : l = Sum.inl j
      · subst hl
        simp [posPart', hv₂j]
      · simp [hl]
    have hd₃ : Homog (coord (Sum.inl i)) 0 (single g₃ (q₃ : A)) := by
      have h := homog_single (coord (Sum.inl i)) g₃ (q₃ : A)
      simpa [coord, hg₃, Function.update_of_ne hne, posPart', hv₂i] using h
    have hd₄ : Homog (coord (Sum.inl i)) 0
        (single (posPart' (-v₂)) (R.ψ (R.h y₂)⁻¹ : A)) := by
      have h := homog_single (coord (Sum.inl i)) (posPart' (-v₂)) (R.ψ (R.h y₂)⁻¹ : A)
      simpa [coord, posPart', hv₂i] using h
    rw [hupd, ← hg₃, ← hq₃, hh _ hd₃, hh _ hd₄,
      ← map_pow, ← map_mul, ← map_add, hTpow, mul_add, add_right_comm, hfirst,
      mul_left_comm, ← mul_add, ← hEdef, map_mul, hpdef, ← h₁.new] at e1
    exact mul_left_cancel₀ hpne e1
  -- the degrees
  have hle : ∀ r : AddMonoidAlgebra A (n ⊕ m → ℤ), TopUnit (coord (Sum.inl i)) r →
      (∃ g u r', SupportedLT (coord (Sum.inl i)) (coord (Sum.inl i) g) r' ∧
        coord (Sum.inl i) g = 0 ∧ r = single g (u : A) + r') →
      ∀ a ∈ r.coeff.support, coord (Sum.inl i) a ≤ 0 := by
    rintro r - ⟨g, u, r', hr', hg0, rfl⟩ a ha
    exact hg0 ▸ hr'.le_single_add a ha
  have hTle : SupportedLT (coord (Sum.inl i)) 1 T := fun a ha => by
    have := hle T hT ⟨g₁, (q₁ : A), _, hrest.supportedLT (by simp [coord, hg₁i]; omega),
      by simp [coord, hg₁i], rfl⟩ a ha
    omega
  have hmul : ∀ {r s : AddMonoidAlgebra A (n ⊕ m → ℤ)}, SupportedLT (coord (Sum.inl i)) 1 r →
      SupportedLT (coord (Sum.inl i)) 1 s → SupportedLT (coord (Sum.inl i)) 1 (r * s) :=
    fun {r s} hr hs => by
      have := hr.mul_of_le (e := 0) fun a ha => by have := hs a ha; omega
      rwa [add_zero] at this
  have hpow : ∀ {r : AddMonoidAlgebra A (n ⊕ m → ℤ)}, SupportedLT (coord (Sum.inl i)) 1 r →
      ∀ e : ℕ, SupportedLT (coord (Sum.inl i)) 1 (r ^ e) := fun {r} hr e => by
    induction e with
    | zero =>
      rw [pow_zero]
      exact (homog_one _).supportedLT (by omega)
    | succ e ih =>
      rw [pow_succ]
      exact hmul ih hr
  have hs₁ : SupportedLT (coord (Sum.inl i)) 1 (single g₁ (q₁ : A)) :=
    (homog_single _ _ _).supportedLT (by simp [coord, hg₁i])
  have hW1 : SupportedLT (coord (Sum.inl i)) 1 W :=
    Finset.sum_induction _ _ (fun _ _ h h' => h.add h') (supportedLT_zero 1) fun x _ =>
      hmul (hpow hTle x) (hpow hs₁ _)
  have hE : TopUnit (coord (Sum.inl i)) E := by
    refine ⟨G₀, _, single g₃ (q₃ : A) * (single g₂ (q₂ : A) * p ^ c₀ * W), ?_, rfl⟩
    have hG : coord (Sum.inl i) G₀ = 1 := by
      simp [coord, hG₀, posPart', hv₂i, hD.diag]
    rw [hG]
    refine hmul ((homog_single _ _ _).supportedLT ?_) (hmul (hmul ((homog_single _ _ _).supportedLT
      ?_) ((hp.pow c₀).supportedLT (by omega))) hW1)
    · simp [coord, hg₃, Function.update_of_ne hne, posPart', hv₂i]
    · simp [coord, hg₂i]
  refine ⟨coord (Sum.inl i), -1, E * T, hp, hE.mul hT, fun l => ?_⟩
  rw [map_mul]
  by_cases hli : l = Sum.inl i
  · subst hli
    refine ⟨⟨_, hx₃.symm⟩, T, ?_⟩
    rw [← hx₃, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  by_cases hlj : l = Sum.inl j
  · subst hlj
    have hx₃j : (S₃.X (Sum.inl j) : K) = S.ev f T := by rw [h₃.others _ hli, hx₂]
    refine ⟨⟨_, hx₃j.symm⟩, E, ?_⟩
    rw [← hx₃j, mul_left_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  · rw [h₃.others l hli, h₂.others l hlj, h₁.others l hli]
    exact ⟨⟨_, S.ev_single_single f l⟩, single (-Pi.single l 1) 1 * (E * T), by
      rw [map_mul, map_mul, S.ev_single_neg_single]⟩

/-- After three mutations in the directions `i, j, i` every variable is a Laurent polynomial in
the first seed, and the product of the changed ones is coprime to the first new variable. -/
theorem Seed.exists_coprime_of_three_steps {i j : n} (hij : i ≠ j) {S S₁ S₂ S₃ : Seed n m P K}
    (hD : S.D.Valid) (hi : S.D.Indep) (h₁ : S.IsStep R f i S₁) (h₂ : S₁.IsStep R f j S₂)
    (h₃ : S₂.IsStep R f i S₃) : S.CoprimeBound R f i S₃ := by
  rcases lt_trichotomy (S.D.col j (Sum.inl i)) 0 with h | h | h
  · exact Seed.coprimeBound_of_neg hij hD h₁ h₂ h₃ h
  · exact Seed.coprimeBound_of_eq_zero hij hD hi h₁ h₂ h₃ h
  · obtain ⟨φ, a, c, h1, h2, h3⟩ := Seed.coprimeBound_of_neg (S := S.op) hij hD.op h₁.op h₂.op
      h₃.op (show -S.D.col j (Sum.inl i) < 0 by omega)
    exact ⟨φ, a, c, by simpa [Seed.op, newVar_op] using h1, h2, h3⟩

end LaurentPhenomenon

end Cluster
