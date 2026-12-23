/-
The q-antisymmetric line and the quantum determinant.
-/
import Canon.Lemmas.ChainFactorization.ReflectionQDet.Copies
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Fin.Basic

/-!
# The `q`-antisymmetric tensor and the quantum determinant

For a reflection matrix the `q`-antisymmetric row and column are eigenvectors of the product of the
braided copies, both with eigenvalue the quantum determinant.
-/

noncomputable section

open Matrix

namespace QuantumGroup.BraidedCopies

variable {k : Type*} [CommRing k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B] {N : ℕ}

/-- The position after `p`. -/
abbrev posSucc (p : ℕ) (h : p + 1 < N) : Fin N := ⟨p + 1, h⟩

/-- The position `p`. -/
abbrev posAt (p : ℕ) (h : p + 1 < N) : Fin N := ⟨p, by omega⟩

/-- Exchanging a descent removes exactly one inversion. -/
theorem inversions_swap_descent (x : Fin N → Fin N) (p : ℕ) (h : p + 1 < N)
    (hd : x (posSucc p h) < x (posAt p h)) :
    inversions x = inversions (x ∘ Equiv.swap (posAt p h) (posSucc p h)) + 1 := by
  set P := posAt p h with hP
  set P' := posSucc p h with hP'
  set σ := Equiv.swap P P'
  have hlt : P < P' := by simp [P, P', Fin.lt_def]
  unfold inversions
  set S := Finset.univ.filter fun z : Fin N × Fin N => z.1 < z.2 ∧ x z.2 < x z.1
  have hmem : (P, P') ∈ S := by simp [S, hlt, hd]
  rw [← Finset.card_erase_add_one hmem]
  congr 1
  have hv : ∀ z, (σ z).val = if z.val = p then p + 1 else if z.val = p + 1 then p else z.val := by
    intro z
    rcases eq_or_ne z P with rfl | h1
    · simp [σ, P, P', Equiv.swap_apply_left]
    rcases eq_or_ne z P' with rfl | h2
    · simp [σ, P, P', Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, if_neg (fun e => h1 (Fin.ext e)),
        if_neg (fun e => h2 (Fin.ext e))]
  refine Finset.card_equiv (Equiv.prodCongr σ σ) fun z => ?_
  have hd' : ∀ a b : Fin N, a.val = p → b.val = p + 1 → x b < x a := fun a b ha hb => by
    rwa [show a = P from Fin.ext ha, show b = P' from Fin.ext hb]
  have hne : ∀ w : Fin N × Fin N, w ≠ (P, P') ↔ ¬(w.1.val = p ∧ w.2.val = p + 1) := fun w => by
    simp [Prod.ext_iff, Fin.ext_iff, P, P']
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S,
    Equiv.prodCongr_apply, Prod.map, Function.comp_apply, hne]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have a := hv z.1
    have b := hv z.2
    refine ⟨?_, by simpa [σ] using h3⟩
    rw [Fin.lt_def, a, b]
    rw [Fin.lt_def] at h2
    split_ifs <;> omega
  · rintro ⟨h2, h3⟩
    have a := hv z.1
    have b := hv z.2
    have h3' : x z.2 < x z.1 := by simpa [σ] using h3
    rw [Fin.lt_def, a, b] at h2
    refine ⟨?_, ?_, h3'⟩
    · rintro ⟨e1, e2⟩
      simp [e1, e2] at h2
    · rw [Fin.lt_def]
      by_contra hle
      have e : z.2.val = p ∧ z.1.val = p + 1 := by
        rcases lt_trichotomy z.2.val z.1.val with hz | hz | hz
        · split_ifs at h2 <;> omega
        · exact absurd (congrArg x (Fin.ext hz : z.2 = z.1)) h3'.ne
        · omega
      exact absurd (hd' z.2 z.1 e.1 e.2) h3'.not_gt

/-- A sequence without weak descents is the identity. -/
theorem eq_id_of_ascending (x : Fin N → Fin N)
    (hx : ∀ p (h : p + 1 < N), x (posAt p h) < x (posSucc p h)) : x = id := by
  obtain _ | n := N
  · exact funext fun i => i.elim0
  · have hm : StrictMono x := Fin.strictMono_iff_lt_succ.2 fun i => hx i.val (by omega)
    exact congrArg (fun e : Fin (n + 1) ≃o Fin (n + 1) => (e : Fin (n + 1) → Fin (n + 1)))
      (Subsingleton.elim (hm.orderIsoOfSurjective x (Finite.surjective_of_injective hm.injective))
        (OrderIso.refl _))

/-- The `q`-antisymmetric tensor. -/
def qSign (x : Fin N → Fin N) : k :=
  if Function.Injective x then (-(↑q⁻¹ : k)) ^ inversions x else 0

/-- It is `1` at the identity. -/
theorem qSign_id : qSign q (id : Fin N → Fin N) = 1 := by
  rw [qSign, if_pos Function.injective_id, show inversions (id : Fin N → Fin N) = 0 by
    rw [inversions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro z - ⟨h1, h2⟩
    exact lt_asymm h1 h2, pow_zero]

/-- It vanishes where two adjacent indices agree. -/
theorem qSign_eq_zero (x : Fin N → Fin N) (p : ℕ) (h : p + 1 < N)
    (he : x (posAt p h) = x (posSucc p h)) : qSign q x = 0 :=
  if_neg fun hi => by simpa [Fin.ext_iff] using hi he

/-- It changes by `-q⁻¹` along a descent. -/
theorem qSign_descent (x : Fin N → Fin N) (p : ℕ) (h : p + 1 < N)
    (hd : x (posSucc p h) < x (posAt p h)) :
    qSign q x = -(↑q⁻¹ : k) * qSign q (x ∘ Equiv.swap (posAt p h) (posSucc p h)) := by
  unfold qSign
  rw [inversions_swap_descent x p h hd]
  by_cases hi : Function.Injective x
  · rw [if_pos hi, if_pos (hi.comp (Equiv.injective _)), pow_succ']
  · rw [if_neg hi, if_neg (mt (Equiv.injective_comp _ _).1 hi), mul_zero]

/-- A tensor is `q`-antisymmetric in adjacent places. -/
def IsAlternating (v : (Fin N → Fin N) → B) : Prop :=
  ∀ p (h : p + 1 < N) x, (x (posAt p h) = x (posSucc p h) → v x = 0) ∧
    (x (posSucc p h) < x (posAt p h) →
      v x = (-(↑q⁻¹ : k)) • v (x ∘ Equiv.swap (posAt p h) (posSucc p h)))

variable {q}

/-- A `q`-antisymmetric tensor is a multiple of `qSign`. -/
theorem IsAlternating.eq_qSign_smul {v : (Fin N → Fin N) → B} (hv : IsAlternating q v)
    (x : Fin N → Fin N) : v x = qSign q x • v id := by
  generalize hn : inversions x = n
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : ∀ p (h : p + 1 < N), x (posAt p h) < x (posSucc p h)
    · rw [eq_id_of_ascending x hx, qSign_id, one_smul]
    · push Not at hx
      obtain ⟨p, h, hle⟩ := hx
      rcases hle.lt_or_eq with hd | he
      · rw [(hv p h x).2 hd, qSign_descent q x p h hd,
          ih _ (by rw [← hn, inversions_swap_descent x p h hd]; omega) _ rfl, mul_smul]
      · rw [(hv p h x).1 he.symm, qSign_eq_zero q x p h he.symm, zero_smul]

variable (q B N)

/-- The `q`-antisymmetric row. -/
def signRow : Matrix Unit (Fin N → Fin N) B := Matrix.of fun _ x => algebraMap k B (qSign q x)

/-- The `q`-antisymmetric column. -/
def signCol : Matrix (Fin N → Fin N) Unit B := Matrix.of fun x _ => algebraMap k B (qSign q x)

variable {B N}

/-- The row is an eigenvector of every braiding. -/
theorem signRow_mul_braiding (p : ℕ) (h : p + 1 < N) :
    signRow q B N * (braiding q (posAt p h) (posSucc p h) : Matrix _ _ B) =
      (-(↑q⁻¹ : k)) • signRow q B N := by
  refine Matrix.ext fun _ x => ?_
  rw [mul_braiding_apply q (by simp [Fin.ext_iff])]
  simp only [signRow, Matrix.of_apply, Matrix.smul_apply, Algebra.smul_def, ← map_mul, ← map_add]
  congr 1
  set P := posAt p h
  set P' := posSucc p h
  rcases lt_trichotomy (x P) (x P') with hc | hc | hc
  · have hd : (x ∘ Equiv.swap P P') P' < (x ∘ Equiv.swap P P') P := by simpa using hc
    rw [qSign_descent q (x ∘ Equiv.swap P P') p h hd,
      show (x ∘ Equiv.swap P P') ∘ Equiv.swap P P' = x by funext l; simp]
    simp [hc.ne, hc.not_gt]
  · have hs : (x ∘ Equiv.swap P P') P = (x ∘ Equiv.swap P P') P' := by simpa using hc.symm
    rw [qSign_eq_zero q x p h hc, qSign_eq_zero q _ p h hs]
    simp
  · rw [if_neg hc.ne', if_pos hc, qSign_descent q x p h hc]
    have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
    linear_combination -(qSign q (x ∘ Equiv.swap P P')) * hq

/-- The row times a matrix commuting with every braiding is `q`-antisymmetric. -/
theorem isAlternating_signRow_mul {Y : Matrix (Fin N → Fin N) (Fin N → Fin N) B}
    (hY : ∀ p (h : p + 1 < N), Commute (adjBraiding q B N N p h).val Y) :
    IsAlternating q fun x => (signRow q B N * Y) () x := by
  intro p h
  set P := posAt p h
  set P' := posSucc p h
  set H : Matrix (Fin N → Fin N) (Fin N → Fin N) B := braiding q P P'
  let u : Matrix Unit (Fin N → Fin N) B := Matrix.of fun _ y =>
    algebraMap k B (if y P < y P' then -(↑q⁻¹ : k) * qSign q y else 0)
  have hne : P ≠ P' := by simp [P, P', Fin.ext_iff]
  have hu : signRow q B N = u * H - (q : k) • u := by
    refine Matrix.ext fun _ y => ?_
    rw [Matrix.sub_apply, mul_braiding_apply q hne]
    simp only [u, signRow, Matrix.of_apply, Matrix.smul_apply, Algebra.smul_def, ← map_mul,
      ← map_add, ← map_sub, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    congr 1
    rcases lt_trichotomy (y P) (y P') with hc | hc | hc
    · simp [hc, hc.ne, hc.not_gt]
    · simp [hc, qSign_eq_zero q y p h hc]
    · rw [if_neg hc.ne', if_pos hc, if_pos hc, if_neg hc.not_gt, qSign_descent q y p h hc]
      simp
      rfl
  set w := u * Y
  have hv : signRow q B N * Y = w * H - (q : k) • w := by
    rw [hu, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc,
      show H * Y = Y * H from (hY p h).eq, ← Matrix.mul_assoc]
  intro x
  simp only [hv, Matrix.sub_apply, Matrix.smul_apply, H, mul_braiding_apply q hne]
  refine ⟨fun he => ?_, fun hd => ?_⟩
  · have hs : x ∘ Equiv.swap P P' = x := by
      funext l
      rcases eq_or_ne l P with rfl | h1
      · simp [he]
      rcases eq_or_ne l P' with rfl | h2
      · simp [he]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hs, if_pos he, if_neg (lt_irrefl _ ∘ fun hlt => he ▸ hlt)]
    simp
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      show (x ∘ Equiv.swap P P') ∘ Equiv.swap P P' = x by funext l; simp]
    rw [if_neg hd.ne', if_pos hd, if_neg hd.ne, if_neg hd.not_gt]
    have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
    match_scalars <;> first | (ring; done) | linear_combination hq | linear_combination -hq

/-- A matrix commuting with every braiding times the column is `q`-antisymmetric. -/
theorem isAlternating_mul_signCol {Y : Matrix (Fin N → Fin N) (Fin N → Fin N) B}
    (hY : ∀ p (h : p + 1 < N), Commute (adjBraiding q B N N p h).val Y) :
    IsAlternating q fun x => (Y * signCol q B N) x () := by
  intro p h
  set P := posAt p h
  set P' := posSucc p h
  set H : Matrix (Fin N → Fin N) (Fin N → Fin N) B := braiding q P P'
  let u : Matrix (Fin N → Fin N) Unit B := Matrix.of fun y _ =>
    algebraMap k B (if y P < y P' then -(↑q⁻¹ : k) * qSign q y else 0)
  have hne : P ≠ P' := by simp [P, P', Fin.ext_iff]
  have hu : signCol q B N = H * u - (q : k) • u := by
    refine Matrix.ext fun y _ => ?_
    rw [Matrix.sub_apply, braiding_mul_apply q hne]
    simp only [u, signCol, Matrix.of_apply, Matrix.smul_apply, Algebra.smul_def, ← map_mul,
      ← map_add, ← map_sub, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    congr 1
    rcases lt_trichotomy (y P) (y P') with hc | hc | hc
    · simp [hc, hc.ne, hc.not_gt]
    · simp [hc, qSign_eq_zero q y p h hc]
    · rw [if_neg hc.ne', if_pos hc, if_pos hc, if_neg hc.not_gt, qSign_descent q y p h hc]
      simp
      rfl
  set w := Y * u
  have hv : Y * signCol q B N = H * w - (q : k) • w := by
    rw [hu, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc,
      show Y * H = H * Y from (hY p h).symm.eq, Matrix.mul_assoc]
  intro x
  simp only [hv, Matrix.sub_apply, Matrix.smul_apply, H, braiding_mul_apply q hne]
  refine ⟨fun he => ?_, fun hd => ?_⟩
  · have hs : x ∘ Equiv.swap P P' = x := by
      funext l
      rcases eq_or_ne l P with rfl | h1
      · simp [he]
      rcases eq_or_ne l P' with rfl | h2
      · simp [he]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hs, if_pos he, if_neg (lt_irrefl _ ∘ fun hlt => he ▸ hlt)]
    simp
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      show (x ∘ Equiv.swap P P') ∘ Equiv.swap P P' = x by funext l; simp]
    rw [if_neg hd.ne', if_pos hd, if_neg hd.ne, if_neg hd.not_gt]
    have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
    match_scalars <;> first | (ring; done) | linear_combination hq | linear_combination -hq

/-- A permutation and its inverse have as many inversions. -/
theorem inversions_perm_inv (σ : Equiv.Perm (Fin N)) :
    inversions (σ⁻¹ : Equiv.Perm (Fin N)) = inversions σ := by
  symm
  refine Finset.card_equiv ((Equiv.prodCongr σ σ).trans (Equiv.prodComm _ _)) fun z => ?_
  simp [and_comm]

variable {q}

/-- A permutation with an inversion has a descent in adjacent places. -/
theorem exists_descent (σ : Equiv.Perm (Fin N)) (hσ : σ ≠ 1) :
    ∃ p, ∃ h : p + 1 < N, σ (posSucc p h) < σ (posAt p h) := by
  by_contra! hc
  refine hσ (DFunLike.coe_injective (eq_id_of_ascending σ fun p h => (hc p h).lt_of_ne fun e => ?_))
  simpa [Fin.ext_iff] using σ.injective e

/-- The number of inversions is subadditive. -/
theorem inversions_mul_le (a b : Equiv.Perm (Fin N)) :
    inversions (a * b : Equiv.Perm (Fin N)) ≤ inversions a + inversions b := by
  generalize hn : inversions b = n
  induction n using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    by_cases hb : b = 1
    · simp [hb]
    · obtain ⟨p, h, hd⟩ := exists_descent b hb
      set s := Equiv.swap (posAt p h) (posSucc p h) with hs
      have e := inversions_swap_descent b p h hd
      have e' : (b : Fin N → Fin N) ∘ s = ⇑(b * s) := rfl
      rw [e'] at e
      have hi := ih _ (by omega) (b * s) rfl
      rw [← mul_assoc] at hi
      have hab : inversions (a * b : Equiv.Perm (Fin N)) ≤
          inversions (a * b * s : Equiv.Perm (Fin N)) + 1 := by
        rcases lt_trichotomy ((a * b) (posSucc p h)) ((a * b) (posAt p h)) with hc | hc | hc
        · exact (inversions_swap_descent _ p h hc).le
        · exact absurd ((a * b).injective hc) (by simp [Fin.ext_iff])
        · have hd' : (a * b * s) (posSucc p h) < (a * b * s) (posAt p h) := by simpa [hs] using hc
          have e2 := inversions_swap_descent _ p h hd'
          rw [show ⇑(a * b * s) ∘ Equiv.swap (posAt p h) (posSucc p h) = ⇑(a * b) by
            funext l; simp [hs]] at e2
          omega
      omega

/-- Where the lengths add, an entry of a matrix commuting with every braiding moves to the first
row. -/
theorem entry_perm_eq {Y : Matrix (Fin N → Fin N) (Fin N → Fin N) B}
    (hY : ∀ p (h : p + 1 < N), Commute (adjBraiding q B N N p h).val Y) (σ π : Equiv.Perm (Fin N))
    (hl : inversions (π * σ⁻¹ : Equiv.Perm (Fin N)) = inversions π + inversions σ) :
    Y σ π = Y id (π * σ⁻¹ : Equiv.Perm (Fin N)) := by
  generalize hn : inversions σ = n
  induction n using Nat.strong_induction_on generalizing σ π with
  | _ n ih =>
    by_cases hσ : σ = 1
    · subst hσ
      simp
    · obtain ⟨p, h, hd⟩ := exists_descent σ hσ
      set P := posAt p h
      set P' := posSucc p h
      set s := Equiv.swap P P'
      have hne : P ≠ P' := by simp [P, P', Fin.ext_iff]
      have e : inversions σ = inversions (σ * s : Equiv.Perm (Fin N)) + 1 :=
        inversions_swap_descent σ p h hd
      have he : π * σ⁻¹ = π * s * (σ * s)⁻¹ := by simp [mul_assoc]
      have hle := inversions_mul_le (π * s) (σ * s)⁻¹
      rw [← he, inversions_perm_inv, hl] at hle
      have hup : π P < π P' := by
        refine lt_of_le_of_ne (le_of_not_gt fun hc => ?_) fun hc => hne (π.injective hc)
        have : inversions π = inversions (π * s : Equiv.Perm (Fin N)) + 1 :=
          inversions_swap_descent π p h hc
        omega
      have hπ : inversions (π * s : Equiv.Perm (Fin N)) = inversions π + 1 := by
        have hd' : (π * s) P' < (π * s) P := by simpa [s] using hup
        have e2 : inversions (π * s : Equiv.Perm (Fin N)) = _ :=
          inversions_swap_descent _ p h hd'
        rwa [show ⇑(π * s) ∘ Equiv.swap P P' = ⇑π by funext l; simp [s]] at e2
      have hc := congrFun (congrFun (hY p h).eq ⇑(σ * s)) ⇑π
      change ((braiding q P P' : Matrix (Fin N → Fin N) (Fin N → Fin N) B) * Y) _ _ =
        (Y * (braiding q P P' : Matrix (Fin N → Fin N) (Fin N → Fin N) B)) _ _ at hc
      rw [braiding_mul_apply q hne, mul_braiding_apply q hne] at hc
      have h1 : (σ * s) P < (σ * s) P' := by simpa [s] using hd
      rw [if_neg h1.ne, if_neg h1.not_gt, if_neg hup.ne, if_neg hup.not_gt] at hc
      simp only [zero_smul, add_zero, one_smul] at hc
      rw [show ⇑(σ * s) ∘ Equiv.swap P P' = ⇑σ by funext l; simp [s],
        show ⇑π ∘ Equiv.swap P P' = ⇑(π * s) from rfl] at hc
      rw [hc, ih _ (by omega) (σ * s) (π * s) (by rw [← he, hl, hπ]; omega) rfl, ← he]

/-- The sum over sequences against `qSign` is the sum over permutations. -/
theorem sum_qSign_smul (F : (Fin N → Fin N) → B) :
    ∑ x, qSign q x • F x = ∑ σ : Equiv.Perm (Fin N), (-(↑q⁻¹ : k)) ^ inversions σ • F σ := by
  symm
  refine Fintype.sum_of_injective (fun σ : Equiv.Perm (Fin N) => (σ : Fin N → Fin N))
    DFunLike.coe_injective _ _ (fun x hx => ?_) fun σ => ?_
  · rw [qSign, if_neg fun hi => hx ⟨Equiv.ofBijective x (Finite.injective_iff_bijective.1 hi), rfl⟩,
      zero_smul]
  · rw [qSign, if_pos σ.injective]

/-- The row is an eigenvector of the product of the copies, with the determinant as eigenvalue. -/
theorem signRow_mul_braidedProduct {A : Matrix (Fin N) (Fin N) B}
    (hA : QuiverFrobenius.IsReflection q A) (x : Fin N → Fin N) :
    (signRow q B N * braidedProduct q A) () x = qSign q x • reflectionQDet q A := by
  have halt := isAlternating_signRow_mul q fun p h => commute_braidedProduct hA p h
  rw [halt.eq_qSign_smul x]
  congr 1
  rw [Matrix.mul_apply, reflectionQDet]
  refine Eq.trans ?_ (sum_qSign_smul fun z => braidedProduct q A z id)
  exact Finset.sum_congr rfl fun z _ => (Algebra.smul_def _ _).symm

/-- The column is an eigenvector of the product of the copies, with the same eigenvalue. -/
theorem braidedProduct_mul_signCol {A : Matrix (Fin N) (Fin N) B}
    (hA : QuiverFrobenius.IsReflection q A) (x : Fin N → Fin N) :
    (braidedProduct q A * signCol q B N) x () = qSign q x • reflectionQDet q A := by
  have hY : ∀ p (h : p + 1 < N), Commute (adjBraiding q B N N p h).val (braidedProduct q A) :=
    fun p h => commute_braidedProduct hA p h
  rw [(isAlternating_mul_signCol q hY).eq_qSign_smul x]
  congr 1
  rw [Matrix.mul_apply, reflectionQDet]
  refine (Finset.sum_congr rfl fun z _ => (Algebra.commutes _ _).symm.trans
    (Algebra.smul_def (qSign q z) (braidedProduct q A id z)).symm).trans ?_
  rw [sum_qSign_smul fun z => braidedProduct q A id z,
    ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin N)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.inv_apply, inversions_perm_inv]
  congr 1
  have hid : inversions ((1 : Equiv.Perm (Fin N)) : Fin N → Fin N) = 0 := by
    rw [inversions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro z - ⟨h1, h2⟩
    exact lt_asymm h1 h2
  have e := entry_perm_eq hY σ 1 (by rw [one_mul, inversions_perm_inv, hid, zero_add])
  simpa using e.symm

end QuantumGroup.BraidedCopies

end
