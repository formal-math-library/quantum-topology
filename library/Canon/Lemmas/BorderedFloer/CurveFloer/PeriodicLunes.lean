/-
The lunes of a periodic walk and the homology of their twisted complex.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.MeanderLunes
import Canon.Lemmas.BorderedFloer.CurveFloer.PeriodicWalk

/-!
# The lunes of a periodic walk

A lune of a periodic walk may follow it in either direction.  Its chord lies under a step on its
side, so it crosses no cut of that side.  Any finitely many times lie in a stretch of the walk from
its leftmost place to its rightmost one, a finite meander with free rays, and the lunes between
them are those of this meander.  Hence the lunes inside one period between two upper cuts square to
zero and are given by the chains of the steps above; the twisted complex of the periodic walk then
has twice as much homology as `1 + M` has kernel.

## Main definitions

* `BorderedFloer.CurveFloer.LuneBetween`: lunes between two times.
* `BorderedFloer.CurveFloer.periodicLunes`: the lunes from one period to a translate of it.

## Main results

* `BorderedFloer.CurveFloer.IsPeriodicWalk.periodicLunes_block`
* `BorderedFloer.CurveFloer.IsPeriodicWalk.twisted_mul_self_and_finrank_ker`
-/

open Matrix Module Set
open scoped Kronecker

noncomputable section

namespace BorderedFloer.CurveFloer

/-- A number modulo two is determined by whether it vanishes. -/
theorem eq_of_ne_zero_iff {a b : ZMod 2} : (a ≠ 0 ↔ b ≠ 0) → a = b := by
  revert a b
  decide

/-- A lune word moved along the axis in increasing order keeps its form. -/
theorem IsLuneWord.map_strictMono {u : ℕ → ℝ} {up b : Bool} {i j : ℕ}
    (h : IsLuneWord u up b i j) {f : ℝ → ℝ} (hf : StrictMono f) :
    IsLuneWord (f ∘ u) up b i j := by
  have key : ∀ {up : Bool} {p q : ℕ}, Forward u up p q → Forward (f ∘ u) up p q := by
    intro up p q h
    cases up <;> simpa [Forward, hf.lt_iff_lt] using h
  induction h with
  | peak h => exact .peak (key h)
  | side h => exact .side (key h)
  | consPeak h _ hc _ ih₁ ih₂ => exact .consPeak (key h) ih₁ (key hc) ih₂
  | consSide h _ hc _ ih₁ ih₂ => exact .consSide (key h) ih₁ (key hc) ih₂

/-- A lune moved along the axis in increasing order is a lune. -/
theorem IsLune.map_strictMono {u : ℕ → ℝ} {up : Bool} {i j : ℕ} (h : IsLune u up i j)
    {f : ℝ → ℝ} (hf : StrictMono f) : IsLune (f ∘ u) up i j :=
  ⟨h.1.map_strictMono hf, by cases up <;> simpa [Forward, hf.lt_iff_lt] using h.2⟩

/-- A lune from the time `a` to the time `b` of a walk whose steps from even times are above. -/
def LuneBetween (w : ℤ → ℝ) (a b : ℤ) : Prop :=
  ∃ n : ℕ, (b = a + n ∧ IsLune (fun k => w (a + k)) (decide (Even a)) 0 n) ∨
    (b = a - n ∧ IsLune (fun k => w (a - k)) (!decide (Even a)) 0 n)

variable {w : ℤ → ℝ} {p : ℕ} {a b : ℤ}

/-- The lunes of the mirrored walk are those of the walk. -/
theorem luneBetween_mirror : LuneBetween (mirror w) (-a) (-b) ↔ LuneBetween w a b := by
  have key : ∀ {u : ℕ → ℝ} {up : Bool} {n : ℕ}, IsLune (-u) up 0 n ↔ IsLune u (!up) 0 n :=
    fun {u up n} => ⟨fun h => by simpa using h.neg, fun h => by simpa using h.neg⟩
  have h₁ : (fun k : ℕ => mirror w (-a + k)) = -fun k : ℕ => w (a - k) := by
    funext k
    simp [mirror, sub_eq_neg_add]
  have h₂ : (fun k : ℕ => mirror w (-a - k)) = -fun k : ℕ => w (a + k) := by
    funext k
    simp [mirror, add_comm]
  refine exists_congr fun n => ?_
  rw [h₁, h₂, key, key, Bool.not_not, decide_eq_decide.2 (even_neg (a := a))]
  constructor <;> rintro (⟨h, hl⟩ | ⟨h, hl⟩) <;>
    first
    | exact Or.inl ⟨by omega, hl⟩
    | exact Or.inr ⟨by omega, hl⟩

namespace LuneBetween

/-- The ends of a lune have times of different parity. -/
theorem even_iff (h : LuneBetween w a b) : Even b ↔ ¬ Even a := by
  obtain ⟨n, ⟨hn, hl⟩ | ⟨hn, hl⟩⟩ := h <;> obtain ⟨d, hd⟩ := hl.1.exists_eq <;>
    rw [Int.even_iff, Int.even_iff] <;> omega

/-- A lune runs forwards in time exactly if it leaves upwards from an even time or downwards from
an odd one. -/
theorem lt_iff (h : LuneBetween w a b) : a < b ↔ (Even a ↔ w a < w b) := by
  obtain ⟨n, ⟨rfl, hl⟩ | ⟨rfl, hl⟩⟩ := h
  · have hn := hl.lt
    have h2 := hl.2
    by_cases he : Even a <;> simp [Forward, he] at h2 ⊢ <;>
      first
      | exact ⟨fun _ => h2, fun _ => by omega⟩
      | exact ⟨fun _ => h2.le, fun _ => by omega⟩
  · have hn := hl.lt
    have h2 := hl.2
    by_cases he : Even a <;> simp [Forward, he] at h2 ⊢ <;>
      first
      | exact ⟨fun h => by omega, fun h => absurd h h2.not_gt⟩
      | exact ⟨fun h => by omega, fun h => absurd h h2.not_ge⟩

/-- No upper cut is in the chord of a lune above. -/
theorem notMem_of_upperCut (h : LuneBetween w a b) {c : ℝ} (hc : IsUpperCut w c)
    (hlt : w a < w b) : ¬ (w a < c ∧ c < w b) := by
  rintro ⟨hca, hcb⟩
  obtain ⟨n, ⟨rfl, hl⟩ | ⟨rfl, hl⟩⟩ := h <;> by_cases he : Even a <;>
    simp only [he, decide_true, decide_false, Bool.not_true, Bool.not_false] at hl
  case neg =>
    have := hl.2
    simp [Forward] at this
    linarith
  case pos =>
    obtain ⟨S, hS⟩ := isLune_iff_exists_isFace.1 hl
    obtain ⟨P, hP, hP₁, hP₂⟩ := hS.peak
    have h₁ := hS.peak_le hP₂ hP
    have h₂ := hS.le_peak hP₂ hP
    have h₃ := hS.even_add hP
    simp only [Forward, if_true, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one,
      ← add_assoc] at h₁ h₂ hP₁
    refine hc.2 (a + P) (he.add ((Int.even_coe_nat P).2 (by simpa using h₃))) ?_
    rw [uIoo_of_le hP₁.le]
    exact ⟨h₁.trans_lt hca, hcb.trans_le h₂⟩
  case pos =>
    have := hl.2
    simp [Forward] at this
    linarith
  case neg =>
    obtain ⟨S, hS⟩ := isLune_iff_exists_isFace.1 hl
    obtain ⟨P, hP, hP₁, hP₂⟩ := hS.peak
    have h₁ := hS.peak_le hP₂ hP
    have h₂ := hS.le_peak hP₂ hP
    have h₃ := hS.even_add hP
    simp only [Forward, if_true, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one,
      ← sub_sub] at h₁ h₂ hP₁
    refine hc.2 (a - P - 1) ?_ ?_
    · rw [add_zero, Nat.even_iff] at h₃
      rw [Int.even_iff] at he ⊢
      omega
    · rw [sub_add_cancel, uIoo_of_ge hP₁.le]
      exact ⟨h₁.trans_lt hca, hcb.trans_le h₂⟩

/-- No lower cut is in the chord of a lune below. -/
theorem notMem_of_lowerCut (h : LuneBetween w a b) {e : ℝ}
    (he : IsUpperCut (mirror w) (-e)) (hlt : w b < w a) : ¬ (w b < e ∧ e < w a) := fun ⟨h₁, h₂⟩ =>
  (luneBetween_mirror.2 h).notMem_of_upperCut he (by simpa [mirror] using hlt)
    ⟨by simpa [mirror] using h₂, by simpa [mirror] using h₁⟩

end LuneBetween

namespace IsPeriodicWalk

/-- The lunes are the same in every period. -/
theorem luneBetween_add_iff (hw : IsPeriodicWalk w p) (a b q : ℤ) :
    LuneBetween w (a + 2 * p * q) (b + 2 * p * q) ↔ LuneBetween w a b := by
  have key : ∀ a b q, LuneBetween w a b → LuneBetween w (a + 2 * p * q) (b + 2 * p * q) := by
    intro a b q ⟨n, h⟩
    have hpar : decide (Even (a + 2 * p * q)) = decide (Even a) := by
      rw [decide_eq_decide]
      simp [parity_simps]
    have hmono : StrictMono fun v : ℝ => v + q := fun _ _ h => add_lt_add_left h _
    refine ⟨n, h.imp (fun ⟨hb, hl⟩ => ⟨by omega, ?_⟩) fun ⟨hb, hl⟩ => ⟨by omega, ?_⟩⟩
    · rw [hpar, show (fun k : ℕ => w (a + 2 * p * q + k)) =
          (· + (q : ℝ)) ∘ fun k : ℕ => w (a + k) by
        funext k; simp [add_right_comm a, hw.add_mul]]
      exact hl.map_strictMono hmono
    · rw [hpar, show (fun k : ℕ => w (a + 2 * p * q - k)) =
          (· + (q : ℝ)) ∘ fun k : ℕ => w (a - k) by
        funext k; simp [← sub_add_eq_add_sub, hw.add_mul]]
      exact hl.map_strictMono hmono
  refine ⟨fun h => ?_, key a b q⟩
  have := key _ _ (-q) h
  simpa using this

/-- Any finitely many times lie in a stretch of the walk that is a finite walk. -/
theorem exists_window (hw : IsPeriodicWalk w p) (S : Finset ℤ) :
    ∃ (A : ℤ) (m : ℕ), IsFiniteWalk (fun k => w (A + k)) m ∧ ∀ t ∈ S, A ≤ t ∧ t ≤ A + m := by
  classical
  have hp : (0 : ℤ) < 2 * p := by have := hw.pos; omega
  obtain ⟨K, hK, hKS⟩ : ∃ K : ℤ, 0 ≤ K ∧ ∀ t ∈ S, -K ≤ t ∧ t ≤ K :=
    ⟨∑ t ∈ S, |t|, Finset.sum_nonneg fun t _ => abs_nonneg t, fun t ht => abs_le.1
      (Finset.single_le_sum (f := fun t : ℤ => |t|) (fun t _ => abs_nonneg t) ht)⟩
  obtain ⟨u, hu, humax⟩ := (Finset.Icc (K - 2 * p) K).exists_max_image w
    ⟨K, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩⟩
  obtain ⟨l, hl, hlmin⟩ := (Finset.Icc (-K) (-K + 2 * p)).exists_min_image w
    ⟨-K, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  have hbelow : ∀ t ≤ K, w t ≤ w u := fun t ht => by
    have e₁ := Int.emod_nonneg (K - t) hp.ne'
    have e₂ := Int.emod_lt_of_pos (K - t) hp
    have e₃ := Int.emod_add_mul_ediv (K - t) (2 * p)
    have e₄ : (0 : ℤ) ≤ (K - t) / (2 * p) := Int.ediv_nonneg (by omega) hp.le
    have h := hw.add_mul t ((K - t) / (2 * p))
    have h' := humax (t + 2 * p * ((K - t) / (2 * p))) (Finset.mem_Icc.2 (by omega))
    have : (0 : ℝ) ≤ ((K - t) / (2 * p) : ℤ) := by exact_mod_cast e₄
    linarith
  have habove : ∀ t, -K ≤ t → w l ≤ w t := fun t ht => by
    have e₁ := Int.emod_nonneg (t + K) hp.ne'
    have e₂ := Int.emod_lt_of_pos (t + K) hp
    have e₃ := Int.emod_add_mul_ediv (t + K) (2 * p)
    have e₄ : (0 : ℤ) ≤ (t + K) / (2 * p) := Int.ediv_nonneg (by omega) hp.le
    have h := hw.add_mul (t - 2 * p * ((t + K) / (2 * p))) ((t + K) / (2 * p))
    rw [sub_add_cancel] at h
    have h' := hlmin (t - 2 * p * ((t + K) / (2 * p))) (Finset.mem_Icc.2 (by omega))
    have : (0 : ℝ) ≤ ((t + K) / (2 * p) : ℤ) := by exact_mod_cast e₄
    linarith
  -- far out the walk passes these places
  obtain ⟨Q, hQ, hQ₁, hQ₂⟩ : ∃ Q : ℤ, 0 ≤ Q ∧ w u < w K + Q ∧ w (-K) - Q < w l := by
    refine ⟨|⌊w u - w K⌋| + |⌊w (-K) - w l⌋| + 1, by positivity, ?_, ?_⟩ <;> push_cast <;>
      linarith [le_abs_self ((⌊w u - w K⌋ : ℤ) : ℝ), le_abs_self ((⌊w (-K) - w l⌋ : ℤ) : ℝ),
        abs_nonneg ((⌊w u - w K⌋ : ℤ) : ℝ), abs_nonneg ((⌊w (-K) - w l⌋ : ℤ) : ℝ),
        Int.lt_floor_add_one (w u - w K), Int.lt_floor_add_one (w (-K) - w l)]
  have hQp : 0 ≤ 2 * (p : ℤ) * Q := mul_nonneg hp.le hQ
  obtain ⟨B, hB, hBmax⟩ := (Finset.Icc (-K - 2 * p * Q) (K + 2 * p * Q)).exists_max_image w
    ⟨K, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨A, hA, hAmin⟩ := (Finset.Icc (-K - 2 * p * Q) (K + 2 * p * Q)).exists_min_image w
    ⟨K, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  rw [Finset.mem_Icc] at hA hB
  have hKB : K < B := by
    by_contra hle
    have h₁ := hBmax (K + 2 * p * Q) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    rw [hw.add_mul] at h₁
    linarith [hbelow B (not_lt.1 hle)]
  have hAK : A < -K := by
    by_contra hle
    have h₁ := hAmin (-K - 2 * p * Q) (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
    have h₂ := hw.add_mul (-K - 2 * p * Q) Q
    rw [sub_add_cancel] at h₂
    linarith [habove A (not_lt.1 hle)]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, B = A + m := ⟨(B - A).toNat, by omega⟩
  have hgap : ∀ i (v : ℝ), InGap (fun k : ℕ => w (A + k)) i v ↔
      v ∈ uIoo (w (A + i)) (w (A + i + 1)) := fun i v => by
    simp only [InGap, Nat.cast_add, Nat.cast_one, ← add_assoc]
    rcases le_total (w (A + i)) (w (A + i + 1)) with h | h
    · rw [uIoo_of_le h, mem_Ioo]
      exact ⟨fun h' => h'.resolve_right fun h'' => by linarith [h''.1, h''.2], Or.inl⟩
    · rw [uIoo_of_ge h, mem_Ioo]
      exact ⟨fun h' => h'.resolve_left fun h'' => by linarith [h''.1, h''.2], Or.inr⟩
  have hbound : ∀ i ≤ m, w A ≤ w (A + i) ∧ w (A + i) ≤ w B := fun i hi => by
    have hmem : A + i ∈ Finset.Icc (-K - 2 * p * Q) (K + 2 * p * Q) :=
      Finset.mem_Icc.2 ⟨by omega, by omega⟩
    exact ⟨hAmin _ hmem, hBmax _ hmem⟩
  refine ⟨A, m, ⟨⟨fun i _ j _ h => ?_, fun i j _ _ _ _ hij he => ?_⟩, fun i hi _ h => ?_,
    fun i hi _ h => ?_⟩, fun t ht => by have := hKS t ht; omega⟩
  · have := hw.injective h
    omega
  · rw [hgap, hgap, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact hw.noncrossing _ _ (by omega) (by rw [Nat.even_iff] at he; rw [Int.even_iff]; omega)
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> simp only [Nat.cast_zero, add_zero] at h
    · exact absurd (hbound i hi.le).1 h.not_ge
    · exact absurd (hbound (i + 1) hi).1 h.not_ge
  · rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> simp only [← hm] at h
    · exact absurd (hbound (i + 1) hi).2 h.not_ge
    · exact absurd (hbound i hi.le).2 h.not_ge

end IsPeriodicWalk

/-- The side of a step in a stretch from the time `A`. -/
theorem sideAt_window (A : ℤ) (i : ℕ) : sideAt (decide (Even A)) i = decide (Even (A + i)) := by
  by_cases hA : Even A <;> by_cases hi : Even i <;> simp [sideAt, Int.even_add, hA, hi]

/-- The lunes of a stretch of the walk are the lunes between its times. -/
theorem luneRel_window (w : ℤ → ℝ) {A : ℤ} {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    luneRel (fun k => w (A + k)) (decide (Even A)) m i j ↔
      LuneBetween w (A + i) (A + j) := by
  constructor
  · rintro (⟨h, hl⟩ | ⟨h, hl⟩)
    · refine ⟨j - i, Or.inl ⟨by omega, ?_⟩⟩
      rw [← sideAt_window]
      have := hl.comp (w' := fun k : ℕ => w (A + i + k)) (g := fun k => k - i)
        (fun k hk _ => by simp only [Nat.cast_sub hk]; congr 1; ring) (fun k hk _ => by omega)
      simpa using this
    · refine ⟨i - j, Or.inr ⟨by omega, ?_⟩⟩
      rw [sideAt_reverse_sub _ (by omega) hi, sideAt_window] at hl
      have hpar : decide (Even (A + ((i - 1 : ℕ) : ℤ))) = !decide (Even (A + i)) := by
        rw [← decide_not, decide_eq_decide, Int.even_iff, Int.even_iff]
        omega
      rw [hpar] at hl
      have := hl.comp (w' := fun k : ℕ => w (A + i - k)) (g := fun k => k - (m - i))
        (fun k hk hk' => by
          simp only [reverseWalk, Nat.cast_sub hk, Nat.cast_sub hi,
            Nat.cast_sub (show k ≤ m by omega)]
          congr 1
          ring)
        (fun k hk _ => by omega)
      simpa [show m - j - (m - i) = i - j by omega] using this
  · rintro ⟨n, ⟨hn, hl⟩ | ⟨hn, hl⟩⟩
    · have := hl.lt
      obtain rfl : j = i + n := by omega
      refine Or.inl ⟨by omega, ?_⟩
      rw [sideAt_window]
      have := hl.comp (w' := fun k : ℕ => w (A + k)) (g := fun k => i + k)
        (fun k _ _ => by push_cast; rw [add_assoc]) (fun k _ _ => rfl)
      simpa using this
    · have := hl.lt
      obtain rfl : i = j + n := by omega
      refine Or.inr ⟨by omega, ?_⟩
      rw [sideAt_reverse_sub _ (by omega) hi, sideAt_window]
      have hpar : decide (Even (A + ((j + n - 1 : ℕ) : ℤ))) =
          !decide (Even (A + ((j + n : ℕ) : ℤ))) := by
        rw [← decide_not, decide_eq_decide, Int.even_iff, Int.even_iff]
        omega
      rw [hpar]
      have := hl.comp (w' := reverseWalk (fun k : ℕ => w (A + k)) m)
        (g := fun k => m - (j + n) + k) (fun k _ hk => by
          simp only [reverseWalk]
          rw [Nat.cast_sub (show m - (j + n) + k ≤ m by omega), Nat.cast_add (m - (j + n)) k,
            Nat.cast_sub hi]
          congr 1
          ring)
        (fun k _ _ => rfl)
      simpa [show m - (j + n) + n = m - j by omega] using this

section restriction

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
  {R X : Matrix ι ι (ZMod 2)}

/-- **The chains seen on a convex set of points** that no arc leaves are its own. -/
theorem upperPart_sideMatrix_submatrix (e : κ ↪o ι)
    (hconv : ∀ a b z, e a ≤ z → z ≤ e b → z ∈ range e) (hR : IsLower Rᵀ) (hX : IsLower X)
    (hclosed : ∀ u v a, R u v ≠ 0 → u ≤ e a → e a ≤ v → u ∈ range e ∧ v ∈ range e) :
    upperPart ((sideMatrix R X).submatrix e e) =
      upperPart (sideMatrix (R.submatrix e e) (X.submatrix e e)) := by
  classical
  have hlow : ∀ {M : Matrix ι ι (ZMod 2)}, IsLower M → IsLower (M.submatrix e e) :=
    fun hM i j hij => hM _ _ (e.monotone hij)
  have hmul : ∀ {M N : Matrix ι ι (ZMod 2)}, IsLower M → IsLower N →
      (M * N).submatrix e e = M.submatrix e e * N.submatrix e e := fun {M N} hM hN => by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e.toEmbedding)) fun z _ hz => ?_,
      Finset.sum_map]
    · rfl
    · by_contra h
      obtain ⟨k, rfl⟩ := hconv b a z (le_of_not_ge fun h' => right_ne_zero_of_mul h (hN _ _ h'))
        (le_of_not_ge fun h' => left_ne_zero_of_mul h (hM _ _ h'))
      exact hz (Finset.mem_map_of_mem _ (Finset.mem_univ k))
  set K := chainSum Rᵀ X with hKdef
  have hKlow : IsLower K := by
    intro i j hij
    rw [hKdef, chainSum, Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    clear hk
    have : IsLower ((Rᵀ * X) ^ k * Rᵀ) := by
      induction k with
      | zero => simpa using hR
      | succ k ih => rw [pow_succ', Matrix.mul_assoc]; exact (hR.mul hX).mul ih
    exact this i j hij
  have hK : K.submatrix e e = chainSum (R.submatrix e e)ᵀ (X.submatrix e e) := by
    refine eq_chainSum (hlow hR) (hlow hX) ?_
    show K.submatrix e e = Rᵀ.submatrix e e +
      Rᵀ.submatrix e e * X.submatrix e e * K.submatrix e e
    rw [← hmul hR hX, ← hmul (hR.mul hX) hKlow]
    conv_lhs => rw [hKdef, chainSum_eq hR hX]
    rfl
  have hone : ((1 : Matrix ι ι (ZMod 2)).submatrix e e) = 1 := Matrix.submatrix_one e e.injective
  have hP : (1 + K * X).submatrix e e =
      1 + chainSum (R.submatrix e e)ᵀ (X.submatrix e e) * X.submatrix e e := by
    rw [← hK, ← hmul hKlow hX, ← hone]
    rfl
  have hQ : (1 + X * K).submatrix e e =
      1 + X.submatrix e e * chainSum (R.submatrix e e)ᵀ (X.submatrix e e) := by
    rw [← hK, ← hmul hX hKlow, ← hone]
    rfl
  have hle : ∀ {M : Matrix ι ι (ZMod 2)}, IsLower M → ∀ {i j}, (1 + M) i j ≠ 0 → j ≤ i := by
    intro M hM i j h
    by_contra h'
    exact h (by simp [Matrix.one_apply_ne (ne_of_lt (not_le.1 h')), hM _ _ (not_le.1 h').le])
  ext a b
  simp only [upperPart, Matrix.of_apply, Matrix.submatrix_apply]
  split_ifs with hab
  swap
  · rfl
  rw [sideMatrix, sideMatrix, ← hP, ← hQ, Matrix.mul_apply, Matrix.mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e.toEmbedding)) fun v _ hv => ?_,
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Matrix.submatrix_apply, RelEmbedding.coe_toEmbedding]
    by_cases hQv : (1 + X * K) (e v) (e b) = 0
    · rw [hQv, mul_zero, mul_zero]
    congr 1
    rw [Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e.toEmbedding)) fun u _ hu => ?_,
      Finset.sum_map]
    · rfl
    · by_contra h
      obtain ⟨k, rfl⟩ := (hclosed u (e v) a (right_ne_zero_of_mul h)
        (hle (hKlow.mul hX) (left_ne_zero_of_mul h))
        ((e.le_iff_le.2 hab.le).trans (hle (hX.mul hKlow) hQv))).1
      exact hu (Finset.mem_map_of_mem _ (Finset.mem_univ k))
  · by_contra h
    have hv' := hle (hX.mul hKlow) (right_ne_zero_of_mul h)
    have h' := left_ne_zero_of_mul h
    rw [Matrix.mul_apply] at h'
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    obtain ⟨k, rfl⟩ := (hclosed u v a (right_ne_zero_of_mul hu)
      (hle (hKlow.mul hX) (left_ne_zero_of_mul hu))
      ((e.le_iff_le.2 hab.le).trans hv')).2
    exact hv (Finset.mem_map_of_mem _ (Finset.mem_univ k))

end restriction

open Classical in
/-- The lunes from the places of one period to those of the period moved `q` times. -/
def periodicLunes (w : ℤ → ℝ) (p : ℕ) (c : ℝ) (q : ℤ) :
    Matrix (Block w c) (Block w c) (ZMod 2) :=
  Matrix.of fun x y => if LuneBetween w x.time (y.time + 2 * p * q) then 1 else 0

variable {c e : ℝ}

/-- The nonzero entries. -/
theorem periodicLunes_ne_zero_iff {q : ℤ} {x y : Block w c} :
    periodicLunes w p c q x y ≠ 0 ↔ LuneBetween w x.time (y.time + 2 * p * q) := by
  simp [periodicLunes]

namespace IsPeriodicWalk

/-- **Inside one period between upper cuts the lunes square to zero and are given by the chains of
the steps above.** -/
theorem periodicLunes_block (hw : IsPeriodicWalk w p) (hc : IsUpperCut w c)
    [Fintype (Block w c)] :
    meanderMatrix (upperArcs w c) (lowerPart (periodicLunes w p c 0)) = periodicLunes w p c 0 ∧
      periodicLunes w p c 0 * periodicLunes w p c 0 = 0 := by
  classical
  obtain ⟨A, m, hfin, hwin⟩ := hw.exists_window (hw.finite_preimage_Icc c (c + 1)).toFinset
  have hinj : Function.Injective fun k : Fin (m + 1) => w (A + (k : ℕ)) := fun i j h => by
    have := hw.injective h
    exact Fin.ext (by omega)
  let pt : Fin (m + 1) ≃ range fun k : Fin (m + 1) => w (A + (k : ℕ)) := Equiv.ofInjective _ hinj
  let u : ℕ → ℝ := fun k => w (A + k)
  have hval : ∀ x : range fun k : Fin (m + 1) => w (A + (k : ℕ)), (x : ℝ) =
      u (pointIndex pt x) := fun x =>
    (congrArg Subtype.val (pt.apply_symm_apply x)).symm
  have hpt : ∀ x y, x < y ↔ u (pointIndex pt x) < u (pointIndex pt y) := fun x y => by
    rw [← hval, ← hval]
    rfl
  -- the block sits in the stretch
  have hmem : ∀ t, c < w t → w t < c + 1 → A ≤ t ∧ t ≤ A + m := fun t h₁ h₂ =>
    hwin t ((Set.Finite.mem_toFinset _).2 ⟨h₁.le, h₂.le⟩)
  have hrange : ∀ x : Block w c, (x : ℝ) ∈ range fun k : Fin (m + 1) => w (A + (k : ℕ)) := by
    intro x
    have := hmem x.time (by rw [x.apply_time]; exact x.2.1) (by rw [x.apply_time]; exact x.2.2.1)
    refine ⟨⟨(x.time - A).toNat, by omega⟩, ?_⟩
    show w (A + ((x.time - A).toNat : ℤ)) = _
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel, x.apply_time]
  let e : Block w c ↪o range fun k : Fin (m + 1) => w (A + (k : ℕ)) :=
    OrderEmbedding.ofStrictMono (fun x => ⟨x, hrange x⟩) fun x y h => h
  have htime : ∀ x, A + (pointIndex pt (e x) : ℤ) = x.time := fun x =>
    hw.injective ((hval (e x)).symm.trans x.apply_time.symm)
  have hblock : ∀ z, c < ((z : range fun k : Fin (m + 1) => w (A + (k : ℕ))) : ℝ) →
      (z : ℝ) < c + 1 → z ∈ range e := fun z h₁ h₂ => by
    obtain ⟨k, hk⟩ := z.2
    exact ⟨⟨z, h₁, h₂, A + (k : ℕ), hk⟩, Subtype.ext rfl⟩
  have hconv : ∀ a b z, e a ≤ z → z ≤ e b → z ∈ range e := fun a b z h₁ h₂ =>
    hblock z (lt_of_lt_of_le a.2.1 h₁) (lt_of_le_of_lt h₂ b.2.2.1)
  -- the lunes of the stretch
  set D := luneMatrix u (decide (Even A)) pt with hD
  have hDxy : ∀ x y, D x y ≠ 0 ↔
      LuneBetween w (A + pointIndex pt x) (A + pointIndex pt y) := fun x y => by
    rw [← luneRel_window w (pointIndex_le pt x) (pointIndex_le pt y), hD]
    simp only [luneMatrix, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not]
    rfl
  have hsub : D.submatrix e e = periodicLunes w p c 0 := by
    ext x y
    have h1 := hDxy (e x) (e y)
    have h2 := periodicLunes_ne_zero_iff (p := p) (q := 0) (x := x) (y := y)
    rw [htime, htime] at h1
    rw [mul_zero, add_zero] at h2
    rw [Matrix.submatrix_apply]
    exact eq_of_ne_zero_iff (h1.trans h2.symm)
  set R : Matrix _ _ (ZMod 2) := arcMatrix (ZMod 2) (upperPartner (decide (Even A)) pt)
    Finset.univ with hR
  have hRxy : ∀ x y, R x y ≠ 0 ↔ upperPartner (decide (Even A)) pt x = y ∧ x < y := fun x y => by
    simp only [hR, arcMatrix, Matrix.of_apply, Finset.mem_univ, true_and, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not]
    exact ⟨fun ⟨h, h'⟩ => ⟨h'.symm, h' ▸ h⟩, fun ⟨h, h'⟩ => ⟨h ▸ h', h.symm⟩⟩
  have hRlow : IsLower Rᵀ := fun i j hij => by
    by_contra h
    exact ((hRxy j i).1 h).2.not_ge hij
  have hRsub : R.submatrix e e = upperArcs w c := by
    ext x y
    refine eq_of_ne_zero_iff ?_
    rw [Matrix.submatrix_apply, hRxy, e.lt_iff_lt]
    have hmate : upperArcs w c x y ≠ 0 ↔ x < y ∧ upperMate x.time = y.time := by simp [upperArcs]
    rw [hmate, and_comm]
    refine and_congr_right fun hxy => ?_
    rw [← (pointIndex_injective pt).eq_iff, pointIndex_upperPartner]
    simp only [sideAt_window, decide_eq_true_eq]
    have hx := htime x
    have hy := htime y
    have hxm := pointIndex_le pt (e x)
    have hym := pointIndex_le pt (e y)
    -- the other foot is in the block, hence in the stretch
    have hin : A ≤ upperMate x.time ∧ upperMate x.time ≤ A + m := by
      refine hmem _ ?_ ?_
      all_goals
        have h0 : ⌊w (upperMate x.time) - c⌋ = 0 := by
          have hx0 : ⌊w x.time - c⌋ = 0 := by
            rw [x.apply_time, Int.floor_eq_zero_iff, mem_Ico]
            exact ⟨by linarith [x.2.1], by linarith [x.2.2.1]⟩
          unfold upperMate
          split_ifs with he
          · rw [← hc.floor_eq hw he, hx0]
          · have h := hc.floor_eq hw (t := x.time - 1) (by rw [Int.even_iff] at he ⊢; omega)
            rw [sub_add_cancel] at h
            rw [h, hx0]
        rw [Int.floor_eq_zero_iff, mem_Ico] at h0
      · exact (Ne.symm (hc.1 _)).lt_of_le (by linarith)
      · linarith
    have hsub1 : 0 < pointIndex pt (e x) →
        A + ((pointIndex pt (e x) - 1 : ℕ) : ℤ) = x.time - 1 := fun h => by omega
    simp only [hx]
    unfold upperMate at hin ⊢
    by_cases he : Even x.time
    · rw [if_pos he] at hin ⊢
      rw [if_pos ⟨by omega, he⟩]
      omega
    · rw [if_neg he] at hin ⊢
      rw [if_neg fun h => he h.2, if_pos ⟨by omega, by
        rw [hsub1 (by omega), Int.even_sub_one]; exact he⟩]
      omega
  have hclosed : ∀ x y a, R x y ≠ 0 → x ≤ e a → e a ≤ y → x ∈ range e ∧ y ∈ range e := by
    intro x y a h h₁ h₂
    obtain ⟨hσ, hlt⟩ := (hRxy x y).1 h
    obtain ⟨k, -, hk, hor⟩ := exists_step_of_partner (x := x) (by rw [hσ]; exact hlt.ne')
    rw [hσ] at hor
    rw [sideAt_window, decide_eq_true_eq] at hk
    have hfl : ⌊(x : ℝ) - c⌋ = ⌊(y : ℝ) - c⌋ := by
      have := hc.floor_eq hw hk
      rw [hval x, hval y]
      rcases hor with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
        simp only [u, e₁, e₂, Nat.cast_add, Nat.cast_one, ← add_assoc, this]
    have hxa : (x : ℝ) ≤ a := h₁
    have hay : (a : ℝ) ≤ y := h₂
    have e₁ : ⌊(x : ℝ) - c⌋ ≤ 0 := Int.lt_add_one_iff.1 (Int.floor_lt.2 (by
      push_cast; linarith [a.2.2.1]))
    have e₂ : 0 ≤ ⌊(y : ℝ) - c⌋ := Int.le_floor.2 (by push_cast; linarith [a.2.1])
    have hxc := Int.floor_eq_zero_iff.1 (show ⌊(x : ℝ) - c⌋ = 0 by omega)
    have hyc := Int.floor_eq_zero_iff.1 (show ⌊(y : ℝ) - c⌋ = 0 by omega)
    rw [mem_Ico] at hxc hyc
    have hne : ∀ z : range fun k : Fin (m + 1) => w (A + (k : ℕ)), (z : ℝ) ≠ c := fun z h => by
      obtain ⟨k, hk⟩ := z.2
      exact hc.1 _ (hk.trans h)
    exact ⟨hblock x ((hne x).symm.lt_of_le (by linarith)) (by linarith),
      hblock y ((hne y).symm.lt_of_le (by linarith)) (by linarith)⟩
  have hdiag : ∀ x, periodicLunes w p c 0 x x = 0 := fun x => by
    rw [← hsub, Matrix.submatrix_apply, hD, luneMatrix_self]
  have hupper : upperPart (periodicLunes w p c 0) =
      upperPart (sideMatrix (upperArcs w c) (lowerPart (periodicLunes w p c 0))) := by
    have h := upperPart_luneMatrix (w := u) (s := decide (Even A)) hpt hRlow hfin.walk
    rw [← hD, ← hR] at h
    have hl : (lowerPart D).submatrix e e = lowerPart (periodicLunes w p c 0) := by
      rw [← hsub]
      ext x y
      simp [lowerPart, e.lt_iff_lt]
    rw [← hl, ← hRsub, ← upperPart_sideMatrix_submatrix e hconv hRlow (isLower_lowerPart D)
      hclosed, ← hsub]
    ext x y
    by_cases hxy : x < y
    · have := congrFun (congrFun h (e x)) (e y)
      simpa [upperPart, hxy, e.lt_iff_lt] using this
    · simp [upperPart, hxy]
  refine ⟨by rw [meanderMatrix, ← hupper, upperPart_add_lowerPart hdiag], ?_⟩
  ext x z
  have hsq := congrFun (congrFun (luneMatrix_mul_self (s := decide (Even A)) hpt hfin) (e x)) (e z)
  rw [← hD, Matrix.mul_apply, ← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.map e.toEmbedding)) fun v _ hv => ?_, Finset.sum_map] at hsq
  · rw [← hsub, Matrix.mul_apply]
    exact hsq
  · -- a lune through another period would cross an upper cut
    by_contra h
    have h₁ := (hDxy _ _).1 (left_ne_zero_of_mul h)
    have h₂ := (hDxy _ _).1 (right_ne_zero_of_mul h)
    rw [htime] at h₁ h₂
    have hv0 : w (A + pointIndex pt v) = v := (hval v).symm
    rcases lt_or_ge c (v : ℝ) with hcv | hcv
    · rcases lt_or_ge (v : ℝ) (c + 1) with hv1 | hv1
      · obtain ⟨k, rfl⟩ := hblock v hcv hv1
        exact hv (Finset.mem_map_of_mem _ (Finset.mem_univ k))
      · have hcut : IsUpperCut w (c + 1) := by simpa using hc.add_intCast hw 1
        have hlt : c + 1 < (v : ℝ) := hv1.lt_of_ne fun h' => hcut.1 _ (hv0.trans h'.symm)
        exact h₁.notMem_of_upperCut hcut (by rw [hv0, x.apply_time]; linarith [x.2.2.1])
          ⟨by rw [x.apply_time]; exact x.2.2.1, by rw [hv0]; exact hlt⟩
    · have hlt : (v : ℝ) < c := hcv.lt_of_ne fun h' => hc.1 _ (hv0.trans h')
      exact h₂.notMem_of_upperCut hc (by rw [hv0, z.apply_time]; linarith [z.2.1])
        ⟨by rw [hv0]; exact hlt, by rw [z.apply_time]; exact z.2.1⟩

/-- Where the lunes of a period can end, given a lower cut in it. -/
theorem periodicLunes_cases (hw : IsPeriodicWalk w p) (hc : IsUpperCut w c)
    (he : IsUpperCut (CurveFloer.mirror w) (-e)) (hce : c < e) (hec : e < c + 1) {q : ℤ}
    {x y : Block w c} (h : periodicLunes w p c q x y ≠ 0) :
    (q = 0 ∧ (x : ℝ) < y) ∨ (q = 0 ∧ (y : ℝ) < x ∧ ((y : ℝ) < e ↔ (x : ℝ) < e)) ∨
      (q = -1 ∧ (x : ℝ) < e ∧ ¬ (y : ℝ) < e) := by
  have hl := periodicLunes_ne_zero_iff.1 h
  have hb : w (y.time + 2 * p * q) = y + q := by rw [hw.add_mul, y.apply_time]
  have ha := x.apply_time
  have hne : w x.time ≠ w (y.time + 2 * p * q) := fun h' => by
    have := hl.even_iff
    rw [← hw.injective h'] at this
    tauto
  rcases hne.lt_or_gt with hlt | hlt
  · left
    have h₁ := hl.notMem_of_upperCut (c := c + 1) (by simpa using hc.add_intCast hw 1) hlt
    rw [ha, hb] at h₁ hlt
    have hy : (y : ℝ) + q ≤ c + 1 := not_lt.1 fun h' => h₁ ⟨x.2.2.1, h'⟩
    have hq : q = 0 := by
      have h₂ : q < 1 := by exact_mod_cast (by linarith [y.2.1] : (q : ℝ) < 1)
      have h₃ : -1 < q := by exact_mod_cast (by linarith [x.2.1, y.2.2.1] : (-1 : ℝ) < q)
      omega
    exact ⟨hq, by simpa [hq] using hlt⟩
  · right
    have hex : (x : ℝ) ≠ e := fun h' => he.1 (-x.time) (by simp [CurveFloer.mirror, ha, h'])
    rcases hex.lt_or_gt with hxe | hxe
    · have h₁ := hl.notMem_of_lowerCut (e := e - 1) (by
        rw [show -(e - 1) = -e + ((1 : ℤ) : ℝ) by push_cast; ring]
        exact he.add_intCast hw.mirror 1) hlt
      rw [ha, hb] at h₁ hlt
      have hy : e - 1 ≤ (y : ℝ) + q := not_lt.1 fun h' => h₁ ⟨h', by linarith [x.2.1]⟩
      have h₂ : q < 1 := by exact_mod_cast (by linarith [y.2.1, hxe, hec] : (q : ℝ) < 1)
      have h₃ : -2 < q := by exact_mod_cast (by linarith [y.2.2.1, hce] : (-2 : ℝ) < q)
      obtain rfl | rfl : q = 0 ∨ q = -1 := by omega
      · push_cast at hlt
        exact Or.inl ⟨rfl, by linarith, iff_of_true (by linarith) hxe⟩
      · push_cast at hy
        exact Or.inr ⟨rfl, hxe, not_lt.2 (by linarith)⟩
    · have h₁ := hl.notMem_of_lowerCut he hlt
      rw [ha, hb] at h₁ hlt
      have hy : e ≤ (y : ℝ) + q := not_lt.1 fun h' => h₁ ⟨h', hxe⟩
      have h₂ : q < 1 := by exact_mod_cast (by linarith [y.2.1, x.2.2.1] : (q : ℝ) < 1)
      have h₃ : -1 < q := by exact_mod_cast (by linarith [y.2.2.1, hce] : (-1 : ℝ) < q)
      obtain rfl : q = 0 := by omega
      push_cast at hlt hy
      exact Or.inl ⟨rfl, by linarith, iff_of_false (not_lt.2 (by linarith)) hxe.not_gt⟩

/-- The twisted lunes of a periodic walk form a complex whose homology is twice the kernel of
`1 + M`. -/
theorem twisted_mul_self_and_finrank_ker (hw : IsPeriodicWalk w p) (hc : IsUpperCut w c)
    (he : IsUpperCut (CurveFloer.mirror w) (-e)) (hce : c < e) (hec : e < c + 1)
    [Fintype (Block w c)] {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m (ZMod 2)) :
    let d := periodicLunes w p c 0 ⊗ₖ (1 : Matrix m m (ZMod 2)) + periodicLunes w p c (-1) ⊗ₖ M
    d * d = 0 ∧ finrank (ZMod 2) (LinearMap.ker d.vecMulLinear) =
      finrank (ZMod 2) (LinearMap.range d.vecMulLinear) +
        2 * finrank (ZMod 2) (LinearMap.ker (1 + M).vecMulLinear) := by
  classical
  intro d
  set d₀ := periodicLunes w p c 0 with hd₀
  set d₁ := periodicLunes w p c (-1) with hd₁
  obtain ⟨s, hs⟩ : ∃ s : Finset (Block w c),
      s = Finset.univ.filter fun x : Block w c => (x : ℝ) < e :=
    ⟨_, rfl⟩
  have hmem : ∀ x, x ∈ s ↔ (x : ℝ) < e := fun x => by simp [hs]
  obtain ⟨hfix, h00⟩ := hw.periodicLunes_block hc
  have hcases := fun q (x y : Block w c) => hw.periodicLunes_cases hc he hce hec (q := q) (x := x)
    (y := y)
  have hcut₀ : ∀ x y, x ∉ s → y ∈ s → d₀ x y = 0 := fun x y hx hy => by
    by_contra h
    rw [hmem] at hx hy
    rcases hcases 0 x y h with ⟨-, h'⟩ | ⟨-, -, h'⟩ | ⟨h', -⟩
    · linarith
    · exact hx (h'.1 hy)
    · omega
  have hcut₁ : ∀ x y, d₁ x y ≠ 0 → x ∈ s ∧ y ∉ s := fun x y h => by
    rw [hmem, hmem]
    rcases hcases (-1) x y h with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h'⟩
    · omega
    · omega
    · exact h'
  -- the period between two lower cuts, as a period of the mirrored walk
  have hψ : ∀ x : Block w c, ∃ v : Block (CurveFloer.mirror w) (-e),
      v.time = if x ∈ s then -x.time else -(x.time + 2 * p * (-1)) := fun x => by
    have hne : (x : ℝ) ≠ e := fun h =>
      he.1 (-x.time) (by simp [CurveFloer.mirror, x.apply_time, h])
    obtain ⟨t, ht⟩ : ∃ t, t = if x ∈ s then -x.time else -(x.time + 2 * p * (-1)) := ⟨_, rfl⟩
    have hv : -e < CurveFloer.mirror w t ∧ CurveFloer.mirror w t < -e + 1 := by
      rw [ht]
      split_ifs with hx <;> rw [hmem] at hx <;>
        simp only [CurveFloer.mirror, neg_neg, hw.add_mul, x.apply_time] <;> push_cast
      · exact ⟨by linarith, by linarith [x.2.1, hec]⟩
      · exact ⟨by linarith [x.2.2.1, hce], by
          linarith [lt_of_le_of_ne (not_lt.1 hx) hne.symm]⟩
    obtain ⟨v, hv'⟩ : ∃ v : Block (CurveFloer.mirror w) (-e), (v : ℝ) = CurveFloer.mirror w t :=
      ⟨⟨_, hv.1, hv.2, t, rfl⟩, rfl⟩
    exact ⟨v, ht ▸ hw.mirror.injective (v.apply_time.trans hv')⟩
  choose ψ hψt using hψ
  have hψbij : Function.Bijective ψ := by
    refine ⟨fun x y h => (hw.bijective_time hc).1 ?_, fun v => ?_⟩
    · have h' := congrArg Block.time h
      rw [hψt, hψt] at h'
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      split_ifs at h'
      · exact ⟨0, by push_cast; linarith⟩
      · exact ⟨1, by push_cast; linarith⟩
      · exact ⟨-1, by push_cast; linarith⟩
      · exact ⟨0, by push_cast; linarith⟩
    · obtain ⟨x, hx⟩ := (hw.bijective_time hc).2 ((-v.time : ℤ) : ZMod (2 * p))
      refine ⟨x, (hw.mirror.bijective_time he).1 ?_⟩
      simp only at hx ⊢
      obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hx
      push_cast at hk
      rw [hψt, ZMod.intCast_eq_intCast_iff_dvd_sub]
      split_ifs
      · exact ⟨-k, by push_cast; linarith⟩
      · exact ⟨-(k + 1), by push_cast; linarith⟩
  have : Fintype (Block (CurveFloer.mirror w) (-e)) := Fintype.ofBijective ψ hψbij
  let ψe : Block w c ≃ Block (CurveFloer.mirror w) (-e) := Equiv.ofBijective ψ hψbij
  set D' : Matrix (Block w c) (Block w c) (ZMod 2) :=
    Matrix.of fun x y => if x ∈ s ∧ y ∉ s then d₁ x y else d₀ x y with hD'
  have hsub : reindex ψe ψe D' = periodicLunes (CurveFloer.mirror w) p (-e) 0 := by
    ext a b
    obtain ⟨x, rfl⟩ := ψe.surjective a
    obtain ⟨y, rfl⟩ := ψe.surjective b
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    refine eq_of_ne_zero_iff ?_
    rw [periodicLunes_ne_zero_iff, mul_zero, add_zero,
      show (ψe x) = ψ x from rfl, show (ψe y) = ψ y from rfl, hψt, hψt]
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
      simp only [hD', Matrix.of_apply, hx, hy, not_true_eq_false, not_false_eq_true, and_self,
        and_false, false_and, if_true, if_false, luneBetween_mirror, hd₀, hd₁,
        periodicLunes_ne_zero_iff, mul_zero, add_zero]
    · refine iff_of_false (fun h => ?_) fun h => ?_
      · have := hcases 0 x y (periodicLunes_ne_zero_iff.2 (by simpa using h))
        rw [hmem] at hx hy
        rcases this with ⟨-, h'⟩ | ⟨-, -, h'⟩ | ⟨h', -⟩
        · linarith
        · exact hx (h'.1 hy)
        · omega
      · rw [← hw.luneBetween_add_iff _ _ 1] at h
        have := hcases 1 x y (periodicLunes_ne_zero_iff.2 (by
          convert h using 2; ring))
        omega
    · exact (hw.luneBetween_add_iff _ _ (-1)).symm
  have hmir := hw.mirror.periodicLunes_block he
  have hDD : D' * D' = 0 := by
    apply (reindex ψe ψe).injective
    rw [reindex_apply, ← Matrix.submatrix_mul_equiv D' D' ψe.symm ψe.symm ψe.symm]
    rw [show D'.submatrix ψe.symm ψe.symm = _ from hsub, hmir.2]
    rfl
  have h01 : d₀ * d₁ + d₁ * d₀ = 0 := by
    ext x z
    simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib, Matrix.zero_apply]
    by_cases hxz : x ∈ s ∧ z ∉ s
    · have h := congrFun (congrFun hDD x) z
      simp only [Matrix.mul_apply, Matrix.zero_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ s
      · have : d₁ x y = 0 := not_not.1 fun h' => (hcut₁ x y h').2 hy
        simp [hD', hxz.1, hxz.2, hy, this]
      · have : d₁ y z = 0 := not_not.1 fun h' => hy (hcut₁ y z h').1
        simp [hD', hxz.1, hy, this]
    · refine Finset.sum_eq_zero fun y _ => ?_
      rw [show d₀ x y * d₁ y z = 0 from not_not.1 fun h => hxz ⟨?_, ?_⟩,
        show d₁ x y * d₀ y z = 0 from not_not.1 fun h => hxz ⟨?_, ?_⟩, add_zero]
      · exact (hcut₁ _ _ (left_ne_zero_of_mul h)).1
      · exact fun hz => right_ne_zero_of_mul h
          (hcut₀ y z (hcut₁ _ _ (left_ne_zero_of_mul h)).2 hz)
      · by_contra hx
        exact left_ne_zero_of_mul h (hcut₀ x y hx (hcut₁ _ _ (right_ne_zero_of_mul h)).1)
      · exact (hcut₁ _ _ (right_ne_zero_of_mul h)).2
  have h11 : d₁ * d₁ = 0 := by
    ext x z
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ => not_not.1 fun h => ?_
    exact (hcut₁ _ _ (left_ne_zero_of_mul h)).2 (hcut₁ _ _ (right_ne_zero_of_mul h)).1
  refine ⟨?_, ?_⟩
  · show (d₀ ⊗ₖ (1 : Matrix m m (ZMod 2)) + d₁ ⊗ₖ M) * (d₀ ⊗ₖ 1 + d₁ ⊗ₖ M) = 0
    rw [_root_.add_mul, mul_add, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, h00, h11, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, zero_kronecker, zero_kronecker, zero_add,
      add_zero, ← add_kronecker, h01, zero_kronecker]
  obtain ⟨a, b, hR, huniv⟩ := hw.isMatching_upperArcs hc
  obtain ⟨a', b', hR', huniv'⟩ := hw.mirror.isMatching_upperArcs he
  have hlower := exists_homotopy_of_reindex ψe (d := D') (by
    rw [hsub]
    exact exists_homotopy_of_meanderMatrix hR' huniv' hmir.1 hmir.2)
  refine finrank_ker_periodicMeander (t := Block.time) (n := 2 * p) (by have := hw.pos; omega)
    (s := s) hR huniv hfix (fun x y h => upperArcs_ne_zero h) (fun x y h => ?_) hcut₀ hcut₁
    (fun x y h => ?_) h00 h01 hlower ?_ M
  · by_cases hyx : y < x
    · simp only [lowerPart, Matrix.of_apply, hyx, if_true] at h
      have hl : LuneBetween w x.time y.time := by simpa using periodicLunes_ne_zero_iff.1 h
      have h₁ := hl.lt_iff
      rw [x.apply_time, y.apply_time] at h₁
      have hyx' : ¬ (x : ℝ) < y := not_lt.2 hyx.le
      have h₂ := hl.even_iff
      have h₃ : x.time ≠ y.time := fun e => by rw [e] at h₂; tauto
      simp only [Int.even_add_one]
      exact ⟨by tauto, fun h => by have := h₁.2 (iff_of_false h hyx'); omega, fun h => by
        have : ¬ x.time < y.time := fun h' => hyx' ((h₁.1 h').1 (not_not.1 h))
        omega⟩
    · simp [lowerPart, hyx] at h
  · have hl : LuneBetween w x.time (y.time + 2 * p * (-1)) := periodicLunes_ne_zero_iff.1 h
    obtain ⟨hx, hy⟩ := hcut₁ x y h
    rw [hmem] at hx hy
    refine ⟨?_, fun he' => ?_⟩
    · have := hl.even_iff
      simpa [parity_simps] using this
    · have h₁ := hl.lt_iff.2 (iff_of_false he' (not_lt.2 ?_))
      · omega
      · rw [hw.add_mul, x.apply_time, y.apply_time]
        push_cast
        linarith [x.2.1, y.2.2.1]
  · rw [hs]
    exact hw.card_odd_add_one_eq hc he hce hec

end IsPeriodicWalk

end BorderedFloer.CurveFloer
