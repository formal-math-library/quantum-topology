/-
The surgery sum as its integral term less residues on the walls, coordinate by coordinate.
-/
import Canon.Lemmas.ChernSimons.SurgerySplitting.LineStep
import Canon.Lemmas.ChernSimons.SurgerySplitting.Translation

/-!
# The splitting of the surgery sum

Trade the integral over one coordinate after another for the sum over its lattice points off the
walls; what is left at each coordinate is a finite sum of residues on the walls through the
coordinates already fixed and those still on the contour.

## Main results

* `ChernSimons.SurgerySplitting.sum_distinctValues_eq_integral_sub_residueTerm`
-/

noncomputable section

open Complex Finset MeasureTheory
open scoped Real

namespace ChernSimons.SurgerySplitting

variable {n N K : ℕ}

/-- The real point through which the contour of a coordinate passes: `-1/4` for positive `H`,
moved by the period `L` for the others. -/
def contourBase (L : ℕ) (H : ℤ) : ℝ :=
  if 0 < H then -1 / 4 else (L : ℝ) - 1 / 4

/-- `2πi` times the residues, at the wall points of the coordinate `j`, of the summand over
`1 - exp (-2πi (z - d / 2))`.  The strip of the wall points has the direction of the contour, which
depends on the sign of `H` alone. -/
def wallResidueSum (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (d : ℤ) (x : Fin N → ℂ) (j : Fin N) :
    ℂ :=
  ∑ᶠ w ∈ wallPoints k p (seifertH p q).sign x j,
    2 * π * I * TopologicalRecursion.residue (stepKernel k p q d x j) w

/-- The tuple with the lattice values `r` before `j` and `a + y` from `j` on. -/
def mixedPoint {j M L : ℕ} (h : j + M = N) (d : ℤ) (a : ℝ) (r : Fin j → Fin L) (y : Fin M → ℂ)
    (i : Fin N) : ℂ :=
  if hi : (i : ℕ) < j then ((r ⟨i, hi⟩ : ℕ) : ℂ) + (d : ℂ) / 2
  else (a : ℂ) + y ⟨(i : ℕ) - j, by omega⟩

open Classical in
/-- The lattice values of pairwise distinct classes mod `l`. -/
def distinctValues (l j L : ℕ) : Finset (Fin j → Fin L) :=
  univ.filter fun r => ∀ i i', i ≠ i' → ¬ ((l : ℕ) : ℤ) ∣ ((r i : ℕ) : ℤ) - ((r i' : ℕ) : ℤ)

/-- The first `j` coordinates summed off the walls, the others integrated on the contour of
direction `exp (-iπ sign (H) / 4)`. -/
def partialSum (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (d : ℤ) {j M : ℕ} (h : j + M = N) : ℂ :=
  ∑ r ∈ distinctValues (k + N) j ((k + N) * ∏ m, p m),
    rotatedContourIntegral (dualLine (seifertH p q).sign) fun y : Fin M → ℂ =>
      seifertSurgerySummand k p q
        (mixedPoint h d (contourBase ((k + N) * ∏ m, p m) (seifertH p q)) r y)

/-- The residue term of the coordinate `j`. -/
def residueTerm (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (d : ℤ) (j : Fin N) : ℂ :=
  ∑ r ∈ distinctValues (k + N) (j : ℕ) ((k + N) * ∏ m, p m),
    rotatedContourIntegral (dualLine (seifertH p q).sign) fun y : Fin (N - ((j : ℕ) + 1)) → ℂ =>
      wallResidueSum k p q d
        (mixedPoint (M := N - ((j : ℕ) + 1) + 1) (by omega) d
          (contourBase ((k + N) * ∏ m, p m) (seifertH p q)) r (Fin.cons 0 y)) j

/-- For `|H| = 1` the number `H` is its own sign. -/
theorem sign_seifertH {p : Fin n → ℕ} {q : Fin n → ℤ}
    (hs : seifertH p q = 1 ∨ seifertH p q = -1) : (seifertH p q).sign = seifertH p q := by
  rcases hs with h | h <;> rw [h] <;> rfl

/-- The base of the contour differs from `-1/4` by `0` or by the period. -/
theorem contourBase_add_quarter (L : ℕ) (s : ℤ) :
    contourBase L s + 1 / 4 = 0 ∨ contourBase L s + 1 / 4 = L := by
  unfold contourBase
  split_ifs
  · left; norm_num
  · right; ring

/-- No multiple of `l` is a lattice value plus `1/4`. -/
theorem lattice_add_quarter_ne (l : ℕ) (d m t : ℤ) :
    (m : ℝ) + (d : ℝ) / 2 + 1 / 4 ≠ (l : ℝ) * t := fun h => by
  have : ((4 * m + 2 * d + 1 : ℤ) : ℝ) = ((4 * ((l : ℤ) * t) : ℤ) : ℝ) := by
    push_cast; linear_combination 4 * h
  rw [Int.cast_inj] at this
  omega

/-- No multiple of `l` is the distance from the contour to a lattice value. -/
theorem contourBase_sub_lattice_ne (l L : ℕ) (s d m t : ℤ) :
    contourBase L s - ((m : ℝ) + (d : ℝ) / 2) ≠ (l : ℝ) * t := fun h => by
  rcases contourBase_add_quarter L s with e | e
  · exact lattice_add_quarter_ne l d m (-t) (by push_cast; linarith)
  · have : ((4 * (L : ℤ) - 1 - 4 * m - 2 * d : ℤ) : ℝ) = ((4 * ((l : ℤ) * t) : ℤ) : ℝ) := by
      push_cast; linarith
    rw [Int.cast_inj] at this
    omega

/-- The coordinate of a lattice value. -/
theorem lineCoord_lattice (s : ℤ) (m : ℕ) (d : ℤ) :
    lineCoord s ((m : ℂ) + (d : ℂ) / 2) = (m : ℝ) + (d : ℝ) / 2 := by
  rw [show (m : ℂ) + (d : ℂ) / 2 = (((m : ℝ) + (d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    lineCoord_ofReal]

/-- Taking one more lattice value is fixing the first coordinate on the contour to it. -/
theorem mixedPoint_snoc {j M L : ℕ} (h : j + (M + 1) = N) (d : ℤ) (a : ℝ) (r : Fin j → Fin L)
    (m : Fin L) (y : Fin M → ℂ) (c : ℂ) :
    mixedPoint (show j + 1 + M = N by omega) d a (Fin.snoc r m) y =
      Function.update (mixedPoint h d a r (Fin.cons c y)) ⟨j, by omega⟩
        ((m : ℂ) + (d : ℂ) / 2) := by
  funext i
  rcases lt_trichotomy (i : ℕ) j with hi | hi | hi
  · rw [Function.update_of_ne (fun e => absurd (congrArg Fin.val e) hi.ne), mixedPoint, mixedPoint,
      dif_pos (by omega), dif_pos hi]
    rw [show (⟨(i : ℕ), _⟩ : Fin (j + 1)) = (⟨i, hi⟩ : Fin j).castSucc from rfl, Fin.snoc_castSucc]
  · rw [show i = (⟨j, by omega⟩ : Fin N) from Fin.ext hi, Function.update_self, mixedPoint, dif_pos (by simp)]
    rw [show (⟨((⟨j, _⟩ : Fin N) : ℕ), _⟩ : Fin (j + 1)) = Fin.last j from rfl, Fin.snoc_last]
  · rw [Function.update_of_ne (fun e => absurd (congrArg Fin.val e) hi.ne'), mixedPoint, mixedPoint,
      dif_neg (by omega), dif_neg (by omega)]
    rw [show (⟨(i : ℕ) - j, _⟩ : Fin (M + 1)) =
      (⟨(i : ℕ) - (j + 1), by omega⟩ : Fin M).succ from Fin.ext (by simp; omega), Fin.cons_succ]

/-- The first coordinate on the contour is moved by updating. -/
theorem mixedPoint_cons {j M L : ℕ} (h : j + (M + 1) = N) (d : ℤ) (a : ℝ) (r : Fin j → Fin L)
    (y : Fin M → ℂ) (b c : ℂ) :
    mixedPoint h d a r (Fin.cons b y) =
      Function.update (mixedPoint h d a r (Fin.cons c y)) ⟨j, by omega⟩ ((a : ℂ) + b) := by
  funext i
  rcases eq_or_ne i ⟨j, by omega⟩ with rfl | hi
  · rw [Function.update_self, mixedPoint, dif_neg (lt_irrefl j)]
    rw [show (⟨((⟨j, _⟩ : Fin N) : ℕ) - j, _⟩ : Fin (M + 1)) = 0 from Fin.ext (by simp),
      Fin.cons_zero]
  · rw [Function.update_of_ne hi, mixedPoint, mixedPoint]
    split_ifs with h'
    · rfl
    · have hne : (i : ℕ) ≠ j := fun e => hi (Fin.ext e)
      rw [show (⟨(i : ℕ) - j, _⟩ : Fin (M + 1)) =
        (⟨(i : ℕ) - j - 1, by omega⟩ : Fin M).succ from Fin.ext (by simp; omega), Fin.cons_succ,
        Fin.cons_succ]

/-- With the first `j` coordinates on distinct classes the summand is absolutely integrable on
the contour in the others. -/
theorem integrable_summand_mixedPoint (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hl : k + N ≠ 0) (hp : ∀ m, p m ≠ 0) (hs : seifertH p q = 1 ∨ seifertH p q = -1) (d : ℤ)
    {j M L : ℕ} (h : j + M = N) (r : Fin j → Fin L) :
    Integrable fun u : Fin M → ℝ => seifertSurgerySummand k p q
      (mixedPoint h d (contourBase ((k + N) * ∏ m, p m) (seifertH p q)) r
        fun i => dualLine (seifertH p q) * (u i : ℂ)) := by
  set s := seifertH p q with hsdef
  set a := contourBase ((k + N) * ∏ m, p m) s with ha
  have he : Function.Injective fun b : Fin M => (⟨j + b, by omega⟩ : Fin N) := fun b b' e => by
    simpa [Fin.ext_iff] using e
  refine (integrable_summand_line hn k p q hl hp hs (mixedPoint h d a r fun _ => 0) he
    fun b i hi t ht => ?_).congr (Filter.Eventually.of_forall fun u => ?_)
  · rw [mixedPoint, dif_neg (by simp), mixedPoint, add_zero, lineCoord_sub, lineCoord_ofReal]
      at ht
    by_cases hij : (i : ℕ) < j
    · rw [dif_pos hij, lineCoord_lattice] at ht
      exact absurd ht (by exact_mod_cast
        contourBase_sub_lattice_ne (k + N) ((k + N) * ∏ m, p m) s d (r ⟨i, hij⟩ : ℕ) t)
    · simp only [dif_neg hij, lineCoord_ofReal, sub_self] at ht
      have : t = 0 := by
        exact_mod_cast (mul_eq_zero.1 ht.symm).resolve_left (Nat.cast_ne_zero.2 hl)
      exact this ▸ dvd_zero _
  · dsimp only
    congr 1
    funext i
    by_cases hij : (i : ℕ) < j
    · rw [Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => by
        have := congrArg Fin.val hb; simp at this; omega]
      simp [mixedPoint, hij]
    · have e : i = (fun b : Fin M => (⟨j + b, by omega⟩ : Fin N)) ⟨(i : ℕ) - j, by omega⟩ :=
        Fin.ext (by simp; omega)
      conv_lhs => rw [e, he.extend_apply]
      simp [mixedPoint, hij, hsdef]

/-- Integrate the head coordinate first. -/
theorem integral_fin_succ {M : ℕ} (g : (Fin (M + 1) → ℝ) → ℂ) (hg : Integrable g) :
    (Integrable fun v : Fin M → ℝ => ∫ t : ℝ, g (Fin.cons t v)) ∧
      ∫ u, g u = ∫ v : Fin M → ℝ, ∫ t : ℝ, g (Fin.cons t v) := by
  have hΦ := (volume_preserving_piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) 0).symm _
  have hi : Integrable (fun z : ℝ × (Fin M → ℝ) =>
      g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) 0).symm z))
      (volume.prod volume) := (hΦ.integrable_comp hg.aestronglyMeasurable).2 hg
  have e : ∀ (t : ℝ) (v : Fin M → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) 0).symm (t, v) = Fin.cons t v :=
    fun t v => by simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.consEquiv]
  refine ⟨by simpa only [e] using hi.integral_prod_right, ?_⟩
  rw [← hΦ.integral_comp' g]
  refine (integral_prod_symm _ hi).trans ?_
  simp only [e]

variable (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (hl : k + N ≠ 0)
  (hp : ∀ m, p m ≠ 0) (hs : seifertH p q = 1 ∨ seifertH p q = -1) (d : ℤ)
  (hd01 : d = 0 ∨ d = 1)
  (hd : Even ((((k + N) * ∏ m, p m : ℕ) : ℤ) + d +
    ((N - 1 : ℕ) : ℤ) * (((∑ m, (∏ m', p m') / p m) + n * ∏ m, p m : ℕ) : ℤ)))
include hn hl hp hs hd01 hd

open Classical in
/-- Trading one coordinate: the integral becomes a sum over lattice values and a residue term. -/
theorem partialSum_succ {j M : ℕ} (h : j + (M + 1) = N) :
    partialSum k p q d h = partialSum k p q d (show j + 1 + M = N by omega) +
      residueTerm k p q d (⟨j, by omega⟩ : Fin N) := by
  obtain rfl : M = N - (j + 1) := by omega
  set s := seifertH p q with hsdef
  set L := (k + N) * ∏ m, p m with hL
  set a := contourBase L s with ha
  set ω := dualLine s with hω
  set J : Fin N := ⟨j, by omega⟩ with hJ
  set X : (Fin j → Fin L) → (Fin (N - (j + 1)) → ℝ) → Fin N → ℂ := fun r v =>
    mixedPoint h d a r (Fin.cons 0 fun i => ω * (v i : ℂ)) with hX
  set A : (Fin j → Fin L) → Finset (Fin L) := fun r =>
    univ.filter fun m => (Fin.snoc r m : Fin (j + 1) → Fin L) ∈ distinctValues (k + N) (j + 1) L
    with hA
  have hallowed : ∀ r ∈ distinctValues (k + N) j L, ∀ v, ∀ m : Fin L,
      (∀ i, i ≠ J → ∀ t : ℤ, ((m : ℕ) : ℂ) + (d : ℂ) / 2 - X r v i ≠ ((k + N : ℕ) : ℂ) * t) ↔
        m ∈ A r := by
    intro r hr v m
    simp only [distinctValues, mem_filter, mem_univ, true_and] at hr
    simp only [hA, distinctValues, mem_filter, mem_univ, true_and]
    constructor
    · intro H i i' hne
      induction i using Fin.lastCases with
      | last =>
        induction i' using Fin.lastCases with
        | last => exact absurd rfl hne
        | cast i' =>
          rintro ⟨t, ht⟩
          rw [Fin.snoc_last, Fin.snoc_castSucc] at ht
          refine H ⟨i', by omega⟩ (fun e => by
            have := congrArg Fin.val e; simp [hJ] at this; omega) t ?_
          rw [hX]; simp only [mixedPoint, dif_pos i'.isLt]
          have htc := congrArg (Int.cast (R := ℂ)) ht
          push_cast at htc ⊢
          linear_combination htc
      | cast i =>
        induction i' using Fin.lastCases with
        | last =>
          rintro ⟨t, ht⟩
          rw [Fin.snoc_last, Fin.snoc_castSucc] at ht
          refine H ⟨i, by omega⟩ (fun e => by
            have := congrArg Fin.val e; simp [hJ] at this; omega) (-t) ?_
          rw [hX]; simp only [mixedPoint, dif_pos i.isLt]
          have htc := congrArg (Int.cast (R := ℂ)) ht
          push_cast at htc ⊢
          linear_combination -htc
        | cast i' =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hr i i' fun e => hne (by rw [e])
    · intro H i hi t ht
      by_cases hij : (i : ℕ) < j
      · refine H (Fin.last j) (⟨i, hij⟩ : Fin j).castSucc
          (by simp [Fin.ext_iff]; omega) ⟨t, ?_⟩
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        rw [hX] at ht; simp only [mixedPoint, dif_pos hij] at ht
        refine Int.cast_injective (α := ℂ) ?_
        push_cast at ht ⊢
        linear_combination ht
      · have hgt : j < (i : ℕ) := lt_of_le_of_ne (not_lt.1 hij)
          fun e => hi (Fin.ext e.symm)
        rw [hX] at ht; simp only [mixedPoint, dif_neg hij] at ht
        rw [show (⟨(i : ℕ) - j, _⟩ : Fin (N - (j + 1) + 1)) =
          (⟨(i : ℕ) - j - 1, by omega⟩ : Fin (N - (j + 1))).succ from Fin.ext (by simp; omega),
          Fin.cons_succ] at ht
        have hc := congrArg (lineCoord s) ht
        rw [lineCoord_sub, lineCoord_lattice, lineCoord_add_mul hs, lineCoord_ofReal,
          show ((k + N : ℕ) : ℂ) * (t : ℂ) = ((((k + N : ℕ) : ℝ) * t : ℝ) : ℂ) by push_cast; rfl,
          lineCoord_ofReal] at hc
        refine contourBase_sub_lattice_ne (k + N) L s d (m : ℕ) (-t) ?_
        push_cast at hc ⊢
        linarith
  have hsep : ∀ r : Fin j → Fin L, ∀ v, ∀ i, i ≠ J →
      SeparatedCoord (k + N) p (lineCoord s (X r v i) + 1 / 4) := by
    intro r v i hi t ht
    rw [hX] at ht; simp only [mixedPoint] at ht
    by_cases hij : (i : ℕ) < j
    · rw [dif_pos hij, lineCoord_lattice] at ht
      exact absurd ht (by exact_mod_cast lattice_add_quarter_ne (k + N) d (r ⟨i, hij⟩ : ℕ) t)
    · have hgt : j < (i : ℕ) := lt_of_le_of_ne (not_lt.1 hij) fun e => hi (Fin.ext e.symm)
      rw [dif_neg hij, show (⟨(i : ℕ) - j, _⟩ : Fin (N - (j + 1) + 1)) =
        (⟨(i : ℕ) - j - 1, by omega⟩ : Fin (N - (j + 1))).succ from Fin.ext (by simp; omega),
        Fin.cons_succ, lineCoord_add_mul hs, lineCoord_ofReal] at ht
      rcases contourBase_add_quarter L s with e | e <;> rw [← ha] at e <;> rw [e] at ht
      · have : t = 0 := by
          exact_mod_cast (mul_eq_zero.1 ht.symm).resolve_left (Nat.cast_ne_zero.2 hl)
        exact this ▸ dvd_zero _
      · have : t = ((∏ m, p m : ℕ) : ℤ) := by
          rw [hL, Nat.cast_mul] at ht
          exact_mod_cast (mul_left_cancel₀ (Nat.cast_ne_zero.2 hl) ht).symm
        exact this ▸ dvd_rfl
  -- one prefix
  have hone : ∀ r ∈ distinctValues (k + N) j L,
      rotatedContourIntegral ω (fun y => seifertSurgerySummand k p q (mixedPoint h d a r y)) =
        (∑ m ∈ A r, rotatedContourIntegral ω fun y => seifertSurgerySummand k p q
          (mixedPoint (show j + 1 + (N - (j + 1)) = N by omega) d a (Fin.snoc r m) y)) +
        rotatedContourIntegral ω fun y => wallResidueSum k p q d
          (mixedPoint h d a r (Fin.cons 0 y)) J := by
    intro r hr
    have hint := integrable_summand_mixedPoint hn k p q hl hp hs d h r
    obtain ⟨htot, hsplit⟩ := integral_fin_succ _ hint
    have hcons : ∀ (t : ℝ) (v : Fin (N - (j + 1)) → ℝ),
        mixedPoint h d a r (fun i => ω * (((Fin.cons t v : Fin _ → ℝ) i : ℝ) : ℂ)) =
          Function.update (X r v) J ((a : ℂ) + ω * t) := fun t v => by
      rw [← mixedPoint_cons h d a r _ (ω * (t : ℂ)) 0]
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    simp only [← hω, ← hsdef, ← ha, ← hL] at htot hsplit
    simp only [hcons] at htot hsplit
    have hA' : ∀ v, ∀ m ∈ A r, seifertSurgerySummand k p q
        (Function.update (X r v) J (((m : ℕ) : ℂ) + (d : ℂ) / 2)) = seifertSurgerySummand k p q
        (mixedPoint (show j + 1 + (N - (j + 1)) = N by omega) d a (Fin.snoc r m)
          fun i => ω * (v i : ℂ)) := fun v m _ => by
      rw [mixedPoint_snoc h d a r m _ 0]
    have hstep' : ∀ v, ω * ∫ t : ℝ, seifertSurgerySummand k p q
        (Function.update (X r v) J ((a : ℂ) + ω * t)) =
          (∑ m ∈ A r, seifertSurgerySummand k p q
            (mixedPoint (show j + 1 + (N - (j + 1)) = N by omega) d a (Fin.snoc r m)
              fun i => ω * (v i : ℂ))) + wallResidueSum k p q d (X r v) J := fun v => by
      have hline := (integral_summand_line_eq_lattice_add_wall hn k p q hl hp hs hd01 hd (X r v) J
        (hsep r v)).2
      have hbase : (if s = 1 then (-1 / 4 : ℂ) else (L : ℂ) - 1 / 4) = (a : ℂ) := by
        rw [ha, contourBase]
        rcases hs with h | h <;> norm_num [h]
      simp only [← hsdef, ← hL, ← hω] at hline
      rw [hbase] at hline
      refine hline.trans ?_
      refine congrArg₂ _ ?_ (by rw [wallResidueSum, sign_seifertH hs])
      refine sum_congr ?_ fun m hm => hA' v m hm
      ext m
      simp only [mem_filter, mem_univ, true_and]
      exact hallowed r hr v m
    have hsumint : Integrable fun v : Fin (N - (j + 1)) → ℝ => ∑ m ∈ A r,
        seifertSurgerySummand k p q
          (mixedPoint (show j + 1 + (N - (j + 1)) = N by omega) d a (Fin.snoc r m)
            fun i => ω * (v i : ℂ)) :=
      integrable_finsetSum _ fun m _ => integrable_summand_mixedPoint hn k p q hl hp hs d _ _
    have hresint : Integrable fun v => wallResidueSum k p q d (X r v) J :=
      ((htot.const_mul ω).sub hsumint).congr (Filter.Eventually.of_forall fun v => by
        simp only [Pi.sub_apply, hstep' v]; ring)
    simp only [rotatedContourIntegral]
    rw [hsplit, pow_succ, mul_assoc, ← integral_const_mul]
    simp only [hstep']
    rw [integral_add hsumint hresint, integral_finsetSum _ fun m _ =>
      integrable_summand_mixedPoint hn k p q hl hp hs d _ _, mul_add, mul_sum]
  rw [partialSum, partialSum, residueTerm, sign_seifertH hs, sum_congr rfl hone, sum_add_distrib]
  congr 1
  rw [Finset.sum_sigma' (distinctValues (k + N) j L) A]
  refine sum_bij (fun x _ => Fin.snoc x.1 x.2) ?_ ?_ ?_ fun x _ => rfl
  · intro x hx
    exact (mem_filter.1 (mem_sigma.1 hx).2).2
  · rintro ⟨r, m⟩ _ ⟨r', m'⟩ _ e
    simp only [Fin.snoc_injective2.eq_iff] at e
    rw [e.1, e.2]
  · intro r' hr'
    have hr'' := hr'
    simp only [distinctValues, mem_filter, mem_univ, true_and] at hr''
    refine ⟨⟨Fin.init r', r' (Fin.last j)⟩, mem_sigma.2 ⟨?_, ?_⟩, Fin.snoc_init_self r'⟩
    · simp only [distinctValues, mem_filter, mem_univ, true_and]
      exact fun i i' hne => hr'' i.castSucc i'.castSucc (Fin.castSucc_injective _ |>.ne hne)
    · simpa only [hA, mem_filter, mem_univ, true_and, Fin.snoc_init_self] using hr'

/-- Every coordinate from `j` on is traded. -/
theorem partialSum_eq_sum_add :
    ∀ {M j : ℕ} (h : j + M = N), partialSum k p q d h = partialSum k p q d (Nat.add_zero N) +
      ∑ i ∈ (univ : Finset (Fin N)).filter fun i : Fin N => j ≤ (i : ℕ), residueTerm k p q d i := by
  intro M
  induction M with
  | zero =>
    intro j h
    obtain rfl : j = N := by omega
    rw [sum_eq_zero fun i hi => absurd (mem_filter.1 hi).2 (by omega), add_zero]
  | succ M ih =>
    intro j h
    rw [partialSum_succ hn k p q hl hp hs d hd01 hd h, ih, add_assoc]
    congr 1
    have e : (univ : Finset (Fin N)).filter (fun i : Fin N => j ≤ (i : ℕ)) =
        insert ⟨j, by omega⟩ ((univ : Finset (Fin N)).filter fun i : Fin N => j + 1 ≤ (i : ℕ)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    rw [e, sum_insert (by simp), add_comm]

/-- **The splitting.**  The sum over the lattice values off the walls is the integral through the
origin less the residue terms of the coordinates. -/
theorem sum_distinctValues_eq_integral_sub_residueTerm :
    ∑ r ∈ distinctValues (k + N) N ((k + N) * ∏ m, p m),
        seifertSurgerySummand k p q (fun i => ((r i : ℕ) : ℂ) + (d : ℂ) / 2) =
      rotatedContourIntegral (dualLine (seifertH p q)) (seifertSurgerySummand (N := N) k p q) -
        ∑ j : Fin N, residueTerm k p q d j := by
  have hall := partialSum_eq_sum_add hn k p q hl hp hs d hd01 hd (Nat.zero_add N)
  rw [show (univ : Finset (Fin N)).filter (fun i : Fin N => 0 ≤ (i : ℕ)) = univ from
    filter_true_of_mem fun _ _ => Nat.zero_le _] at hall
  have h0 : partialSum k p q d (Nat.zero_add N) =
      rotatedContourIntegral (dualLine (seifertH p q)) (seifertSurgerySummand (N := N) k p q) := by
    rw [partialSum, sign_seifertH hs, ← rotatedContourIntegral_summand_translate hn k p q hl hp hs
      (contourBase ((k + N) * ∏ m, p m) (seifertH p q))]
    rw [show distinctValues (k + N) 0 ((k + N) * ∏ m, p m) = {Fin.elim0} by
      simp [distinctValues, eq_iff_true_of_subsingleton, Finset.ext_iff], sum_singleton]
    rfl
  have hN : partialSum k p q d (Nat.add_zero N) = ∑ r ∈ distinctValues (k + N) N
      ((k + N) * ∏ m, p m),
        seifertSurgerySummand k p q (fun i => ((r i : ℕ) : ℂ) + (d : ℂ) / 2) := by
    refine sum_congr rfl fun r _ => ?_
    rw [rotatedContourIntegral, pow_zero, one_mul, integral_unique]
    simp only [measureReal_def, MeasureTheory.volume_pi, Measure.pi_univ, univ_eq_empty,
      prod_empty, ENNReal.toReal_one, one_smul]
    congr 1
    funext i
    rw [mixedPoint, dif_pos i.isLt]
  rw [← h0, hall, hN]
  ring

end ChernSimons.SurgerySplitting

end
