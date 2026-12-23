/-
Accesses across several meridian discs of one side as words in two letters.
-/
import Canon.Lemmas.FloerApplications.LensSpace.BergeGroup.SideGeneration
import Canon.Lemmas.FloerApplications.LensSpace.BergeWords.Basic

/-!
# Crossing the meridian discs along the torus

At an angle `B` outside `2π/p · ℤ` the whole line `ζ = e^{iB}` of the torus is off the knot.  Two
accesses to a point of it whose angles are on the two sides of one meridian disc differ by the loop
round the chord when the line passes the disc over the arc of the chord, and are the same
otherwise.  So the accesses whose angles are `n` steps apart differ by a word in the letters
`X = μ⁻¹ κ` and `Y = κ`, for the core loop `κ` and the loop `μ` round the chord.

## Main definitions

* `FarFloer.LensBerge.Datum.IsFreeAngle`: an angle off the lattice.
* `FarFloer.LensBerge.Datum.letterIn`, `FarFloer.LensBerge.Datum.letterOut`: the letters `X`, `Y`.

## Main results

* `FarFloer.LensBerge.Datum.loopClass_walk`: accesses `n` steps apart differ by a word of `n`
  letters.
-/

open Set Real unitInterval

noncomputable section

namespace FarFloer.LensBerge

open BergeWords (segment letter)

/-- The point of one side over `A` on the line of the torus at the angle `B`. -/
def linePoint (B A : ℝ) : ℝ × ℂ := (A, Complex.exp (B * Complex.I))

namespace Datum

variable {L : Type} [TopologicalSpace L] {d : Datum} {f : S3 → L}
  (hf : IsQuotientProjection d.p d.q f)

variable (d) in
/-- An angle outside `2π/p · ℤ`. -/
def IsFreeAngle (B : ℝ) : Prop := ∀ k : ℤ, B ≠ 2 * π * k / d.p

omit [TopologicalSpace L] in
/-- An angle strictly between `0` and one step of the lattice is free. -/
theorem isFreeAngle_of_mem_Ioo {B : ℝ} {j : ℤ}
    (h : B ∈ Ioo (2 * π * j / d.p) (2 * π * (j + 1) / d.p)) : d.IsFreeAngle B := by
  intro k e
  rw [e] at h
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  have a : (j : ℝ) < k := by
    have := (div_lt_div_iff_of_pos_right hp).1 h.1
    nlinarith [pi_pos]
  have b : (k : ℝ) < j + 1 := by
    have := (div_lt_div_iff_of_pos_right hp).1 h.2
    nlinarith [pi_pos]
  norm_cast at a b
  omega

include hf

/-- A free line of the torus is off the knot. -/
theorem linePoint_notMem {B : ℝ} (hB : d.IsFreeAngle B) (A : ℝ) :
    linePoint B A ∉ d.sideKnot f := by
  intro h
  obtain ⟨M, -, θ, hθ, e⟩ := d.eq_lattice_of_mem_knotSet hf h
    (Complex.norm_exp_ofReal_mul_I B).le
  simp only [linePoint] at e
  have hr : radius (sin θ / 2) = 1 := by
    have h := (congrArg norm e).symm
    rwa [norm_mul, norm_mul, norm_deck, one_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
      Real.norm_of_nonneg (radius_nonneg _)] at h
  rw [hr, Complex.ofReal_one, one_mul, deck, ← Complex.exp_add] at e
  rw [radius, radiusW, radiusZ,
    div_eq_one_iff_eq (Real.sqrt_pos.2 (by linarith [neg_one_le_sin θ])).ne',
    Real.sqrt_inj (by linarith [sin_le_one θ]) (by linarith [neg_one_le_sin θ])] at hr
  have hs : sin θ = 0 := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℤ, turn θ = t := by
    rcases hθ.1.eq_or_lt with h0 | h0
    · exact ⟨0, by rw [← h0, turn_zero, Int.cast_zero]⟩
    rcases hθ.2.eq_or_lt with h1 | h1
    · exact ⟨1, by rw [h1, turn_eq_one le_rfl (by linarith [pi_pos]), Int.cast_one]⟩
    · exact absurd hs (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have him := congrArg Complex.im hn
  simp [ht, riseB] at him
  refine hB (d.q * M + d.a * t + d.p * n) ?_
  have hp : (d.p : ℝ) ≠ 0 := by exact_mod_cast d.p_pos.ne'
  rw [him]
  push_cast
  field_simp

/-- Over an angle off the lattice every point of a free line has an access. -/
theorem isAccess_linePoint {a B : ℝ} (ha : d.IsFreeAngle a) (hB : d.IsFreeAngle B) (A : ℝ) :
    d.IsAccess f a (linePoint B A) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  set j : ℤ := ⌊a * d.p / (2 * π)⌋
  have hj : a ∈ Ioo (2 * π * j / d.p) (2 * π * (j + 1) / d.p) := by
    have h1 := Int.floor_le (a * d.p / (2 * π))
    have h2 := Int.lt_floor_add_one (a * d.p / (2 * π))
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)] at h2
    refine ⟨lt_of_le_of_ne ?_ (fun e => ha j e.symm), ?_⟩
    · rw [div_le_iff₀ hp]; linarith
    · rw [lt_div_iff₀ hp]; linarith
  refine d.isAccess_of hf _ _ (fun s hs => d.notMem_of_mem_Ioo hf (j := j) hj ?_)
    fun A' _ => d.linePoint_notMem hf hB A'
  simpa [linePoint, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hs.1] using hs.2

/-- The loop of two accesses does not change when their common end moves along a free line. -/
theorem loopClass_linePoint_congr {a a' B : ℝ} (hB : d.IsFreeAngle B) (ha : d.IsFreeAngle a)
    (ha' : d.IsFreeAngle a') {A A' : ℝ} {y y' : d.Exterior f}
    (hy : (y : L) = f (sidePoint (linePoint B A)))
    (hy' : (y' : L) = f (sidePoint (linePoint B A'))) :
    loopClass (d.accessClass hf (d.isAccess_linePoint hf ha hB A) hy)
        (d.accessClass hf (d.isAccess_linePoint hf ha' hB A) hy) =
      loopClass (d.accessClass hf (d.isAccess_linePoint hf ha hB A') hy')
        (d.accessClass hf (d.isAccess_linePoint hf ha' hB A') hy') := by
  let c : C(I, ℝ × ℂ) := ⟨fun t => linePoint B (A + t * (A' - A)), by
    simp only [linePoint]; fun_prop⟩
  have e0 : c 0 = linePoint B A := by simp [c]
  have e1 : c 1 = linePoint B A' := by simp [c]
  refine Eq.trans ?_ ((d.loopClass_access_family hf c (fun t => d.isAccess_linePoint hf ha hB _)
    (fun t => d.isAccess_linePoint hf ha' hB _) (fun t => d.linePoint_notMem hf hB _)
    (y := y) (y' := y') (by rw [e0]; exact hy) (by rw [e1]; exact hy')).trans ?_)
  · exact congr (congrArg loopClass (d.accessClass_congr hf rfl e0.symm _ _ _ _))
      (d.accessClass_congr hf rfl e0.symm _ _ _ _)
  · exact congr (congrArg loopClass (d.accessClass_congr hf rfl e1 _ _ _ _))
      (d.accessClass_congr hf rfl e1 _ _ _ _)

/-! ### Letters -/

/-- Powers of the first core loop. -/
theorem fromPath_coreLoop (M : ℤ) :
    FundamentalGroup.fromPath (d.coreLoop hf M) =
      FundamentalGroup.fromPath (d.coreLoop hf 1) ^ M := by
  have h0 : FundamentalGroup.fromPath (d.coreLoop hf 0) = 1 :=
    congrArg FundamentalGroup.fromPath (d.sideClass_const hf fun t => by simp [base])
  have hadd : ∀ M N, FundamentalGroup.fromPath (d.coreLoop hf (M + N)) =
      FundamentalGroup.fromPath (d.coreLoop hf N) * FundamentalGroup.fromPath (d.coreLoop hf M) :=
    fun M N => by rw [d.coreLoop_add hf M N]; rfl
  induction M with
  | zero => simpa using h0
  | succ n ih => rw [hadd, ih]; group
  | pred n ih =>
    have h := hadd (-(n : ℤ) - 1) 1
    rw [sub_add_cancel, ih] at h
    rw [eq_inv_mul_of_mul_eq h.symm]
    group

/-- The letter of a crossing over the arc of the chord: `μ⁻¹ κ`. -/
def letterIn : FundamentalGroup (d.Exterior f) (d.base hf) :=
  (d.meridianClass hf)⁻¹ * FundamentalGroup.fromPath (d.coreLoop hf 1)

/-- The letter of a crossing off the arc of the chord: `κ`. -/
def letterOut : FundamentalGroup (d.Exterior f) (d.base hf) :=
  FundamentalGroup.fromPath (d.coreLoop hf 1)

/-- A subgroup containing both letters contains both generators. -/
theorem letters_mem {H : Subgroup (FundamentalGroup (d.Exterior f) (d.base hf))}
    (hX : d.letterIn hf ∈ H) (hY : d.letterOut hf ∈ H) :
    FundamentalGroup.fromPath (d.coreLoop hf 1) ∈ H ∧ d.meridianClass hf ∈ H := by
  refine ⟨hY, ?_⟩
  have h := H.mul_mem hY (H.inv_mem hX)
  rwa [letterIn, letterOut, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] at h

/-- Across the disc over `0` two accesses to a point over the arc differ by the loop round the
chord. -/
theorem loopClass_crossing_in {a a' B : ℝ} (ha : a ∈ Ioo 0 (2 * π / d.p))
    (ha' : a' ∈ Ioo (-(2 * π / d.p)) 0) {k : ℤ} (hk : B - 2 * π * k ∈ Ioo 0 d.riseB)
    {y : d.Exterior f} (hy : (y : L) = f (sidePoint (linePoint B 0)))
    (h : d.IsAccess f a (linePoint B 0)) (h' : d.IsAccess f a' (linePoint B 0)) :
    loopClass (d.accessClass hf h hy) (d.accessClass hf h' hy) = d.meridianClass hf := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  have hπ : π / d.p ∈ Ioo 0 (2 * π / d.p) :=
    ⟨by positivity, (div_lt_div_iff_of_pos_right hp).2 (by linarith [pi_pos])⟩
  have hπ' : -(π / d.p) ∈ Ioo (-(2 * π / d.p)) 0 :=
    ⟨neg_lt_neg hπ.2, neg_lt_zero.2 hπ.1⟩
  set β := B - 2 * π * k
  have hexp : Complex.exp (B * Complex.I) = Complex.exp (β * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by simp only [β]; push_cast; ring⟩
  let c : C(I, ℝ × ℂ) := ⟨fun t : I =>
    (0, Complex.exp ((β + t * (d.riseB / 2 - β) : ℝ) * Complex.I)), by fun_prop⟩
  have hc : ∀ t, c t ∉ d.sideKnot f := fun t => d.arc_notMem hf
    ((convex_Ioo (0 : ℝ) d.riseB).add_smul_sub_mem hk d.middle_mem t.2)
  have hslice : ∀ {x : ℝ}, x ≠ 0 → |x| < 2 * π / d.p → ∀ t, d.IsAccess f x (c t) :=
    fun hx hx' t => d.isAccess_slice hf hx hx' (Complex.norm_exp_ofReal_mul_I _).le (hc t)
  have hne : ∀ {x : ℝ}, x ∈ Ioo 0 (2 * π / d.p) ∪ Ioo (-(2 * π / d.p)) 0 →
      x ≠ 0 ∧ |x| < 2 * π / d.p := by
    rintro x (hx | hx)
    · exact ⟨hx.1.ne', by rw [abs_of_pos hx.1]; exact hx.2⟩
    · exact ⟨hx.2.ne, by rw [abs_of_neg hx.2]; linarith [hx.1]⟩
  have hc0 : c 0 = linePoint B 0 := by simp [c, linePoint, hexp]
  let y' : d.Exterior f := ⟨f (sidePoint (0, Complex.exp ((d.riseB / 2 : ℝ) * Complex.I))),
    d.arc_notMem hf d.middle_mem⟩
  have hy' : (y' : L) = f (sidePoint (c 1)) := by simp [c, y']
  have hy0 : (y : L) = f (sidePoint (c 0)) := by rw [hc0]; exact hy
  have e := d.loopClass_access_family hf c (hslice (hne (Or.inl ha)).1 (hne (Or.inl ha)).2)
    (hslice (hne (Or.inr ha')).1 (hne (Or.inr ha')).2) hc hy0 hy'
  have seg : ∀ {x x₀ : ℝ} {s : Set ℝ}, s.OrdConnected →
      (∀ z ∈ s, z ≠ 0 ∧ |z| < 2 * π / d.p) → x ∈ s → x₀ ∈ s → ∀ (hx : d.IsAccess f x (c 1))
        (hx₀ : d.IsAccess f x₀ (c 1)),
      d.accessClass hf hx hy' = d.accessClass hf hx₀ hy' := fun hs hz hx hx₀ _ _ =>
    d.accessClass_eq_of_segment hf
      (fun z hz' => hslice (hz z (hs.uIcc_subset hx hx₀ hz')).1
        (hz z (hs.uIcc_subset hx hx₀ hz')).2 1) (hc 1) hy'
  rw [seg ordConnected_Ioo (fun z hz => hne (Or.inl hz)) ha hπ _
      (hslice (hne (Or.inl hπ)).1 (hne (Or.inl hπ)).2 1),
    seg ordConnected_Ioo (fun z hz => hne (Or.inr hz)) ha' hπ' _
      (hslice (hne (Or.inr hπ')).1 (hne (Or.inr hπ')).2 1)] at e
  refine Eq.trans ?_ (e.trans ?_)
  · exact congr (congrArg loopClass (d.accessClass_congr hf rfl hc0.symm _ _ _ _))
      (d.accessClass_congr hf rfl hc0.symm _ _ _ _)
  · rw [meridianClass]
    exact congr (congrArg loopClass (d.accessClass_congr hf rfl (by simp [c]) _ _ _ _))
      (d.accessClass_congr hf rfl (by simp [c]) _ _ _ _)

/-- Across the disc over `0` two accesses to a point off the arc are the same. -/
theorem loopClass_crossing_out {a a' B : ℝ} (ha : |a| < 2 * π / d.p) (ha' : |a'| < 2 * π / d.p)
    {k : ℤ} (hk : B - 2 * π * k ∈ Ioo d.riseB (2 * π))
    (hB : d.IsFreeAngle B) {y : d.Exterior f} (hy : (y : L) = f (sidePoint (linePoint B 0)))
    (h : d.IsAccess f a (linePoint B 0)) (h' : d.IsAccess f a' (linePoint B 0)) :
    loopClass (d.accessClass hf h hy) (d.accessClass hf h' hy) = 1 := by
  have hray : ∀ s ∈ Icc (0 : ℝ) 1,
      ((0 : ℝ), (s : ℂ) * Complex.exp (B * Complex.I)) ∉ d.sideKnot f := by
    intro s hs hK
    rcases hs.1.eq_or_lt with h0 | h0
    · exact d.zero_notMem hf (by simpa [← h0] using hK)
    obtain ⟨θ, hθ, e⟩ := d.mem_chord hf hK
      (by simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos h0] using hs.2)
    have hn := congrArg norm e
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h0, abs_of_nonneg (radius_nonneg (sin θ / 2)), mul_one] at hn
    rw [← hn] at e
    obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0.ne') e)
    have him := congrArg Complex.im hn'
    simp at him
    have ht : turn θ ∈ Icc (0 : ℝ) 1 := by
      rw [turn_eq_smoothTransition (by linarith [hθ.1, pi_pos]) (by linarith [hθ.2, pi_pos])]
      exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have hb := d.riseB_mem
    have h1 : d.riseB * turn θ ≤ d.riseB := mul_le_of_le_one_right hb.1.le ht.2
    have h2 : 0 ≤ d.riseB * turn θ := mul_nonneg hb.1.le ht.1
    have hlo : (0 : ℝ) < (n : ℝ) - k := by nlinarith [pi_pos, hk.1]
    have hhi : (n : ℝ) - k < 1 := by nlinarith [pi_pos, hk.2]
    have c1 : k < n := by exact_mod_cast (sub_pos.1 hlo)
    have c2 : n < k + 1 := by exact_mod_cast (sub_lt_iff_lt_add'.1 hhi)
    omega
  have hacc : ∀ x ∈ uIcc a a', d.IsAccess f x (linePoint B 0) := fun x hx => by
    have hx' : |x| < 2 * π / d.p := abs_lt.2
      ((ordConnected_Ioo (a := -(2 * π / (d.p : ℝ))) (b := 2 * π / d.p)).uIcc_subset
        (abs_lt.1 ha) (abs_lt.1 ha') hx)
    refine d.isAccess_of hf _ _ (fun s hs => d.strip_notMem hf hx' ?_ fun _ => hray s hs)
      fun A _ => d.linePoint_notMem hf hB A
    simpa [linePoint, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hs.1] using hs.2
  rw [d.accessClass_eq_of_segment hf hacc (d.linePoint_notMem hf hB 0) hy, loopClass_self]

/-! ### Walks -/

/-- **Accesses `n` steps apart.**  With the core loops of the steps the difference is the word
whose `j`-th letter is `X` or `Y` as the `j`-th translate of the line passes over the arc of the
chord or not. -/
theorem loopClass_walk {a B : ℝ} (ha : a ∈ Ioo 0 (2 * π / d.p)) (hB : d.IsFreeAngle B)
    (e : ℕ → Bool) {n : ℕ}
    (he : ∀ j < n, ∃ k : ℤ, B + 2 * π * (d.q * j) / d.p - 2 * π * k ∈
      if e j then Ioo 0 d.riseB else Ioo d.riseB (2 * π))
    (A : ℝ) {y : d.Exterior f} (hy : (y : L) = f (sidePoint (linePoint B A)))
    (h : d.IsAccess f (a - 2 * π * n / d.p) (linePoint B A))
    (h' : d.IsAccess f a (linePoint B A)) :
    loopClass (d.accessClass hf h hy) (d.accessClass hf h' hy) *
        FundamentalGroup.fromPath (d.coreLoop hf 1) ^ (n : ℤ) =
      segment (d.letterIn hf) (d.letterOut hf) e 0 n := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  set κ := FundamentalGroup.fromPath (d.coreLoop hf 1) with hκ
  have hfree : ∀ m : ℕ, d.IsFreeAngle (a - 2 * π * m / d.p) := by
    intro m k hk
    refine d.isFreeAngle_of_mem_Ioo (j := 0) (by simpa using ha) (k + m) ?_
    rw [sub_eq_iff_eq_add.1 hk]
    push_cast
    ring
  induction n generalizing y A with
  | zero =>
    rw [d.accessClass_congr hf (by simp) rfl h h' hy hy, loopClass_self]
    simp
  | succ m ih =>
    have hm := d.isAccess_linePoint hf (hfree m) hB A
    rw [BergeWords.segment_succ_right, Nat.zero_add,
      ← ih (fun j hj => he j (Nat.lt_succ_of_lt hj)) A hy hm h',
      ← loopClass_mul _ (d.accessClass hf hm hy) _]
    -- one step, moved over the disc over `0`
    set A₀ : ℝ := -(2 * π * m / d.p)
    set Bm : ℝ := B + 2 * π * (d.q * m) / d.p
    have hBm : d.IsFreeAngle Bm := fun k hk => hB (k - d.q * m) (by
      rw [eq_sub_of_add_eq hk]; push_cast; ring)
    let y₀ : d.Exterior f :=
      ⟨f (sidePoint (linePoint B A₀)), d.linePoint_notMem hf hB A₀⟩
    have hy₀ : (y₀ : L) = f (sidePoint (linePoint Bm 0)) := by
      refine (hf.side_eq_iff d.p_pos).2 ⟨(m : ℤ), ?_, ?_⟩
      · simp only [linePoint, A₀]; push_cast; ring
      · simp only [linePoint, deck, Bm, ← Complex.exp_add]
        congr 1
        push_cast
        ring
    have hsum : ∀ x : ℝ, x - 2 * π * m / d.p + 2 * π * (m : ℤ) / d.p = x := fun x => by
      push_cast; ring
    set a' : ℝ := a - 2 * π / d.p
    have ha' : a' ∈ Ioo (-(2 * π / d.p)) 0 := by
      simp only [a']; constructor <;> linarith [ha.1, ha.2]
    have hga : d.IsFreeAngle a := d.isFreeAngle_of_mem_Ioo (j := 0) (by simpa using ha)
    have hga' : d.IsFreeAngle a' := d.isFreeAngle_of_mem_Ioo (j := -1)
      (by simpa [neg_div] using ha')
    have hs : a - 2 * π * ((m + 1 : ℕ) : ℝ) / d.p = a' - 2 * π * m / d.p := by
      simp only [a']; push_cast; ring
    have step : loopClass (d.accessClass hf h hy) (d.accessClass hf hm hy) =
        κ ^ (m : ℤ) * (loopClass (d.accessClass hf (d.isAccess_linePoint hf hga hBm 0) hy₀)
          (d.accessClass hf (d.isAccess_linePoint hf hga' hBm 0) hy₀))⁻¹ * (κ ^ (m : ℤ))⁻¹ := by
      rw [d.loopClass_linePoint_congr hf hB (hfree (m + 1)) (hfree m) hy
        (A' := A₀) (y' := y₀) rfl, inv_loopClass]
      have hdeck : ∀ {x x' : ℝ} (hx : x = x' - 2 * π * m / d.p) (h₁ : d.IsAccess f x
          (linePoint B A₀)) (h₂ : d.IsAccess f x' (linePoint Bm 0)),
          (d.coreLoop hf m).trans (d.accessClass hf h₁ rfl) = d.accessClass hf h₂ hy₀ := by
        intro x x' hx h₁ h₂
        have h₂' : d.IsAccess f (x + 2 * π * (m : ℤ) / d.p) (linePoint Bm 0) := by
          rw [hx, hsum]; exact h₂
        refine (d.accessClass_deck hf (y := y₀) (m : ℤ) ?_ ?_ h₁ h₂' rfl hy₀).trans
          (d.accessClass_congr hf (by rw [hx, hsum]) rfl _ _ _ _)
        · simp only [linePoint, A₀]; push_cast; ring
        · simp only [linePoint, deck, Bm, ← Complex.exp_add]
          congr 1
          push_cast
          ring
      rw [← hdeck hs (d.isAccess_linePoint hf (hfree (m + 1)) hB A₀)
          (d.isAccess_linePoint hf hga' hBm 0),
        ← hdeck rfl (d.isAccess_linePoint hf (hfree m) hB A₀)
          (d.isAccess_linePoint hf hga hBm 0),
        loopClass_trans_left, d.fromPath_coreLoop hf, ← hκ]
      group
    rw [step]
    obtain ⟨k, hk⟩ := he m (Nat.lt_succ_self m)
    have habs : |a| < 2 * π / d.p ∧ |a'| < 2 * π / d.p :=
      ⟨by rw [abs_of_pos ha.1]; exact ha.2, by rw [abs_of_neg ha'.2]; linarith [ha'.1]⟩
    cases hem : e m with
    | true =>
      rw [hem, if_pos rfl] at hk
      rw [d.loopClass_crossing_in hf ha ha' hk hy₀]
      simp only [letter, cond_true, letterIn, ← hκ]
      push_cast
      group
    | false =>
      rw [hem, if_neg (by simp)] at hk
      rw [d.loopClass_crossing_out hf habs.1 habs.2 hk hBm hy₀]
      simp only [letter, cond_false, letterOut, ← hκ]
      push_cast
      group

end Datum

end FarFloer.LensBerge
