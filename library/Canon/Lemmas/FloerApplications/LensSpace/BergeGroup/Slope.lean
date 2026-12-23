/-
The slope loops of the two surgeries as words in the two letters.
-/
import Canon.Lemmas.FloerApplications.LensSpace.BergeGroup.Relations
import Canon.Lemmas.FloerApplications.LensSpace.Berge.Sides

/-!
# The slope loops

A pushed off knot whose upper half lies over one step of `A` next to the chord and whose lower half
lies over one step of `B` next to its chord is homotopic to an access followed by a walk of `i`
steps along the torus.  For the two surgery coefficients `0` and `1` the tube in torus coordinates
has such pushed off knots, with the last letter `X` and `Y`.

## Main results

* `FarFloer.LensBerge.Datum.isConj_slope`: the word of such a pushed off knot.
* `FarFloer.LensBerge.TubedKnot.exists_slope_loop`: the slope loops of the two surgeries.
-/

open Set Real unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensBerge

open BergeWords (segment letter hit)

/-- The radius of the circle at a height in `[0, 1)` is at most one. -/
theorem radius_le_one {v : ℝ} (hv : v ∈ Ico 0 1) : Datum.radius v ≤ 1 := by
  rw [Datum.radius, radiusW, radiusZ,
    div_le_one (Real.sqrt_pos.2 (by linarith [hv.1, hv.2]))]
  exact Real.sqrt_le_sqrt (by linarith [hv.1])

namespace Datum

variable {L : Type} [TopologicalSpace L] {d : Datum} {f : S3 → L}
  (hf : IsQuotientProjection d.p d.q f)

omit [TopologicalSpace L] in
/-- An angle less than one step to the side `m` of the second end of the chord is free. -/
theorem isFreeAngle_next {m : Bool} {x : ℝ}
    (hx : x ∈ if m then Ioo 0 (2 * π / d.p) else Ioo (-(2 * π / d.p)) 0) :
    d.IsFreeAngle (d.riseB + x) ∧ d.IsFreeAngle x := by
  have e : d.riseB = 2 * π * d.a / d.p := rfl
  cases m
  · rw [if_neg (by simp)] at hx
    have e1 : 2 * π * ((d.a - 1 : ℤ) : ℝ) / d.p = d.riseB - 2 * π / d.p := by
      rw [e]; push_cast; ring
    refine ⟨d.isFreeAngle_of_mem_Ioo (j := d.a - 1) ⟨?_, ?_⟩,
      d.isFreeAngle_of_mem_Ioo (j := -1) (by simpa [neg_div] using hx)⟩
    · rw [e1]; linarith [hx.1]
    · push_cast
      rw [sub_add_cancel, ← e]
      linarith [hx.2]
  · rw [if_pos rfl] at hx
    refine ⟨d.isFreeAngle_of_mem_Ioo (j := d.a) ⟨?_, ?_⟩,
      d.isFreeAngle_of_mem_Ioo (j := 0) (by simpa using hx)⟩
    · rw [← e]; linarith [hx.1]
    · rw [show 2 * π * ((d.a : ℝ) + 1) / d.p = d.riseB + 2 * π / d.p by rw [e]; ring]
      linarith [hx.2]

omit [TopologicalSpace L] in
/-- Where the walk of `i` steps passes the arc of the chord. -/
theorem slope_walk_mem {m : Bool} {η : ℝ}
    (hη : η ∈ if m then Ioo 0 (2 * π / d.p) else Ioo (-(2 * π / d.p)) 0) :
    ∀ j < d.i.toNat, ∃ k : ℤ, η + 2 * π * (d.q * j) / d.p - 2 * π * k ∈
      if (if j = 0 then m else hit d.p (d.q % d.p).toNat d.a.toNat j) then Ioo 0 d.riseB
      else Ioo d.riseB (2 * π) := by
  intro j hj
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  set s := 2 * π / (d.p : ℝ) with hs
  have hs0 : 0 < s := by positivity
  have hps : (d.p : ℝ) * s = 2 * π := by rw [hs]; field_simp
  have hb : d.riseB = d.a * s := by rw [riseB, hs]; ring
  have ha1 : (1 : ℝ) ≤ d.a := by exact_mod_cast d.a_pos
  have hap : (d.a : ℝ) + 1 ≤ d.p := by exact_mod_cast d.a_lt
  have hη' : -s < η ∧ η < s := by
    cases m
    · exact ⟨hη.1, hη.2.trans hs0⟩
    · exact ⟨(neg_lt_zero.2 hs0).trans hη.1, hη.2⟩
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte, Nat.cast_zero, mul_zero, zero_div, add_zero]
    cases m
    · refine ⟨-1, ?_⟩
      rw [if_neg (by simp)] at hη ⊢
      rw [hb, ← hps]
      push_cast
      constructor <;> nlinarith [hη.1, hη.2]
    · refine ⟨0, ?_⟩
      rw [if_pos rfl] at hη ⊢
      rw [hb, Int.cast_zero]
      exact ⟨by linarith [hη.1], by nlinarith [hη.2]⟩
  obtain ⟨r, K, hr, hrj, hK⟩ := d.exists_residue j
  refine ⟨K, ?_⟩
  rw [if_neg hj0, hit, ← hrj]
  have hK' : (d.q : ℝ) * j = r + d.p * K := by exact_mod_cast hK
  rw [show η + 2 * π * (d.q * j) / d.p - 2 * π * K = η + r * s by
    rw [hK', hs]; field_simp; ring, hb]
  have hi : (j : ℤ) < d.i := by have := d.i_pos; omega
  have hcop : ∀ x : ℤ, (d.p : ℤ) ∣ d.q * x → |x| < d.p → x = 0 := fun x h hx =>
    Int.eq_zero_of_abs_lt_dvd (d.isCoprime.dvd_of_dvd_mul_left h) hx
  have hr0 : (1 : ℝ) ≤ r := by
    have : r ≠ 0 := by
      rintro rfl
      have h := hcop j ⟨K, by simpa using hK⟩
        (by rw [Nat.abs_cast]; exact hi.trans d.i_lt)
      omega
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hra : (r : ℤ) ≠ d.a := by
    intro h
    have := hcop (j - d.i) ⟨K + d.e, by linear_combination hK + h + d.a_eq⟩
      (abs_lt.2 ⟨by linarith [d.i_lt, Int.natCast_nonneg j],
        by linarith [hi, d.i_lt, d.i_pos]⟩)
    omega
  by_cases h : r < d.a.toNat
  · have h' : (r : ℝ) + 1 ≤ d.a := by
      have : (r : ℤ) + 1 ≤ d.a := by omega
      exact_mod_cast this
    rw [decide_eq_true h, if_pos rfl]
    constructor <;> nlinarith
  · have h' : (d.a : ℝ) + 1 ≤ r := by
      have : d.a + 1 ≤ (r : ℤ) := by have := d.a_pos; omega
      exact_mod_cast this
    have hr' : (r : ℝ) + 1 ≤ d.p := by exact_mod_cast hr
    rw [decide_eq_false h, if_neg (by simp), ← hps]
    constructor <;> nlinarith

include hf

/-- **The word of a pushed off knot.**  Its upper half lies over one step of `A` next to `0`, its
lower half over one step of `B` on the side `m` of the second end of the chord. -/
theorem isConj_slope {v A B : ℝ → ℝ} (hv : Continuous v) (hA : Continuous A) (hB : Continuous B)
    {a η : ℝ} {m : Bool}
    (hη : η ∈ if m then Ioo 0 (2 * π / d.p) else Ioo (-(2 * π / d.p)) 0)
    (hup : ∀ θ ∈ Icc 0 π, v θ ∈ Ico 0 1 ∧ A θ ∈ Ioo 0 (2 * π / d.p))
    (hlow : ∀ θ ∈ Icc π (2 * π), v θ ∈ Ioc (-1) 0 ∧
      B θ - d.riseB ∈ if m then Ioo 0 (2 * π / d.p) else Ioo (-(2 * π / d.p)) 0)
    (hv₀ : v 0 = 0) (hv₁ : v π = 0) (hv₂ : v (2 * π) = 0)
    (hA₀ : A 0 = a) (hA₁ : A π = a) (hA₂ : A (2 * π) = a + d.riseA)
    (hB₀ : B 0 = η) (hB₁ : B π = d.riseB + η) (hB₂ : B (2 * π) = d.riseB + η)
    {y : d.Exterior f} (c : Path y y)
    (hc : ∀ t : I, (c t : L) = f (point (v (2 * π * t)) (A (2 * π * t)) (B (2 * π * t)))) :
    ∃ ε : Path.Homotopic.Quotient (d.base hf) y,
      IsConj (FundamentalGroup.fromPath ((ε.trans (Path.Homotopic.Quotient.mk c)).trans ε.symm))
        (segment (d.letterIn hf) (d.letterOut hf) (hit d.p (d.q % d.p).toNat d.a.toNat) 1
          (d.i.toNat - 1) * letter (d.letterIn hf) (d.letterOut hf) m) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  have hπ := pi_pos
  have ha : a ∈ Ioo 0 (2 * π / d.p) := hA₀ ▸ (hup 0 ⟨le_rfl, hπ.le⟩).2
  have hfa : d.IsFreeAngle a := d.isFreeAngle_of_mem_Ioo (j := 0) (by simpa using ha)
  obtain ⟨hfB, hfη⟩ := d.isFreeAngle_next hη
  set B' := d.riseB + η
  have hyη : (y : L) = f (sidePoint (linePoint η a)) := by
    have h := hc 0
    rw [c.source] at h
    rw [h, Icc.coe_zero, mul_zero, hv₀, hA₀, hB₀, point_zero_eq_sidePoint]
    rfl
  have hy' : (y : L) = f (sidePoint (linePoint B' (a + d.riseA))) := by
    have h := hc 1
    rw [c.target] at h
    rw [h, Icc.coe_one, mul_one, hv₂, hA₂, hB₂, point_zero_eq_sidePoint]
    rfl
  let ε := d.accessClass hf (d.isAccess_linePoint hf hfa hfη a) hyη
  refine ⟨ε, ?_⟩
  -- the two halves
  let z : d.Exterior f := c ⟨1 / 2, by norm_num, by norm_num⟩
  have hz : (z : L) = f (sidePoint (linePoint B' a)) := by
    rw [show (z : L) = _ from hc ⟨1 / 2, by norm_num, by norm_num⟩]
    rw [show 2 * π * (1 / 2 : ℝ) = π by ring, hv₁, hA₁, hB₁, point_zero_eq_sidePoint]
    rfl
  let pu : Path y z :=
    { toFun := fun t => c ⟨t / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [z] }
  let pl : Path z y :=
    { toFun := fun t => c ⟨(1 + t) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
      continuous_toFun := by fun_prop
      source' := by simp [z]
      target' := by simp }
  have hsplit : pu.trans pl = c := by
    refine Path.ext (funext fun t => ?_)
    rw [Path.trans_apply]
    split_ifs with ht
    · refine congrArg c (Subtype.ext ?_)
      show 2 * (t : ℝ) / 2 = t
      ring
    · refine congrArg c (Subtype.ext ?_)
      show (1 + (2 * (t : ℝ) - 1)) / 2 = t
      ring
  -- the upper half is an access family
  have hθu : ∀ t : I, π * t ∈ Icc 0 π := fun t =>
    ⟨mul_nonneg hπ.le t.2.1, mul_le_of_le_one_right hπ.le t.2.2⟩
  let γu : C(I, ℝ × ℂ) := ⟨fun t =>
    (A (π * t), radius (v (π * t)) * Complex.exp (B (π * t) * Complex.I)), by
      have hrc : Continuous fun t : I => radius (v (π * t)) := by
        simp only [radius, radiusW, radiusZ]
        refine Continuous.div (by fun_prop) (by fun_prop) fun t => (Real.sqrt_pos.2 ?_).ne'
        linarith [(hup _ (hθu t)).1.1]
      fun_prop⟩
  have hup' : ∀ t, (γu t).1 ∈ Ioo (2 * π * (0 : ℤ) / d.p) (2 * π * ((0 : ℤ) + 1) / d.p) ∧
      ‖(γu t).2‖ ≤ 1 := fun t => by
    refine ⟨by simpa [γu] using (hup _ (hθu t)).2, ?_⟩
    simpa [γu, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg (radius_nonneg _)] using
      radius_le_one (hup _ (hθu t)).1
  have hfu : ∀ t, γu t ∉ d.sideKnot f := fun t =>
    d.notMem_of_mem_Ioo hf (hup' t).1 (hup' t).2
  let αu : C(I, ℝ) := ⟨fun t => A (π * t), by fun_prop⟩
  have hau : ∀ t, d.IsAccess f (αu t) (γu t) := fun t =>
    d.isAccess_of hf _ _ (fun s hs => d.notMem_of_mem_Ioo hf (hup' t).1 (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact mul_le_one₀ hs.2 (norm_nonneg _) (hup' t).2)) fun x hx => by
      obtain rfl : x = A (π * t) := by simpa [αu, γu] using hx
      exact hfu t
  have eu0 : γu 0 = linePoint η a := by
    simp [γu, linePoint, hv₀, hA₀, hB₀, radius, radiusW, radiusZ]
  have eu1 : γu 1 = linePoint B' a := by
    simp [γu, linePoint, hv₁, hA₁, hB₁, radius, radiusW, radiusZ]
  have hu0 : (y : L) = f (sidePoint (γu 0)) := by rw [eu0]; exact hyη
  have hu1 : (z : L) = f (sidePoint (γu 1)) := by rw [eu1]; exact hz
  have hpu : Path.Homotopic.Quotient.mk pu = d.sideClass hf γu hfu hu0 hu1 := by
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext ?_))
    show (c ⟨(t : ℝ) / 2, _⟩ : L) = f (sidePoint (γu t))
    rw [hc, show 2 * π * ((t : ℝ) / 2) = π * t by ring,
      point_eq_sidePoint ⟨by linarith [(hup _ (hθu t)).1.1], (hup _ (hθu t)).1.2.le⟩]
    rfl
  have hE1 : ε.trans (Path.Homotopic.Quotient.mk pu) =
      d.accessClass hf (d.isAccess_linePoint hf hfa hfB a) hz := by
    rw [hpu, show ε = d.accessClass hf (hau 0) hu0 from
      d.accessClass_congr hf (by simp [αu, hA₀]) eu0.symm _ _ _ _,
      d.accessClass_trans_of_family hf αu γu hau hfu hu0 hu1]
    exact d.accessClass_congr hf (by simp [αu, hA₁]) eu1 _ _ _ _
  -- the lower half is pushed to the torus
  let γl : C(I, ℝ × ℂ) := ⟨fun t => linePoint B' (a + t * d.riseA), by
    simp only [linePoint]; fun_prop⟩
  have el0 : γl 0 = linePoint B' a := by simp [γl]
  have el1 : γl 1 = linePoint B' (a + d.riseA) := by simp [γl]
  have hfl : ∀ t, γl t ∉ d.sideKnot f := fun t => d.linePoint_notMem hf hfB _
  have hl0 : (z : L) = f (sidePoint (γl 0)) := by rw [el0]; exact hz
  have hl1 : (y : L) = f (sidePoint (γl 1)) := by rw [el1]; exact hy'
  have hθl : ∀ t : I, π + π * t ∈ Icc π (2 * π) := fun t =>
    ⟨by linarith [(hθu t).1], by linarith [(hθu t).2]⟩
  have hG : ∀ x : I × I, f (point ((1 - x.2) * v (π + π * x.1))
      ((1 - x.2) * A (π + π * x.1) + x.2 * (a + x.1 * d.riseA))
      ((1 - x.2) * B (π + π * x.1) + x.2 * B')) ∉ d.knotSet f := fun x => by
    obtain ⟨⟨hv1, hv2⟩, hB'⟩ := hlow _ (hθl x.1)
    have h0 := x.2.2.1
    have h1 := x.2.2.2
    refine d.point_notMem_of_nonpos hf ⟨by nlinarith, by nlinarith⟩ ?_ _
    rw [show (1 - x.2 : ℝ) * B (π + π * x.1) + x.2 * B' =
      d.riseB + ((B (π + π * x.1) - d.riseB) +
        (x.2 : ℝ) * (η - (B (π + π * x.1) - d.riseB))) by simp only [B']; ring]
    refine (d.isFreeAngle_next (m := m) ?_).1
    cases m
    · rw [if_neg (by simp)] at hB' hη ⊢
      exact (convex_Ioo _ _).add_smul_sub_mem hB' hη x.2.2
    · rw [if_pos rfl] at hB' hη ⊢
      exact (convex_Ioo _ _).add_smul_sub_mem hB' hη x.2.2
  let G : C(I × I, d.Exterior f) :=
    ⟨fun x => ⟨_, hG x⟩, (hf.continuous.comp (continuous_point.comp
      (show Continuous fun x : I × I => (((1 - x.2) * v (π + π * x.1) : ℝ),
        (1 - x.2) * A (π + π * x.1) + x.2 * (a + x.1 * d.riseA),
        (1 - x.2) * B (π + π * x.1) + x.2 * B') by fun_prop))).subtype_mk _⟩
  have hpl : Path.Homotopic.Quotient.mk pl = d.sideClass hf γl hfl hl0 hl1 := by
    refine Path.Homotopic.Quotient.eq.2 (Path.Homotopic.of_square_const G (fun t => ?_)
      (fun t => ?_) (fun r => ?_) fun r => ?_) <;> refine Subtype.ext ?_
    · show _ = (c ⟨(1 + (t : ℝ)) / 2, _⟩ : L)
      rw [hc, show 2 * π * ((1 + (t : ℝ)) / 2) = π + π * t by ring]
      simp [G]
    · show _ = f (sidePoint (γl t))
      simp [G, γl, linePoint, point_zero_eq_sidePoint]
    · rw [hz, linePoint, ← point_zero_eq_sidePoint]
      simp only [G, ContinuousMap.coe_mk, Icc.coe_zero, mul_zero, add_zero, zero_mul, hv₁, hA₁,
        hB₁]
      congr 2 <;> ring
    · rw [hy', linePoint, ← point_zero_eq_sidePoint]
      simp only [G, ContinuousMap.coe_mk, Icc.coe_one, mul_one, one_mul, show π + π = 2 * π by ring,
        hv₂, hA₂, hB₂, mul_zero]
      congr 2 <;> ring
  have hE2 : (d.accessClass hf (d.isAccess_linePoint hf hfa hfB a) hz).trans
        (Path.Homotopic.Quotient.mk pl) =
      d.accessClass hf (d.isAccess_linePoint hf hfa hfB (a + d.riseA)) hy' := by
    rw [hpl, d.accessClass_congr hf rfl el0.symm _ (d.isAccess_linePoint hf hfa hfB _) hz hl0]
    refine (d.accessClass_trans_of_family hf (ContinuousMap.const I a) γl
      (fun t => d.isAccess_linePoint hf hfa hfB _) hfl hl0 hl1).trans ?_
    exact d.accessClass_congr hf rfl el1 _ _ _ _
  -- translate the end back by `i` steps
  set n := d.i.toNat
  have hn : (n : ℤ) = d.i := Int.toNat_of_nonneg d.i_pos.le
  have hnR : (n : ℝ) = d.i := by exact_mod_cast hn
  have hfn : d.IsFreeAngle (a - 2 * π * n / d.p) := fun k hk => hfa (k + n) (by
    rw [sub_eq_iff_eq_add.1 hk]; push_cast; ring)
  have hE3 : (d.coreLoop hf d.i).trans
      (d.accessClass hf (d.isAccess_linePoint hf hfn hfη a) hyη) =
      d.accessClass hf (d.isAccess_linePoint hf hfa hfB (a + d.riseA)) hy' := by
    have hacc : d.IsAccess f (a - 2 * π * n / d.p + 2 * π * d.i / d.p)
        (linePoint B' (a + d.riseA)) := by
      rw [show a - 2 * π * n / d.p + 2 * π * d.i / d.p = a by rw [hnR]; ring]
      exact d.isAccess_linePoint hf hfa hfB _
    refine (d.accessClass_deck hf d.i ?_ ?_ (d.isAccess_linePoint hf hfn hfη a) hacc hyη hy').trans
      (d.accessClass_congr hf (by rw [hnR]; ring) rfl _ _ _ _)
    · simp only [linePoint, riseA]
    · simp only [linePoint, deck, B', riseB]
      rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨d.e, ?_⟩
      have hp' : (d.p : ℂ) ≠ 0 := by exact_mod_cast d.p_pos.ne'
      have : (d.a : ℂ) = d.q * d.i + d.p * d.e := by exact_mod_cast d.a_eq
      push_cast
      rw [this]
      field_simp
      ring
  have key : FundamentalGroup.fromPath ((ε.trans (Path.Homotopic.Quotient.mk c)).trans ε.symm) =
      segment (d.letterIn hf) (d.letterOut hf)
        (fun j => if j = 0 then m else hit d.p (d.q % d.p).toNat d.a.toNat j) 0 n := by
    rw [← d.loopClass_walk hf ha hfη _ (d.slope_walk_mem hη) a hyη
      (d.isAccess_linePoint hf hfn hfη a) (d.isAccess_linePoint hf hfa hfη a), hn,
      ← d.fromPath_coreLoop hf d.i, ← loopClass_trans_left_one, hE3, ← hE2, ← hE1,
      ← hsplit, Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc ε]
    rfl
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := d.i_pos; omega⟩
  rw [key, hk, Nat.add_sub_cancel, BergeWords.segment_succ, zero_add, if_pos rfl,
    BergeWords.segment_congr (t := 1) (f := hit d.p (d.q % d.p).toNat d.a.toNat)
      (fun j _ => if_neg (by omega))]
  refine isConj_iff.2 ⟨(letter (d.letterIn hf) (d.letterOut hf) m)⁻¹, ?_⟩
  group

end Datum

namespace TubedKnot

variable {d : Datum} {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L}

/-- **The slope loops.**  With the surgery coefficient `0` for `m = true` and `1` for `m = false`
a loop along the slope is, moved to the base point, the word of the surgery slope with the last
letter `m`. -/
theorem exists_slope_loop (S : TubedKnot d oL) (m : Bool) :
    ∃ (t u : ℝ) (y : d.Exterior S.proj.toFun) (c : Path y y)
      (ε : Path.Homotopic.Quotient (d.base S.proj.isQuotientProjection) y),
      (∀ s : I, (c s : L) = S.tube 0 (2 * π * s, Complex.exp ((u : ℂ) +
        ((((bif m then 0 else 1 : ℤ) : ℝ) * (2 * π * s) - t : ℝ) : ℂ) * Complex.I))) ∧
      IsConj (FundamentalGroup.fromPath ((ε.trans (Path.Homotopic.Quotient.mk c)).trans ε.symm))
        (segment (d.letterIn S.proj.isQuotientProjection) (d.letterOut S.proj.isQuotientProjection)
          (hit d.p (d.q % d.p).toNat d.a.toNat) 1 (d.i.toNat - 1) *
        letter (d.letterIn S.proj.isQuotientProjection)
          (d.letterOut S.proj.isQuotientProjection) m) := by
  have hp : (1 : ℝ) ≤ d.p := by exact_mod_cast d.p_pos
  have hπ := pi_pos
  set t : ℝ := bif m then -(π / 2) else 0
  set u : ℝ := -Real.log d.p
  set n : ℤ := bif m then 0 else 1
  -- the offset in the disc coordinate
  set δ : ℝ := S.radius / √(1 + (1 / (d.p : ℝ)) ^ 2) * (1 / d.p) with hδ
  have hr := S.radius_pos
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < π / d.p ∧ δ ≤ 1 / 4 := by
    have hsq : 1 ≤ √(1 + (1 / (d.p : ℝ)) ^ 2) :=
      Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))
    have h1 : δ ≤ 1 / 4 * (1 / d.p) :=
      mul_le_mul_of_nonneg_right ((div_le_self hr.le hsq).trans S.radius_le) (by positivity)
    refine ⟨h1.trans_lt ?_, h1.trans ?_⟩
    · rw [mul_one_div]
      exact (div_lt_div_iff_of_pos_right (by linarith)).2 (by linarith [pi_gt_three])
    · calc (1 / 4 : ℝ) * (1 / d.p) ≤ 1 / 4 * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 hp) (by norm_num)
        _ = 1 / 4 := mul_one _
  have hshrink : ∀ φ : ℝ, shrink S.radius (Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)) =
      (δ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := fun φ => by
    have hexp : Complex.exp (u : ℂ) = ((1 / d.p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by linarith), one_div]
    rw [shrink, Complex.exp_add, hexp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul]
  let k : ℕ := bif m then 1 else 3
  let sg : ℝ := bif m then 1 else -1
  let v : ℝ → ℝ := fun θ => sin θ * (1 / 2 + (bif m then 0 else δ * cos θ))
  let A : ℝ → ℝ := fun θ => d.riseA * turn (θ - π) + δ / 2 * (1 + sin θ ^ k)
  let B : ℝ → ℝ := fun θ => d.riseB * turn θ + sg * (δ / 2 * (1 - sin θ ^ k))
  have hcoord : ∀ θ : ℝ,
      d.chart (θ, shrink S.radius (Complex.exp ((u : ℂ) + (((n : ℝ) * θ - t : ℝ) : ℂ) *
        Complex.I))) = point (v θ) (A θ) (B θ) := fun θ => by
    have hs := sin_sq_add_cos_sq θ
    rw [hshrink, Datum.chart]
    cases m
    · have e : ((n : ℝ) * θ - t) = θ := by simp [n, t]
      rw [e]
      simp only [Datum.height, Datum.angleA, Datum.angleB, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        normalA, normalB, v, A, B, k, sg, cond_false]
      congr 1
      · linear_combination (δ * (sin θ - 1) / 2) * (-1) * hs
      · linear_combination (δ * (-1) * (sin θ + 1) / 2) * hs
    · have e : ((n : ℝ) * θ - t) = π / 2 := by simp [n, t]
      rw [e]
      simp only [Datum.height, Datum.angleA, Datum.angleB, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        cos_pi_div_two, sin_pi_div_two, normalA, normalB, v, A, B, k, sg, cond_true]
      ring_nf
  let loopPt : I → d.Exterior S.proj.toFun := fun s =>
    ⟨S.tube 0 (2 * π * s, Complex.exp ((u : ℂ) +
      (((n : ℝ) * (2 * π * s) - t : ℝ) : ℂ) * Complex.I)),
      by rw [S.knotSet_eq]; exact S.tube.apply_mem_compl_range 0 _ (Complex.exp_ne_zero _)⟩
  have hcont : Continuous loopPt :=
    ((S.tube.continuous 0).comp (by fun_prop)).subtype_mk _
  let c : Path (loopPt 0) (loopPt 0) :=
    { toFun := loopPt
      continuous_toFun := hcont
      source' := rfl
      target' := Subtype.ext (by
        show S.tube 0 (2 * π * (1 : ℝ), _) = S.tube 0 (2 * π * (0 : ℝ), _)
        rw [mul_one, mul_zero, show (2 * π : ℝ) = 0 + 2 * π by ring, S.tube.periodic' 0 0]
        congr 2
        rw [zero_add, Complex.exp_eq_exp_iff_exists_int]
        exact ⟨n, by push_cast; ring⟩) }
  have hsin : ∀ θ, θ ∈ Icc (0 : ℝ) π → sin θ ^ k ∈ Icc (0 : ℝ) 1 := fun θ h =>
    ⟨pow_nonneg (sin_nonneg_of_nonneg_of_le_pi h.1 h.2) k,
      pow_le_one₀ (sin_nonneg_of_nonneg_of_le_pi h.1 h.2) (sin_le_one θ)⟩
  have hsin' : ∀ θ, θ ∈ Icc π (2 * π) → sin θ ^ k ∈ Icc (-1 : ℝ) 0 := fun θ h => by
    have h' := hsin (θ - π) ⟨by linarith [h.1], by linarith [h.2]⟩
    have hk : sin θ ^ k = -(sin (θ - π) ^ k) := by
      rw [sin_sub_pi]
      cases m <;> simp [k, Odd.neg_pow, show Odd 3 by decide]
    rw [hk]
    exact ⟨by linarith [h'.2], by linarith [h'.1]⟩
  have hfac : ∀ θ, |(bif m then (0 : ℝ) else δ * cos θ)| ≤ 1 / 4 := fun θ => by
    cases m
    · rw [cond_false, abs_mul, abs_of_pos hδ0]
      exact (mul_le_of_le_one_right hδ0.le (abs_cos_le_one θ)).trans hδ1.2
    · simp
  have h2 : 2 * π / (d.p : ℝ) = π / d.p + π / d.p := by ring
  refine ⟨t, u, loopPt 0, c, ?_⟩
  obtain ⟨ε, hε⟩ := d.isConj_slope S.proj.isQuotientProjection (v := v) (A := A) (B := B)
    (a := δ / 2) (η := sg * (δ / 2)) (m := m)
    (by
      cases m <;> simp only [v, cond_true, cond_false] <;> fun_prop)
    (by have := contDiff_turn.continuous; fun_prop)
    (by have := contDiff_turn.continuous; fun_prop)
    (by cases m <;> simp [sg] <;> constructor <;> linarith)
    (fun θ h => by
      have hs := hsin θ h
      have hsθ := sin_nonneg_of_nonneg_of_le_pi h.1 h.2
      have hf' := abs_le.1 (hfac θ)
      simp only [v, A, turn_eq_zero (show -π ≤ θ - π by linarith [h.1]) (by linarith [h.2]),
        mul_zero, zero_add]
      exact ⟨⟨mul_nonneg hsθ (by linarith), by nlinarith [sin_le_one θ]⟩,
        by nlinarith [hs.1], by nlinarith [hs.2]⟩)
    (fun θ h => by
      have hs := hsin' θ h
      have hsθ : sin θ ≤ 0 := by
        have := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ - π by linarith [h.1])
          (by linarith [h.2])
        rw [sin_sub_pi] at this
        linarith
      have hf' := abs_le.1 (hfac θ)
      simp only [v, B, turn_eq_one h.1 h.2, mul_one, add_sub_cancel_left]
      refine ⟨⟨by nlinarith [neg_one_le_sin θ],
        mul_nonpos_of_nonpos_of_nonneg hsθ (by linarith)⟩, ?_⟩
      cases m <;> simp only [sg, cond_true, cond_false, ↓reduceIte, Bool.false_eq_true] <;>
        constructor <;> nlinarith [hs.1, hs.2])
    (by simp [v]) (by simp [v]) (by simp [v])
    (by cases m <;> simp [A, k, turn_eq_zero (show -π ≤ -π from le_rfl) (by linarith)])
    (by cases m <;> simp [A, k, turn_zero])
    (by
      have : turn (2 * π - π) = 1 := by
        rw [show 2 * π - π = π by ring]; exact turn_eq_one le_rfl (by linarith)
      cases m <;> simp [A, k, this] <;> ring)
    (by cases m <;> simp [B, k, turn_zero])
    (by
      have : turn π = 1 := turn_eq_one le_rfl (by linarith)
      cases m <;> simp [B, k, this])
    (by
      have : turn (2 * π) = 1 := turn_eq_one (by linarith) le_rfl
      cases m <;> simp [B, k, this])
    c (fun s => by
      show S.tube 0 (2 * π * s, _) = _
      rw [S.tube_apply, hcoord])
  exact ⟨ε, fun s => rfl, hε⟩

end TubedKnot

end FarFloer.LensBerge
