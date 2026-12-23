/-
The parallels of the rings round consecutive holes and the meridians of the standard surface.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.GapCurve
import Canon.Bridge.Proofs.Skein.GenusTwo.TwistRing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideArcs

/-!
# Crossings of the rings with the meridians

A parallel of the ring round consecutive holes crosses the curve across a hole once if it goes
round the hole and misses it otherwise.  It crosses the curve between two neighbouring holes once
if just one of them is inside.

## Main results

* `Canon.StandardSurface.crossing_parallel_arcCurve`,
  `Canon.StandardSurface.disjoint_parallel_arcCurve`
* `Canon.StandardSurface.crossing_parallel_gapCurve`,
  `Canon.StandardSurface.disjoint_parallel_gapCurve`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g i j k : ℕ}

/-- A coordinate that is constant on one curve and moves along another proves them transverse. -/
private theorem linearIndependent_velocity (γ δ : SimpleClosedCurve (𝓡 2) (Surface g)) {l : Fin 3}
    {c d : ℝ} (hδ : ∀ p ∈ δ.range, incl p l = c) {u t : ℝ} (e : γ u = δ t)
    (hγ : HasDerivAt (fun r => incl (γ r) l) d u) (hd : d ≠ 0) :
    LinearIndependent ℝ ![γ.velocity u, δ.velocity t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have hdγ : HasDerivAt (fun r => incl (γ r)) (deriv (fun r => incl (γ r)) u) u :=
    ((contMDiff_incl.comp γ.contMDiff_toFun).contDiff.differentiable (by simp) u).hasDerivAt
  have hdδ : HasDerivAt (fun r => incl (δ r)) (deriv (fun r => incl (δ r)) t) t :=
    ((contMDiff_incl.comp δ.contMDiff_toFun).contDiff.differentiable (by simp) t).hasDerivAt
  have hδ0 : deriv (fun r => incl (δ r)) t l = 0 :=
    ((EuclideanSpace.proj l : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      hdδ).unique ((hasDerivAt_const t c).congr_of_eventuallyEq
        (.of_forall fun r => by simpa using hδ (δ r) ⟨r, rfl⟩))
  have hγ0 : deriv (fun r => incl (γ r)) u l = d :=
    ((EuclideanSpace.proj l : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u hdγ).unique
      (hγ.congr_of_eventuallyEq (.of_forall fun r => by simp))
  have he := congrArg (differential (𝓡 2) (𝓡 3) incl (γ u)) hab
  rw [map_add, map_smul, map_smul, map_zero, differential_incl_velocity (fun _ => rfl) hdγ, e,
    differential_incl_velocity (fun _ => rfl) hdδ] at he
  have ha : a = 0 := by
    have h0 := congrArg (· l) he
    simpa [hδ0, hγ0, hd] using h0
  rw [ha, zero_smul, zero_add] at hab
  exact ⟨ha, (smul_eq_zero.1 hab).resolve_right (δ.immersion t)⟩

variable (h : i < j) (hj : j ≤ g) (s : ℝ)

/-- The derivatives of the horizontal coordinates along a parallel. -/
private theorem hasDerivAt_parallel (t : ℝ) :
    HasDerivAt (fun r => incl ((isAnnularBand_twistRing h hj).parallel s r) 0)
      (-(2 * Real.pi) * incl ((isAnnularBand_twistRing h hj).parallel s t) 1) t ∧
    HasDerivAt (fun r => incl ((isAnnularBand_twistRing h hj).parallel s r) 1)
      (2 * Real.pi * (incl ((isAnnularBand_twistRing h hj).parallel s t) 0 - centreBetween i j))
      t := by
  have hl : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have e : ∀ r, incl ((isAnnularBand_twistRing h hj).parallel s r) =
      incl (twistRing g i j (r, s)) := fun r => rfl
  simp only [e, incl_twistRing h hj, Matrix.cons_val, PiLp.toLp_apply, twistRingPlane]
  exact ⟨((hl.cos.const_mul _).const_sub _).congr_deriv (by ring),
    ((hl.sin.const_mul _).neg).congr_deriv (by ring)⟩

/-- A point of a parallel is fixed by its horizontal coordinates. -/
private theorem eq_of_plane_eq {p q : Surface g}
    (hp : p ∈ ((isAnnularBand_twistRing h hj).parallel s).range)
    (hq : q ∈ ((isAnnularBand_twistRing h hj).parallel s).range) (e : plane p = plane q) :
    p = q := by
  rw [range_parallel_twistRing h hj] at hp hq
  rw [← lift_plane (p := p) (b := true) (by simp [sign, hp.1.le]), e,
    lift_plane (p := q) (b := true) (by simp [sign, hq.1.le])]

/-- The squared radius on a parallel. -/
private theorem sq_coord_parallel {p : Surface g}
    (hp : p ∈ ((isAnnularBand_twistRing h hj).parallel s).range) :
    (incl p 0 - centreBetween i j) ^ 2 + incl p 1 ^ 2 = twistRadius i j s ^ 2 := by
  rw [range_parallel_twistRing h hj] at hp
  exact hp.2

/-- **A parallel crosses the curve across a hole it goes round once.** -/
theorem crossing_parallel_arcCurve (hik : i ≤ k) (hkj : k < j) :
    ((isAnnularBand_twistRing h hj).parallel s).IsTransverse
        (arcCurve g true (hkj.trans_le hj)) ∧
      (((isAnnularBand_twistRing h hj).parallel s).range ∩
        (arcCurve g true (hkj.trans_le hj)).range).ncard = 1 := by
  have hk : k < g := hkj.trans_le hj
  refine ⟨(SimpleClosedCurve.isTransverse_iff_linearIndependent finrank_euclideanSpace_fin).2
    fun u t e => linearIndependent_velocity _ _ (fun p hp => (arcCurve_coord hk hp).1) e
      (hasDerivAt_parallel h hj s u).1 ?_, ?_⟩
  · have := (arcCurve_coord (s := true) hk
      (p := (isAnnularBand_twistRing h hj).parallel s u) ⟨t, e.symm⟩).2
    simp [sign] at this
    exact mul_ne_zero (neg_ne_zero.2 Real.two_pi_pos.ne') this.ne'
  obtain ⟨hr1, hr, -⟩ := twistRadius_mem h s
  set r := twistRadius i j s with hrdef
  have hM := middleRadius_eq i j
  have h1 : (i : ℝ) ≤ k := by exact_mod_cast hik
  have h2 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
  set d := (centreBetween i j - holeAbscissa k) / r with hd
  have hd1 : -1 < d ∧ d < 1 := by
    rw [hd, lt_div_iff₀ (by linarith), div_lt_one (by linarith)]
    simp only [centreBetween, holeAbscissa]
    constructor <;> linarith
  set t₀ := -Real.arccos d / (2 * Real.pi) with ht₀
  have hφ : 2 * Real.pi * t₀ = -Real.arccos d := by rw [ht₀]; field_simp
  set p₀ := (isAnnularBand_twistRing h hj).parallel s t₀
  have hx : incl p₀ 0 = holeAbscissa k := by
    show incl (twistRing g i j (t₀, s)) 0 = _
    simp only [incl_twistRing h hj, Matrix.cons_val, PiLp.toLp_apply, twistRingPlane, hφ,
      Real.cos_neg, ← hrdef]
    rw [Real.cos_arccos hd1.1.le hd1.2.le, hd]
    field_simp
    ring
  have hy : incl p₀ 1 = r * √(1 - d ^ 2) := by
    show incl (twistRing g i j (t₀, s)) 1 = _
    simp only [incl_twistRing h hj, Matrix.cons_val, PiLp.toLp_apply, twistRingPlane, hφ,
      Real.sin_neg, Real.sin_arccos, ← hrdef]
    ring
  have hy0 : 0 < incl p₀ 1 := by
    rw [hy]
    exact mul_pos (by linarith) (Real.sqrt_pos.2 (by nlinarith))
  refine ncard_eq_one.2 ⟨p₀, Subset.antisymm (fun p ⟨hp, hpa⟩ => ?_) ?_⟩
  · obtain ⟨hpx, hpy⟩ := arcCurve_coord hk hpa
    simp [sign] at hpy
    have e1 := sq_coord_parallel h hj s hp
    have e2 := sq_coord_parallel h hj s (p := p₀) ⟨t₀, rfl⟩
    rw [hpx] at e1
    rw [hx] at e2
    exact eq_of_plane_eq h hj s hp ⟨t₀, rfl⟩
      (Prod.ext (hpx.trans hx.symm) (by show incl p 1 = incl p₀ 1; nlinarith))
  · rintro _ rfl
    exact ⟨⟨t₀, rfl⟩, (mem_range_arcCurve_iff hk true).2 ⟨hx, by simpa [sign] using hy0⟩⟩

/-- A parallel misses the curves across the holes outside. -/
theorem disjoint_parallel_arcCurve (hk : k < g) (hout : k < i ∨ j ≤ k) (b : Bool) :
    Disjoint ((isAnnularBand_twistRing h hj).parallel s).range (arcCurve g b hk).range := by
  refine disjoint_left.2 fun p hp hpa => ?_
  obtain ⟨hpx, hpy⟩ := arcCurve_coord hk hpa
  have e1 := sq_coord_parallel h hj s hp
  rw [hpx] at e1
  obtain ⟨hr1, -, hr⟩ := twistRadius_mem h s
  rw [middleRadius_eq] at hr
  have hy : 0 < incl p 1 ^ 2 := by
    cases b <;> simp [sign] at hpy <;> nlinarith
  simp only [centreBetween, holeAbscissa] at e1
  rcases hout with hk' | hk'
  · have : (k : ℝ) + 1 ≤ i := by exact_mod_cast hk'
    nlinarith
  · have : (j : ℝ) ≤ k := by exact_mod_cast hk'
    nlinarith

/-- The curve between neighbouring holes meets a parallel only at its ends. -/
private theorem coord_of_mem_gapSet {p : Surface g}
    (hp : p ∈ ((isAnnularBand_twistRing h hj).parallel s).range) (hpg : p ∈ gapSet g k) :
    incl p 0 = centreBetween i j - twistRadius i j s ∨
      incl p 0 = centreBetween i j + twistRadius i j s := by
  have e1 := sq_coord_parallel h hj s hp
  rw [hpg.1, zero_pow two_ne_zero, add_zero] at e1
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with e | e
  · exact .inr (by linarith)
  · exact .inl (by linarith)

/-- **A parallel crosses the curve between two holes once if just one is inside.** -/
theorem crossing_parallel_gapCurve (hend : i = k + 1 ∨ j = k + 1)
    {γ : SimpleClosedCurve (𝓡 2) (Surface g)} (hγ : γ.range = gapSet g k) :
    ((isAnnularBand_twistRing h hj).parallel s).IsTransverse γ ∧
      (((isAnnularBand_twistRing h hj).parallel s).range ∩ γ.range).ncard = 1 := by
  obtain ⟨hr1, hr, hr'⟩ := twistRadius_mem h s
  rw [middleRadius_eq] at hr hr'
  set r := twistRadius i j s with hrdef
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  refine ⟨(SimpleClosedCurve.isTransverse_iff_linearIndependent finrank_euclideanSpace_fin).2
    fun u t e => linearIndependent_velocity _ _ (fun p hp => (hγ.subset hp).1) e
      (hasDerivAt_parallel h hj s u).2 (mul_ne_zero Real.two_pi_pos.ne' ?_), ?_⟩
  · rcases coord_of_mem_gapSet h hj s ⟨u, rfl⟩ (hγ.subset ⟨t, e.symm⟩) with e' | e' <;>
      rw [e'] <;> linarith
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, incl ((isAnnularBand_twistRing h hj).parallel s t₀) 1 = 0 ∧
      incl ((isAnnularBand_twistRing h hj).parallel s t₀) 0 ∈
        Icc (holeAbscissa k + 1) (holeAbscissa k + 2) := by
    rcases hend with rfl | rfl
    · refine ⟨0, ?_⟩
      show incl (twistRing g _ j (0, s)) 1 = 0 ∧ incl (twistRing g _ j (0, s)) 0 ∈ _
      simp [incl_twistRing h hj, twistRingPlane, ← hrdef, centreBetween, holeAbscissa] at hr hr' ⊢
      constructor <;> linarith
    · refine ⟨1 / 2, ?_⟩
      show incl (twistRing g i _ (1 / 2, s)) 1 = 0 ∧ incl (twistRing g i _ (1 / 2, s)) 0 ∈ _
      simp [incl_twistRing h hj, twistRingPlane, ← hrdef, centreBetween, holeAbscissa,
        show 2 * Real.pi * 2⁻¹ = Real.pi by ring] at hr hr' ⊢
      constructor <;> linarith
  refine ncard_eq_one.2 ⟨(isAnnularBand_twistRing h hj).parallel s t₀,
    Subset.antisymm (fun p ⟨hp, hpg⟩ => ?_) ?_⟩
  · exact eq_of_plane_eq h hj s hp ⟨t₀, rfl⟩ (Prod.ext (by
      show incl p 0 = _
      obtain ⟨hx1, hx2⟩ := (hγ.subset hpg).2
      rcases coord_of_mem_gapSet h hj s hp (hγ.subset hpg) with e | e <;>
        rcases coord_of_mem_gapSet h hj s ⟨t₀, rfl⟩ ht₀ with e' | e' <;>
        show incl p 0 = incl _ 0 <;> linarith [ht₀.2.1, ht₀.2.2])
      ((hγ.subset hpg).1.trans ht₀.1.symm))
  · rintro _ rfl
    exact ⟨⟨t₀, rfl⟩, hγ.superset ht₀⟩

/-- A parallel misses the curve between two holes on one side of it. -/
theorem disjoint_parallel_gapCurve (hi : i ≠ k + 1) (hj' : j ≠ k + 1)
    {γ : SimpleClosedCurve (𝓡 2) (Surface g)} (hγ : γ.range = gapSet g k) :
    Disjoint ((isAnnularBand_twistRing h hj).parallel s).range γ.range := by
  refine disjoint_left.2 fun p hp hpg => ?_
  obtain ⟨hr1, hr, hr'⟩ := twistRadius_mem h s
  rw [middleRadius_eq] at hr hr'
  obtain ⟨hx1, hx2⟩ := (hγ.subset hpg).2
  simp only [holeAbscissa] at hx1 hx2
  rcases coord_of_mem_gapSet h hj s hp (hγ.subset hpg) with e | e <;>
    simp only [centreBetween] at e
  · rcases Nat.lt_or_ge i (k + 1) with h' | h'
    · have : (i : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ h'
      linarith
    · have : (k : ℝ) + 2 ≤ i := by exact_mod_cast (by omega : k + 2 ≤ i)
      linarith
  · rcases Nat.lt_or_ge j (k + 1) with h' | h'
    · have : (j : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ h'
      linarith
    · have : (k : ℝ) + 2 ≤ j := by exact_mod_cast (by omega : k + 2 ≤ j)
      linarith

end Canon.StandardSurface

end
