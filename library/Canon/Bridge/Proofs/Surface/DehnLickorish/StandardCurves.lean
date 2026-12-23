/-
Humphries' pattern of curves on the standard surface.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.StandardNecklace
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange
import Canon.Surface.HumphriesSystem

/-!
# Humphries' curves on the standard surface

On the standard surface of genus `g` the circles over the gaps between the holes and the boundary
circles of the holes form a chain. Over the centre of the second hole the half of the section by
the plane across the axis on one side of the axis is one more circle; it crosses the boundary
circle of that hole once and misses the other circles of the chain.

## Main results

* `Canon.StandardSurface.exists_acrossBand`: the band about the extra circle;
* `Canon.StandardSurface.exists_humphriesCurves`: the curves, crossing in Humphries' pattern.
-/

noncomputable section

open Set Filter Function Complex
open scoped Manifold Topology ContDiff Real

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- The sign with which a factor depends on the distance to the axis. -/
private def radialSign (l : Option (Fin g)) : ℝ := if l = none then -1 else 1

/-- Across the second hole a factor which is less than one half is that of the hole, on its side
of the height two, or that of the outer circle, beyond it. -/
private theorem radialSign_mul_neg (hg : 2 ≤ g) {q : Space} (hx : |q 0 - 6| ≤ 1 / 2)
    (hy : 0 ≤ q 1) {l : Option (Fin g)} (hl : factor g l q < 1 / 2) :
    radialSign l * (q 1 - 2) < 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  cases l with
  | none =>
    simp only [factor] at hl
    simp only [radialSign, if_pos]
    have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
    nlinarith
  | some i =>
    simp only [factor] at hl
    simp only [radialSign, reduceCtorEq, if_false, one_mul]
    rcases lt_trichotomy (i : ℕ) 1 with h | h | h
    · rw [Nat.lt_one_iff.1 h] at hl
      push_cast at hl
      nlinarith
    · rw [h] at hl
      push_cast at hl
      nlinarith
    · have : (2 : ℝ) ≤ (i : ℕ) := by exact_mod_cast h
      nlinarith

variable (g) in
/-- The part of the surface near the plane across the second hole, on one side of the axis. -/
def across : Set (Surface g) := {p | |incl p 0 - 6| < 1 / 2 ∧ 0 < incl p 1}

/-- Across the second hole a point of the surface is off the axis. -/
private theorem pos_of_nonneg (hg : 2 ≤ g) {p : Surface g} (hx : |incl p 0 - 6| ≤ 1 / 2)
    (hy : 0 ≤ incl p 1) : 0 < incl p 1 := by
  refine hy.lt_of_ne fun h => ?_
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have := factor_incl_nonneg p (some ⟨1, hg⟩)
  simp only [factor, ← h] at this
  push_cast at this
  nlinarith

/-- The vector whose direction turns along the extra circle. -/
private def acrossVec (q : Space) : ℂ := ((q 1 - 2 : ℝ) : ℂ) + (q 2 : ℝ) * I

/-- Across the second hole the vector of the direction does not vanish. -/
private theorem acrossVec_ne_zero (hg : 2 ≤ g) {p : Surface g} (hx : |incl p 0 - 6| ≤ 1 / 2)
    (hy : 0 ≤ incl p 1) : acrossVec (incl p) ≠ 0 := by
  intro e
  have h1 := congrArg re e
  have h2 := congrArg im e
  simp [acrossVec] at h1 h2
  obtain ⟨l, hl⟩ := (height_eq_zero_iff p).1 h2
  have := radialSign_mul_neg hg hx hy (l := l) (by rw [hl]; norm_num)
  rw [show incl p 1 - 2 = 0 by linarith, mul_zero] at this
  exact lt_irrefl _ this

/-- Along a ray from the height two the surface has one point. -/
private theorem acrossVec_ne_smul (hg : 2 ≤ g) {p p' : Surface g}
    (hx : |incl p 0 - 6| ≤ 1 / 2) (hy : 0 < incl p 1) (hy' : 0 < incl p' 1)
    (he : incl p' 0 = incl p 0) {c : ℝ} (hc : 1 < c) :
    acrossVec (incl p') ≠ c • acrossVec (incl p) := by
  intro e
  have h1 := congrArg re e
  have h2 := congrArg im e
  simp [acrossVec] at h1 h2
  have hd : ∀ l, factor g l (incl p) < 1 / 2 → factor g l (incl p') < factor g l (incl p) := by
    intro l hl
    have h := mul_neg_of_pos_of_neg (mul_pos (sub_pos.2 hc) (add_pos hy' hy))
      (radialSign_mul_neg hg hx hy.le hl)
    have hdiff : factor g l (incl p') - factor g l (incl p) =
        radialSign l * ((incl p' 1 - incl p 1) * (incl p' 1 + incl p 1)) := by
      cases l <;> simp [factor, radialSign, he] <;> ring
    rw [show incl p' 1 - incl p 1 = (c - 1) * (incl p 1 - 2) by linarith] at hdiff
    nlinarith
  have hP : profile g (incl p') ≤ profile g (incl p) := by
    refine sub_le_sub_left (Finset.sum_le_sum fun l _ => ?_) _
    rcases lt_or_ge (factor g l (incl p)) (1 / 2) with hl | hl
    · exact monotone_bump (by linarith [hd l hl])
    · exact (bump_of_nonpos (by linarith)).trans_le (bump_nonneg _)
  rw [← sq_height p', ← sq_height p, h2] at hP
  have hz : incl p 2 = 0 := by
    by_contra h0
    have hpos : 0 < incl p 2 ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_right (show (1 : ℝ) < c ^ 2 by nlinarith) hpos]
  obtain ⟨l, hl⟩ := (height_eq_zero_iff p).1 hz
  linarith [hd l (by rw [hl]; norm_num), factor_incl_nonneg p' l]

/-- The band about the circle across the second hole: its middle is in the plane. -/
theorem exists_acrossBand (hg : 2 ≤ g) :
    ∃ e : ℝ × ℝ → Surface g, IsAnnularBand (𝓡 2) e ∧ range e = across g ∧
      ∀ s t, SignType.sign (incl (e (s, t)) 0 - 6) = SignType.sign t := by
  set G : Space → ℂ := fun q => rayPoint (q 0 - 6) (acrossVec q)
  set C : Set (Surface g) := {p | |incl p 0 - 6| ≤ 1 / 2 ∧ 0 ≤ incl p 1}
  have hc : ∀ j : Fin 3, Continuous fun p : Surface g => incl p j := fun j =>
    (EuclideanSpace.proj j).continuous.comp isEmbedding_incl.continuous
  have hV : IsOpen (across g) :=
    (isOpen_lt ((hc 0).sub continuous_const).abs continuous_const).inter
      (isOpen_lt continuous_const (hc 1))
  have hC : IsCompact C := IsClosed.isCompact
    ((isClosed_le ((hc 0).sub continuous_const).abs continuous_const).inter
      (isClosed_le continuous_const (hc 1)))
  have hVC : across g ⊆ C := fun p hp => ⟨hp.1.le, hp.2.le⟩
  have hv : ∀ p ∈ C, acrossVec (incl p) ≠ 0 := fun p hp => acrossVec_ne_zero hg hp.1 hp.2
  have hvc : ContDiff ℝ ∞ acrossVec := by
    unfold acrossVec
    exact (ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun q : Space => q 1 - 2)).add
      ((ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun q : Space => q 2)).mul
        contDiff_const)
  have hGat : ∀ p ∈ C, ContDiffAt ℝ ∞ G (incl p) := fun p hp =>
    contDiffAt_rayPoint (by fun_prop) hvc.contDiffAt (hv p hp)
  have hne : (across g).Nonempty := by
    have hreg : InRegion g (6, 2) := fun l => by
      by_contra h
      have := radialSign_mul_neg hg (q := !₂[(6 : ℝ), 2, 0]) (by simp) (by simp) (l := l)
        (by linarith [not_le.1 h])
      simp at this
    refine ⟨lift g true (6, 2), ?_, ?_⟩ <;> rw [incl_lift true hreg] <;> simp
  have hinj : InjOn (fun p => G (incl p)) (across g) := by
    intro p hp p' hp' he
    obtain ⟨hx, c, hc0, hv'⟩ := eq_of_rayPoint_eq (hv p (hVC hp)) (hv p' (hVC hp')) he
    have hx' : incl p' 0 = incl p 0 := by linarith
    rcases lt_trichotomy c 1 with hlt | rfl | hgt
    · refine absurd ?_ (acrossVec_ne_smul hg hp'.1.le hp'.2 hp.2 hx'.symm
        ((one_lt_inv₀ hc0).2 hlt))
      rw [hv', smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
    · have h1 := congrArg re hv'
      have h2 := congrArg im hv'
      simp [acrossVec] at h1 h2
      refine isEmbedding_incl.injective ?_
      ext j
      fin_cases j <;> simp [h1, h2, hx']
    · exact absurd hv' (acrossVec_ne_smul hg hp.1.le hp.2 hp'.2 hx' hgt)
  have hd : ∀ p ∈ across g, Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x => G (incl x)) p) := by
    intro p hp
    refine injective_mfderiv_comp_incl ((hGat p (hVC hp)).differentiableAt (by simp))
      fun w hrw hu => ?_
    set q := incl p
    have hline : HasDerivAt (fun t : ℝ => q + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
    have hc' : ∀ j, HasDerivAt (fun t : ℝ => (q + t • w) j) (w j) 0 := fun j => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w j)).const_add (q j)
    obtain ⟨hw0, hcross⟩ := eq_zero_of_hasDerivAt_rayPoint (t := (0 : ℝ))
      ((hc' 0).sub_const 6)
      ((((hc' 1).sub_const 2).ofReal_comp).add ((hc' 2).ofReal_comp.mul_const I))
      (by simpa [acrossVec] using hv p (hVC hp))
      ((((hGat p (hVC hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
        (by simp [q])).congr_deriv hu)
    simp at hcross
    rw [fderiv_rounded_apply] at hrw
    simp only [hw0, mul_zero, zero_add] at hrw
    have hterm : ∀ l, deriv bump (1 - 2 * factor g l q) *
        (radialSign l * (q 1 * (q 1 - 2))) ≤ 0 ∧ (factor g l q = 0 →
        deriv bump (1 - 2 * factor g l q) * (radialSign l * (q 1 * (q 1 - 2))) < 0) := fun l => by
      rcases lt_or_ge (factor g l q) (1 / 2) with hl | hl
      · have hb := deriv_bump_pos (show 0 < 1 - 2 * factor g l q by linarith)
        have : radialSign l * (q 1 * (q 1 - 2)) < 0 := by
          nlinarith [mul_neg_of_pos_of_neg hp.2 (radialSign_mul_neg hg hp.1.le hp.2.le hl)]
        exact ⟨(mul_neg_of_pos_of_neg hb this).le, fun _ => mul_neg_of_pos_of_neg hb this⟩
      · rw [deriv_bump_of_nonpos (by linarith)]
        exact ⟨by simp, fun e => by linarith⟩
    set S := ∑ l, deriv bump (1 - 2 * factor g l q) * (radialSign l * (q 1 * (q 1 - 2)))
    have hS : S ≤ 0 ∧ (q 2 = 0 → S < 0) := by
      refine ⟨Finset.sum_nonpos fun l _ => (hterm l).1, fun hz => ?_⟩
      obtain ⟨l, hl⟩ := (height_eq_zero_iff p).1 hz
      exact Finset.sum_neg' (fun l _ => (hterm l).1) ⟨l, Finset.mem_univ l, (hterm l).2 hl⟩
    have h1 : w 1 * (4 * S - 2 * q 2 ^ 2) = 0 := by
      have e : 4 * S * w 1 = (q 1 - 2) * (4 * ∑ l, deriv bump (1 - 2 * factor g l q) *
          ((if l = none then -1 else 1) * (q 1 * w 1))) := by
        simp only [S, radialSign, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
      linear_combination e + (q 1 - 2) * hrw + 2 * q 2 * hcross
    have hneg : 4 * S - 2 * q 2 ^ 2 < 0 := by
      rcases eq_or_ne (q 2) 0 with hz | hz
      · rw [hz]; linarith [hS.2 hz]
      · have : 0 < q 2 ^ 2 := by positivity
        linarith [hS.1]
    have hw1 := (mul_eq_zero.1 h1).resolve_right hneg.ne
    have hw2 : w 2 = 0 := by
      by_contra hne'
      simp [hw1] at hcross hrw
      rcases hrw with h | h
      · exact hv p (hVC hp) (by
          have := hcross.resolve_right hne'
          simp [acrossVec, q, h, this])
      · exact hne' h
    ext j
    fin_cases j <;> simpa
  have hnorm : ∀ p ∈ C, ‖G (incl p)‖ = Real.exp (incl p 0 - 6) := fun p hp =>
    norm_rayPoint _ (hv p hp)
  obtain ⟨e, he, hr, hval⟩ := exists_annularBand_of_coordinate (G := fun p => G (incl p))
    (η := 1 / 2) (by norm_num) hV hne hC hVC
    (fun p hp => ((hGat p hp).continuousAt.comp
      isEmbedding_incl.continuous.continuousAt).continuousWithinAt)
    (fun p hp => ((hGat p (hVC hp)).contMDiffAt.comp p (contMDiff_incl p)).contMDiffWithinAt)
    hd hinj
    (fun p hp => by
      rw [hnorm p (hVC hp)]
      exact ⟨Real.exp_lt_exp.2 (abs_lt.1 hp.1).1, Real.exp_lt_exp.2 (abs_lt.1 hp.1).2⟩)
    fun p hp h1 h2 => by
      rw [hnorm p hp] at h1 h2
      exact ⟨abs_lt.2 ⟨Real.exp_lt_exp.1 h1, Real.exp_lt_exp.1 h2⟩, pos_of_nonneg hg hp.1 hp.2⟩
  refine ⟨e, he, hr, fun s t => ?_⟩
  obtain ⟨h1, -, -⟩ := sign_of_rayPoint_eq (hv _ (hVC (hr ▸ mem_range_self (s, t)))) (hval s t)
  rw [h1, sign_squeezeLine (by norm_num)]

/-- The middle of a band whose height is the sign of a function. -/
private theorem range_parallel_zero {e : ℝ × ℝ → Surface g} (he : IsAnnularBand (𝓡 2) e)
    {f : Surface g → ℝ} (hf : ∀ s t, SignType.sign (f (e (s, t))) = SignType.sign t) :
    (he.parallel 0).range = range e ∩ {p | f p = 0} := by
  refine Subset.antisymm (range_subset_iff.2 fun s => ⟨⟨(s, 0), rfl⟩, ?_⟩) ?_
  · exact sign_eq_zero_iff.1 ((hf s 0).trans sign_zero)
  · rintro _ ⟨⟨⟨s, t⟩, rfl⟩, h⟩
    have ht : t = 0 :=
      sign_eq_zero_iff.1 (by rw [← hf s t, show f (e (s, t)) = 0 from h, sign_zero])
    exact ⟨s, by rw [ht]; rfl⟩

/-- A velocity read in space is tangent to the surface, is not zero, and is zero in a coordinate
which is constant on the curve. -/
private theorem velocity_incl (γ : SimpleClosedCurve (𝓡 2) (Surface g)) (s : ℝ) :
    let D : Space := differential (𝓡 2) (𝓡 3) incl (γ s) (γ.velocity s)
    D ≠ 0 ∧ fderiv ℝ (rounded g) (incl (γ s)) D = 0 ∧
      ∀ (j : Fin 3) (a : ℝ), (∀ x ∈ γ.range, incl x j = a) → D j = 0 := by
  intro D
  have hcomp : ContDiff ℝ ∞ (incl ∘ γ.toFun) :=
    contMDiff_iff_contDiff.1 (contMDiff_incl.comp γ.contMDiff_toFun)
  have hD : HasDerivAt (incl ∘ γ.toFun) D s := by
    have h := (hcomp.differentiable (by simp) s).hasFDerivAt.hasDerivAt
    refine h.congr_deriv ?_
    rw [← mfderiv_eq_fderiv, mfderiv_comp s ((contMDiff_incl (γ s)).mdifferentiableAt (by simp))
      (γ.contMDiff_toFun.mdifferentiableAt (by simp))]
    rfl
  refine ⟨fun h => γ.immersion s ?_, ?_, fun j a ha => ?_⟩
  · exact injective_differential_incl (γ s) (h.trans (map_zero _).symm)
  · have h1 := ((contDiff_rounded g).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      (f := incl ∘ γ.toFun) s hD
    rw [show rounded g ∘ incl ∘ γ.toFun = fun _ => 0 from funext fun u => toFun_incl (γ u)] at h1
    exact h1.unique (hasDerivAt_const s 0)
  · have h1 := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      (f := incl ∘ γ.toFun) s hD
    rw [show (EuclideanSpace.proj j : Space →L[ℝ] ℝ) ∘ incl ∘ γ.toFun = fun _ => a from
      funext fun u => ha _ ⟨u, rfl⟩] at h1
    exact h1.unique (hasDerivAt_const s a)

/-- Curves in two planes of coordinates are transverse where the surface is perpendicular to the
third axis. -/
private theorem isTransverse_of_coordinates {γ δ : SimpleClosedCurve (𝓡 2) (Surface g)}
    {j k l : Fin 3} (hjkl : ∀ m, m = j ∨ m = k ∨ m = l) {a b : ℝ}
    (hγ : ∀ x ∈ γ.range, incl x j = a) (hδ : ∀ x ∈ δ.range, incl x k = b)
    (hl : ∀ x ∈ γ.range ∩ δ.range, ∀ w : Space, fderiv ℝ (rounded g) (incl x) w = 0 → w l = 0) :
    γ.IsTransverse δ := by
  intro s t hst
  obtain ⟨u0, ut, uj⟩ := velocity_incl γ s
  obtain ⟨v0, vt, vk⟩ := velocity_incl δ t
  have ul := hl (γ s) ⟨⟨s, rfl⟩, t, hst.symm⟩ _ ut
  have vl := hl (δ t) ⟨⟨s, hst⟩, t, rfl⟩ _ vt
  replace uj := uj j a hγ
  replace vk := vk k b hδ
  rw [← hst] at vl vk v0
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Space := differential (𝓡 2) (𝓡 3) incl (γ s)
  have hind : LinearIndependent ℝ ![γ.velocity s, δ.velocity t] := by
    refine LinearIndependent.pair_iff.2 fun x y h => ?_
    have h' : x • L (γ.velocity s) + y • L (δ.velocity t) = 0 := by
      rw [← map_smul, ← map_smul, ← map_add, h, map_zero]
    have hu : L (γ.velocity s) k ≠ 0 := fun e => u0 <| by
      ext m
      rcases hjkl m with rfl | rfl | rfl <;> assumption
    have hv : L (δ.velocity t) j ≠ 0 := fun e => v0 <| by
      ext m
      rcases hjkl m with rfl | rfl | rfl <;> assumption
    have hk := congrArg (fun z : Space => z k) h'
    have hj := congrArg (fun z : Space => z j) h'
    simp [L] at hk hj
    refine ⟨?_, ?_⟩
    · rw [show L (δ.velocity t) k = 0 from vk, mul_zero, add_zero] at hk
      exact (mul_eq_zero.1 hk).resolve_right hu
    · rw [show L (γ.velocity s) j = 0 from uj, mul_zero, zero_add] at hj
      exact (mul_eq_zero.1 hj).resolve_right hv
  have h := hind.span_eq_top_of_card_eq_finrank (by simp)
  rwa [Matrix.range_cons_cons_empty] at h

/-- At a point of the boundary circle of a hole in the horizontal plane the surface is
perpendicular to the radius. -/
private theorem eq_zero_of_fderiv_hole {q w : Space} {i : Fin g}
    (hi : factor g (some i) q = 0) (hz : q 2 = 0) (h : fderiv ℝ (rounded g) q w = 0) :
    (q 0 - centre g (some i)) * w 0 + q 1 * w 1 = 0 := by
  have hb : ∀ l, l ≠ some i → deriv bump (1 - 2 * factor g l q) = 0 := fun l hl => by
    have h' := half_le_factor (l := l) (q := q) (k := some i) (by rw [hi]; norm_num) (Ne.symm hl)
    exact deriv_bump_of_nonpos (by linarith)
  rw [fderiv_rounded_apply, Finset.sum_eq_single (some i)
    (fun l _ hl => by rw [hb l hl, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), hi, hz] at h
  simpa [(deriv_bump_pos one_pos).ne'] using h

variable (g) in
/-- The circle over a gap. -/
private def meridianCircle (k : ℕ) : Set (Surface g) := gap g k ∩ {p | incl p 1 = 0}

variable (g) in
/-- A boundary circle. -/
private def equatorCircle (l : Option (Fin g)) : Set (Surface g) :=
  {p | incl p 2 = 0 ∧ factor g l (incl p) = 0}

variable (g) in
/-- The circle across the second hole. -/
private def acrossCircle : Set (Surface g) := {p | incl p 0 = 6 ∧ 0 < incl p 1}

/-- A point of the horizontal plane on the boundary circle of a hole is on the surface. -/
private theorem exists_mem_equatorCircle (i : Fin g) {x y : ℝ}
    (h : (x - 3 * ((i : ℕ) + 1)) ^ 2 + y ^ 2 = 1) :
    ∃ p ∈ equatorCircle g (some i), incl p 0 = x ∧ incl p 1 = y := by
  have hf : factor g (some i) !₂[x, y, 0] = 0 := by simp [factor, h]
  have hreg : InRegion g (x, y) := fun l => by
    rcases eq_or_ne l (some i) with rfl | hl
    · exact hf.ge
    · linarith [half_le_factor (l := l) (q := !₂[x, y, 0]) (k := some i) (by rw [hf]; norm_num)
        (Ne.symm hl)]
  refine ⟨lift g true (x, y), ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [incl_lift true hreg]
  · simp [profile_eq_zero hf]
  · simp [factor, h]
  all_goals simp

/-- The circle over a gap meets the boundary circle of a neighbouring hole once, transversally,
and misses the others. -/
private theorem meridian_equator {γ δ : SimpleClosedCurve (𝓡 2) (Surface g)} {k : ℕ}
    (hk : k ≤ g) (i : Fin g) (hγ : γ.range = meridianCircle g k)
    (hδ : δ.range = equatorCircle g (some i)) :
    ((i : ℕ) = k ∨ (i : ℕ) + 1 = k →
      γ.IsTransverse δ ∧ (γ.range ∩ δ.range).ncard = 1) ∧
    (¬((i : ℕ) = k ∨ (i : ℕ) + 1 = k) → Disjoint γ.range δ.range) := by
  have hmem : ∀ p ∈ γ.range ∩ δ.range, incl p 1 = 0 ∧ incl p 2 = 0 ∧
      factor g (some i) (incl p) = 0 ∧
      ((i : ℕ) = k ∧ incl p 0 = 3 * (k : ℝ) + 2 ∨
        (i : ℕ) + 1 = k ∧ incl p 0 = 3 * (k : ℝ) + 1) := by
    rintro p ⟨h1, h2⟩
    rw [hγ] at h1
    rw [hδ] at h2
    refine ⟨h1.2, h2.1, h2.2, ?_⟩
    rcases axisPoint_cases hk h1.1 h1.2 h2.2 with
      ⟨e, -⟩ | ⟨e, -⟩ | ⟨j, e, hj, hx⟩ | ⟨j, e, hj, hx⟩
    · simp at e
    · simp at e
    all_goals obtain rfl := Option.some.inj e
    exacts [.inl ⟨hj, hx⟩, .inr ⟨hj, hx⟩]
  refine ⟨fun hik => ⟨?_, ?_⟩, fun hik => disjoint_left.2 fun p h1 h2 => hik ?_⟩
  · refine isTransverse_of_coordinates (j := 1) (k := 2) (l := 0) (by decide) (a := 0) (b := 0)
      (fun x hx => (hγ ▸ hx : x ∈ meridianCircle g k).2)
      (fun x hx => (hδ ▸ hx : x ∈ equatorCircle g (some i)).1) fun x hx w hw => ?_
    obtain ⟨hy, hz, hf, hcase⟩ := hmem x hx
    have h := eq_zero_of_fderiv_hole hf hz hw
    rw [hy, zero_mul, add_zero] at h
    refine (mul_eq_zero.1 h).resolve_left ?_
    rcases hcase with ⟨e, hx⟩ | ⟨e, hx⟩
    all_goals
      subst e
      intro h'
      simp only [centre, hx] at h'
      push_cast at h'
      linarith
  · obtain ⟨x, hx, hgap⟩ : ∃ x : ℝ, (x - 3 * ((i : ℕ) + 1)) ^ 2 + (0 : ℝ) ^ 2 = 1 ∧
        3 * (k : ℝ) ≤ x ∧ x ≤ 3 * (k : ℝ) + 3 := by
      rcases hik with e | e <;> subst e
      · exact ⟨3 * ((i : ℕ) : ℝ) + 2, by ring, by linarith, by linarith⟩
      · exact ⟨3 * ((i : ℕ) : ℝ) + 4, by ring, by push_cast; linarith, by push_cast; linarith⟩
    obtain ⟨p, hp, hpx, hpy⟩ := exists_mem_equatorCircle i hx
    refine ncard_eq_one.2 ⟨p, Subset.antisymm (fun q hq => ?_) (singleton_subset_iff.2 ⟨?_, ?_⟩)⟩
    · obtain ⟨hy, hz, -, hcase⟩ := hmem q hq
      have hpm : p ∈ γ.range ∩ δ.range := ⟨hγ ▸ ⟨mem_gap hk (by simp [hpy])
        (fun _ => hpx ▸ hgap.1) (fun _ => hpx ▸ hgap.2), hpy⟩, hδ ▸ hp⟩
      obtain ⟨-, -, -, hcase'⟩ := hmem p hpm
      refine eq_of_axis hy hz hpy hp.1 ?_
      rcases hcase with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases hcase' with ⟨e', h'⟩ | ⟨e', h'⟩ <;>
        first | omega | linarith
    · exact hγ ▸ ⟨mem_gap hk (by simp [hpy]) (fun _ => hpx ▸ hgap.1) (fun _ => hpx ▸ hgap.2), hpy⟩
    · exact hδ ▸ hp
  · exact (hmem p ⟨h1, h2⟩).2.2.2.imp And.left And.left

/-- The circle across the second hole meets the boundary circle of that hole once, transversally,
and misses the others. -/
private theorem across_equator (hg : 2 ≤ g) {γ δ : SimpleClosedCurve (𝓡 2) (Surface g)}
    (i : Fin g) (hγ : γ.range = acrossCircle g) (hδ : δ.range = equatorCircle g (some i)) :
    ((i : ℕ) = 1 → γ.IsTransverse δ ∧ (γ.range ∩ δ.range).ncard = 1) ∧
    ((i : ℕ) ≠ 1 → Disjoint γ.range δ.range) := by
  have hmem : ∀ p ∈ γ.range ∩ δ.range, incl p 0 = 6 ∧ incl p 2 = 0 ∧
      factor g (some i) (incl p) = 0 ∧ (i : ℕ) = 1 ∧ incl p 1 = 1 := by
    rintro p ⟨h1, h2⟩
    rw [hγ] at h1
    rw [hδ] at h2
    have hi : (i : ℕ) = 1 := by
      by_contra hne
      have h3 := radialSign_mul_neg hg (q := incl p) (by simp [h1.1]) h1.2.le (l := some i)
        (by rw [h2.2]; norm_num)
      have h4 := h2.2
      simp only [factor, h1.1] at h4
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · rw [Nat.lt_one_iff.1 h] at h4
        norm_num at h4
        nlinarith
      · have : (2 : ℝ) ≤ (i : ℕ) := by exact_mod_cast h
        nlinarith
    refine ⟨h1.1, h2.1, h2.2, hi, ?_⟩
    have h4 := h2.2
    simp only [factor, h1.1, hi] at h4
    norm_num at h4
    rcases sq_eq_one_iff.1 (show incl p 1 ^ 2 = 1 by linarith) with h | h
    · exact h
    · linarith [h1.2]
  refine ⟨fun hi => ⟨?_, ?_⟩, fun hi => disjoint_left.2 fun p h1 h2 => hi (hmem p ⟨h1, h2⟩).2.2.2.1⟩
  · refine isTransverse_of_coordinates (j := 0) (k := 2) (l := 1) (by decide) (a := 6) (b := 0)
      (fun x hx => (hγ ▸ hx : x ∈ acrossCircle g).1)
      (fun x hx => (hδ ▸ hx : x ∈ equatorCircle g (some i)).1) fun x hx w hw => ?_
    obtain ⟨hx0, hz, hf, hi', hy⟩ := hmem x hx
    have h := eq_zero_of_fderiv_hole hf hz hw
    simp [centre, hx0, hi', hy] at h
    norm_num at h
    exact h
  · obtain ⟨p, hp, hpx, hpy⟩ :=
      exists_mem_equatorCircle i (x := 6) (y := 1) (by simp [hi]; norm_num)
    refine ncard_eq_one.2 ⟨p, Subset.antisymm (fun q hq => ?_) (singleton_subset_iff.2
      ⟨hγ ▸ ⟨hpx, by rw [hpy]; exact one_pos⟩, hδ ▸ hp⟩)⟩
    obtain ⟨hqx, hqz, -, -, hqy⟩ := hmem q hq
    refine isEmbedding_incl.injective ?_
    ext j
    fin_cases j <;> simp [hqx, hqy, hqz, hpx, hpy, hp.1]

/-- **Humphries' curves.** The standard surface carries curves in Humphries' pattern, those of a
crossing pair being transverse with one common point. -/
theorem exists_humphriesCurves :
    ∃ c : ℕ → SimpleClosedCurve (𝓡 2) (Surface g),
      ∀ i ∈ _root_.Surface.humphriesIndices g, ∀ j ∈ _root_.Surface.humphriesIndices g,
        (_root_.Surface.humphriesMeets i j →
          (c i).IsTransverse (c j) ∧ ((c i).range ∩ (c j).range).ncard = 1) ∧
        (i ≠ j → ¬_root_.Surface.humphriesMeets i j → Disjoint (c i).range (c j).range) := by
  choose Bm hBm hBmr hBms using fun k : Fin (g + 1) =>
    exists_meridianBand (g := g) (k := (k : ℕ)) (Nat.lt_succ_iff.1 k.2)
  choose Be hBe hBer hBes using exists_equatorBand (g := g)
  let m : ℕ → SimpleClosedCurve (𝓡 2) (Surface g) := fun k =>
    (hBm ⟨min k g, by omega⟩).parallel 0
  let q : Option (Fin g) → SimpleClosedCurve (𝓡 2) (Surface g) := fun l => (hBe l).parallel 0
  have hm : ∀ k ≤ g, (m k).range = meridianCircle g k := fun k hk => by
    rw [range_parallel_zero _ (f := fun p => incl p 1) fun s t => (hBms _ s t).1, hBmr,
      Fin.val_mk, min_eq_left hk]
    rfl
  have hq : ∀ l, (q l).range = equatorCircle g l := fun l => by
    rw [range_parallel_zero _ (f := fun p => incl p 2) fun s t => (hBes l s t).1, hBer]
    ext p
    exact ⟨fun h => ⟨h.2, factor_eq_zero_of_mem_collar h.1 h.2⟩, fun h =>
      ⟨⟨by rw [h.2]; norm_num, by rw [h.1, abs_zero]; exact collarWidth_pos⟩, h.1⟩⟩
  obtain ⟨a, ha⟩ : ∃ a : SimpleClosedCurve (𝓡 2) (Surface g),
      2 ≤ g → a.range = acrossCircle g := by
    by_cases hg : 2 ≤ g
    · obtain ⟨e, he, her, hes⟩ := exists_acrossBand hg
      refine ⟨he.parallel 0, fun _ => ?_⟩
      rw [range_parallel_zero _ (f := fun p => incl p 0 - 6) hes, her]
      ext p
      exact ⟨fun h => ⟨sub_eq_zero.1 h.2, h.1.2⟩, fun h =>
        ⟨⟨by simp [h.1], h.2⟩, sub_eq_zero.2 h.1⟩⟩
    · exact ⟨m 0, fun h => absurd h hg⟩
  let c : ℕ → SimpleClosedCurve (𝓡 2) (Surface g) := fun i =>
    if i = 0 then a else if i % 2 = 1 then m (i / 2) else q (holeAt g (i / 2 - 1))
  let P : ℕ → ℕ → Prop := fun i j => (_root_.Surface.humphriesMeets i j →
    (c i).IsTransverse (c j) ∧ ((c i).range ∩ (c j).range).ncard = 1) ∧
    (i ≠ j → ¬_root_.Surface.humphriesMeets i j → Disjoint (c i).range (c j).range)
  have hsymm : ∀ i j, P i j → P j i := fun i j h => by
    have hc : _root_.Surface.humphriesMeets j i → _root_.Surface.humphriesMeets i j := by
      unfold _root_.Surface.humphriesMeets; omega
    have hc' : _root_.Surface.humphriesMeets i j → _root_.Surface.humphriesMeets j i := by
      unfold _root_.Surface.humphriesMeets; omega
    exact ⟨fun hm => ⟨(h.1 (hc hm)).1.symm, inter_comm (c i).range _ ▸ (h.1 (hc hm)).2⟩,
      fun hne hn => (h.2 hne.symm fun hm => hn (hc' hm)).symm⟩
  suffices h : ∀ i j, i ≤ j → i ∈ _root_.Surface.humphriesIndices g →
      j ∈ _root_.Surface.humphriesIndices g → P i j by
    refine ⟨c, fun i hi j hj => ?_⟩
    rcases le_total i j with hij | hij
    exacts [h i j hij hi hj, hsymm j i (h j i hij hj hi)]
  intro i j hij hi hj
  have hidx : ∀ n ∈ _root_.Surface.humphriesIndices g, n ≤ 2 * g ∧ (n = 0 → 2 ≤ g) := fun n hn => by
    unfold _root_.Surface.humphriesIndices at hn
    split_ifs at hn <;> simp at hn <;> omega
  obtain ⟨hi1, hi0⟩ := hidx i hi
  obtain ⟨hj1, hj0⟩ := hidx j hj
  have hole : ∀ n, n ≠ 0 → n % 2 = 0 → n ≤ 2 * g → ∃ l : Fin g, (l : ℕ) = n / 2 - 1 ∧
      (c n).range = equatorCircle g (some l) := fun n h0 h2 hn => by
    refine ⟨⟨n / 2 - 1, by omega⟩, rfl, ?_⟩
    simp only [c, if_neg h0, if_neg (by omega : ¬n % 2 = 1), hq, holeAt,
      dif_pos (by omega : n / 2 - 1 < g)]
  have mer : ∀ n, n % 2 = 1 → n ≤ 2 * g → (c n).range = meridianCircle g (n / 2) :=
    fun n h2 hn => by
    simp only [c, if_neg (by omega : n ≠ 0), if_pos h2]
    exact hm _ (by omega)
  by_cases hne : i = j
  · subst hne
    exact ⟨fun h => by unfold _root_.Surface.humphriesMeets at h; omega, fun h => absurd rfl h⟩
  simp only [P, _root_.Surface.humphriesMeets]
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · have h0 : (c 0).range = acrossCircle g := ha (hi0 rfl)
    rcases Nat.mod_two_eq_zero_or_one j with h2 | h2
    · obtain ⟨l, hl, hr⟩ := hole j (by omega) h2 hj1
      obtain ⟨h1, h3⟩ := across_equator (hi0 rfl) l h0 hr
      exact ⟨fun h => h1 (by omega), fun _ h => h3 (by omega)⟩
    · refine ⟨fun h => by omega, fun _ _ => ?_⟩
      rw [h0, mer j h2 hj1]
      exact disjoint_left.2 fun p h h' => h.2.ne' h'.2
  rcases Nat.mod_two_eq_zero_or_one i with h2 | h2 <;>
    rcases Nat.mod_two_eq_zero_or_one j with h2' | h2'
  · obtain ⟨l, hl, hr⟩ := hole i (by omega) h2 hi1
    obtain ⟨l', hl', hr'⟩ := hole j (by omega) h2' hj1
    refine ⟨fun h => by omega, fun _ _ => ?_⟩
    rw [hr, hr']
    refine disjoint_left.2 fun p h h' => ?_
    have := half_le_factor (k := some l) (l := some l') (q := incl p) (by rw [h.2]; norm_num)
      fun e => by have := congrArg Fin.val (Option.some.inj e); omega
    linarith [h'.2]
  · obtain ⟨l, hl, hr⟩ := hole i (by omega) h2 hi1
    obtain ⟨h1, h3⟩ := meridian_equator (δ := c i) (γ := c j) (by omega) l (mer j h2' hj1) hr
    exact ⟨fun h => ⟨(h1 (by omega)).1.symm, inter_comm (c j).range _ ▸ (h1 (by omega)).2⟩,
      fun _ h => (h3 (by omega)).symm⟩
  · obtain ⟨l, hl, hr⟩ := hole j (by omega) h2' hj1
    obtain ⟨h1, h3⟩ := meridian_equator (γ := c i) (δ := c j) (by omega) l (mer i h2 hi1) hr
    exact ⟨fun h => h1 (by omega), fun _ h => h3 (by omega)⟩
  · refine ⟨fun h => by omega, fun _ _ => ?_⟩
    rw [mer i h2 hi1, mer j h2' hj1]
    refine disjoint_left.2 fun p h h' => ?_
    have := gap_unique (by omega) (by omega) h.1 h'.1
    omega

end Canon.StandardSurface
