/-
The Poincaré extension is the only isometry that extends a Möbius transformation.
-/
import Canon.Hyperbolic.PoincareExtension
import Canon.Lemmas.Hyperbolic.HalfSpaceAux

/-!
# The Poincaré extension is the only extension

A Möbius transformation of the boundary plane extends in one way only to an isometry of the upper
half-space. Take the horospheres through a point `p` at two points `w₁` and `w₂` of the plane. An
isometry with the boundary values `v₁` and `v₂` at `w₁` and `w₂` multiplies the product of their
diameters by a factor that does not depend on `p`. The diameters of the horospheres through a point
at the points of a dense set determine the point.

## Main results

* `Checks.PoincareExtension.tendsto_poincareExtension`: the extension has the boundary values of
  the Möbius transformation.
* `Checks.PoincareExtension.eq_poincareExtension_iff`: it is the only isometry with these boundary
  values.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.HalfSpaceAux Filter Topology ComplexConjugate

noncomputable section

namespace Checks.PoincareExtension

/-- The Euclidean diameter of the horosphere at the point `v` of the boundary plane that passes
through `p`. -/
def horosphereDiam (p : UpperHalfSpace) (v : ℂ) : ℝ :=
  (Complex.normSq (p.z - v) + p.t ^ 2) / p.t

/-- The diameter of a horosphere is positive. -/
theorem horosphereDiam_pos (p : UpperHalfSpace) (v : ℂ) : 0 < horosphereDiam p v :=
  div_pos (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (pow_pos p.t_pos 2)) p.t_pos

/-- The diameters of the horospheres through a point at the points of a dense set determine the
point. -/
theorem eq_of_horosphereDiam_eq {p q : UpperHalfSpace} {s : Set ℂ} (hs : Dense s)
    (h : ∀ v ∈ s, horosphereDiam p v = horosphereDiam q v) : p = q := by
  have hc : ∀ p : UpperHalfSpace, Continuous (horosphereDiam p) := fun p =>
    ((Complex.continuous_normSq.comp (continuous_const.sub continuous_id)).add
      continuous_const).div_const _
  have h' := congrFun ((hc p).ext_on hs (hc q) h)
  have h1 := h' p.z
  have h2 := h' q.z
  have hp := p.t_pos
  have hq := q.t_pos
  have hn := Complex.normSq_nonneg (q.z - p.z)
  simp only [horosphereDiam, sub_self, map_zero, zero_add] at h1 h2
  rw [← neg_sub, Complex.normSq_neg] at h2
  field_simp at h1 h2
  have ht : p.t = q.t := by nlinarith
  have hz : Complex.normSq (q.z - p.z) = 0 := by nlinarith
  exact UpperHalfSpace.ext (sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz)).symm ht

/-- The hyperbolic cosine of the hyperbolic distance of two points. -/
theorem cosh_hyperbolicDist (p q : UpperHalfSpace) :
    Real.cosh (hyperbolicDist p q) =
      (Complex.normSq (p.z - q.z) + p.t ^ 2 + q.t ^ 2) / (2 * p.t * q.t) := by
  have hp := p.t_pos
  have hq := q.t_pos
  refine (cosh_rawDist p.z q.z hp hq).trans ?_
  field_simp
  ring

/-- The filter of the neighbourhoods of the point `w` of the boundary plane in the upper
half-space. -/
def nhdsBoundary (w : ℂ) : Filter UpperHalfSpace :=
  comap (fun p => (p.z, p.t)) (𝓝 (w, 0))

/-- Points over `w` whose height tends to zero tend to `w`. -/
theorem tendsto_nhdsBoundary (w : ℂ) :
    Tendsto (fun n : ℕ => UpperHalfSpace.mk w (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat) atTop
      (nhdsBoundary w) :=
  tendsto_comap_iff.mpr (tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat)

/-- The diameters of the horospheres through a point are determined by the distances to the points
near their base points. -/
theorem tendsto_cosh_hyperbolicDist (p : UpperHalfSpace) {u v : ℂ} (huv : u ≠ v)
    {x y : ℕ → UpperHalfSpace} (hx : Tendsto (fun n => ((x n).z, (x n).t)) atTop (𝓝 (u, 0)))
    (hy : Tendsto (fun n => ((y n).z, (y n).t)) atTop (𝓝 (v, 0))) :
    Tendsto (fun n => Real.cosh (hyperbolicDist p (x n)) * Real.cosh (hyperbolicDist p (y n)) /
      Real.cosh (hyperbolicDist (x n) (y n)) * 2) atTop
      (𝓝 (horosphereDiam p u * horosphereDiam p v / Complex.normSq (u - v))) := by
  have hp := p.t_pos
  have hxz := (continuous_fst.tendsto _).comp hx
  have hxt := (continuous_snd.tendsto _).comp hx
  have hyz := (continuous_fst.tendsto _).comp hy
  have hyt := (continuous_snd.tendsto _).comp hy
  have e1 := (((Complex.continuous_normSq.tendsto _).comp (hxz.const_sub p.z)).add_const
    (p.t ^ 2)).add (hxt.pow 2)
  have e2 := (((Complex.continuous_normSq.tendsto _).comp (hyz.const_sub p.z)).add_const
    (p.t ^ 2)).add (hyt.pow 2)
  have e3 := ((((Complex.continuous_normSq.tendsto _).comp (hxz.sub hyz)).add (hxt.pow 2)).add
    (hyt.pow 2)).const_mul (p.t ^ 2)
  have e4 := (e1.mul e2).div e3 (by simpa using ⟨hp.ne', sub_ne_zero.mpr huv⟩)
  refine Tendsto.congr (fun n => ?_) (e4.trans_eq ?_)
  · have hx := (x n).t_pos
    have hy := (y n).t_pos
    have hn := Complex.normSq_nonneg ((x n).z - (y n).z)
    have h : 0 < Complex.normSq ((x n).z - (y n).z) + (x n).t ^ 2 + (y n).t ^ 2 := by positivity
    simp only [cosh_hyperbolicDist, Function.comp_apply, Pi.div_apply]
    field_simp
  · simp only [horosphereDiam]
    congr 1
    field_simp
    simp

/-- An isometry with the boundary values `v₁` and `v₂` at `w₁` and `w₂` multiplies the product of
the diameters of the horospheres through a point at `w₁` and `w₂` by a factor that does not depend
on the point. -/
theorem horosphereDiam_mul_horosphereDiam {F : UpperHalfSpace → UpperHalfSpace}
    (hF : ∀ p q, hyperbolicDist (F p) (F q) = hyperbolicDist p q) {w₁ w₂ v₁ v₂ : ℂ}
    (h₁ : Tendsto (fun p => ((F p).z, (F p).t)) (nhdsBoundary w₁) (𝓝 (v₁, 0)))
    (h₂ : Tendsto (fun p => ((F p).z, (F p).t)) (nhdsBoundary w₂) (𝓝 (v₂, 0)))
    (hw : w₁ ≠ w₂) (hv : v₁ ≠ v₂) (p : UpperHalfSpace) :
    horosphereDiam (F p) v₁ * horosphereDiam (F p) v₂ / Complex.normSq (v₁ - v₂) =
      horosphereDiam p w₁ * horosphereDiam p w₂ / Complex.normSq (w₁ - w₂) := by
  refine tendsto_nhds_unique (tendsto_cosh_hyperbolicDist (F p) hv
    (h₁.comp (tendsto_nhdsBoundary w₁)) (h₂.comp (tendsto_nhdsBoundary w₂))) ?_
  simp only [hF]
  exact tendsto_cosh_hyperbolicDist p hw (tendsto_comap_iff.mp (tendsto_nhdsBoundary w₁))
    (tendsto_comap_iff.mp (tendsto_nhdsBoundary w₂))

/-- **The Poincaré extension has the boundary values of the Möbius transformation.** -/
theorem tendsto_poincareExtension (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) {w : ℂ}
    (h : g 1 0 * w + g 1 1 ≠ 0) :
    Tendsto (fun p => ((poincareExtension g p).z, (poincareExtension g p).t)) (nhdsBoundary w)
      (𝓝 ((g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1), 0)) := by
  set F : ℂ × ℝ → ℂ × ℝ := fun q =>
    (((g 0 0 * q.1 + g 0 1) * conj (g 1 0 * q.1 + g 1 1) + g 0 0 * conj (g 1 0) * (q.2 : ℂ) ^ 2) /
        ((Complex.normSq (g 1 0 * q.1 + g 1 1) + Complex.normSq (g 1 0) * q.2 ^ 2 : ℝ) : ℂ),
      q.2 / (Complex.normSq (g 1 0 * q.1 + g 1 1) + Complex.normSq (g 1 0) * q.2 ^ 2)) with hF
  have hden : ContinuousAt (fun q : ℂ × ℝ =>
      Complex.normSq (g 1 0 * q.1 + g 1 1) + Complex.normSq (g 1 0) * q.2 ^ 2) (w, 0) :=
    Continuous.continuousAt (by fun_prop)
  have hcont : ContinuousAt F (w, 0) :=
    ContinuousAt.prodMk (ContinuousAt.div (Continuous.continuousAt (by fun_prop))
      (Complex.continuous_ofReal.continuousAt.comp hden) (by simpa using h))
      (ContinuousAt.div (Continuous.continuousAt (by fun_prop)) hden (by simpa using h))
  have hval : F (w, 0) = ((g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1), 0) := by
    refine Prod.ext ?_ (by simp [hF])
    have hc : conj (g 1 0 * w + g 1 1) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr h
    simp only [hF, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    rw [← Complex.mul_conj, mul_div_mul_right _ _ hc]
  exact hval ▸ hcont.tendsto.comp tendsto_comap

/-- **There is a unique way to extend a Möbius transformation to hyperbolic space**: the Poincaré
extension is the only isometry that has its boundary values. -/
theorem eq_poincareExtension_iff (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (F : UpperHalfSpace → UpperHalfSpace) :
    F = poincareExtension g ↔
      (∀ p q, hyperbolicDist (F p) (F q) = hyperbolicDist p q) ∧
        ∀ w, g 1 0 * w + g 1 1 ≠ 0 → Tendsto (fun p => ((F p).z, (F p).t)) (nhdsBoundary w)
          (𝓝 ((g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1), 0)) := by
  have hd := det_entries g
  have hg : ∀ p q, hyperbolicDist (poincareExtension g p) (poincareExtension g q) =
      hyperbolicDist p q := fun p q => mob_dist hd p.z q.z p.t_pos q.t_pos
  refine ⟨?_, fun ⟨hF, h⟩ => funext fun p => ?_⟩
  · rintro rfl
    exact ⟨hg, fun w hw => tendsto_poincareExtension g hw⟩
  have hs : ∀ v ≠ g 0 0 / g 1 0, ∃ w, g 1 0 * w + g 1 1 ≠ 0 ∧
      (g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1) = v := fun v hv => by
    have hv' : g 0 0 - g 1 0 * v ≠ 0 := fun h0 => by
      rcases eq_or_ne (g 1 0) 0 with hc | hc
      · simp_all
      · exact hv (by field_simp; linear_combination -h0)
    have hw := div_mul_cancel₀ (g 1 1 * v - g 0 1) hv'
    have hc : (g 1 0 * ((g 1 1 * v - g 0 1) / (g 0 0 - g 1 0 * v)) + g 1 1) *
        (g 0 0 - g 1 0 * v) = 1 := by linear_combination g 1 0 * hw + hd
    refine ⟨_, left_ne_zero_of_mul_eq_one hc, ?_⟩
    rw [div_eq_iff (left_ne_zero_of_mul_eq_one hc)]
    refine mul_right_cancel₀ hv' ?_
    linear_combination g 0 0 * hw + v * hd - v * hc
  have key : ∀ v₁ ≠ g 0 0 / g 1 0, ∀ v₂ ≠ g 0 0 / g 1 0, v₁ ≠ v₂ →
      horosphereDiam (F p) v₁ * horosphereDiam (F p) v₂ =
        horosphereDiam (poincareExtension g p) v₁ * horosphereDiam (poincareExtension g p) v₂ := by
    intro v₁ hv₁ v₂ hv₂ hv
    obtain ⟨w₁, hw₁, rfl⟩ := hs v₁ hv₁
    obtain ⟨w₂, hw₂, rfl⟩ := hs v₂ hv₂
    have hw : w₁ ≠ w₂ := fun e => hv (e ▸ rfl)
    have e := (horosphereDiam_mul_horosphereDiam hF (h w₁ hw₁) (h w₂ hw₂) hw hv p).trans
      (horosphereDiam_mul_horosphereDiam hg (tendsto_poincareExtension g hw₁)
        (tendsto_poincareExtension g hw₂) hw hv p).symm
    exact (div_left_inj' (Complex.normSq_pos.mpr (sub_ne_zero.mpr hv)).ne').mp e
  refine eq_of_horosphereDiam_eq (dense_compl_singleton (g 0 0 / g 1 0)) fun v hv => ?_
  obtain ⟨v', hv'⟩ := Infinite.exists_notMem_finset {g 0 0 / g 1 0, v}
  obtain ⟨v'', hv''⟩ := Infinite.exists_notMem_finset {g 0 0 / g 1 0, v, v'}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv' hv''
  have k1 := key v hv v' hv'.1 (Ne.symm hv'.2)
  have k2 := key v hv v'' hv''.1 (Ne.symm hv''.2.1)
  have k3 := key v' hv'.1 v'' hv''.1 (Ne.symm hv''.2.2)
  have h0 := mul_pos (horosphereDiam_pos (F p) v') (horosphereDiam_pos (F p) v'')
  refine (pow_left_inj₀ (horosphereDiam_pos _ v).le (horosphereDiam_pos _ v).le two_ne_zero).mp
    (mul_right_cancel₀ h0.ne' ?_)
  linear_combination horosphereDiam (F p) v * horosphereDiam (F p) v'' * k1 +
    horosphereDiam (poincareExtension g p) v * horosphereDiam (poincareExtension g p) v' * k2 -
    horosphereDiam (poincareExtension g p) v ^ 2 * k3

end Checks.PoincareExtension
