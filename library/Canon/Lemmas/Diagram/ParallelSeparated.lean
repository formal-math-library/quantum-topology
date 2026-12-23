/-
The parallels of a closed immersed plane curve meet only near its double points.
-/
import Canon.Lemmas.Diagram.Parallel
import Canon.Lemmas.Analysis.NormalBand

/-!
# The parallels of a closed curve meet only near its double points

For a closed immersed plane curve and small levels, the parallels are immersed, and two points of
parallels coincide only if they are the same point of the same parallel or their parameters are
close to the two parameters of a double point of the curve.

## Main results

* `Diagram.exists_pos_deriv_parallel_ne_zero`: the parallels at small levels are immersed.
* `Diagram.exists_pos_parallel_separated`: the parallels at small levels meet only near the double
  points.
-/

open scoped ContDiff

open Set

namespace Diagram

/-- The quarter turn of the velocity of a smooth plane curve is a field of class `C¹`. -/
private theorem contDiff_quarter_deriv {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ 1 fun t => quarter (deriv γ t) := by
  have hd : ContDiff ℝ 1 (deriv γ) :=
    ((contDiff_infty_iff_deriv.1 hγ).2).of_le (by exact_mod_cast le_top)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_euclidean.1 hd 1).neg
  · exact contDiff_euclidean.1 hd 0

/-- A nonzero vector of the plane and its quarter turn are linearly independent. -/
private theorem linearIndependent_quarter {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    LinearIndependent ℝ ![w, quarter w] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h0 : a * w 0 + b * -(w 1) = 0 := by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h
    simpa using this
  have h1 : a * w 1 + b * w 0 = 0 := by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h
    simpa using this
  have hpos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
    by_contra hle
    have hz : w 0 ^ 2 + w 1 ^ 2 = 0 := le_antisymm (not_lt.1 hle) (by positivity)
    have hz0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have hz1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    apply hw
    ext i
    fin_cases i
    · simpa using hz0
    · simpa using hz1
  have ha : a * (w 0 ^ 2 + w 1 ^ 2) = 0 := by linear_combination w 0 * h0 + w 1 * h1
  have hb : b * (w 0 ^ 2 + w 1 ^ 2) = 0 := by linear_combination w 0 * h1 - w 1 * h0
  exact ⟨(mul_eq_zero.1 ha).resolve_right hpos.ne', (mul_eq_zero.1 hb).resolve_right hpos.ne'⟩

/-- The parallels of a closed immersed plane curve at small levels are immersed. -/
theorem exists_pos_deriv_parallel_ne_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi)) (hd : ∀ t, deriv γ t ≠ 0) :
    ∃ ε > 0, ∀ s t, |s| ≤ ε → deriv (parallel γ s) t ≠ 0 := by
  set v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => quarter (deriv γ t) with hv
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by exact_mod_cast le_top)
  have hv1 : ContDiff ℝ 1 v := contDiff_quarter_deriv hγ
  have hvper : Function.Periodic v (2 * Real.pi) := fun t => by
    simp only [hv]
    rw [NormalBand.periodic_deriv hper t]
  obtain ⟨ε, hε, h⟩ := NormalBand.exists_pos_forall_linearIndependent_single Real.two_pi_pos hγ1
    hv1 hper hvper fun t => linearIndependent_quarter (hd t)
  refine ⟨ε, hε, fun s t hs => ?_⟩
  have hderiv : deriv (parallel γ s) t = deriv γ t + s • deriv v t := by
    have h1 : DifferentiableAt ℝ γ t := (hγ1.differentiable one_ne_zero).differentiableAt
    have h2 : DifferentiableAt ℝ v t := (hv1.differentiable one_ne_zero).differentiableAt
    have h3 : HasDerivAt (parallel γ s) (deriv γ t + s • deriv v t) t :=
      h1.hasDerivAt.add (h2.hasDerivAt.const_smul s)
    exact h3.deriv
  rw [hderiv]
  simpa using (h t s hs).ne_zero 0

/-- **The parallels meet only near the double points.**  For a closed immersed plane curve `γ`
of period `2π` and a radius `δ > 0` there is a bound `ε > 0` for the levels such that two points
of parallels at levels `|s|, |s'| ≤ ε` coincide only if the levels are equal and the parameters
differ by a multiple of the period, or the two parameters are within `δ` of the two parameters of
a double point of `γ`. -/
theorem exists_pos_parallel_separated {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hd : ∀ t, deriv γ t ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ s s' t t', |s| ≤ ε → |s'| ≤ ε → parallel γ s t = parallel γ s' t' →
      (s = s' ∧ ∃ m : ℤ, t - t' = m * (2 * Real.pi)) ∨
        ∃ a b, IsDoubleParam γ a b ∧ |t - a| < δ ∧ |t' - b| < δ := by
  set v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => quarter (deriv γ t) with hv
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by exact_mod_cast le_top)
  have hv1 : ContDiff ℝ 1 v := contDiff_quarter_deriv hγ
  have hvper : Function.Periodic v (2 * Real.pi) := fun t => by
    simp only [hv]
    rw [NormalBand.periodic_deriv hper t]
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- the parallels as the band map of the curve with the quarter turn of its velocity
  set Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := NormalBand.bandMap γ v with hΦ
  have hΦc : Continuous Φ := NormalBand.continuous_bandMap hγ1.continuous hv1.continuous
  set K : Set (ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ Icc (-1) 1
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  set h : ℝ × ℝ → ℝ := fun y => |y.2|
  have hhc : Continuous h := continuous_snd.abs
  set S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {z | Φ z.1 = Φ z.2}
  have hSc : IsClosed S := isClosed_eq (hΦc.comp continuous_fst) (hΦc.comp continuous_snd)
  -- the good pairs: after a shift by a period both points lie in an open set on which the band
  -- map is injective, or the parameters are close to the parameters of a double point
  set A : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {z | ∃ (k : ℤ) (U : Set (ℝ × ℝ)), IsOpen U ∧ InjOn Φ U ∧ z.1 ∈ U ∧
      (z.2.1 + k * (2 * Real.pi), z.2.2) ∈ U}
  set B : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {z | ∃ a b, IsDoubleParam γ a b ∧ |z.1.1 - a| < δ ∧ |z.2.1 - b| < δ}
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨k, U, hUo, hUinj, h1, h2⟩
    have hNo : IsOpen {z' : (ℝ × ℝ) × (ℝ × ℝ) |
        z'.1 ∈ U ∧ (z'.2.1 + k * (2 * Real.pi), z'.2.2) ∈ U} := by
      refine (hUo.preimage continuous_fst).inter (hUo.preimage ?_)
      exact ((continuous_fst.comp continuous_snd).add continuous_const).prodMk
        (continuous_snd.comp continuous_snd)
    refine Filter.mem_of_superset (hNo.mem_nhds ⟨h1, h2⟩) ?_
    rintro z' ⟨g1, g2⟩
    exact ⟨k, U, hUo, hUinj, g1, g2⟩
  have hBo : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨a, b, hab, h1, h2⟩
    have c1 : Continuous fun z' : (ℝ × ℝ) × (ℝ × ℝ) => |z'.1.1 - a| :=
      ((continuous_fst.comp continuous_fst).sub continuous_const).abs
    have c2 : Continuous fun z' : (ℝ × ℝ) × (ℝ × ℝ) => |z'.2.1 - b| :=
      ((continuous_fst.comp continuous_snd).sub continuous_const).abs
    have hNo : IsOpen {z' : (ℝ × ℝ) × (ℝ × ℝ) | |z'.1.1 - a| < δ ∧ |z'.2.1 - b| < δ} :=
      (isOpen_lt c1 continuous_const).inter (isOpen_lt c2 continuous_const)
    refine Filter.mem_of_superset (hNo.mem_nhds ⟨h1, h2⟩) ?_
    rintro z' ⟨g1, g2⟩
    exact ⟨a, b, hab, g1, g2⟩
  have h0 : ∀ p ∈ K, ∀ q ∈ K, (p, q) ∈ S → h p ≤ 0 → h q ≤ 0 → (p, q) ∈ A ∪ B := by
    rintro ⟨t, s⟩ - ⟨t', s'⟩ - hpq hs hs'
    have hs0 : s = 0 := abs_nonpos_iff.1 hs
    have hs'0 : s' = 0 := abs_nonpos_iff.1 hs'
    subst hs0 hs'0
    have hγeq : γ t = γ t' := by
      have : Φ (t, 0) = Φ (t', 0) := hpq
      simpa [hΦ, NormalBand.bandMap] using this
    by_cases hm : ∃ m : ℤ, t - t' = m * (2 * Real.pi)
    · obtain ⟨m, hm⟩ := hm
      obtain ⟨U, hUo, hU, hUinj⟩ := NormalBand.exists_isOpen_injOn_bandMap hγ1 hv1
        (linearIndependent_quarter (hd t))
      refine Or.inl ⟨m, U, hUo, hUinj, hU, ?_⟩
      have : t' + m * (2 * Real.pi) = t := by linarith
      simpa [this] using hU
    · exact Or.inr ⟨t, t', ⟨hγeq, hm⟩, by simpa using hδ, by simpa using hδ⟩
  obtain ⟨ε₀, hε₀, hmain⟩ :=
    NormalBand.exists_pos_forall_mem_of_isCompact hKc hhc hSc (hAo.union hBo) h0
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun s s' t t' hs hs' heq => ?_⟩
  -- reduce the parameters modulo the period
  set t₀ := toIcoMod hT 0 t with ht₀
  set t₀' := toIcoMod hT 0 t' with ht₀'
  have ht₀mem : t₀ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have := toIcoMod_mem_Ico hT 0 t
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have ht₀'mem : t₀' ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have := toIcoMod_mem_Ico hT 0 t'
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have hdt := toIcoMod_add_toIcoDiv_zsmul hT 0 t
  have hdt' := toIcoMod_add_toIcoDiv_zsmul hT 0 t'
  rw [zsmul_eq_mul, ← ht₀] at hdt
  rw [zsmul_eq_mul, ← ht₀'] at hdt'
  have hs1 : |s| ≤ 1 := hs.trans (min_le_right _ _)
  have hs'1 : |s'| ≤ 1 := hs'.trans (min_le_right _ _)
  have hpK : ((t₀, s) : ℝ × ℝ) ∈ K := ⟨ht₀mem, abs_le.1 hs1⟩
  have hqK : ((t₀', s') : ℝ × ℝ) ∈ K := ⟨ht₀'mem, abs_le.1 hs'1⟩
  have hpqS : (((t₀, s), (t₀', s')) : (ℝ × ℝ) × (ℝ × ℝ)) ∈ S := by
    show NormalBand.bandMap γ v (t₀, s) = NormalBand.bandMap γ v (t₀', s')
    simp only [NormalBand.bandMap]
    rw [ht₀, ht₀', NormalBand.periodic_toIcoMod hper hT, NormalBand.periodic_toIcoMod hvper hT,
      NormalBand.periodic_toIcoMod hper hT, NormalBand.periodic_toIcoMod hvper hT]
    exact heq
  rcases hmain _ hpK _ hqK hpqS (hs.trans (min_le_left _ _)) (hs'.trans (min_le_left _ _)) with
    ⟨k, U, -, hUinj, hpU, hqU⟩ | ⟨a, b, hab, h1, h2⟩
  · left
    have hval : Φ (t₀, s) = Φ (t₀' + k * (2 * Real.pi), s') := by
      have e : Φ (t₀' + k * (2 * Real.pi), s') = Φ (t₀', s') := by
        simp only [hΦ, NormalBand.bandMap]
        rw [hper.int_mul k t₀', hvper.int_mul k t₀']
      rw [e]
      exact hpqS
    have hpair := hUinj hpU hqU hval
    have e1 : t₀ = t₀' + k * (2 * Real.pi) := congrArg Prod.fst hpair
    have e2 : s = s' := congrArg Prod.snd hpair
    refine ⟨e2, k + toIcoDiv hT 0 t - toIcoDiv hT 0 t', ?_⟩
    push_cast
    linarith
  · right
    have h1' : |t₀ - a| < δ := h1
    have h2' : |t₀' - b| < δ := h2
    refine ⟨a + toIcoDiv hT 0 t * (2 * Real.pi), b + toIcoDiv hT 0 t' * (2 * Real.pi),
      ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hper.int_mul, hper.int_mul]
      exact hab.1
    · rintro ⟨m, hm⟩
      refine hab.2 ⟨m - toIcoDiv hT 0 t + toIcoDiv hT 0 t', ?_⟩
      push_cast
      linarith
    · have e : t - (a + toIcoDiv hT 0 t * (2 * Real.pi)) = t₀ - a := by linarith
      rw [e]
      exact h1'
    · have e : t' - (b + toIcoDiv hT 0 t' * (2 * Real.pi)) = t₀' - b := by linarith
      rw [e]
      exact h2'

end Diagram
