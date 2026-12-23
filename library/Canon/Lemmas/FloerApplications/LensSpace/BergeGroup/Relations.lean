/-
The word of the lens space is trivial in the complement of the simple knot.
-/
import Canon.Lemmas.FloerApplications.LensSpace.BergeGroup.Crossing
import Canon.Lemmas.Manifold3.SurgeryGroup

/-!
# The relation of the lens space

At an angle `B` outside `2π/p · ℤ` the whole disc `v ≤ 0` over `B` is off the knot, so the circle
`A ↦ (A, e^{iB})` of the torus is null homotopic in the complement.  Read as a walk across the `p`
meridian discs of the other side it gives the word of the lens space.

## Main results

* `FarFloer.LensBerge.Datum.point_notMem_of_nonpos`: below the torus a free angle is off the knot.
* `FarFloer.LensBerge.Datum.segment_hit_eq_one`: the word of the lens space is trivial.
-/

open Set Real unitInterval

noncomputable section

namespace FarFloer.LensBerge

open BergeWords (segment letter hit)

namespace Datum

variable {L : Type} [TopologicalSpace L] {d : Datum} {f : S3 → L}
  (hf : IsQuotientProjection d.p d.q f)

omit [TopologicalSpace L] in
/-- The residue of a multiple of `q` and the whole turns left over. -/
theorem exists_residue (j : ℕ) : ∃ (r : ℕ) (K : ℤ), r < d.p ∧
    r = j * (d.q % d.p).toNat % d.p ∧ d.q * j = r + d.p * K := by
  refine ⟨_, ?_, Nat.mod_lt _ d.p_pos, rfl, ?_⟩
  · exact (d.q * j - (j * (d.q % d.p).toNat % d.p : ℕ)) / d.p
  have hq : ((d.q % d.p).toNat : ℤ) = d.q % d.p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := d.p_pos; omega))
  rw [Int.mul_ediv_cancel' (Int.ModEq.dvd ?_)]
  · ring
  push_cast
  rw [hq]
  refine (Int.mod_modEq _ _).trans ?_
  rw [mul_comm d.q]
  exact (Int.mod_modEq _ _).mul_left _

include hf

/-- Below the torus a free angle is off the knot. -/
theorem point_notMem_of_nonpos {v B : ℝ} (hv : v ∈ Icc (-1) 0) (hB : d.IsFreeAngle B) (A : ℝ) :
    f (point v A B) ∉ d.knotSet f := by
  intro h
  obtain ⟨θ, ⟨h0, h1⟩, he⟩ := d.exists_mem_Ico_of_mem_knotSet hf h
  have hh : height θ 0 ∈ Icc (-(1 / 2)) (1 / 2) := by
    simp only [height, Complex.zero_re, add_zero, mem_Icc]
    constructor <;> linarith [neg_one_le_sin θ, sin_le_one θ]
  have hI : height θ 0 ∈ Icc (-1) 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hvI : v ∈ Icc (-1) 1 := ⟨hv.1, by linarith [hv.2]⟩
  obtain ⟨M, hz, hw⟩ := (hf.eq_iff _ _).1 he
  have hvh : v = height θ 0 := by
    rw [← hgt_point hvI A B, ← hgt_point hI (d.angleA θ 0) (d.angleB θ 0)]
    simp [hgt, hz, hw, Complex.normSq_eq_norm_sq, -Complex.ofReal_div, -Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  subst hvh
  rw [wc_point hvI, wc_point hI, mul_left_comm, ← Complex.exp_add] at hw
  have hr : (radiusW (height θ 0) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by linarith [hh.2])).ne'
  obtain ⟨t, ht⟩ : ∃ t : ℤ, turn θ = t := by
    rcases le_or_gt π θ with hθ | hθ
    · exact ⟨1, by rw [turn_eq_one hθ h1.le, Int.cast_one]⟩
    rcases h0.eq_or_lt with h0' | h0'
    · exact ⟨0, by rw [← h0', turn_zero, Int.cast_zero]⟩
    have hs : height θ 0 ≤ 0 := hv.2
    simp [height] at hs
    linarith [sin_pos_of_pos_of_lt_pi h0' hθ]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hr hw)
  have him := congrArg Complex.im hn
  simp [d.angleB_core, ht, riseB, -Complex.ofReal_div, -Complex.ofReal_mul] at him
  refine hB (d.q * M + d.a * t + d.p * n) ?_
  have hp : (d.p : ℝ) ≠ 0 := by exact_mod_cast d.p_pos.ne'
  rw [him]
  push_cast
  field_simp

/-- An access to a point of a free line is one to the point a whole turn before it. -/
theorem accessClass_linePoint_sub_two_pi {a B : ℝ} (ha : d.IsFreeAngle a) (hB : d.IsFreeAngle B)
    (A : ℝ) {y : d.Exterior f} (hy : (y : L) = f (sidePoint (linePoint B A)))
    (hy' : (y : L) = f (sidePoint (linePoint B (A - 2 * π)))) :
    d.accessClass hf (d.isAccess_linePoint hf ha hB (A - 2 * π)) hy' =
      d.accessClass hf (d.isAccess_linePoint hf ha hB A) hy := by
  let γ : C(I, ℝ × ℂ) := ⟨fun t => linePoint B (A - 2 * π * t), by
    simp only [linePoint]; fun_prop⟩
  have e0 : γ 0 = linePoint B A := by simp [γ]
  have e1 : γ 1 = linePoint B (A - 2 * π) := by simp [γ]
  have hγ : ∀ t, γ t ∉ d.sideKnot f := fun t => d.linePoint_notMem hf hB _
  let G : C(I × I, d.Exterior f) :=
    ⟨fun z => ⟨f (point (-z.2) (A - 2 * π * z.1) B),
      d.point_notMem_of_nonpos hf ⟨by linarith [z.2.2.2], by linarith [z.2.2.1]⟩ hB _⟩,
      (hf.continuous.comp (continuous_point.comp
        (show Continuous fun z : I × I => ((-z.2 : ℝ), A - 2 * π * z.1, B) by
          fun_prop))).subtype_mk _⟩
  have hG0 : ∀ t, (G (t, 0) : L) = f (sidePoint (γ t)) := fun t => by
    simp [G, γ, linePoint, point_zero_eq_sidePoint]
  have hG1 : ∀ t, G (t, 1) = G (0, 1) := fun t => by
    refine Subtype.ext (congrArg f (ext_zc_wc ?_ ?_))
    · simp [zc_point, radiusZ]
    · simp [wc_point]
  have hside : ∀ r, G (1, r) = G (0, r) := fun r => by
    refine Subtype.ext (congrArg f ?_)
    have hr : (-(r : ℝ)) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [r.2.2], by linarith [r.2.1]⟩
    refine ext_zc_wc ?_ ?_
    · rw [zc_point hr, zc_point hr]
      congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-1, by simp; ring⟩
    · rw [wc_point hr, wc_point hr]
  have hyG : y = G (0, 0) := Subtype.ext (by rw [hG0, e0]; exact hy)
  let bot : Path y y :=
    { toFun := fun t => G (t, 0)
      continuous_toFun := by fun_prop
      source' := hyG.symm
      target' := (hside 0).trans hyG.symm }
  let side : Path y (G (0, 1)) :=
    { toFun := fun r => G (0, r)
      continuous_toFun := by fun_prop
      source' := hyG.symm
      target' := rfl }
  have hsq := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.trans_of_square G bot side side
    (Path.refl _) (fun _ => rfl) (fun r => (hside r).symm) (fun _ => rfl) fun t => (hG1 t).symm)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] at hsq
  have hbot : Path.Homotopic.Quotient.mk bot = Path.Homotopic.Quotient.refl y := by
    have h := congrArg (fun z => Path.Homotopic.Quotient.trans z
      (Path.Homotopic.Quotient.mk side).symm) hsq
    simpa [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm] using h
  have hline : d.sideClass hf γ hγ (x := y) (y := y) (by rw [e0]; exact hy)
      (by rw [e1]; exact hy') = Path.Homotopic.Quotient.refl y := by
    rw [← hbot]
    exact congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => Subtype.ext (hG0 t).symm))
  have key := d.accessClass_trans_of_family hf (ContinuousMap.const I a) γ
    (fun t => d.isAccess_linePoint hf ha hB _) hγ (y := y) (y' := y) (by rw [e0]; exact hy)
    (by rw [e1]; exact hy')
  rw [hline, Path.Homotopic.Quotient.trans_refl] at key
  exact ((d.accessClass_congr hf rfl e0.symm _ _ _ _).trans
    (key.trans (d.accessClass_congr hf rfl e1 _ _ _ _))).symm

/-- **The word of the lens space is trivial.** -/
theorem segment_hit_eq_one :
    segment (d.letterIn hf) (d.letterOut hf)
      (hit d.p (d.q % d.p).toNat d.a.toNat) 0 d.p = 1 := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  set a : ℝ := π / d.p
  have ha : a ∈ Ioo 0 (2 * π / d.p) :=
    ⟨by positivity, (div_lt_div_iff_of_pos_right hp).2 (by linarith [pi_pos])⟩
  have hfa : d.IsFreeAngle a := d.isFreeAngle_of_mem_Ioo (j := 0) (by simpa using ha)
  have hturn : a - 2 * π * d.p / d.p = a - 2 * π := by field_simp
  have hfree : d.IsFreeAngle (a - 2 * π * d.p / d.p) := fun k hk => hfa (k + d.p) (by
    rw [sub_eq_iff_eq_add.1 hk]; push_cast; ring)
  let y : d.Exterior f :=
    ⟨f (sidePoint (linePoint a (-(2 * π)))), d.linePoint_notMem hf hfa _⟩
  have hy' : (y : L) = f (sidePoint (linePoint a 0)) := by
    refine (hf.side_eq_iff d.p_pos).2 ⟨d.p, ?_, ?_⟩
    · simp only [linePoint]; push_cast; field_simp; ring
    · simp only [linePoint, deck]
      rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-d.q, ?_⟩
      have hp' : (d.p : ℂ) ≠ 0 := by exact_mod_cast d.p_pos.ne'
      push_cast
      field_simp
      ring
  have he : ∀ j < d.p, ∃ k : ℤ, a + 2 * π * (d.q * j) / d.p - 2 * π * k ∈
      if hit d.p (d.q % d.p).toNat d.a.toNat j then Ioo 0 d.riseB
      else Ioo d.riseB (2 * π) := by
    intro j _
    obtain ⟨r, K, hr, hrj, hK⟩ := d.exists_residue j
    refine ⟨K, ?_⟩
    have hK' : (d.q : ℝ) * j = r + d.p * K := by exact_mod_cast hK
    rw [hit, ← hrj, show a + 2 * π * (d.q * j) / d.p - 2 * π * K = (2 * r + 1) * π / d.p by
      rw [hK']; simp only [a]; field_simp; ring, riseB]
    have hlt : r < d.a.toNat ↔ (r : ℤ) + 1 ≤ d.a := by have := d.a_pos; omega
    by_cases h : r < d.a.toNat
    · have h' : (r : ℝ) + 1 ≤ d.a := by exact_mod_cast hlt.1 h
      rw [decide_eq_true h, if_pos rfl]
      exact ⟨by positivity, (div_lt_div_iff_of_pos_right hp).2 (by nlinarith [pi_pos])⟩
    · have h' : (d.a : ℝ) ≤ r := by
        have : d.a ≤ (r : ℤ) := by have := mt hlt.2 h; omega
        exact_mod_cast this
      have hr' : (r : ℝ) + 1 ≤ d.p := by exact_mod_cast hr
      rw [decide_eq_false h, if_neg (by simp)]
      refine ⟨(div_lt_div_iff_of_pos_right hp).2 (by nlinarith [pi_pos]), ?_⟩
      rw [div_lt_iff₀ hp]
      nlinarith [pi_pos]
  rw [← d.loopClass_walk hf ha hfa (hit d.p (d.q % d.p).toNat d.a.toNat) he (-(2 * π))
    (y := y) rfl (d.isAccess_linePoint hf hfree hfa _) (d.isAccess_linePoint hf hfa hfa _)]
  have hshift : (d.coreLoop hf (d.p : ℤ)).trans
      (d.accessClass hf (d.isAccess_linePoint hf hfree hfa (-(2 * π))) (y := y) rfl) =
      d.accessClass hf (d.isAccess_linePoint hf hfa hfa (-(2 * π))) (y := y) rfl := by
    have hacc : d.IsAccess f (a - 2 * π * d.p / d.p + 2 * π * (d.p : ℤ) / d.p)
        (linePoint a 0) := by
      rw [show a - 2 * π * d.p / d.p + 2 * π * (d.p : ℤ) / d.p = a by push_cast; ring]
      exact d.isAccess_linePoint hf hfa hfa 0
    rw [d.accessClass_deck hf (c' := linePoint a 0) (d.p : ℤ) (by
        simp only [linePoint]; push_cast; field_simp; ring) (by
        simp only [linePoint, deck]
        rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
        refine ⟨-d.q, ?_⟩
        have hp' : (d.p : ℂ) ≠ 0 := by exact_mod_cast d.p_pos.ne'
        push_cast
        field_simp
        ring) (d.isAccess_linePoint hf hfree hfa _) hacc (y := y) rfl hy']
    refine (d.accessClass_congr hf (by push_cast; ring) rfl _
      (d.isAccess_linePoint hf hfa hfa 0) hy' hy').trans ?_
    have e := d.accessClass_linePoint_sub_two_pi hf hfa hfa 0 (y := y) hy'
      (by rw [zero_sub])
    exact e.symm.trans (d.accessClass_congr hf rfl (by rw [zero_sub]) _ _ _ _)
  rw [← hshift, ← inv_loopClass, loopClass_trans_left_one, loopClass_self, one_mul,
    d.fromPath_coreLoop hf, inv_mul_cancel]

end Datum

end FarFloer.LensBerge
