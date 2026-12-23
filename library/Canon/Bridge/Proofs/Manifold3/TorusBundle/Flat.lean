import Canon.Bridge.Proofs.Manifold3.TorusBundle.Motion
import Canon.Bridge.Proofs.Manifold3.TorusBundle.Pieces

/-!
# The clasped loops are the rings of the necklace

The clasped loops in the cover, each a graph over the angle about the centre of the disc, are
carried onto the rings of the necklace by the lifts of three families of pairs of loops: the loops
become planar, the factor across the plane becomes constant, and the angle is turned linearly.
The loops meet the centre of the disc only at angles that are not whole half turns, so the round
circle and infinity are never met.

## Main results

* `Canon.TorusNecklace.exists_isotopy_necklacePiece`.
-/

noncomputable section

open Real Set Function
open scoped ContDiff ComplexConjugate

namespace Canon.TorusNecklace

open HandleTarget (lift modulus shiftedLoop planarLoop planarFactor profile)
open SeifertHandle (liftTube)

variable {m : ℕ}

/-- The loop of a ring in the cover, over a pair of loops downstairs. -/
def liftLoop (m : ℕ) (Q : Fin 2 → ℝ → ℝ × ℂ) (k : Fin (2 * m)) (x : ℝ) : ℝ × ℂ :=
  ((((k : ℕ) : ℤ) - ((parity (k : ℕ) : ℕ) : ℝ) + (Q (parity (k : ℕ)) x).1) / m,
    (Q (parity (k : ℕ)) x).2)

private theorem exists_sub_parity (a : ℤ) : ∃ b : ℤ, a - (parity a : ℕ) = 2 * b := by
  rcases Int.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact ⟨b, by simp [parity, show Even a from ⟨b, hb⟩]; linarith⟩
  · exact ⟨b, by simp [parity, Int.not_even_iff_odd.2 ⟨b, hb⟩]; linarith⟩

/-- A family of pairs of loops, disjoint in the handle and meeting the centre of the disc at no
whole number of half turns, lifts to an isotopy in the cover. -/
theorem chartIsotopic_liftLoop [NeZero m] (Q : ℝ → Fin 2 → ℝ → ℝ × ℂ)
    (hQ : ∀ j, ContDiff ℝ ∞ (uncurry fun u => Q u j)) (hper : ∀ u j, Periodic (Q u j) 1)
    (hn : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j x, ‖(Q u j x).2‖ < 1)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j x, deriv (Q u j) x ≠ 0)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, ∀ a : ℤ, (Q u i s).2 = (Q u j t).2 →
      (Q u i s).1 = (Q u j t).1 + 2 * a → i = j ∧ ∃ b : ℤ, t = s + b)
    (hoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j x, (Q u j x).2 = 0 → ∀ a : ℤ, (Q u j x).1 ≠ a) :
    ChartIsotopic (liftLoop m (Q 0)) (liftLoop m (Q 1)) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  refine chartIsotopic_of_family (fun u => liftLoop m (Q u))
    (fun k => ((contDiff_const.add (contDiff_fst.comp (hQ _))).div_const _).prodMk
      (contDiff_snd.comp (hQ _))) fun u hu => ?_
  have hsm : ∀ j, ContDiff ℝ ∞ (Q u j) := fun j =>
    (hQ j).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun k => ((contDiff_const.add (contDiff_fst.comp (hsm _))).div_const _).prodMk
      (contDiff_snd.comp (hsm _)), fun k x => ?_, fun k x => ⟨hn u hu _ x, fun h0 he => ?_⟩,
    fun k x h => ?_, fun k l s t h1 h2 => ?_⟩
  · simp only [liftLoop, hper u _ x]
  · obtain ⟨i, hi⟩ := Circle.exp_eq_one.1 he
    refine hoff u hu _ x h0 (2 * i * m - (k : ℕ) + (parity (k : ℕ) : ℕ)) ?_
    have e : (liftLoop m (Q u) k x).1 = 2 * i :=
      mul_left_cancel₀ pi_ne_zero (by linear_combination hi)
    simp only [liftLoop] at e
    rw [div_eq_iff hm] at e
    push_cast at e ⊢
    linarith
  · have hD := (((hsm (parity (k : ℕ))).differentiable (by simp)) x).hasDerivAt
    have h1 := (((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x hD).const_add
      ((((k : ℕ) : ℤ) : ℝ) - ((parity (k : ℕ) : ℕ) : ℝ))).div_const (m : ℝ)
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x hD
    have e := (h1.prodMk h2).deriv
    change deriv (liftLoop m (Q u) k) x = _ at e
    rw [h] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e.symm
    exact hd u hu _ x (Prod.ext (by simpa [hm] using e1) e2)
  · obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 h2
    obtain ⟨b, hb⟩ := exists_sub_parity (k : ℕ)
    obtain ⟨c, hc⟩ := exists_sub_parity (l : ℕ)
    have hkl : (liftLoop m (Q u) k s).1 = (liftLoop m (Q u) l t).1 + 2 * i :=
      mul_left_cancel₀ pi_ne_zero (by linear_combination hi)
    have hb' : (((k : ℕ) : ℤ) : ℝ) - ((parity (k : ℕ) : ℕ) : ℝ) = 2 * b := by exact_mod_cast hb
    have hc' : (((l : ℕ) : ℤ) : ℝ) - ((parity (l : ℕ) : ℕ) : ℝ) = 2 * c := by exact_mod_cast hc
    simp only [liftLoop, hb', hc'] at hkl
    field_simp at hkl
    obtain ⟨hp, j, rfl⟩ := hsep u hu _ _ s t (c - b + i * m) h1 (by push_cast; linarith)
    refine ⟨?_, j, rfl⟩
    rw [hp, show (Q u (parity (l : ℕ)) (s + j)).1 = (Q u (parity (l : ℕ)) s).1 by
      simpa using congrArg Prod.fst ((hper u (parity (l : ℕ))).int_mul j s)] at hkl
    have hbc : b = c + i * m := by
      have : (b : ℝ) = c + i * m := by linarith
      exact_mod_cast this
    rw [hbc, hp] at hb
    have hk : ((k : ℕ) : ℤ) < 2 * m := by exact_mod_cast k.isLt
    have hl : ((l : ℕ) : ℤ) < 2 * m := by exact_mod_cast l.isLt
    obtain rfl : i = 0 := by
      have h1 : i * m < 1 * m := by linarith [Int.natCast_nonneg (l : ℕ)]
      have h2 : (-1) * (m : ℤ) < i * m := by linarith [Int.natCast_nonneg (k : ℕ)]
      have := lt_of_mul_lt_mul_right h1 (Int.natCast_nonneg m)
      have := lt_of_mul_lt_mul_right h2 (Int.natCast_nonneg m)
      omega
    exact Fin.ext (by omega)

/-- Where the sine and cosine agree, a planar loop is at no whole number of half turns. -/
private theorem diagonal_ne_int {σ p : ℝ} (h1 : 1 ≤ σ) (h2 : σ ^ 2 ≤ 2) (hp : p ^ 2 = 1 / 2)
    (a : ℤ) : 3 / 4 * (σ * p) ≠ a := by
  intro e
  have hsq : (a : ℝ) ^ 2 = 9 / 16 * σ ^ 2 * (1 / 2) := by rw [← e, ← hp]; ring
  have h0 : (0 : ℝ) < ((a ^ 2 : ℤ) : ℝ) := by push_cast; nlinarith
  have h3 : ((a ^ 2 : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith
  rw [Int.cast_lt] at h3
  have : (0 : ℤ) < a ^ 2 := by exact_mod_cast h0
  omega

private theorem sq_cos_of_eq_sin {θ : ℝ} (h : cos θ = sin θ) : sin θ ^ 2 = 1 / 2 := by
  have := sin_sq_add_cos_sq θ
  rw [h] at this
  linarith

/-- The planar loops meet the centre of the disc at no whole number of half turns. -/
theorem planarLoop_fst_ne_int {a : ℝ → ℝ} {α β : ℝ} (hpos : ∀ z, |z| ≤ 1 → 0 < a z)
    (h1 : 1 ≤ α + β) (h2 : (α + β) ^ 2 ≤ 2) (j : Fin 2) (x : ℝ)
    (hw : (planarLoop a α β j x).2 = 0) (b : ℤ) : (planarLoop a α β j x).1 ≠ b := by
  fin_cases j <;>
    simp [planarLoop, -Complex.ofReal_mul, -Complex.ofReal_sub] at hw ⊢
  · have e := sub_eq_zero.1 (hw.resolve_left (hpos _ (abs_sin_le_one _)).ne')
    intro hb
    refine diagonal_ne_int h1 h2 (sq_cos_of_eq_sin e) (-b) ?_
    rw [e] at hb
    push_cast
    linear_combination -hb
  · have e := (sub_eq_zero.1 (hw.resolve_left (hpos _ (abs_cos_le_one _)).ne')).symm
    intro hb
    refine diagonal_ne_int h1 h2 (sq_cos_of_eq_sin e) (b - 1) ?_
    rw [e] at hb
    push_cast
    linear_combination hb

variable [NeZero m]

/-- The loops become planar when they are pushed along the diagonal. -/
theorem chartIsotopic_liftLoop_shifted :
    ChartIsotopic (liftLoop m (shiftedLoop (1 / 4) 0)) (liftLoop m (shiftedLoop (1 / 4) 1)) := by
  have hε : (0 : ℝ) < 1 / 4 := by norm_num
  have hpos : ∀ j x, 0 < 1 / 4 * modulus j x := fun j x => mul_pos hε (HandleTarget.modulus_pos j x)
  have hsm : ∀ j, ContDiff ℝ ∞ (uncurry fun u => shiftedLoop (1 / 4) u j) := fun j => by
    have hl := (HandleTarget.contDiff_lift j).comp (contDiff_snd (E := ℝ) (F := ℝ))
    exact hl.prodMk (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      ((HandleTarget.contDiff_modulus j).comp contDiff_snd))).mul
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
          contDiff_const).cexp).add
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_fst.mul contDiff_const).mul
        (contDiff_const.mul hl).sin)).mul contDiff_const))
  refine chartIsotopic_liftLoop (fun u => shiftedLoop (1 / 4) u) hsm (fun u j x => ?_)
    (fun u hu j x => ?_) (fun u _ j x h => ?_) (fun u _ i j s t a h1 h2 => ?_)
    fun u _ j x h b => ?_
  · simp only [shiftedLoop, HandleTarget.periodic_exp_two_pi, HandleTarget.lift_periodic j x,
      HandleTarget.modulus_periodic j x]
  · refine lt_of_le_of_lt (norm_add_le _ _) ?_
    have hI : ‖(1 : ℂ) + Complex.I‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
    have hs : |u * ((1 / 4 : ℝ) / 4) * sin (π * lift j x)| ≤ 1 * (1 / 16) * 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu.1]
      gcongr
      exacts [hu.2, by norm_num, abs_sin_le_one _]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_pos (hpos j x)]
    nlinarith [HandleTarget.modulus_le j x, mul_le_mul hs hI (norm_nonneg _) (by norm_num)]
  · have hP : ContDiff ℝ ∞ (shiftedLoop (1 / 4) u j) :=
      (hsm j).comp (contDiff_const.prodMk contDiff_id)
    have hD := h ▸ (hP.differentiable (by simp) x).hasDerivAt
    have hl : HasDerivAt (lift j) 0 x :=
      (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x hD
    have hshift : HasDerivAt
        (fun z => ((u * ((1 / 4 : ℝ) / 4) * sin (π * lift j z) : ℝ) : ℂ) *
          (1 + Complex.I)) 0 x := by
      simpa using (((hl.const_mul π).sin.const_mul (u * ((1 / 4 : ℝ) / 4))).ofReal_comp).mul_const
        (1 + Complex.I)
    have hX := ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x hD).sub hshift
    exact HandleTarget.deriv_mul_exp_ne_zero
      (((contDiff_const (c := (1 / 4 : ℝ))).mul
        (HandleTarget.contDiff_modulus j)).differentiable (by simp) x).hasDerivAt
      (hpos j x).ne' (hX.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
        simp [shiftedLoop])) (by simp)
  · simp only [shiftedLoop] at h1 h2
    rw [show sin (π * lift i s) = sin (π * lift j t) by
      rw [h2, mul_add, show π * (2 * (a : ℝ)) = a * (2 * π) by ring, sin_add_int_mul_two_pi],
      add_left_inj] at h1
    obtain ⟨hm, b, rfl⟩ := HandleTarget.eq_of_mul_exp_eq (hpos _ _) (hpos _ _) h1
    rw [HandleTarget.lift_int] at h2
    rw [HandleTarget.modulus_int] at hm
    exact ⟨HandleTarget.eq_of_lift_eq h2 (mul_left_cancel₀ hε.ne' hm), b, rfl⟩
  · have e1 := congrArg Complex.re h
    have e2 := congrArg Complex.im h
    simp [shiftedLoop, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      -Complex.ofReal_mul] at e1 e2
    have hcs : cos (2 * π * x) = sin (2 * π * x) := by
      have e : (1 / 4 * modulus j x) * (cos (2 * π * x) - sin (2 * π * x)) = 0 := by
        linear_combination e1 - e2
      exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left (hpos j x).ne')
    have h2 := sq_cos_of_eq_sin hcs
    show lift j x ≠ b
    intro hb
    fin_cases j <;> simp [lift] at hb
    · refine diagonal_ne_int le_rfl (by norm_num) h2 (-b) ?_
      push_cast
      linear_combination -hb
    · refine diagonal_ne_int le_rfl (by norm_num) h2 (b - 1) ?_
      rw [hcs] at hb
      push_cast
      linear_combination hb

/-- The factor across the planes becomes constant. -/
theorem chartIsotopic_liftLoop_factor :
    ChartIsotopic (liftLoop m (planarLoop (planarFactor 1 (1 / 4) 0) 1 0))
      (liftLoop m (planarLoop (planarFactor 1 (1 / 4) 1) 1 0)) := by
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, |z| ≤ 1 → 0 < planarFactor 1 (1 / 4) u z :=
    fun u hu z hz => HandleTarget.planarFactor_pos one_pos (by norm_num) hu hz
  have hlt : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, planarFactor 1 (1 / 4) u z ≤ 1 / 4 := fun u hu z => by
    have h1 := HandleTarget.profile_le z
    have h3 := one_lt_sqrt_two
    have h4 : 1 / (4 * √2) ≤ 1 / 4 := by gcongr; linarith
    have h5 := pi_lt_d2
    unfold planarFactor
    nlinarith [hu.1, hu.2]
  have hsm : ∀ u, ContDiff ℝ ∞ (planarFactor 1 (1 / 4) u) := fun u =>
    (contDiff_const.mul (contDiff_const.mul HandleTarget.contDiff_profile)).add contDiff_const
  have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ => planarFactor 1 (1 / 4) q.1 q.2 :=
    ((contDiff_const.sub contDiff_fst).mul
      (contDiff_const.mul (HandleTarget.contDiff_profile.comp contDiff_snd))).add
      (contDiff_fst.mul contDiff_const)
  refine chartIsotopic_liftLoop (fun u => planarLoop (planarFactor 1 (1 / 4) u) 1 0) (fun j => ?_)
    (fun u j => HandleTarget.planarLoop_periodic _ _ _ j) (fun u hu j x => ?_)
    (fun u hu j x => ?_) (fun u hu => HandleTarget.planarLoop_separated (hpos u hu) (by norm_num)
      (by norm_num) (by norm_num) fun s c s' c' hs e1 e2 => ?_)
    fun u hu => planarLoop_fst_ne_int (hpos u hu) (by norm_num) (by norm_num)
  · have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => sin (2 * π * q.2) := by fun_prop
    have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => cos (2 * π * q.2) := by fun_prop
    fin_cases j
    · exact ((contDiff_const.mul ((contDiff_const.mul hs).add (contDiff_const.mul hc))).neg).prodMk
        (Complex.ofRealCLM.contDiff.comp ((ha.comp (contDiff_fst.prodMk hs)).mul (hc.sub hs)))
    · exact (contDiff_const.add
        (contDiff_const.mul ((contDiff_const.mul hc).add (contDiff_const.mul hs)))).prodMk
        ((Complex.ofRealCLM.contDiff.comp
          ((ha.comp (contDiff_fst.prodMk hc)).mul (hs.sub hc))).mul contDiff_const)
  · exact (HandleTarget.norm_planarLoop_snd_le (M := 1 / 4) (fun z hz =>
      (abs_of_pos (hpos u hu z hz)).trans_le (hlt u hu z)) j x).trans_lt (by norm_num)
  · refine HandleTarget.deriv_planarLoop_ne_zero (hsm u) (fun z h => ?_) j x
    obtain ⟨e1, e2⟩ := HandleTarget.deriv_planarLoop_zero
      ((hsm u).differentiable (by simp) _).hasDerivAt h
    simp only [one_mul, zero_mul, sub_zero] at e1
    rw [e1] at e2
    have hs : sin (2 * π * z) ≠ 0 := fun hs => by nlinarith [sin_sq_add_cos_sq (2 * π * z)]
    simp [hs] at e2
    exact (hpos u hu _ (abs_sin_le_one _)).ne' (by simpa [one_div] using e2)
  · obtain rfl : s = s' := by simpa using e1
    exact ⟨rfl, by simpa using mul_left_cancel₀ (hpos u hu s hs).ne' e2⟩

/-- The angle is turned to that of the ellipses. -/
theorem chartIsotopic_liftLoop_turn :
    ChartIsotopic (liftLoop m (planarLoop (fun _ => 1 / (4 * √2)) 1 0))
      (liftLoop m (planarLoop (fun _ => 1 / (4 * √2)) (1 / √2) (1 / √2))) := by
  have hb : (0 : ℝ) < 1 / (4 * √2) := by positivity
  have hle : 1 / (4 * √2) ≤ 1 / 4 := by gcongr; linarith [one_lt_sqrt_two]
  have h := chartIsotopic_liftLoop (m := m)
    (fun u => planarLoop (fun _ => 1 / (4 * √2)) ((1 - u) + u / √2) (u / √2)) (fun j => ?_)
    (fun u j => HandleTarget.planarLoop_periodic _ _ _ j)
    (fun u _ j x => (HandleTarget.norm_planarLoop_snd_le
      (fun z _ => (abs_of_pos hb).trans_le hle) j x).trans_lt (by norm_num))
    (fun u hu j x => ?_)
    (fun u hu => HandleTarget.planarLoop_separated (fun _ _ => hb)
      (HandleTarget.turn_coefficients hu).1 (HandleTarget.turn_coefficients hu).2.1
      (HandleTarget.turn_coefficients hu).2.2 fun s c s' c' _ e1 e2 => ?_)
    fun u hu => planarLoop_fst_ne_int (fun _ _ => hb) (HandleTarget.turn_coefficients hu).2.1
      (HandleTarget.turn_coefficients hu).2.2
  · simpa using h
  · have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => sin (2 * π * q.2) := by fun_prop
    have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => cos (2 * π * q.2) := by fun_prop
    have hα : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) + q.1 / √2 := by fun_prop
    have hβ : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 / √2 := by fun_prop
    fin_cases j
    · exact ((contDiff_const.mul ((hα.mul hs).add (hβ.mul hc))).neg).prodMk
        (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hc.sub hs)))
    · exact (contDiff_const.add (contDiff_const.mul ((hα.mul hc).add (hβ.mul hs)))).prodMk
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hs.sub hc))).mul contDiff_const)
  · refine HandleTarget.deriv_planarLoop_ne_zero contDiff_const (fun z h => ?_) j x
    obtain ⟨e1, e2⟩ := HandleTarget.deriv_planarLoop_zero (hasDerivAt_const _ _) h
    simp only [zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, hb.ne', false_or] at e2
    have hsum := (HandleTarget.turn_coefficients hu).2.1
    have hcos : cos (2 * π * z) = 0 := (mul_eq_zero.1
      (show ((1 - u) + u / √2 + u / √2) * cos (2 * π * z) = 0 by
        linear_combination e1 + u / √2 * e2)).resolve_left (by linarith)
    have h1 := sin_sq_add_cos_sq (2 * π * z)
    rw [show sin (2 * π * z) = 0 by linarith, hcos] at h1
    norm_num at h1
  · have e2' := mul_left_cancel₀ hb.ne' e2
    have hsum := (HandleTarget.turn_coefficients hu).2.1
    obtain rfl := sub_eq_zero.1 ((mul_eq_zero.1
      (show ((1 - u) + u / √2 + u / √2) * (s - s') = 0 by
        linear_combination e1 - u / √2 * e2')).resolve_left (by linarith))
    exact ⟨rfl, by linarith⟩

omit [NeZero m] in
/-- The round circle in space is the first coordinate circle. -/
theorem range_roundCircle : range roundCircle = necklacePiece m none := by
  ext p
  have hd := sqLength_add_one_pos p
  simp only [necklacePiece, mem_preimage, offCircle, mem_compl_iff, mem_ofPred_eq, not_not,
    Complex.ext_iff, SphereThree.secondCoord, toSphereThree, SphereThree.mk', Complex.zero_re,
    Complex.zero_im]
  simp [hd.ne', sub_eq_zero]
  constructor
  · rintro ⟨t, rfl⟩
    simp [roundCircle, sqLength, cos_sq_add_sin_sq]
  · rintro ⟨h2, h1⟩
    have hz : (⟨p 0, p 1⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
      simp [Submonoid.unitSphere, Complex.norm_def, Complex.normSq_mk]
      simp [sqLength, h2] at h1
      linarith
    obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨_, hz⟩
    refine ⟨t / (2 * π), ?_⟩
    have e : Complex.exp (t * Complex.I) = ⟨p 0, p 1⟩ := by
      rw [← Circle.coe_exp, ht]
    have e0 := congrArg Complex.re e
    have e1 := congrArg Complex.im e
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at e0 e1
    have ht' : 2 * π * (t / (2 * π)) = t := by field_simp
    ext i
    fin_cases i <;> simp [roundCircle, ht', e0, e1, h2]

/-- The last stage is the ring of the necklace. -/
theorem range_chartCurve_liftLoop (k : Fin (2 * m)) :
    range (chartCurve (liftLoop m (planarLoop (fun _ => 1 / (4 * √2)) (1 / √2) (1 / √2)) k)) =
      necklacePiece m (some k) := by
  set P := liftLoop m (planarLoop (fun _ => 1 / (4 * √2)) (1 / √2) (1 / √2)) k with hP
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hmem : ∀ x, P x ∈ axisDomain := fun x => by
    have hb : (0 : ℝ) < 1 / (4 * √2) := by positivity
    have hle : 1 / (4 * √2) ≤ 1 / 4 := by gcongr; linarith [one_lt_sqrt_two]
    have ht := HandleTarget.turn_coefficients (u := 1) ⟨zero_le_one, le_rfl⟩
    simp only [sub_self, zero_add] at ht
    refine ⟨(HandleTarget.norm_planarLoop_snd_le
      (fun z _ => (abs_of_pos hb).trans_le hle) _ x).trans_lt (by norm_num), fun h0 he => ?_⟩
    obtain ⟨i, hi⟩ := Circle.exp_eq_one.1 he
    refine planarLoop_fst_ne_int (fun _ _ => hb) ht.2.1 ht.2.2 _ x h0
      (2 * i * m - (k : ℕ) + (parity (k : ℕ) : ℕ)) ?_
    have e : (P x).1 = 2 * i := mul_left_cancel₀ pi_ne_zero (by linear_combination hi)
    simp only [hP, liftLoop] at e
    rw [div_eq_iff hm] at e
    push_cast at e ⊢
    linarith
  let z : ℝ → Circle := fun x => Circle.exp (-(2 * π * x + π / 4))
  have key : ∀ x, toSphereThree (chartCurve P x) =
      spherePoint (liftTube m (k : ℕ) (z x, 0)) := fun x => by
    obtain ⟨e1, e2⟩ := toSphereThree_chartPoint (hmem x)
    have hv : P x = ((π * (k : ℕ) + SeifertHandle.ringAlpha (k : ℕ) (z x, 0)) / (π * m),
        conj (shrinkPlane (liftTube m (k : ℕ) (z x, 0)).1)) := by
      have hu : ‖(liftTube m (k : ℕ) (z x, 0)).1‖ ≤ 3 := by
        have := SeifertHandle.norm_tube_fst_le (SeifertHandle.ringIndex ((k : ℕ) : ℤ)) (z x, 0)
        simp only [norm_zero, mul_zero, add_zero] at this
        show ‖(SeifertHandle.tube _ (z x, 0)).1‖ ≤ 3
        linarith
      have hsh : shrinkPlane (liftTube m (k : ℕ) (z x, 0)).1 =
          (liftTube m (k : ℕ) (z x, 0)).1 / 4 := by
        rw [shrinkPlane, min_eq_left (one_div_le_one_div_of_le (by positivity) (by linarith))]
        push_cast
        ring
      have hd : 1 / √2 = √2 / 2 := by
        rw [div_eq_div_iff (by positivity) two_ne_zero]; linarith
      have hd' : 1 / (4 * √2) = √2 / 8 := by
        rw [div_eq_div_iff (by positivity) (by norm_num)]; linarith
      have hre : (z x : ℂ).re = √2 / 2 * (cos (2 * π * x) - sin (2 * π * x)) := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_neg, cos_add, sin_pi_div_four,
          cos_pi_div_four]
        ring
      have him : (z x : ℂ).im = -(√2 / 2 * (sin (2 * π * x) + cos (2 * π * x))) := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_neg, sin_add, sin_pi_div_four,
          cos_pi_div_four]
        ring
      rw [hsh, map_div₀, Complex.conj_ofNat, hP, liftLoop, hd, hd']
      by_cases he : Even ((k : ℕ) : ℤ) <;>
        refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
        simp [parity, he, planarLoop, hre, him, liftTube, SeifertHandle.ringIndex,
          SeifertHandle.ringAlpha, SeifertHandle.tube, SeifertHandle.firstTube,
          SeifertHandle.exchange, -Complex.ofReal_mul, -Complex.ofReal_sub,
          -Complex.ofReal_neg] <;>
        field_simp <;> ring_nf
    have hang : Circle.exp (π * (P x).1) = (liftTube m (k : ℕ) (z x, 0)).2 := by
      rw [hv]
      exact congrArg Circle.exp (by push_cast; field_simp)
    rw [hang] at e2
    have hn : ‖conj (shrinkPlane (liftTube m (k : ℕ) (z x, 0)).1)‖ ≤ 1 := by
      rw [Complex.norm_conj]; exact (norm_shrinkPlane_lt _).le
    rw [show (P x).2 = conj (shrinkPlane (liftTube m (k : ℕ) (z x, 0)).1) from
      congrArg Prod.snd hv] at e1 e2
    exact SphereThree.ext_coord (e1.trans (firstCoord_exteriorPoint hn).symm)
      (e2.trans (secondCoord_exteriorPoint hn).symm)
  have hsurj : Surjective z := fun w => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    exact ⟨(-t - π / 4) / (2 * π), congrArg Circle.exp (by field_simp; ring)⟩
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨z x, (key x).symm⟩
  · rintro ⟨w, hw⟩
    obtain ⟨x, rfl⟩ := hsurj w
    exact ⟨x, toSphereThree_injective ((key x).trans hw)⟩

/-- The clasped loops are carried onto the rings of the necklace and the round circle onto the
first coordinate circle. -/
theorem exists_isotopy_necklacePiece (m : ℕ) [NeZero m] :
    ∃ ψ : AmbientIsotopy, ψ.toFun 1 '' range roundCircle = necklacePiece m none ∧
      ∀ k : Fin (2 * m), ψ.toFun 1 '' range (chartCurve
        (ringCurve (fun k x => ringPosition (k : Fin (2 * m)) x / m)
          (fun k x => ringDepth k x) k)) =
          necklacePiece m (some k) := by
  have e0 : ringCurve (fun k x => ringPosition (k : Fin (2 * m)) x / m)
      (fun k x => ringDepth k x) = liftLoop m (shiftedLoop (1 / 4) 0) := by
    funext k x
    refine Prod.ext rfl ?_
    simp [ringCurve, liftLoop, shiftedLoop, ringDepth, exp_log, HandleTarget.modulus_pos,
      -Complex.ofReal_exp]
    ring
  have e2 : shiftedLoop (1 / 4) 1 = planarLoop (planarFactor 1 (1 / 4) 0) 1 0 := by
    funext j x
    have hs := HandleTarget.profile_mul_self (sin (2 * π * x))
    have hc := HandleTarget.profile_mul_self (cos (2 * π * x))
    fin_cases j <;> refine Prod.ext (by simp [shiftedLoop, planarLoop, lift]) ?_
    · have hsin : sin (π * lift 0 x) = -(profile (sin (2 * π * x)) * sin (2 * π * x)) := by
        rw [hs, ← sin_neg]; simp [lift]; ring_nf
      apply Complex.ext <;>
        simp [shiftedLoop, planarLoop, planarFactor, modulus, hsin, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul, -Complex.ofReal_neg] <;> ring
    · have hsin : sin (π * lift 1 x) = -(profile (cos (2 * π * x)) * cos (2 * π * x)) := by
        rw [hc, ← sin_add_pi]
        show sin (π * (1 + 3 / 4 * cos (2 * π * x))) = _
        ring_nf
      apply Complex.ext <;>
        simp [shiftedLoop, planarLoop, planarFactor, modulus, hsin, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul, -Complex.ofReal_neg] <;> ring
  have e3 : planarFactor 1 (1 / 4) 1 = fun _ => 1 / (4 * √2) := by
    funext z; simp [planarFactor]
  obtain ⟨ψ, hO, hψ⟩ := (e0 ▸ chartIsotopic_liftLoop_shifted (m := m)).trans
    ((e2 ▸ (e3 ▸ chartIsotopic_liftLoop_factor)).trans chartIsotopic_liftLoop_turn)
  exact ⟨ψ, hO.trans range_roundCircle, fun k => (hψ k).trans (range_chartCurve_liftLoop k)⟩

end Canon.TorusNecklace

end
