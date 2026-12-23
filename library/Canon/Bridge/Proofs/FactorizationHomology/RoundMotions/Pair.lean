/-
The two halves of the round disc and the two half-planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Alexander
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Beside

/-!
# Configurations of round discs and standard embeddings

Read on planes, renumberings are renumberings, forgetting is the unit, the full turn is the
rotation, and the two halves of a disc are joined by a tame axial family to the two half-planes.

## Main definitions

* `FactorizationHomology.Bridge.pairFamily`: the family from the two halves to the half-planes.

## Main results

* `FactorizationHomology.Bridge.spreadConfig_drop_zero`, `spreadConfig_fullTurn`,
  `spreadConfig_halfTurn`
* `FactorizationHomology.Bridge.spreadConfig_beside`
-/

universe u

open CategoryTheory Set Topology
open scoped unitInterval ContDiff Real

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {m n r : ℕ}

/-- A smooth map that gives an embedding after an embedding is one. -/
theorem IsPlaneEmbedding.of_comp {g h : ℂ → ℂ} (hg : IsPlaneEmbedding g) (hh : ContDiff ℝ ∞ h)
    (hgh : IsPlaneEmbedding (g ∘ h)) : IsPlaneEmbedding h where
  contDiff := hh
  injective _ _ e := hgh.injective (congrArg g e :)
  det_pos z := by
    have h1 := hgh.det_pos z
    rw [fderiv_comp z (hg.differentiable _) (hh.differentiable (by simp) _)] at h1
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h1
    exact pos_of_mul_pos_right h1 (hg.det_pos _).le

theorem spreadMap_zero_one : spreadMap 0 1 = id :=
  funext fun v => isPlaneEmbedding_squeeze_one.injective (by
    rw [squeeze_spreadMap one_ne_zero (by simp)]
    simp)

theorem squeeze_re_sign {z : ℂ} : ((squeeze 1 z).re < 0 ↔ z.re < 0) ∧
    (0 < (squeeze 1 z).re ↔ 0 < z.re) := by
  have h : 0 < (√(1 + ‖z‖ ^ 2))⁻¹ := by positivity
  have e : (squeeze 1 z).re = (√(1 + ‖z‖ ^ 2))⁻¹ * z.re := by simp [squeeze]
  rw [e]
  exact ⟨⟨fun h' => neg_of_mul_neg_right h' h.le, mul_neg_of_pos_of_neg h⟩,
    ⟨fun h' => pos_of_mul_pos_right h' h.le, mul_pos h⟩⟩

theorem re_spreadMap_half (v : ℂ) :
    (spreadMap (-1 / 2) (1 / 2) v).re < 0 ∧ 0 < (spreadMap (1 / 2) (1 / 2) v).re := by
  have hs := (Complex.abs_re_le_norm _).trans_lt (norm_squeeze_one_lt v)
  have h1 := squeeze_spreadMap (a := (-1 / 2 : ℂ)) (w := (1 / 2 : ℂ)) (by norm_num) (by norm_num) v
  have h2 := squeeze_spreadMap (a := (1 / 2 : ℂ)) (w := (1 / 2 : ℂ)) (by norm_num) (by norm_num) v
  refine ⟨squeeze_re_sign.1.1 ?_, squeeze_re_sign.2.1 ?_⟩
  · rw [h1]
    simp
    linarith [abs_lt.1 hs]
  · rw [h2]
    simp
    linarith [abs_lt.1 hs]

/-! ### The two halves and the half-planes -/

/-- The two halves read in the coordinates of the two half-planes. -/
def halfMap : Fin 2 → ℂ → ℂ :=
  ![fun v => ((-Real.log (-(spreadMap (-1 / 2) (1 / 2) v).re) : ℝ) : ℂ) +
      ((spreadMap (-1 / 2) (1 / 2) v).im : ℂ) * Complex.I,
    fun v => ((Real.log (spreadMap (1 / 2) (1 / 2) v).re : ℝ) : ℂ) +
      ((spreadMap (1 / 2) (1 / 2) v).im : ℂ) * Complex.I]

theorem contDiff_halfMap (i : Fin 2) : ContDiff ℝ ∞ (halfMap i) := by
  have h1 := (isPlaneEmbedding_spreadMap (a := (-1 / 2 : ℂ)) (w := (1 / 2 : ℂ)) (by norm_num)
    (by norm_num)).contDiff
  have h2 := (isPlaneEmbedding_spreadMap (a := (1 / 2 : ℂ)) (w := (1 / 2 : ℂ)) (by norm_num)
    (by norm_num)).contDiff
  fin_cases i
  · exact (Complex.ofRealCLM.contDiff.comp (((Complex.reCLM.contDiff.comp h1).neg.log fun v =>
      (neg_pos.2 (re_spreadMap_half v).1).ne').neg)).add
      ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp h1)).mul contDiff_const)
  · exact (Complex.ofRealCLM.contDiff.comp ((Complex.reCLM.contDiff.comp h2).log fun v =>
      (re_spreadMap_half v).2.ne')).add
      ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp h2)).mul contDiff_const)

theorem mulMap_halfMap (i : Fin 2) (v : ℂ) :
    complexMap mulMap i (halfMap i v) =
      complexMap (spreadConfig (Canon.DiscConfiguration.pair 0)) i v := by
  rw [complexMap_spreadConfig, mulMap, complexMap_strips]
  fin_cases i
  · have h := (re_spreadMap_half v).1
    apply Complex.ext <;> simp [halfMap, Canon.DiscConfiguration.pair]
    rw [one_div] at h
    rw [Complex.exp_ofReal_re, Real.exp_log_eq_abs h.ne, abs_of_neg h, neg_neg]
  · have h := (re_spreadMap_half v).2
    apply Complex.ext <;> simp [halfMap, Canon.DiscConfiguration.pair]
    rw [one_div] at h
    rw [Complex.exp_ofReal_re, Real.exp_log h]

theorem isAxial_mulMap : IsAxial mulMap := by
  refine isAxial_strips _ _ _ monotone_const fun i i' h _ x y => ?_
  obtain ⟨rfl, rfl⟩ := fin_two_lt h
  exact (IncreasingMap.negExp_neg x).trans (IncreasingMap.exp_pos y)

theorem isAxial_spreadConfig_pair : IsAxial (spreadConfig (Canon.DiscConfiguration.pair 0)) := by
  refine isAxial_spreadConfig _ (fun a b _ => le_of_eq (Subsingleton.elim (α := Fin 1) _ _))
    ![-1 / 2, 1 / 2] ![1 / 2, 1 / 2] (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i i' h _ => ?_
  · fin_cases i <;> simp [Canon.DiscConfiguration.pair]
  · fin_cases i <;> simp [Canon.DiscConfiguration.pair]
  · fin_cases i <;> norm_num
  · obtain ⟨rfl, rfl⟩ := fin_two_lt h
    norm_num

theorem isPlaneEmbedding_halfMap (i : Fin 2) : IsPlaneEmbedding (halfMap i) := by
  refine (isPlaneEmbedding_complexMap mulMap i).of_comp (contDiff_halfMap i) ?_
  rw [show complexMap mulMap i ∘ halfMap i =
    complexMap (spreadConfig (Canon.DiscConfiguration.pair 0)) i from funext (mulMap_halfMap i)]
  exact isPlaneEmbedding_complexMap _ i

theorem exists_pairFamily : ∃ H : I → PlanesEmbedding 2 1, IsTame H ∧ (∀ t, IsAxial (H t)) ∧
    H 0 = spreadConfig (Canon.DiscConfiguration.pair 0) ∧ H 1 = mulMap := by
  set h := diagonalEmbedding halfMap isPlaneEmbedding_halfMap
  have him : ∀ i (x : ℝ), (halfMap i x).im = 0 := fun i x => by
    have h := congrArg Complex.im (mulMap_halfMap i x)
    rw [isAxial_spreadConfig_pair.im_eq_zero, mulMap, complexMap_strips] at h
    simpa using h
  have hax : IsAxial h := isAxial_diagonalEmbedding _ _ him fun i x y hxy => by
    have h := isAxial_spreadConfig_pair.strictMono i hxy
    simp only [← mulMap_halfMap, mulMap, complexMap_strips, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero] at h
    exact ((![IncreasingMap.negExp, IncreasingMap.exp] : Fin 2 → IncreasingMap) i).strictMono
      |>.lt_iff_lt.1 h
  obtain ⟨H, hH, hA, h0, h1⟩ := exists_axial_path_comp h hax rfl isAxial_mulMap
  refine ⟨H, hH, hA, h0.trans (eq_of_complexMap (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
    fun i z => ?_), h1⟩
  rw [complexMap_comp, Function.comp_apply, complexMap_diagonalEmbedding]
  exact mulMap_halfMap i z

/-- The tame axial family from the two halves of a disc to the two half-planes. -/
def pairFamily : I → PlanesEmbedding 2 1 :=
  exists_pairFamily.choose

theorem isTame_pairFamily : IsTame pairFamily :=
  exists_pairFamily.choose_spec.1

theorem isAxial_pairFamily (t : I) : IsAxial (pairFamily t) :=
  exists_pairFamily.choose_spec.2.1 t

theorem pairFamily_zero : pairFamily 0 = spreadConfig (Canon.DiscConfiguration.pair 0) :=
  exists_pairFamily.choose_spec.2.2.1

theorem pairFamily_one : pairFamily 1 = mulMap :=
  exists_pairFamily.choose_spec.2.2.2

/-! ### Forgetting, renumbering and turning -/

theorem spreadConfig_drop_zero : spreadConfig (Canon.DiscConfiguration.drop 0) = unitMap :=
  PlanesEmbedding.ext' (funext fun i => i.elim0) (funext fun i => i.elim0)

theorem spreadConfig_relabel_swapFirst :
    spreadConfig (Canon.DiscConfiguration.relabel (Canon.swapFirst 0)) = swapMap := by
  refine eq_of_complexMap (funext fun i => ?_) fun i z => ?_
  · fin_cases i <;> rfl
  · rw [complexMap_spreadConfig, swapMap, complexMap_strips]
    simp [Canon.DiscConfiguration.relabel, spreadMap_zero_one, Complex.re_add_im]

theorem spreadMap_rotate {w : ℂ} (hw : ‖w‖ = 1) {a s : ℂ} (hs : s ≠ 0) (h : ‖a‖ + ‖s‖ ≤ 1)
    (v : ℂ) : w * spreadMap a s (w⁻¹ * v) = spreadMap (w * a) s v := by
  have h0 : w ≠ 0 := by intro e; simp [e] at hw
  refine isPlaneEmbedding_squeeze_one.injective ?_
  rw [squeeze_one_mul hw, squeeze_spreadMap hs h,
    squeeze_one_mul (by rw [norm_inv, hw, inv_one]),
    squeeze_spreadMap hs (by rwa [norm_mul, hw, one_mul])]
  field_simp

theorem spreadConfig_fullTurn (t : I) :
    spreadConfig ((Canon.DiscMotion.fullTurn 0).config t) = rotationIsotopy t := by
  refine eq_of_complexMap rfl fun i z => ?_
  rw [complexMap_spreadConfig, rotationIsotopy, complexMap_turn]
  refine isPlaneEmbedding_squeeze_one.injective ?_
  rw [squeeze_spreadMap ((Canon.DiscMotion.fullTurn 0).config t |>.scale_ne_zero i)
    ((Canon.DiscMotion.fullTurn 0).config t |>.inside i),
    squeeze_one_mul (Complex.norm_exp_ofReal_mul_I _)]
  fin_cases i
  simp [Canon.DiscMotion.fullTurn]

/-- The half turn of two round discs is the two halves, turned. -/
theorem spreadConfig_halfTurn (t : I) :
    spreadConfig ((Canon.DiscMotion.halfTurn 0).config t) =
      (turn 2 (-(π * t))).comp ((spreadConfig (Canon.DiscConfiguration.pair 0)).comp
        (turn 1 (π * t))) := by
  refine eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => ?_
  rw [complexMap_spreadConfig, complexMap_comp, Function.comp_apply, complexMap_turn,
    complexMap_comp, Function.comp_apply, complexMap_turn, complexMap_spreadConfig,
    show (turn 2 (-(π * t))).index i = i from rfl]
  have hw : ‖Complex.exp ((π * t : ℝ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [show Complex.exp (((-(π * t)) : ℝ) * Complex.I) = (Complex.exp ((π * t : ℝ) * Complex.I))⁻¹ by
    rw [← Complex.exp_neg]; push_cast; ring_nf]
  rw [spreadMap_rotate hw ((Canon.DiscConfiguration.pair 0).scale_ne_zero i)
    ((Canon.DiscConfiguration.pair 0).inside i)]
  fin_cases i <;>
    simp [Canon.DiscMotion.halfTurn, Canon.DiscConfiguration.pair] <;> ring_nf

/-- A configuration that keeps the further discs whole is read beside kept planes. -/
theorem spreadConfig_beside (c : Canon.DiscConfiguration m n)
    (c' : Canon.DiscConfiguration (r + m) (r + n))
    (hfirst : ∀ (i : Fin (r + m)) (h : (i : ℕ) < m), c'.target i = firstPlace r (c.target ⟨i, h⟩) ∧
      c'.centre i = c.centre ⟨i, h⟩ ∧ c'.scale i = c.scale ⟨i, h⟩)
    (hrest : ∀ (i : Fin (r + m)) (h : ¬(i : ℕ) < m), c'.target i = keptPlace n i h ∧
      c'.centre i = 0 ∧ c'.scale i = 1) :
    spreadConfig c' = besideEmbedding r (spreadConfig c) := by
  refine PlanesEmbedding.ext' (funext fun i => ?_) (funext fun i => ?_)
  · by_cases h : (i : ℕ) < m
    · show c'.target i = _
      rw [(hfirst i h).1]
      simp [besideEmbedding, spreadConfig, h]
    · show c'.target i = _
      rw [(hrest i h).1]
      simp [besideEmbedding, h]
  · by_cases h : (i : ℕ) < m
    · simp [besideEmbedding, spreadConfig, h, (hfirst i h).2.1, (hfirst i h).2.2]
    · simp [besideEmbedding, spreadConfig, h, (hrest i h).2.1, (hrest i h).2.2, spreadMap_zero_one]

end FactorizationHomology.Bridge

end
