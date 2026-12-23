import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CompletedVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ThickThin

/-!
# The region that an isometry moves little

For a nontrivial orientation-preserving element `a` of a uniformizing group the excess
`cosh d(a x, x) - 1` is a constant plus a multiple of a coordinate that a scaling of hyperbolic
space divides by four. The scaling divides the measure by four and commutes with the elements that
commute with `a`. So the region of small excess is, up to a null set, covered by the images of a
shell of excess under the iterates of the scaling, and the level sets of the excess are connected.

## Main definitions

* `Canon.UpperHalfSpace3.displacementExcess`
* `Canon.UpperHalfSpace3.baseHalving`, `Canon.UpperHalfSpace3.heightDoubling`

## Main results

* `Canon.IsUniformizingGroup.exists_scaling`
-/

noncomputable section

open MeasureTheory Set Topology
open scoped MatrixGroups ENNReal

namespace Canon

namespace UpperHalfSpace3

/-- How far an isometry moves a point: the hyperbolic cosine of the distance, less one. -/
def displacementExcess (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (p : UpperHalfSpace3) : ℝ :=
  Real.cosh (dist (e p) p) - 1

/-- The excess is continuous in the point. -/
theorem continuous_displacementExcess (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    Continuous (displacementExcess e) :=
  (Real.continuous_cosh.comp (e.continuous.dist continuous_id)).sub continuous_const

/-- The excess of a conjugate is the excess at the point carried back. -/
theorem displacementExcess_conj (g : SL(2, ℂ)) (A : SL(2, ℂ)) (p : UpperHalfSpace3) :
    displacementExcess (toIsometryEquiv (g * A * g⁻¹)) p =
      Real.cosh (dist (A • g⁻¹ • p) (g⁻¹ • p)) - 1 := by
  rw [displacementExcess, dist_conj_smul]

/-- Halving the base. -/
def baseHalving : UpperHalfSpace3 ≃ₜ UpperHalfSpace3 where
  toFun p := ⟨p.base / 2, p.height, p.height_pos⟩
  invFun p := ⟨p.base * 2, p.height, p.height_pos⟩
  left_inv _ := UpperHalfSpace3.ext (div_mul_cancel₀ _ two_ne_zero) rfl
  right_inv _ := UpperHalfSpace3.ext (mul_div_cancel_right₀ _ two_ne_zero) rfl
  continuous_toFun := continuous_mk (continuous_base.div_const _) continuous_height _
  continuous_invFun := continuous_mk (continuous_base.mul continuous_const) continuous_height _

/-- Doubling the height. -/
def heightDoubling : UpperHalfSpace3 ≃ₜ UpperHalfSpace3 where
  toFun p := ⟨p.base, 2 * p.height, mul_pos two_pos p.height_pos⟩
  invFun p := ⟨p.base, p.height / 2, div_pos p.height_pos two_pos⟩
  left_inv _ := UpperHalfSpace3.ext rfl (mul_div_cancel_left₀ _ two_ne_zero)
  right_inv _ := UpperHalfSpace3.ext rfl (mul_div_cancel₀ _ two_ne_zero)
  continuous_toFun := continuous_mk continuous_base (continuous_height.const_mul _) _
  continuous_invFun := continuous_mk continuous_base (continuous_height.div_const _) _

/-- The measure of the image under a map that is linear in Euclidean coordinates and multiplies
the heights by a constant. -/
theorem hyperbolicMeasure_image_of_linear {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hfe : MeasurableEmbedding f) (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    {c : ℝ} (hc : 0 < c) (hL : ∀ p, L p.toEuclidean = (f p).toEuclidean)
    (hh : ∀ p, (f p).height = c * p.height) {s : Set UpperHalfSpace3} (hs : MeasurableSet s) :
    hyperbolicMeasure (f '' s) = ENNReal.ofReal (|L.det| / c ^ 3) * hyperbolicMeasure s := by
  have hinj : InjOn L (toEuclidean '' s) := by
    rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ h
    rw [hL, hL] at h
    exact congrArg _ (hfe.injective (toEuclidean_injective h))
  have hts := measurableEmbedding_toEuclidean.measurableSet_image.2 hs
  rw [hyperbolicMeasure_apply hs, hyperbolicMeasure_apply (hfe.measurableSet_image.2 hs),
    show toEuclidean '' (f '' s) = L '' (toEuclidean '' s) by
      rw [← image_comp, ← image_comp]; exact image_congr fun p _ => (hL p).symm,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hts
      (fun x _ => L.hasFDerivWithinAt) hinj,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hts ?_
  rintro _ ⟨p, -, rfl⟩
  have hp := p.height_pos
  simp only [hL, show ∀ q : UpperHalfSpace3, q.toEuclidean 2 = q.height from fun _ => rfl, hh]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Halving the base divides the measure by four. -/
theorem hyperbolicMeasure_image_baseHalving {s : Set UpperHalfSpace3} (hs : MeasurableSet s) :
    hyperbolicMeasure (baseHalving '' s) = ENNReal.ofReal (1 / 4) * hyperbolicMeasure s := by
  rw [hyperbolicMeasure_image_of_linear baseHalving.measurableEmbedding
    (coordinateMap (1 / 2) 0 1 1) one_pos (fun p => by
      ext i
      fin_cases i <;> simp [coordinateMap_apply, baseHalving, toEuclidean] <;> ring)
    (fun p => (one_mul _).symm) hs, det_coordinateMap]
  norm_num

/-- Doubling the height divides the measure by four. -/
theorem hyperbolicMeasure_image_heightDoubling {s : Set UpperHalfSpace3} (hs : MeasurableSet s) :
    hyperbolicMeasure (heightDoubling '' s) = ENNReal.ofReal (1 / 4) * hyperbolicMeasure s := by
  rw [hyperbolicMeasure_image_of_linear heightDoubling.measurableEmbedding
    (coordinateMap 1 0 1 2) two_pos (fun p => by
      ext i
      fin_cases i <;> simp [coordinateMap_apply, heightDoubling, toEuclidean])
    (fun p => rfl) hs, det_coordinateMap]
  norm_num

end UpperHalfSpace3

open UpperHalfSpace3

/-- The reduction from the scaling coordinate `q` in a frame `g` to the statement about excess. -/
theorem exists_scaling_of_frame {G : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {a : G}
    (g : SL(2, ℂ)) (ψ : UpperHalfSpace3 ≃ₜ UpperHalfSpace3) (q : UpperHalfSpace3 → ℝ) {a₀ K : ℝ}
    (ha₀ : 0 ≤ a₀) (hK : 0 < K) (hq : ∀ p, 0 ≤ q p) (hψq : ∀ p, q (ψ p) = q p / 4)
    (hnull : hyperbolicMeasure {p | q p = 0} = 0)
    (hψμ : ∀ s, MeasurableSet s →
      hyperbolicMeasure (ψ '' s) = ENNReal.ofReal (1 / 4) * hyperbolicMeasure s)
    (hlevel : ∀ c, IsPreconnected {p | q p = c})
    (hexc : ∀ p, displacementExcess a.1 p = a₀ + K * q (g⁻¹ • p))
    (hcomm : ∀ b : G, Commute b a → ∀ p, g⁻¹ • b.1 (g • ψ p) = ψ (g⁻¹ • b.1 (g • p))) :
    ∃ (Ψ : UpperHalfSpace3 ≃ₜ UpperHalfSpace3) (N : Set UpperHalfSpace3),
      hyperbolicMeasure N = 0 ∧
      (∀ s, MeasurableSet s →
        hyperbolicMeasure (Ψ '' s) = ENNReal.ofReal (1 / 4) * hyperbolicMeasure s) ∧
      (∀ b : G, Commute b a → ∀ p, b.1 (Ψ p) = Ψ (b.1 p)) ∧
      (∀ S, IsPreconnected {p | displacementExcess a.1 p = S}) ∧
      ∀ S, ∀ p, displacementExcess a.1 p ≤ S → p ∈ N ∨
        ∃ (j : ℕ) (y : UpperHalfSpace3), (Ψ : UpperHalfSpace3 → UpperHalfSpace3)^[j] y = p ∧
          S / 4 ≤ displacementExcess a.1 y ∧ displacementExcess a.1 y ≤ S := by
  let Ψ : UpperHalfSpace3 ≃ₜ UpperHalfSpace3 :=
    ((Homeomorph.smul g⁻¹).trans ψ).trans (Homeomorph.smul g)
  have hsymm : ∀ p, q (g⁻¹ • Ψ.symm p) = 4 * q (g⁻¹ • p) := fun p => by
    have h := hψq (g⁻¹ • Ψ.symm p)
    rw [show ψ (g⁻¹ • Ψ.symm p) = g⁻¹ • Ψ (Ψ.symm p) from (inv_smul_smul g _).symm,
      Ψ.apply_symm_apply] at h
    linarith
  have hμsmul : ∀ (h : SL(2, ℂ)) (s : Set UpperHalfSpace3),
      hyperbolicMeasure ((fun p => h • p) '' s) = hyperbolicMeasure s := fun h s => by
    have := (measurePreserving_isometryEquiv (toIsometryEquiv h)).measure_preimage_emb
      (toIsometryEquiv h).toHomeomorph.measurableEmbedding ((fun p => h • p) '' s)
    rw [← this]
    exact congrArg _ ((MulAction.injective h).preimage_image s)
  refine ⟨Ψ, (fun p => g • p) '' {p | q p = 0}, by rw [hμsmul, hnull], fun s hs => ?_,
    fun b hb p => ?_, fun S => ?_, fun S p hp => ?_⟩
  · rw [show ⇑Ψ '' s = (fun p => g • p) '' (ψ '' ((fun p => g⁻¹ • p) '' s)) by
      rw [← image_comp, ← image_comp]; rfl, hμsmul,
      hψμ ((fun p => g⁻¹ • p) '' s)
        ((Homeomorph.smul g⁻¹).measurableEmbedding.measurableSet_image.2 hs), hμsmul]
  · show b.1 (g • ψ (g⁻¹ • p)) = g • ψ (g⁻¹ • b.1 p)
    rw [← inv_smul_eq_iff, hcomm b hb, smul_inv_smul]
  · rw [show {p | displacementExcess a.1 p = S} =
        (fun p => g • p) '' {p | q p = (S - a₀) / K} from ?_]
    · exact (hlevel _).image _ (continuous_const_smul g).continuousOn
    ext p
    simp only [mem_ofPred_eq, mem_image, hexc]
    constructor
    · exact fun h => ⟨g⁻¹ • p, by field_simp; linarith, smul_inv_smul g p⟩
    · rintro ⟨x, hx, rfl⟩
      rw [inv_smul_smul, hx]
      field_simp
      ring
  · rw [hexc] at hp
    by_cases h0 : q (g⁻¹ • p) = 0
    · exact .inl ⟨_, h0, smul_inv_smul g p⟩
    set x := K * q (g⁻¹ • p)
    have hx : 0 < x := mul_pos hK ((hq _).lt_of_ne' h0)
    -- the last iterate backwards that keeps the excess at most `S`
    have hiter : ∀ j : ℕ, K * q (g⁻¹ • (Ψ.symm : UpperHalfSpace3 → UpperHalfSpace3)^[j] p) =
        4 ^ j * x := fun j => by
      induction j with
      | zero => simp [x]
      | succ j ih => rw [Function.iterate_succ_apply', hsymm, pow_succ]; linarith
    have hex : ∃ j : ℕ, S - a₀ < 4 ^ (j + 1) * x := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((S - a₀) / x) (by norm_num : (1 : ℝ) < 4)
      refine ⟨j, ?_⟩
      rw [div_lt_iff₀ hx] at hj
      have : (0 : ℝ) < 4 ^ j * x := by positivity
      rw [pow_succ]
      linarith
    classical
    set j := Nat.find hex
    have hle : 4 ^ j * x ≤ S - a₀ := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, pow_zero, one_mul]; linarith
      · have := not_lt.1 (Nat.find_min hex (show j - 1 < j by omega))
        rwa [show j - 1 + 1 = j by omega] at this
    refine .inr ⟨j, (Ψ.symm : UpperHalfSpace3 → UpperHalfSpace3)^[j] p,
      (Function.LeftInverse.iterate Ψ.apply_symm_apply j) p, ?_, ?_⟩
    · rw [hexc, hiter]
      have := Nat.find_spec hex
      rw [pow_succ] at this
      linarith
    · rw [hexc, hiter]
      linarith

variable {G : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]

/-- A nontrivial element of a uniformizing group of Poincaré extensions has a scaling of
hyperbolic space that commutes with its centraliser, divides the measure by four and sweeps a
shell of its excess over the region of smaller excess; its levels of excess are connected. -/
theorem IsUniformizingGroup.exists_scaling (hG : IsUniformizingGroup G X)
    (hlift : ∀ γ : G, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {a : G} (ha : a ≠ 1) :
    ∃ (Ψ : UpperHalfSpace3 ≃ₜ UpperHalfSpace3) (N : Set UpperHalfSpace3),
      hyperbolicMeasure N = 0 ∧
      (∀ s, MeasurableSet s →
        hyperbolicMeasure (Ψ '' s) = ENNReal.ofReal (1 / 4) * hyperbolicMeasure s) ∧
      (∀ b : G, Commute b a → ∀ p, b.1 (Ψ p) = Ψ (b.1 p)) ∧
      (∀ S, IsPreconnected {p | displacementExcess a.1 p = S}) ∧
      ∀ S, ∀ p, displacementExcess a.1 p ≤ S → p ∈ N ∨
        ∃ (j : ℕ) (y : UpperHalfSpace3), (Ψ : UpperHalfSpace3 → UpperHalfSpace3)^[j] y = p ∧
          S / 4 ≤ displacementExcess a.1 y ∧ displacementExcess a.1 y ≤ S := by
  obtain ⟨g, ⟨α, hα, hag, hcen⟩ | ⟨hag, hcen⟩⟩ := hG.exists_centraliserFrame hlift ha
  · -- a dilation: the base over the height
    have hN : 0 < Complex.normSq α := Complex.normSq_pos.2 α.ne_zero
    have hK : 0 < Complex.normSq ((α : ℂ) ^ 2 - 1) / (2 * Complex.normSq α) := by
      refine div_pos (Complex.normSq_pos.2 fun h => hα ?_) (by positivity)
      have h2 := congrArg Complex.normSq (sub_eq_zero.1 h)
      rw [map_pow, map_one] at h2
      exact (pow_eq_one_iff_of_nonneg hN.le two_ne_zero).1 h2
    refine exists_scaling_of_frame g baseHalving
      (fun p => Complex.normSq p.base / p.height ^ 2)
      (a₀ := (Complex.normSq α - 1) ^ 2 / (2 * Complex.normSq α)) (by positivity) hK
      (fun p => div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)) (fun p => ?_) ?_
      (fun s => hyperbolicMeasure_image_baseHalving) (fun c => ?_) (fun p => ?_) fun b hb p => ?_
    · show Complex.normSq (p.base / 2) / p.height ^ 2 = _
      rw [map_div₀, Complex.normSq_ofNat]
      ring
    · refine measure_mono_null (fun p hp => ?_) hyperbolicMeasure_base_eq_zero
      rcases div_eq_zero_iff.1 (show Complex.normSq p.base / p.height ^ 2 = 0 from hp) with h | h
      · exact Complex.normSq_eq_zero.1 h
      · exact absurd h (pow_ne_zero 2 p.height_pos.ne')
    · rcases lt_or_ge c 0 with hc | hc
      · rw [show {p : UpperHalfSpace3 | Complex.normSq p.base / p.height ^ 2 = c} = ∅ from
          eq_empty_of_forall_notMem fun p hp => absurd hp
            (hc.trans_le (div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))).ne']
        exact isPreconnected_empty
      rw [show {p : UpperHalfSpace3 | Complex.normSq p.base / p.height ^ 2 = c} =
        range fun v : ℝ × ℝ => (⟨Real.sqrt c * Real.exp v.1 * Complex.exp (v.2 * Complex.I),
          Real.exp v.1, Real.exp_pos _⟩ : UpperHalfSpace3) from ?_]
      · exact isPreconnected_range (continuous_mk (by fun_prop) (by fun_prop) _)
      ext p
      simp only [mem_ofPred_eq, mem_range]
      constructor
      · intro hp
        refine ⟨(Real.log p.height, p.base.arg), UpperHalfSpace3.ext ?_
          (Real.exp_log p.height_pos)⟩
        have hn : Real.sqrt c * Real.exp (Real.log p.height) = ‖p.base‖ := by
          rw [Real.exp_log p.height_pos, ← hp, Real.sqrt_div (Complex.normSq_nonneg _),
            Real.sqrt_sq p.height_pos.le, div_mul_cancel₀ _ p.height_pos.ne', Complex.norm_def]
        show (Real.sqrt c : ℂ) * (Real.exp (Real.log p.height) : ℝ) * _ = _
        rw [← Complex.ofReal_mul, hn, Complex.norm_mul_exp_arg_mul_I]
      · rintro ⟨v, rfl⟩
        simp only [map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (Complex.exp _),
          Complex.norm_exp_ofReal_mul_I, Real.mul_self_sqrt hc]
        field_simp
    · rw [hag, displacementExcess_conj, cosh_dist_dilationMatrix_smul]
      have := (g⁻¹ • p).height_pos
      field_simp
      ring
    · obtain ⟨β, hβ⟩ := hcen b hb
      have h : ∀ x, g⁻¹ • b.1 (g • x) = dilationMatrix β • x := fun x => by
        rw [hβ, toIsometryEquiv_apply, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
      rw [h, h]
      ext1
      · show _ = (dilationMatrix β • p).base / 2
        rw [dilationMatrix_smul_base, dilationMatrix_smul_base]
        exact mul_div_assoc' _ _ _
      · show _ = (dilationMatrix β • p).height
        rw [dilationMatrix_smul_height, dilationMatrix_smul_height]
        rfl
  · -- a translation: the inverse square of the height
    refine exists_scaling_of_frame g heightDoubling (fun p => 1 / p.height ^ 2) (a₀ := 0) le_rfl
      (one_half_pos (α := ℝ)) (fun p => by positivity) (fun p => ?_) ?_
      (fun s => hyperbolicMeasure_image_heightDoubling) (fun c => ?_) (fun p => ?_) fun b hb p => ?_
    · show 1 / (2 * p.height) ^ 2 = _
      ring
    · rw [show {p : UpperHalfSpace3 | 1 / p.height ^ 2 = 0} = ∅ from
        eq_empty_of_forall_notMem fun p hp =>
          (div_pos one_pos (pow_pos p.height_pos 2)).ne' hp]
      exact measure_empty
    · rcases le_or_gt c 0 with hc | hc
      · rw [show {p : UpperHalfSpace3 | 1 / p.height ^ 2 = c} = ∅ from
          eq_empty_of_forall_notMem fun p hp => absurd (hp ▸ hc : 1 / p.height ^ 2 ≤ 0)
            (by have := p.height_pos; simp only [not_le]; positivity)]
        exact isPreconnected_empty
      rw [show {p : UpperHalfSpace3 | 1 / p.height ^ 2 = c} =
        range fun z : ℂ => (⟨z, (Real.sqrt c)⁻¹, by positivity⟩ : UpperHalfSpace3) from ?_]
      · exact isPreconnected_range (continuous_mk continuous_id continuous_const _)
      ext p
      simp only [mem_ofPred_eq, mem_range]
      constructor
      · intro hp
        refine ⟨p.base, UpperHalfSpace3.ext rfl ?_⟩
        show (Real.sqrt c)⁻¹ = p.height
        rw [← hp, one_div, Real.sqrt_inv, Real.sqrt_sq p.height_pos.le, inv_inv]
      · rintro ⟨z, rfl⟩
        rw [inv_pow, Real.sq_sqrt hc.le, one_div, inv_inv]
    · rw [hag, frameTranslation, displacementExcess_conj, cosh_dist_translationMatrix_smul]
      simp
      ring
    · obtain ⟨u, hu⟩ := hcen b hb
      have h : ∀ x, g⁻¹ • b.1 (g • x) = translationMatrix u • x := fun x => by
        rw [hu, inv_smul_frameTranslation, inv_smul_smul]
      rw [h, h]
      ext1
      · show _ = (translationMatrix u • p).base
        rw [translationMatrix_smul_base, translationMatrix_smul_base]
        rfl
      · show _ = 2 * (translationMatrix u • p).height
        rw [translationMatrix_smul_height, translationMatrix_smul_height]
        rfl

end Canon

end
