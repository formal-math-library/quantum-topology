import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups
import Canon.Topology.Instances.ProjectiveSpace

open CategoryTheory Limits Filter Topology Quaternion

noncomputable section

namespace OnePoint

variable {W K : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [ProperSpace W]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [ProperSpace K]

open scoped Classical in
def hopfMap (A : ℝ → W → K) (μ : K → K → K) (hA : Continuous fun p : ℝ × W => A p.1 p.2)
    (hμ : Continuous fun p : K × K => μ p.1 p.2) (hAn : ∀ c x, c ^ 2 + ‖x‖ ^ 2 ≤ ‖A c x‖ ^ 2)
    (hμn : ∀ a b, ‖μ a b‖ = ‖a‖ * ‖b‖) : C(OnePoint (W × K), OnePoint K) where
  toFun p := p.elim ∞ fun q => if q.2 = 0 then ∞ else
    ↑((‖q.2‖ ^ 2)⁻¹ • μ (A ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - 1) / 2) q.1) q.2)
  continuous_toFun := by
    have hc : ∀ c x, |c| ≤ ‖A c x‖ := fun c x =>
      abs_le_of_sq_le_sq (by nlinarith [hAn c x, sq_nonneg ‖x‖]) (norm_nonneg _)
    have hx : ∀ c x, ‖x‖ ≤ ‖A c x‖ := fun c x => (le_abs_self _).trans
      (abs_le_of_sq_le_sq (by nlinarith [hAn c x, sq_nonneg c]) (norm_nonneg _))
    have ha : Continuous fun q : W × K => A ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - 1) / 2) q.1 :=
      hA.comp (by fun_prop : Continuous fun q : W × K => ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - 1) / 2, q.1))
    have key : ∀ l : Filter (W × K), (∀ R : ℝ, ∀ᶠ q in l, q.2 ≠ 0 →
        R * ‖q.2‖ < ‖A ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - 1) / 2) q.1‖) →
        Tendsto (fun q : W × K => if q.2 = 0 then (∞ : OnePoint K) else
          ↑((‖q.2‖ ^ 2)⁻¹ • μ (A ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - 1) / 2) q.1) q.2)) l (𝓝 ∞) := by
      intro l h
      refine hasBasis_nhds_infty.tendsto_right_iff.2 fun C hC => ?_
      obtain ⟨R, hR⟩ := hC.2.isBounded.subset_closedBall 0
      filter_upwards [h R] with q hq
      by_cases hy : q.2 = 0
      · rw [if_pos hy]; exact Or.inr rfl
      · rw [if_neg hy]
        refine Or.inl ⟨_, fun hm => ?_, rfl⟩
        have h1 := mem_closedBall_zero_iff.1 (hR hm)
        have hy' : 0 < ‖q.2‖ := norm_pos_iff.2 hy
        rw [norm_smul, norm_inv, norm_pow, norm_norm, hμn, inv_mul_le_iff₀ (by positivity)] at h1
        nlinarith [mul_lt_mul_of_pos_right (hq hy) hy']
    refine (OnePoint.continuous_iff _).2
      ⟨key _ fun R => ?_, continuous_iff_continuousAt.2 fun q₀ => ?_⟩
    · rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (2 * |R| + 2)] with q hq _
      have h3 : ‖q‖ ^ 2 ≤ ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
        rw [Prod.norm_def]
        rcases le_total ‖q.1‖ ‖q.2‖ with h | h
        · rw [max_eq_right h]; nlinarith [sq_nonneg ‖q.1‖]
        · rw [max_eq_left h]; nlinarith [sq_nonneg ‖q.2‖]
      nlinarith [le_abs_self ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - 1) / 2),
        hc ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - 1) / 2) q.1,
        mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg q.2), abs_nonneg R,
        mul_le_mul_of_nonneg_left (norm_snd_le q) (abs_nonneg R),
        mul_nonneg (sub_nonneg.2 hq) (norm_nonneg q)]
    · have hP : Continuous fun q : W × K => μ (A ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - 1) / 2) q.1) q.2 :=
        hμ.comp (ha.prodMk continuous_snd)
      by_cases hy : q₀.2 = 0
      · refine (key _ fun R => ?_).mono_right (le_of_eq (congrArg 𝓝 (if_pos hy).symm))
        have h0 : 0 < ‖A ((‖q₀.1‖ ^ 2 + ‖q₀.2‖ ^ 2 - 1) / 2) q₀.1‖ := by
          rcases (norm_nonneg q₀.1).eq_or_lt with h | h
          · refine lt_of_lt_of_le ?_ (hc _ _)
            rw [← h, hy, norm_zero]; norm_num
          · exact h.trans_le (hx _ _)
        have hδ := div_pos (half_pos h0) (by positivity : (0 : ℝ) < |R| + 1)
        filter_upwards [ha.norm.continuousAt.eventually (lt_mem_nhds (half_lt_self h0)),
          (continuous_snd.norm.continuousAt (x := q₀)).eventually
            (gt_mem_nhds (show ‖q₀.2‖ < _ by rw [hy, norm_zero]; exact hδ))] with q h1 h2 _
        rw [lt_div_iff₀ (by positivity)] at h2
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg q.2), norm_nonneg q.2]
      · refine (continuous_coe.continuousAt.comp ((((continuous_snd.norm.pow 2).continuousAt).inv₀
          (pow_ne_zero 2 (norm_ne_zero_iff.2 hy))).smul hP.continuousAt)).congr ?_
        filter_upwards [continuous_snd.continuousAt.eventually_ne hy] with q hq
        exact (if_neg hq).symm

def fundamentalLoop : (d : ℕ) → GenLoop (Fin d) (sphere d) ∞
  | 0 => ⟨ContinuousMap.const _ ((0 : Fin 0 → ℝ) : sphere 0), fun _ ⟨i, _⟩ => i.elim0⟩
  | d + 1 => SymmetricSpectrum.stabilizationLoop (Y := sphere) (fun _ => ∞)
      (fun n x t => sphereSmash n 1 (x, t))
      (fun n => Continuous.continuousGeneratedBy (sphereSmash n 1).continuous) (fun _ _ => rfl)
      (fun _ x => by cases x <;> rfl) (fundamentalLoop d)

def sphereClass {k m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : (Fin k → ℝ) ≃ₜ X) (ψ : (Fin m → ℝ) ≃ₜ Y) (f : C(OnePoint X, OnePoint Y)) (hf : f ∞ = ∞) :
    HomotopyGroup (Fin k) (sphere m) ∞ :=
  ⟦⟨(ψ.symm.onePointCongr : C(OnePoint Y, sphere m)).comp
      (f.comp ((φ.onePointCongr : C(sphere k, OnePoint X)).comp (fundamentalLoop k).1)),
    fun t ht => by
      show ψ.symm.onePointCongr (f (φ.onePointCongr ((fundamentalLoop k).1 t))) = ∞
      rw [(fundamentalLoop k).2 t ht]
      exact congrArg ψ.symm.onePointCongr hf⟩⟧

def hopfDomainHomeomorph (k : ℕ) {m : ℕ} {Z : Type*} [TopologicalSpace Z]
    (e : (Fin m → ℝ) ≃ₜ Z) : (Fin (k + m) → ℝ) ≃ₜ EuclideanSpace ℝ (Fin k) × Z :=
  (Fin.appendHomeomorph k m).symm.trans
    ((EuclideanSpace.equiv (Fin k) ℝ).toHomeomorph.symm.prodCongr e)

end OnePoint

def Complex.hopfMap : C(OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ), OnePoint ℂ) :=
  OnePoint.hopfMap (fun c x => (c : ℂ) + (x 0 : ℂ) * Complex.I) (fun a b => a * star b)
    ((Complex.continuous_ofReal.comp continuous_fst).add ((Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)).mul continuous_const))
    (continuous_fst.mul (continuous_star.comp continuous_snd))
    (fun c x => le_of_eq (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      sq_abs, Complex.sq_norm, Complex.normSq_add_mul_I]))
    (fun a b => by rw [norm_mul, _root_.norm_star])

abbrev Quaternion.ofCoords (a₀ a₁ a₂ a₃ : ℝ) : ℍ[ℝ] := ⟨a₀, a₁, a₂, a₃⟩

def Quaternion.hopfMap : C(OnePoint (EuclideanSpace ℝ (Fin 3) × ℍ[ℝ]), OnePoint ℍ[ℝ]) :=
  have hq (a b c d : ℝ) : ‖ofCoords a b c d‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    rw [sq, ← normSq_eq_norm_mul_self, normSq_def']
  OnePoint.hopfMap (fun c x => ofCoords c (x 0) (x 1) (x 2)) (fun a b => a * star b)
    (by
      have h (i : Fin 3) : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i :=
        (PiLp.continuous_apply 2 _ i).comp continuous_snd
      have h₀ := h 0; have h₁ := h 1; have h₂ := h 2
      have hc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.1 := continuous_fst
      have hA : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
          ofCoords p.1 (p.2 0) (p.2 1) (p.2 2) :=
        linearIsometryEquivTuple.symm.continuous.comp ((PiLp.continuous_toLp 2 _).comp
          (show Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ![p.1, p.2 0, p.2 1, p.2 2]
            from continuous_pi fun i => by
              fin_cases i <;> simpa only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
                Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val]))
      exact hA)
    (continuous_fst.mul (continuous_star.comp continuous_snd))
    (fun c x => le_of_eq (by
      rw [hq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, add_assoc]))
    (fun a b => by rw [norm_mul, norm_star])

def Octonion.hopfMap : C(OnePoint (EuclideanSpace ℝ (Fin 7) × Octonion), OnePoint Octonion) :=
  haveI : ProperSpace Octonion := inferInstanceAs (ProperSpace (WithLp 2 (ℍ[ℝ] × ℍ[ℝ])))
  have hn (a b : ℍ[ℝ]) : ‖mk a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 (mk a b)
  have hn₄ (a b c d : ℝ) : ‖Quaternion.ofCoords a b c d‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    rw [sq, ← normSq_eq_norm_mul_self, normSq_def']
  have hmk : Continuous fun ab : ℍ[ℝ] × ℍ[ℝ] => mk ab.1 ab.2 := WithLp.prod_continuous_toLp 2 _ _
  have hf : Continuous fst := WithLp.continuous_fst 2 _ _
  have hs : Continuous snd := WithLp.continuous_snd 2 _ _
  have h (i : Fin 7) : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 7) => p.2 i :=
    (PiLp.continuous_apply 2 _ i).comp continuous_snd
  have hq (a b c d : ℝ × EuclideanSpace ℝ (Fin 7) → ℝ) (ha : Continuous a) (hb : Continuous b)
      (hc : Continuous c) (hd : Continuous d) :
      Continuous fun p => Quaternion.ofCoords (a p) (b p) (c p) (d p) :=
    linearIsometryEquivTuple.symm.continuous.comp ((PiLp.continuous_toLp 2 _).comp
      (show Continuous fun p => ![a p, b p, c p, d p] from continuous_pi fun i => by
        fin_cases i <;> simpa only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]))
  OnePoint.hopfMap (fun c x => mk (Quaternion.ofCoords c (x 0) (x 1) (x 2))
      (Quaternion.ofCoords (x 3) (x 4) (x 5) (x 6))) (fun a b => a * star b)
    (hmk.comp ((hq _ _ _ _ continuous_fst (h 0) (h 1) (h 2)).prodMk
      (hq _ _ _ _ (h 3) (h 4) (h 5) (h 6))))
    (hmk.comp ((((hf.comp continuous_fst).mul ((hf.comp continuous_snd).star)).sub
      (((hs.comp continuous_snd).neg.star).mul (hs.comp continuous_fst))).prodMk
      (((hs.comp continuous_snd).neg.mul (hf.comp continuous_fst)).add
        ((hs.comp continuous_fst).mul (hf.comp continuous_snd).star.star))))
    (fun c x => le_of_eq (by
      rw [hn, hn₄, hn₄, EuclideanSpace.norm_sq_eq, Fin.sum_univ_seven]
      simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, add_assoc]))
    (fun p q => by
      have hn' (r : Octonion) : ‖r‖ ^ 2 = normSq r.fst + normSq r.snd := by
        have := hn r.fst r.snd
        rw [sq ‖r.fst‖, sq ‖r.snd‖, ← normSq_eq_norm_mul_self, ← normSq_eq_norm_mul_self] at this
        exact this
      have e : ‖p * star q‖ ^ 2 = (‖p‖ * ‖q‖) ^ 2 := by
        rw [mul_pow, hn', hn', hn']
        change normSq (p.fst * star q.fst - star (-q.snd) * p.snd) +
          normSq (-q.snd * p.fst + p.snd * star (star q.fst)) = _
        simp only [normSq_def']
        simp only [star_neg, neg_mul, sub_neg_eq_add, re_add, re_mul, re_star, imI_star, mul_neg,
          imJ_star, imK_star, imI_add, imI_mul, imJ_add, imJ_mul, imK_add, imK_mul, star_star,
          re_neg, neg_sub, imI_neg, imJ_neg, neg_add_rev, imK_neg]
        ring
      rw [← Real.sqrt_sq (norm_nonneg (p * star q)), e, Real.sqrt_sq (by positivity)])

def Complex.coordHomeomorph : (Fin 2 → ℝ) ≃ₜ ℂ :=
  Homeomorph.finTwoArrow.trans Complex.equivRealProdCLM.toHomeomorph.symm

def Quaternion.coordHomeomorph : (Fin 4 → ℝ) ≃ₜ ℍ[ℝ] :=
  (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph.symm.trans
    linearIsometryEquivTuple.toHomeomorph.symm

def Octonion.coordHomeomorph : (Fin 8 → ℝ) ≃ₜ Octonion :=
  (Fin.appendHomeomorph 4 4).symm.trans
    ((Quaternion.coordHomeomorph.prodCongr Quaternion.coordHomeomorph).trans
      (WithLp.homeomorphProd 2 _ _).symm)

namespace SymmetricSpectrum.stableStem

def eta : stableStem 1 :=
  colimit.ι (stableStemLevels 1) 0 (Additive.ofMul (OnePoint.sphereClass
    (OnePoint.hopfDomainHomeomorph 1 Complex.coordHomeomorph) Complex.coordHomeomorph
    Complex.hopfMap rfl))

def nu : stableStem 3 :=
  colimit.ι (stableStemLevels 3) 2 (Additive.ofMul (OnePoint.sphereClass
    (OnePoint.hopfDomainHomeomorph 3 Quaternion.coordHomeomorph) Quaternion.coordHomeomorph
    Quaternion.hopfMap rfl))

def sigma : stableStem 7 :=
  colimit.ι (stableStemLevels 7) 6 (Additive.ofMul (OnePoint.sphereClass
    (OnePoint.hopfDomainHomeomorph 7 Octonion.coordHomeomorph) Octonion.coordHomeomorph
    Octonion.hopfMap rfl))

end SymmetricSpectrum.stableStem
