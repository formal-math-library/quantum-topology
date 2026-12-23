/-
The jet norms of the right hand side of the equation of the velocity.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.BracketTerm
import Canon.InstantonFloer.Closed.Proofs.Spectral.HessianEnd
import Canon.InstantonFloer.Closed.Proofs.Trajectory.GradientJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SystemConjugation

/-!
# The right hand side in the jet norms

The jet norms of the field of a form and of the form are comparable, and so are those of a field
and the sums of the powers of an extended Hessian on it.  The bracket with a connection plus the
derivative of the gradient grows in the first order like the root of the second orders, and
polynomially in the connection from the second order on.

## Main results

* `FarTopology.InstantonClosed.powerSum`: the sum of the norms of the powers.
* `FarTopology.InstantonClosed.exists_jetNorm_one_force_le`: the first order.
* `FarTopology.InstantonClosed.exists_jetNorm_force_le`: the orders from two on.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Powers

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The sum of the norms of the powers up to `n`. -/
def powerSum (T : End ℝ S) (n : ℕ) (u : S) : ℝ := ∑ j ∈ Finset.range (n + 1), ‖(T ^ j) u‖

/-- It is not negative. -/
theorem powerSum_nonneg (T : End ℝ S) (n : ℕ) (u : S) : 0 ≤ powerSum T n u :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- It bounds each of the powers. -/
theorem norm_pow_le_powerSum (T : End ℝ S) {j n : ℕ} (h : j ≤ n) (u : S) :
    ‖(T ^ j) u‖ ≤ powerSum T n u :=
  Finset.single_le_sum (f := fun j => ‖(T ^ j) u‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le h))

end Powers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

section Compare

variable {B : Form M} (hB : IsConnection B)

/-- The powers are bounded by the jet norms. -/
theorem exists_powerSum_le_jetNorm (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PairFields e,
    powerSum (extendedHessianEnd hB) n u ≤ C * jetNorm e.toFun n ⇑u := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hB
  choose C hC hC' using fun j => exists_norm_pow_le_jetNorm e.isFrame hY hD j
  refine ⟨∑ j ∈ Finset.range (n + 1), C j, Finset.sum_nonneg fun j _ => hC j, fun u => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => (hC' j u).trans (mul_le_mul_of_nonneg_left
    (jetNorm_mono (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) _) (hC j))

/-- The jet norms are bounded by the powers. -/
theorem exists_jetNorm_le_powerSum [T2Space M] (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PairFields e,
    jetNorm e.toFun n ⇑u ≤ C * powerSum (extendedHessianEnd hB) n u := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hB
  exact exists_jetNorm_le_sum_norm_pow e.isFrame hY hD inner_imaginarySymbol
    imaginarySymbol_clifford n

end Compare

/-- The jet norm of the field of a form is bounded by that of the form. -/
theorem exists_jetNorm_formField_le_formJet (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Form M)
    (hb : IsConnection b), jetNorm e.toFun m ⇑(formField e b hb) ≤ C * formJet e m b := by
  set N := ∑ k : Fin 4, ‖componentInclusion k‖
  have hN : ∀ k, ‖componentInclusion k‖ ≤ N := fun k => Finset.single_le_sum
    (f := fun k => ‖componentInclusion k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  refine ⟨N, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun b hb => ?_⟩
  have hs : ∀ (k : Fin 4) (a : Fin 3),
      ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues) ∞ fun x => componentInclusion k (b a x) := fun k a =>
    (componentInclusion k).contMDiff.comp (hb a).1
  have hle : ∀ (k : Fin 4) (a : Fin 3),
      jetNorm e.toFun m (fun x => componentInclusion k (b a x)) ≤ N * jetNorm e.toFun m (b a) :=
    fun k a => (jetNorm_clm_le e.isFrame (componentInclusion k) m (hb a).1).trans
      (mul_le_mul_of_nonneg_right (hN k) (jetNorm_nonneg _ _))
  rw [coe_formField, formJet, Fin.sum_univ_three, mul_add, mul_add]
  exact (jetNorm_add_le e.isFrame m ((hs 1 0).add (hs 2 1)) (hs 3 2)).trans (add_le_add
    ((jetNorm_add_le e.isFrame m (hs 1 0) (hs 2 1)).trans (add_le_add (hle 1 0) (hle 2 1)))
    (hle 3 2))

/-- The jet norm of a form is bounded by that of its field. -/
theorem exists_formJet_le_jetNorm_formField (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Form M)
    (hb : IsConnection b), formJet e m b ≤ C * jetNorm e.toFun m ⇑(formField e b hb) := by
  set pr : Fin 3 → imaginaryValues →L[ℝ] ℍ[ℝ] := fun a =>
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) a.succ).comp imaginaryValues.subtypeL
  refine ⟨∑ a, ‖pr a‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun b hb => ?_⟩
  rw [formJet, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  refine le_of_eq_of_le (congrArg _ (funext fun x => ?_))
    (jetNorm_clm_le e.isFrame (pr a) m (formField e b hb).contMDiff)
  show b a x = (formField e b hb x).1 a.succ
  rw [← pairVec_toPair, show toPair (formField e b hb) = (0, b) from toPair_ofPair _ _]
  fin_cases a <;> rfl

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The values of the field of a form. -/
theorem exists_norm_formField_apply_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Form M) (hb : IsConnection b)
    (R : ℝ), (∀ a x, ‖b a x‖ ≤ R) → ∀ x, ‖formField e b hb x‖ ≤ C * R := by
  refine ⟨‖componentInclusion 1‖ + ‖componentInclusion 2‖ + ‖componentInclusion 3‖, by positivity,
    fun b hb R hR x => ?_⟩
  rw [coe_formField, Pi.add_apply, Pi.add_apply, add_mul, add_mul]
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_) <;>
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hR _ x) (norm_nonneg _))

/-- The first order of a product of two bounded functions. -/
theorem jetNorm_one_bilin_le_sup {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (β : E₁ →L[ℝ] E₂ →L[ℝ] F) {f : M → E₁} {g : M → E₂} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, E₁) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, E₂) ∞ g) {R₁ R₂ : ℝ} (h₁ : ∀ x, ‖f x‖ ≤ R₁)
    (h₂ : ∀ x, ‖g x‖ ≤ R₂) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    jetNorm e.toFun 1 (fun x => β (f x) (g x)) ≤
      ‖β‖ * (R₁ * jetNorm e.toFun 1 g + R₂ * jetNorm e.toFun 1 f) := by
  have hi : ∀ i, meanNorm e.toFun (Manifold.frameDeriv e.toFun i fun x => β (f x) (g x)) ≤
      ‖β‖ * R₂ * meanNorm e.toFun (Manifold.frameDeriv e.toFun i f) +
        ‖β‖ * R₁ * meanNorm e.toFun (Manifold.frameDeriv e.toFun i g) := fun i => by
    have hdf := (contMDiff_frameDeriv' e.isFrame i hf).continuous
    have hdg := (contMDiff_frameDeriv' e.isFrame i hg).continuous
    rw [frameDeriv_bilin' β hf hg]
    refine (meanNorm_add_le e.isFrame ((β.continuous.comp hdf).clm_apply hg.continuous)
      ((β.continuous.comp hf.continuous).clm_apply hdg)).trans (add_le_add ?_ ?_)
    · exact meanNorm_le_mul e.isFrame hdf (by positivity) fun x => (β.le_opNorm₂ _ _).trans
        ((mul_le_mul_of_nonneg_left (h₂ x) (by positivity)).trans_eq (by ring))
    · exact meanNorm_le_mul e.isFrame hdg (by positivity) fun x => (β.le_opNorm₂ _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁ x) (norm_nonneg β))
          (norm_nonneg _))
  show meanNorm e.toFun _ + ∑ i, meanNorm e.toFun _ ≤ _
  refine (add_le_add (meanNorm_bilin_le_sup e.isFrame β hg.continuous h₁ hR₁)
    (Finset.sum_le_sum fun i _ => hi i)).trans ?_
  show _ ≤ ‖β‖ * (R₁ * (meanNorm e.toFun g + ∑ i, meanNorm e.toFun _) +
    R₂ * (meanNorm e.toFun f + ∑ i, meanNorm e.toFun _))
  simp only [mul_add, Finset.mul_sum, ← mul_assoc, Finset.sum_add_distrib]
  have h0 : 0 ≤ ‖β‖ * R₂ * meanNorm e.toFun f :=
    mul_nonneg (by positivity) ENNReal.toReal_nonneg
  linarith

variable [T2Space M] (P : PerturbationFamily e) (π : P.Element)

/-- The derivative of the gradient in the first order, by the roots of the second orders. -/
theorem exists_jetNorm_one_gradientDerivEnd_le (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {A v : Form M} (hA : IsConnection A) (hv : IsConnection v),
      jetNorm e.toFun 1 ⇑(formField e A hA) ≤ R → jetNorm e.toFun 1 ⇑(formField e v hv) ≤ R →
        jetNorm e.toFun 1 ⇑(gradientDerivEnd P π hA (formField e v hv)) ≤
          C * √((1 + jetNorm e.toFun 2 ⇑(formField e A hA)) *
            jetNorm e.toFun 2 ⇑(formField e v hv)) := by
  obtain ⟨Cg, hCg, hg⟩ := exists_formJet_one_gradientDeriv_le (P := P)
  obtain ⟨Ci, hCi, hi⟩ := exists_jetNorm_formField_le_formJet (e := e) 1
  obtain ⟨C1, hC1, h1⟩ := exists_formJet_le_jetNorm_formField (e := e) 1
  obtain ⟨C2, hC2, h2⟩ := exists_formJet_le_jetNorm_formField (e := e) 2
  set K := C1 * |R| * C2
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC1 (abs_nonneg R)) hC2
  refine ⟨Ci * (|Cg * P.norm π| * ((1 + √K) * √K)), by positivity, fun {A v} hA hv hA1 hv1 => ?_⟩
  have hbd : ∀ (b : Form M) (hb : IsConnection b), jetNorm e.toFun 1 ⇑(formField e b hb) ≤ R →
      √(formJet e 1 b * formJet e 2 b) ≤ √K * √(jetNorm e.toFun 2 ⇑(formField e b hb)) :=
    fun b hb hb1 => by
    rw [← Real.sqrt_mul hK]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_assoc (C1 * |R|)]
    exact mul_le_mul ((h1 b hb).trans (mul_le_mul_of_nonneg_left (hb1.trans (le_abs_self R)) hC1))
      (h2 b hb) (formJet_nonneg _ _) (mul_nonneg hC1 (abs_nonneg R))
  set a₂ := jetNorm e.toFun 2 ⇑(formField e A hA)
  have ha₂ : 0 ≤ a₂ := jetNorm_nonneg _ _
  rw [gradientDerivEnd_eq]
  refine (hi _ _).trans ?_
  rw [mul_assoc Ci]
  refine mul_le_mul_of_nonneg_left ?_ hCi
  rw [show toPair (formField e v hv) = (0, v) from toPair_ofPair _ _]
  refine (hg π A v hA hv).trans ?_
  rw [Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 1 + a₂)]
  have hone : 1 ≤ √(1 + a₂) := Real.one_le_sqrt.2 (by linarith)
  have hfac : 1 + √(formJet e 1 A * formJet e 2 A) ≤ (1 + √K) * √(1 + a₂) := by
    nlinarith [hbd A hA hA1, mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (by linarith : a₂ ≤ 1 + a₂)) (Real.sqrt_nonneg K)]
  refine (mul_le_mul (mul_le_mul (le_abs_self _) hfac (by positivity) (abs_nonneg _))
    (hbd v hv hv1) (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- **The right hand side in the first order.** -/
theorem exists_jetNorm_one_force_le (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {A v : Form M} (hA : IsConnection A) (hv : IsConnection v),
      (∀ a x, ‖A a x‖ ≤ R) → (∀ a x, ‖v a x‖ ≤ R) →
      jetNorm e.toFun 1 ⇑(formField e A hA) ≤ R → jetNorm e.toFun 1 ⇑(formField e v hv) ≤ R →
        jetNorm e.toFun 1 ⇑(Cylinder.bracketMap (formField e A hA) (formField e v hv) +
            gradientDerivEnd P π hA (formField e v hv)) ≤
          C * (1 + √((1 + jetNorm e.toFun 2 ⇑(formField e A hA)) *
            jetNorm e.toFun 2 ⇑(formField e v hv))) := by
  obtain ⟨Cf, hCf, hf⟩ := exists_norm_formField_apply_le (e := e)
  obtain ⟨Cg, hCg, hg⟩ := exists_jetNorm_one_gradientDerivEnd_le P π R
  refine ⟨‖Cylinder.hessianBracket‖ * (2 * (Cf * |R|) * |R|) + Cg, by positivity,
    fun {A v} hA hv hAR hvR hA1 hv1 => ?_⟩
  set q := √((1 + jetNorm e.toFun 2 ⇑(formField e A hA)) * jetNorm e.toFun 2 ⇑(formField e v hv))
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  rw [FrameFields.coe_add, add_mul]
  refine (jetNorm_add_le e.isFrame 1 (Cylinder.bracketMap (formField e A hA)
    (formField e v hv)).contMDiff (gradientDerivEnd P π hA _).contMDiff).trans (add_le_add ?_ ?_)
  · refine (jetNorm_one_bilin_le_sup (e := e) Cylinder.hessianBracket
      (formField e A hA).contMDiff (formField e v hv).contMDiff
      (hf A hA |R| fun a x => (hAR a x).trans (le_abs_self R))
      (hf v hv |R| fun a x => (hvR a x).trans (le_abs_self R)) (by positivity) (by positivity)).trans
      (le_trans ?_ (le_mul_of_one_le_right (by positivity) (by linarith)))
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left (hv1.trans (le_abs_self R))
      (mul_nonneg hCf (abs_nonneg R)), mul_le_mul_of_nonneg_left (hA1.trans (le_abs_self R))
      (mul_nonneg hCf (abs_nonneg R))]
  · exact (hg hA hv hA1 hv1).trans (mul_le_mul_of_nonneg_left (by linarith) hCg)

/-- **The right hand side in the orders from two on.** -/
theorem exists_jetNorm_force_le [ConnectedSpace M] {n : ℕ} (hn : 2 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {A v : Form M} (hA : IsConnection A) (hv : IsConnection v),
      jetNorm e.toFun n ⇑(Cylinder.bracketMap (formField e A hA) (formField e v hv) +
          gradientDerivEnd P π hA (formField e v hv)) ≤
        C * (1 + jetNorm e.toFun n ⇑(formField e A hA)) ^ n *
          jetNorm e.toFun n ⇑(formField e v hv) := by
  obtain ⟨Cb, hCb, hb⟩ := exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin
    Cylinder.hessianBracket n hn
  obtain ⟨Cg, hCg, hg⟩ := exists_formJet_gradientDeriv_le (P := P) hn
  obtain ⟨Ci, hCi, hi⟩ := exists_jetNorm_formField_le_formJet (e := e) n
  obtain ⟨Co, hCo, ho⟩ := exists_formJet_le_jetNorm_formField (e := e) n
  refine ⟨Cb + Ci * (|Cg * P.norm π| * (1 + Co) ^ n * Co), by positivity, fun {A v} hA hv => ?_⟩
  set a := jetNorm e.toFun n ⇑(formField e A hA)
  set w := jetNorm e.toFun n ⇑(formField e v hv)
  have ha : 0 ≤ a := jetNorm_nonneg _ _
  have hw : 0 ≤ w := jetNorm_nonneg _ _
  rw [FrameFields.coe_add, add_mul, add_mul]
  refine (jetNorm_add_le e.isFrame n (Cylinder.bracketMap _ _).contMDiff
    (gradientDerivEnd P π hA _).contMDiff).trans (add_le_add ?_ ?_)
  · refine (hb _ (formField e A hA).contMDiff _ (formField e v hv).contMDiff).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hw) hCb
    exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) (by omega))
  · rw [gradientDerivEnd_eq]
    refine (hi _ _).trans ?_
    rw [mul_assoc Ci, mul_assoc Ci]
    refine mul_le_mul_of_nonneg_left ?_ hCi
    rw [show toPair (formField e v hv) = (0, v) from toPair_ofPair _ _]
    refine (hg π A v hA hv).trans ?_
    calc Cg * P.norm π * (1 + formJet e n A) ^ n * formJet e n v
        ≤ |Cg * P.norm π| * ((1 + Co) * (1 + a)) ^ n * (Co * w) := by
          refine mul_le_mul (mul_le_mul (le_abs_self _) (pow_le_pow_left₀
            (by linarith [formJet_nonneg (e := e) n A]) ?_ n) (pow_nonneg
            (by linarith [formJet_nonneg (e := e) n A]) n) (abs_nonneg _)) (ho v hv)
            (formJet_nonneg _ _) (by positivity)
          nlinarith [ho A hA]
      _ = _ := by rw [mul_pow]; ring

end FarTopology.InstantonClosed
