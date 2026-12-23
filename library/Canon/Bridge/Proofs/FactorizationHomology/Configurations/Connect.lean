/-
Embeddings of planes in a plane are joined by tame paths.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Deformation
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Families

/-!
# Tame paths between embeddings of planes

Embeddings of planes in a plane are joined by tame paths: squeeze to small discs, dilate to the
derivatives at the origins, remove the antilinear parts, and move the planted configuration.

## Main results

* `FactorizationHomology.Bridge.TameJoined`: joined by a tame path, an equivalence relation.
* `FactorizationHomology.Bridge.tameJoined`: two embeddings of planes in a plane are so joined.
-/

universe u

open CategoryTheory Set Topology
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {l m n : ℕ}

/-- Two embeddings of planes are joined by a tame path. -/
def TameJoined (f g : PlanesEmbedding m n) : Prop :=
  ∃ H : I → PlanesEmbedding m n, IsTame H ∧ H 0 = f ∧ H 1 = g

namespace TameJoined

variable {f g h : PlanesEmbedding m n}

theorem symm : TameJoined f g → TameJoined g f := fun ⟨H, hH, h0, h1⟩ =>
  ⟨fun t => H (unitInterval.symm t), hH.comp_right unitInterval.continuous_symm, by simpa, by simpa⟩

theorem trans : TameJoined f g → TameJoined g h → TameJoined f h :=
  fun ⟨H, hH, h0, h1⟩ ⟨K, hK, k0, k1⟩ => ⟨transFamily H K, hH.trans hK (h1.trans k0.symm),
    (transFamily_zero H K).trans h0, (transFamily_one H K).trans k1⟩

end TameJoined

/-- A family of maps of `ℂ` with continuous derivatives gives a tame path. -/
theorem tameJoined_ofComplex (G : I → Fin m → ℂ → ℂ) (hG : ∀ t i, IsPlaneEmbedding (G t i))
    (ha : ∀ t i i', i < i' → ∀ z w, G t i z ≠ G t i' w)
    (hc : ∀ i, Continuous fun q : I × ℂ => G q.1 i q.2)
    (hd : ∀ i, Continuous fun q : I × ℂ => fderiv ℝ (G q.1 i) q.2) {g g' : Fin m → ℂ → ℂ}
    (h0 : G 0 = g) (h1 : G 1 = g') (hg : ∀ i, IsPlaneEmbedding (g i))
    (hag : ∀ i i', i < i' → ∀ z w, g i z ≠ g i' w) (hg' : ∀ i, IsPlaneEmbedding (g' i))
    (hag' : ∀ i i', i < i' → ∀ z w, g' i z ≠ g' i' w) :
    TameJoined (ofComplex g hg hag) (ofComplex g' hg' hag') := by
  subst h0 h1
  refine ⟨fun t => ofComplex (G t) (hG t) (ha t), ⟨fun _ _ _ => rfl, fun i => ?_, fun i => ?_⟩,
    rfl, rfl⟩
  · simp only [complexMap_ofComplex]
    exact hc i
  · simp only [complexMap_ofComplex]
    exact hd i

/-- A family that is smooth in the time and the point gives a tame path. -/
theorem tameJoined_of_contDiff (G : ℝ → Fin m → ℂ → ℂ)
    (hs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℂ => G q.1 i q.2)
    (hG : ∀ (t : I) i, IsPlaneEmbedding (G t i))
    (ha : ∀ (t : I) i i', i < i' → ∀ z w, G t i z ≠ G t i' w) {g g' : Fin m → ℂ → ℂ}
    (h0 : G 0 = g) (h1 : G 1 = g') (hg : ∀ i, IsPlaneEmbedding (g i))
    (hag : ∀ i i', i < i' → ∀ z w, g i z ≠ g i' w) (hg' : ∀ i, IsPlaneEmbedding (g' i))
    (hag' : ∀ i i', i < i' → ∀ z w, g' i z ≠ g' i' w) :
    TameJoined (ofComplex g hg hag) (ofComplex g' hg' hag') := by
  refine tameJoined_ofComplex (fun t => G t) hG ha (fun i => ?_) (fun i => ?_) (by simpa)
    (by simpa) hg hag hg' hag'
  · exact (hs i).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · have h : ContDiff ℝ 0 fun q : ℝ × ℂ => fderiv ℝ (G q.1 i) q.2 :=
      ContDiff.fderiv (f := fun (q : ℝ × ℂ) => G q.1 i) (g := Prod.snd) (m := ∞) (n := 0)
        ((hs i).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
        (mod_cast le_top)
    exact h.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem fderiv_plantMap (c : FramedTuple m) (i : Fin m) (x : ℂ) :
    fderiv ℝ (plantMap c i) x = (c.2.1 i * plantRadius c) • fderiv ℝ (squeeze 1) x := by
  have e : plantMap c i = fun x => c.1.1 i + (c.2.1 i * plantRadius c) * squeeze 1 x :=
    funext fun x => by simp [plantMap, Complex.real_smul]; ring
  rw [e]
  exact (((isPlaneEmbedding_squeeze_one.differentiable x).hasFDerivAt.const_mul _).const_add
    _).fderiv

/-- Planted configurations joined by a path are tame joined. -/
theorem tameJoined_plant {c d : FramedTuple m} (p : Path c d) :
    TameJoined (ofComplex (plantMap c) (isPlaneEmbedding_plantMap c) (plantMap_ne c))
      (ofComplex (plantMap d) (isPlaneEmbedding_plantMap d) (plantMap_ne d)) := by
  refine tameJoined_ofComplex (fun t => plantMap (p t)) (fun t => isPlaneEmbedding_plantMap _)
    (fun t => plantMap_ne _) (fun i => ?_) (fun i => ?_) (by simp) (by simp) _ _ _ _
  · exact (continuous_plantMap i).comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)
  · simp only [fderiv_plantMap]
    exact (((continuous_framing i).comp (p.continuous.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp (continuous_plantRadius.comp
        (p.continuous.comp continuous_fst)))).smul
      ((isPlaneEmbedding_squeeze_one.contDiff.continuous_fderiv (by simp)).comp continuous_snd)

theorem nonempty_framedPath (c d : FramedTuple m) : Nonempty (Path c d) := by
  obtain ⟨p⟩ := nonempty_path c.1
  obtain ⟨q⟩ := nonempty_path d.1
  exact ⟨(p.trans q.symm).prod (expPath (fun i => Complex.log (c.2.1 i))
    (fun i => Complex.log (d.2.1 i)) (fun i => Complex.exp_log (c.2.2 i))
    fun i => Complex.exp_log (d.2.2 i))⟩

/-- An embedding of planes in a plane is tame joined to a planted configuration. -/
theorem exists_tameJoined_plant (f : PlanesEmbedding m 1) :
    ∃ c : FramedTuple m, TameJoined f
      (ofComplex (plantMap c) (isPlaneEmbedding_plantMap c) (plantMap_ne c)) := by
  set g := complexMap f
  have hg : ∀ i, IsPlaneEmbedding (g i) := isPlaneEmbedding_complexMap f
  have hne := complexMap_ne f
  let c : PlaneTuple m := ⟨fun i => g i 0, fun i i' e => by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    exacts [hne i i' h _ _ e, hne i' i h _ _ e.symm]⟩
  obtain ⟨M, hM'⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun z i => fderiv ℝ (g i) z)
    (continuous_pi fun i => (hg i).contDiff.continuous_fderiv (by simp)).continuousOn
  have hM : ∀ i z, ‖z‖ ≤ 1 → ‖fderiv ℝ (g i) z‖ ≤ M := fun i z hz =>
    (norm_le_pi_norm (fun i => fderiv ℝ (g i) z) i).trans (hM' z (by simpa using hz))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0 (by simp))
  set u := min 1 (separation c / (6 * (M + 1)))
  have hu : 0 < u := lt_min one_pos (div_pos (separation_pos _) (by linarith))
  have hu₁ : u ≤ 1 := min_le_left _ _
  have hu₂ : u * (2 * (M + 1)) ≤ separation c / 3 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans_eq ?_
    field_simp
    ring
  have hbound : ∀ R, R ≤ 2 * (M + 1) → u * R ≤ separation c / 3 := fun R hR =>
    (mul_le_mul_of_nonneg_left hR hu.le).trans hu₂
  set L : Fin m → ℂ →L[ℝ] ℂ := fun i => fderiv ℝ (g i) 0
  set a : Fin m → ℂ := fun i => (L i 1 - Complex.I * L i Complex.I) / 2
  set b : Fin m → ℂ := fun i => (L i 1 + Complex.I * L i Complex.I) / 2
  have hL : ∀ i, realLinear (a i) (b i) = L i := fun i => realLinear_eq _
  have hab : ∀ i, Complex.normSq (b i) < Complex.normSq (a i) := fun i => by
    have := (hg i).det_pos 0
    rw [show fderiv ℝ (g i) 0 = L i from rfl, ← hL, det_realLinear] at this
    linarith
  have ha0 : ∀ i, a i ≠ 0 := fun i e => by
    have := hab i
    rw [e, map_zero] at this
    exact this.not_ge (Complex.normSq_nonneg _)
  have hab' : ∀ i, ‖a i‖ + ‖b i‖ ≤ 2 * (M + 1) := fun i => by
    have h1 : ‖L i 1‖ ≤ M := by simpa using (L i).le_of_opNorm_le (hM i 0 (by simp)) 1
    have h2 : ‖Complex.I * L i Complex.I‖ ≤ M := by
      simpa using (L i).le_of_opNorm_le (hM i 0 (by simp)) Complex.I
    simp only [a, b, norm_div, Complex.norm_ofNat]
    linarith [norm_sub_le (L i 1) (Complex.I * L i Complex.I),
      norm_add_le (L i 1) (Complex.I * L i Complex.I)]
  let γ : FramedTuple m := (c, ⟨a, ha0⟩)
  have hsq : ∀ z, ‖squeeze 1 z‖ ≤ 1 := fun z => (norm_squeeze_one_lt z).le
  have hsq' : ContDiff ℝ ∞ fun q : ℝ × ℂ => squeeze 1 q.2 :=
    isPlaneEmbedding_squeeze_one.contDiff.comp contDiff_snd
  have small : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ i z,
      ‖u • dilation (g i) ((1 - t) * u) (squeeze 1 z)‖ ≤ separation c / 3 := fun h0 h1 i z => by
    rw [norm_smul, Real.norm_of_nonneg hu.le]
    refine (mul_le_mul_of_nonneg_left (norm_dilation_le (hM i) ?_ (hsq z)) hu.le).trans
      (hbound M (by linarith))
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h1), abs_of_pos hu]
    exact mul_le_one₀ (sub_le_self _ h0) hu.le hu₁
  -- squeeze
  let g₁ : Fin m → ℂ → ℂ := fun i z => g i (u • squeeze 1 z)
  have hg₁ : ∀ i, IsPlaneEmbedding (g₁ i) := fun i =>
    (hg i).comp ((isPlaneEmbedding_real_smul hu.ne').comp isPlaneEmbedding_squeeze_one)
  have ha₁ : ∀ i i', i < i' → ∀ z w, g₁ i z ≠ g₁ i' w := fun i i' h _ _ => hne i i' h _ _
  -- dilate
  let g₂ : Fin m → ℂ → ℂ := fun i z => c.1 i + u • L i (squeeze 1 z)
  have hg₂ : ∀ i, IsPlaneEmbedding (g₂ i) := fun i =>
    ((isPlaneEmbedding_real_smul hu.ne').comp
      ((IsPlaneEmbedding.of_linear _ ((hg i).det_pos 0)).comp
        isPlaneEmbedding_squeeze_one)).const_add _
  have ha₂ : ∀ i i', i < i' → ∀ z w, g₂ i z ≠ g₂ i' w := ne_of_norm_sub_le c fun i z => by
    simpa [g₂, dilation_zero, L] using small zero_le_one le_rfl i z
  -- no antilinear part
  let g₃ : Fin m → ℂ → ℂ := fun i z => c.1 i + a i * (u • squeeze 1 z)
  have hg₃ : ∀ i, IsPlaneEmbedding (g₃ i) := fun i =>
    ((isPlaneEmbedding_mul (ha0 i)).comp ((isPlaneEmbedding_real_smul hu.ne').comp
      isPlaneEmbedding_squeeze_one)).const_add _
  have ha₃ : ∀ i i', i < i' → ∀ z w, g₃ i z ≠ g₃ i' w := ne_of_norm_sub_le c fun i z => by
    simp only [g₃, add_sub_cancel_left, norm_mul, norm_smul, Real.norm_of_nonneg hu.le]
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left ?_ hu.le).trans (hbound _ (hab' i))
    exact (mul_le_of_le_one_right (norm_nonneg _) (hsq z)).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  have hpos : ∀ (t : I) {v : ℝ}, 0 < v → ∀ {w : ℝ}, 0 < w →
      0 < (1 - (t : ℝ)) * v + (t : ℝ) * w := fun t _ hv {w} hw => by
    rcases t.2.2.eq_or_lt with h | h
    · simp [h, hw]
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hv) (mul_nonneg t.2.1 hw.le)
  refine ⟨γ, .trans (g := ofComplex g₁ hg₁ ha₁) ?_ (.trans (g := ofComplex g₂ hg₂ ha₂) ?_
    (.trans (g := ofComplex g₃ hg₃ ha₃) ?_ ?_))⟩
  · rw [← ofComplex_complexMap f]
    refine tameJoined_of_contDiff (fun t (i : Fin m) z => g i (((1 - t) * 1 + t * u) • squeeze t z))
      (fun i => (hg i).contDiff.comp ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)).smul contDiff_uncurry_squeeze))
      (fun t i => (hg i).comp ((isPlaneEmbedding_real_smul (hpos t one_pos hu).ne').comp
        (isPlaneEmbedding_squeeze _))) (fun t i i' h _ _ => hne i i' h _ _)
      (funext₂ fun i z => by simp [g]) (funext₂ fun i z => by simp [g₁]) _ _ _ _
  · have h0 : Continuous fun q : I × ℂ => ((), (1 - (q.1 : ℝ)) * u, squeeze 1 q.2) :=
      continuous_const.prodMk
        ((by fun_prop : Continuous fun q : I × ℂ => (1 - (q.1 : ℝ)) * u).prodMk
          (isPlaneEmbedding_squeeze_one.contDiff.continuous.comp continuous_snd))
    refine tameJoined_ofComplex
      (fun t (i : Fin m) z => c.1 i + u • dilation (g i) ((1 - (t : ℝ)) * u) (squeeze 1 z))
      (fun t i => ((isPlaneEmbedding_real_smul hu.ne').comp
        ((isPlaneEmbedding_dilation (hg i) _).comp isPlaneEmbedding_squeeze_one)).const_add _)
      (fun t => ne_of_norm_sub_le c fun i z => by simpa using small t.2.1 t.2.2 i z)
      (fun i => continuous_const.add (((continuous_dilation (T := Unit) (f := fun _ => g i)
        (((hg i).contDiff.continuous_fderiv (by simp)).comp continuous_snd)).comp
          h0).const_smul u))
      (fun i => ?_) (funext₂ fun i z => ?_) (funext₂ fun i z => by simp [g₂, dilation_zero, L])
      _ _ _ _
    · have h : ∀ (t : I) (z : ℂ),
          fderiv ℝ (fun z => c.1 i + u • dilation (g i) ((1 - (t : ℝ)) * u) (squeeze 1 z)) z =
            u • (fderiv ℝ (g i) (((1 - (t : ℝ)) * u) • squeeze 1 z)).comp
              (fderiv ℝ (squeeze 1) z) := fun t z =>
        ((((hasFDerivAt_dilation (hg i).contDiff _ _).comp z
          (isPlaneEmbedding_squeeze_one.differentiable z).hasFDerivAt).const_smul u).const_add
            _).fderiv
      simp only [h]
      exact ((((hg i).contDiff.continuous_fderiv (by simp)).comp
          ((by fun_prop : Continuous fun q : I × ℂ => (1 - (q.1 : ℝ)) * u).smul
            (isPlaneEmbedding_squeeze_one.contDiff.continuous.comp continuous_snd))).clm_comp
        ((isPlaneEmbedding_squeeze_one.contDiff.continuous_fderiv (by simp)).comp
          continuous_snd)).const_smul u
    · simp [g₁, c, smul_dilation (hg i).contDiff]
  · refine tameJoined_of_contDiff
      (fun t (i : Fin m) z => c.1 i + u • (a i * squeeze 1 z +
        ((1 - t : ℝ) : ℂ) * b i * starRingEnd ℂ (squeeze 1 z)))
      (fun i => contDiff_const.add (((contDiff_const.mul hsq').add
        (((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul
          contDiff_const).mul (Complex.conjCLE.contDiff.comp hsq'))).const_smul u))
      (fun t i => ?_) (fun t => ne_of_norm_sub_le c fun i z => ?_)
      (funext₂ fun i z => by simp [g₂, ← hL])
      (funext₂ fun i z => by simp [g₃, mul_left_comm]) _ _ _ _
    · have e : (fun z => c.1 i + u • (a i * squeeze 1 z +
          ((1 - t : ℝ) : ℂ) * b i * starRingEnd ℂ (squeeze 1 z))) = fun z =>
          c.1 i + u • realLinear (a i) (((1 - t : ℝ) : ℂ) * b i) (squeeze 1 z) := by simp
      rw [e]
      refine ((isPlaneEmbedding_real_smul hu.ne').comp ((IsPlaneEmbedding.of_linear _ ?_).comp
        isPlaneEmbedding_squeeze_one)).const_add _
      rw [det_realLinear, map_mul, Complex.normSq_ofReal]
      have h1 : (1 - (t : ℝ)) * (1 - t) ≤ 1 :=
        mul_le_one₀ (sub_le_self _ t.2.1) (sub_nonneg.2 t.2.2) (sub_le_self _ t.2.1)
      nlinarith [hab i, mul_le_of_le_one_left (Complex.normSq_nonneg (b i)) h1]
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hu.le]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hu.le) (hbound _ (hab' i))
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hsq z)
      · rw [norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj,
          Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
        exact (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.2 t.2.2) (norm_nonneg _))
          (hsq z)).trans (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ t.2.1))
  · refine tameJoined_of_contDiff
      (fun t (i : Fin m) z => c.1 i + a i * (((1 - t) * u + t * plantRadius γ) • squeeze 1 z))
      (fun i => contDiff_const.add (contDiff_const.mul
        ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
          (contDiff_fst.mul contDiff_const)).smul hsq')))
      (fun t i => ((isPlaneEmbedding_mul (ha0 i)).comp ((isPlaneEmbedding_real_smul
        (hpos t hu (plantRadius_pos γ)).ne').comp isPlaneEmbedding_squeeze_one)).const_add _)
      (fun t => ne_of_norm_sub_le c fun i z => ?_) (funext₂ fun i z => by simp [g₃])
      (funext₂ fun i z => by simp [plantMap, γ]) _ _ _ _
    have hr := hpos t hu (plantRadius_pos γ)
    rw [add_sub_cancel_left, norm_mul, norm_smul, Real.norm_of_nonneg hr.le, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (hsq z))
      hr.le).trans ?_
    have h1 : u * ‖a i‖ ≤ separation c / 3 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hu.le).trans
        (hbound _ (hab' i))
    have h2 : plantRadius γ * ‖a i‖ ≤ separation c / 3 := plantRadius_mul_le γ i
    rw [add_mul, mul_assoc, mul_assoc]
    linarith [mul_le_mul_of_nonneg_left h2 t.2.1,
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 t.2.2)]

/-- Embeddings of planes in a plane are joined by tame paths. -/
theorem tameJoined (f g : PlanesEmbedding m 1) : TameJoined f g := by
  obtain ⟨c, hc⟩ := exists_tameJoined_plant f
  obtain ⟨d, hd⟩ := exists_tameJoined_plant g
  exact hc.trans ((tameJoined_plant (nonempty_framedPath c d).some).trans hd.symm)

end FactorizationHomology.Bridge

end
