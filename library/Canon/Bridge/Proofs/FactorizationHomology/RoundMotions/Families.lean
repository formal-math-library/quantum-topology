/-
Tame families of standard embeddings of planes and the paths that they give.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Configurations
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Axial

/-!
# Tame families of standard embeddings

The standard isotopies of vertical strips, the rotations and the configurations of round discs
read on planes are tame; those along the real axis are axial.

## Main definitions

* `FactorizationHomology.Bridge.tamePath`: the path of morphisms of a tame family.
* `FactorizationHomology.Bridge.transFamily`: two families, one after the other.

## Main results

* `FactorizationHomology.Bridge.isTame_spreadConfig`, `isAxial_spreadConfig`
* `FactorizationHomology.Bridge.isTame_assocIsotopy`, `isAxial_assocIsotopy`
* `FactorizationHomology.Bridge.isTame_unitIsotopy`, `isAxial_unitIsotopy`
-/

universe u

open CategoryTheory Set Topology
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op IncreasingMap

variable {l m n : ℕ} {T : Type*} [TopologicalSpace T]

/-- The derivatives of the maps of a family that is jointly differentiable are continuous. -/
theorem continuous_fderiv_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P × ℂ → ℂ} {φ : T → P} (hφ : Continuous φ)
    (hF : ∀ t z, ContDiffAt ℝ 1 F (φ t, z)) :
    Continuous fun q : T × ℂ => fderiv ℝ (fun z => F (φ q.1, z)) q.2 := by
  have h : ∀ q : T × ℂ, fderiv ℝ (fun z => F (φ q.1, z)) q.2 =
      (fderiv ℝ F (φ q.1, q.2)).comp (ContinuousLinearMap.inr ℝ P ℂ) := fun q =>
    (((hF q.1 q.2).differentiableAt one_ne_zero).hasFDerivAt.comp
      (f := fun z : ℂ => (φ q.1, z)) q.2 (hasFDerivAt_prodMk_right (φ q.1) q.2)).fderiv
  simp only [h]
  refine Continuous.clm_comp ?_ continuous_const
  refine continuous_iff_continuousAt.2 fun q => ?_
  exact ((hF q.1 q.2).continuousAt_fderiv one_ne_zero).comp
    (f := fun q : T × ℂ => (φ q.1, q.2))
    (((hφ.comp continuous_fst).prodMk continuous_snd).continuousAt)

/-! ### Paths of families -/

theorem continuous_planesMap {H : T → PlanesEmbedding m n} (hH : IsTame H) (i : Fin m) :
    Continuous fun q : T × EuclideanSpace ℝ (Fin 2) => (H q.1).map i q.2 := by
  have h := planeCoords.continuous.comp ((hH.continuous_map i).comp
    (f := fun q : T × EuclideanSpace ℝ (Fin 2) => (q.1, planeCoords.symm q.2)) (by fun_prop))
  simpa [complexMap, Function.comp_def] using h

/-- The path of morphisms of a tame family. -/
def tamePath {H : I → PlanesEmbedding m n} (hH : IsTame H) :
    Path (H 0).toHom.{u} (H 1).toHom.{u} where
  toFun t := (H t).toHom
  continuous_toFun := PlanesEmbedding.continuous_toHom H (H 0).index
    (fun t => funext (hH.index_eq t 0)) (continuous_planesMap hH)
  source' := rfl
  target' := rfl

@[simp]
theorem tamePath_apply {H : I → PlanesEmbedding m n} (hH : IsTame H) (t : I) :
    tamePath.{u} hH t = (H t).toHom :=
  rfl

/-- The first family at twice the speed, then the second. -/
def transFamily (P Q : I → PlanesEmbedding m n) (t : I) : PlanesEmbedding m n :=
  if (t : ℝ) ≤ 1 / 2 then P (projIcc 0 1 zero_le_one (2 * t))
  else Q (projIcc 0 1 zero_le_one (2 * t - 1))

theorem transFamily_zero (P Q : I → PlanesEmbedding m n) : transFamily P Q 0 = P 0 := by
  simp [transFamily]

theorem transFamily_one (P Q : I → PlanesEmbedding m n) : transFamily P Q 1 = Q 1 := by
  norm_num [transFamily]

theorem transFamily_prop {S : PlanesEmbedding m n → Prop} {P Q : I → PlanesEmbedding m n}
    (hP : ∀ t, S (P t)) (hQ : ∀ t, S (Q t)) (t : I) : S (transFamily P Q t) := by
  unfold transFamily
  split_ifs
  exacts [hP _, hQ _]

theorem IsTame.trans {P Q : I → PlanesEmbedding m n} (hP : IsTame P) (hQ : IsTame Q)
    (h : P 1 = Q 0) : IsTame (transFamily P Q) := by
  have hP' := hP.comp_right (φ := fun t : I => projIcc (0 : ℝ) 1 zero_le_one (2 * t))
    (continuous_projIcc.comp (by fun_prop))
  have hQ' := hQ.comp_right (φ := fun t : I => projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1))
    (continuous_projIcc.comp (by fun_prop))
  have hmid : ∀ x : I, (x : ℝ) = 1 / 2 → P (projIcc 0 1 zero_le_one (2 * x)) =
      Q (projIcc 0 1 zero_le_one (2 * x - 1)) := fun x hx => by
    rw [hx]
    norm_num
    exact h
  have hi : ∀ t i, (transFamily P Q t).index i = (P 0).index i := fun t i => by
    unfold transFamily
    split_ifs
    · exact hP.index_eq _ 0 i
    · rw [hQ.index_eq _ 0 i, ← h]
      exact hP.index_eq 1 0 i
  have hc : Continuous fun q : I × ℂ => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  refine ⟨fun t t' i => (hi t i).trans (hi t' i).symm, fun i => ?_, fun i => ?_⟩
  · refine ((hP'.continuous_map i).if_le (hQ'.continuous_map i) hc continuous_const
      fun x hx => by rw [hmid _ hx]).congr fun x => ?_
    unfold transFamily
    split_ifs <;> rfl
  · refine ((hP'.continuous_fderiv i).if_le (hQ'.continuous_fderiv i) hc continuous_const
      fun x hx => by rw [hmid _ hx]).congr fun x => ?_
    unfold transFamily
    split_ifs <;> rfl

/-! ### Vertical strips and rotations -/

theorem complexMap_strips (index : Fin m → Fin n) (a : Fin m → IncreasingMap)
    (h : ∀ i i', i < i' → index i = index i' → ∀ x y, a i x ≠ a i' y) (i : Fin m) (z : ℂ) :
    complexMap (strips index a h) i z = (a i z.re : ℂ) + (z.im : ℂ) * Complex.I := by
  refine planeCoords.injective ?_
  rw [complexMap, Function.comp_apply, Function.comp_apply, planeCoords.apply_symm_apply]
  refine PiLp.ext fun j => ?_
  fin_cases j <;> simp [strips, planeCoords, Complex.orthonormalBasisOneI_repr_apply]

theorem isAxial_strips (index : Fin m → Fin n) (a : Fin m → IncreasingMap)
    (h : ∀ i i', i < i' → index i = index i' → ∀ x y, a i x ≠ a i' y) (hm : Monotone index)
    (hlt : ∀ i i', i < i' → index i = index i' → ∀ x y, a i x < a i' y) :
    IsAxial (strips index a h) where
  index_mono := hm
  im_eq_zero i x := by simp [complexMap_strips]
  strictMono i x y hxy := by simpa [complexMap_strips] using (a i).strictMono hxy
  lt_of_lt i i' hi e x y := by simpa [complexMap_strips] using hlt i i' hi e x y

theorem isTame_strips_mix (index : Fin m → Fin n) (a b : Fin m → IncreasingMap) {s : T → I}
    (hs : Continuous s)
    (h : ∀ t i i', i < i' → index i = index i' → ∀ x y,
      IncreasingMap.mix (s t) (a i) (b i) x ≠ IncreasingMap.mix (s t) (a i') (b i') y) :
    IsTame fun t => strips index (fun i => IncreasingMap.mix (s t) (a i) (b i)) (h t) := by
  have hs' : Continuous fun t => (s t : ℝ) := continuous_subtype_val.comp hs
  let F : Fin m → ℝ × ℂ → ℂ := fun i p =>
    (((1 - p.1) * a i p.2.re + p.1 * b i p.2.re : ℝ) : ℂ) + (p.2.im : ℂ) * Complex.I
  have hF : ∀ i, ContDiff ℝ 1 (F i) := fun i => by
    have ha : ContDiff ℝ 1 (a i) := (a i).contDiff.of_le (by simp)
    have hb : ContDiff ℝ 1 (b i) := (b i).contDiff.of_le (by simp)
    have hre : ContDiff ℝ 1 fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    exact (Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub contDiff_fst).mul
      (ha.comp hre)).add (contDiff_fst.mul (hb.comp hre)))).add
      ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_snd)).mul
        contDiff_const)
  have e : ∀ t i, complexMap (strips index (fun i => IncreasingMap.mix (s t) (a i) (b i)) (h t)) i
      = fun z => F i ((s t : ℝ), z) := fun t i => funext fun z => by
    simp [complexMap_strips, F]
  refine ⟨fun _ _ _ => rfl, fun i => ?_, fun i => ?_⟩
  · simp only [e]
    exact (hF i).continuous.comp ((hs'.comp continuous_fst).prodMk continuous_snd)
  · simp only [e]
    exact continuous_fderiv_family hs' fun _ _ => (hF i).contDiffAt

theorem complexMap_turn (i : Fin l) (θ : ℝ) (z : ℂ) :
    complexMap (turn l θ) i z = Complex.exp (θ * Complex.I) * z :=
  coords_rot θ z

theorem isTame_turn {θ : T → ℝ} (hθ : Continuous θ) : IsTame fun t => turn l (θ t) := by
  have hw : Continuous fun t => Complex.exp (θ t * Complex.I) := by fun_prop
  refine ⟨fun _ _ _ => rfl, fun i => ?_, fun i => ?_⟩
  · simp only [complexMap_turn]
    exact (hw.comp continuous_fst).mul continuous_snd
  · have e : ∀ t, complexMap (turn l (θ t)) i = fun z => Complex.exp (θ t * Complex.I) * z :=
      fun t => funext fun z => complexMap_turn i _ z
    simp only [e]
    exact continuous_fderiv_family (F := fun p : ℂ × ℂ => p.1 * p.2) hw
      fun _ _ => (contDiff_fst.mul contDiff_snd).contDiffAt

theorem isTame_assocIsotopy : IsTame fun t : I => assocIsotopy t :=
  isTame_strips_mix _ _ _ continuous_id _

theorem isTame_unitIsotopy (a : IncreasingMap) : IsTame fun t : I => unitIsotopy a t :=
  isTame_strips_mix _ _ _ continuous_id _

theorem isTame_braidIsotopy : IsTame fun t : I => braidIsotopy t :=
  (isTame_turn (by fun_prop)).comp ((isTame_const _).comp (isTame_turn (by fun_prop)))

theorem isTame_rotationIsotopy : IsTame fun t : I => rotationIsotopy t :=
  isTame_turn (by fun_prop)

theorem isAxial_assocIsotopy (t : I) : IsAxial (assocIsotopy t) := by
  refine isAxial_strips _ _ _ monotone_const fun i i' h _ x y => ?_
  have ht0 := t.2.1
  have ht1 := t.2.2
  rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (mix_lt (negExp_comp_negExp_lt x) (IncreasingMap.negExp_neg x)).trans
      (lt_mix (exp_comp_negExp_gt y) (negExp_comp_exp_gt y))
  · refine (mix_lt (negExp_comp_negExp_lt x) (IncreasingMap.negExp_neg x)).trans
      (lt_of_le_of_lt ?_ (lt_mix (IncreasingMap.exp_pos y) (exp_comp_exp_gt y)))
    nlinarith
  · exact (mix_lt (exp_comp_negExp_lt x) (negExp_comp_exp_lt x)).trans
      (lt_mix (IncreasingMap.exp_pos y) (exp_comp_exp_gt y))

theorem isAxial_unitIsotopy (a : IncreasingMap) (t : I) : IsAxial (unitIsotopy a t) :=
  isAxial_strips _ _ _ monotone_const fun _ _ h _ => absurd h (by omega)

/-! ### Configurations of round discs -/

theorem complexMap_spreadConfig (c : Canon.DiscConfiguration m n) (i : Fin m) :
    complexMap (spreadConfig c) i = spreadMap (c.centre i) (c.scale i) :=
  funext fun z => by simp [complexMap, spreadConfig]

theorem isTame_spreadConfig {c : T → Canon.DiscConfiguration m n} {α : Fin m → Fin n}
    (hα : ∀ t, (c t).target = α) (hc : Continuous fun t => (c t).centre)
    (hs : Continuous fun t => (c t).scale) : IsTame fun t => spreadConfig (c t) := by
  have hφ : ∀ i, Continuous fun t => ((c t).centre i, (c t).scale i) := fun i =>
    ((continuous_apply i).comp hc).prodMk ((continuous_apply i).comp hs)
  have hF : ∀ t i z, ContDiffAt ℝ 1 (fun p : (ℂ × ℂ) × ℂ => spreadMap p.1.1 p.1.2 p.2)
      (((c t).centre i, (c t).scale i), z) := fun t i z => by
    have hi : ContDiff ℝ 1 fun p : (ℂ × ℂ) × ℂ => p.1.1 + p.1.2 * squeeze 1 p.2 :=
      (contDiff_fst.comp contDiff_fst).add ((contDiff_snd.comp contDiff_fst).mul
        ((isPlaneEmbedding_squeeze_one.contDiff.of_le (by simp)).comp contDiff_snd))
    have hg : ContDiffAt ℝ 1 (OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm
        ((fun p : (ℂ × ℂ) × ℂ => p.1.1 + p.1.2 * squeeze 1 p.2)
          (((c t).centre i, (c t).scale i), z)) :=
      OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
        (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2
          (norm_affine_squeeze_lt ((c t).scale_ne_zero i) ((c t).inside i) z)))
    exact hg.comp (f := fun p : (ℂ × ℂ) × ℂ => p.1.1 + p.1.2 * squeeze 1 p.2) _ hi.contDiffAt
  refine ⟨fun t t' i => ?_, fun i => ?_, fun i => ?_⟩
  · show (c t).target i = (c t').target i
    rw [hα, hα]
  · simp only [complexMap_spreadConfig]
    exact continuous_iff_continuousAt.2 fun q => (hF q.1 i q.2).continuousAt.comp
      (f := fun q : T × ℂ => (((c q.1).centre i, (c q.1).scale i), q.2))
      (((hφ i).comp continuous_fst).prodMk continuous_snd).continuousAt
  · simp only [complexMap_spreadConfig]
    exact continuous_fderiv_family (hφ i) fun t z => hF t i z

theorem squeeze_ofReal (x : ℝ) : squeeze 1 (x : ℂ) = ((x / √(1 + x ^ 2) : ℝ) : ℂ) := by
  simp [squeeze, Complex.real_smul, div_eq_inv_mul]

theorem strictMono_div_sqrt : StrictMono fun x : ℝ => x / √(1 + x ^ 2) := by
  intro x y hxy
  have hx : 0 < √(1 + x ^ 2) := by positivity
  have hy : 0 < √(1 + y ^ 2) := by positivity
  have hx2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)
  have hy2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + y ^ 2)
  show x / √(1 + x ^ 2) < y / √(1 + y ^ 2)
  rw [div_lt_div_iff₀ hx hy]
  rcases le_or_gt 0 x with h0 | h0
  · refine (pow_lt_pow_iff_left₀ (by positivity) (mul_nonneg (h0.trans hxy.le) hx.le)
      two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, hx2, hy2]
    nlinarith
  rcases le_or_gt y 0 with h1 | h1
  · have : -(y * √(1 + x ^ 2)) < -(x * √(1 + y ^ 2)) := by
      refine (pow_lt_pow_iff_left₀ (by nlinarith) (by nlinarith) two_ne_zero).1 ?_
      rw [neg_sq, neg_sq, mul_pow, mul_pow, hx2, hy2]
      nlinarith
    linarith
  · nlinarith [mul_pos (neg_pos.2 h0) hy, mul_pos h1 hx]

theorem spreadMap_ofReal {a w : ℝ} (hw : 0 < w) (h : |a| + w ≤ 1) (x : ℝ) :
    ∃ y : ℝ, spreadMap a w x = y ∧ y / √(1 + y ^ 2) = a + w * (x / √(1 + x ^ 2)) := by
  have hq := squeeze_spreadMap (a := (a : ℂ)) (w := (w : ℂ)) (Complex.ofReal_ne_zero.2 hw.ne')
    (by simpa [abs_of_pos hw] using h) (x : ℂ)
  rw [squeeze_ofReal] at hq
  have hi : (spreadMap a w x).im = 0 := by
    have hi := congrArg Complex.im hq
    simp [squeeze] at hi
    exact hi.resolve_left (by positivity)
  have e : spreadMap a w x = ((spreadMap a w x).re : ℂ) := Complex.ext (by simp) (by simp [hi])
  refine ⟨_, e, ?_⟩
  rw [e, squeeze_ofReal] at hq
  exact_mod_cast hq

/-- A configuration with centres in increasing order on the axis and positive scales is axial. -/
theorem isAxial_spreadConfig (c : Canon.DiscConfiguration m n) (hm : Monotone c.target)
    (a w : Fin m → ℝ) (ha : ∀ i, c.centre i = a i) (hw : ∀ i, c.scale i = w i)
    (hw0 : ∀ i, 0 < w i) (hlt : ∀ i i', i < i' → c.target i = c.target i' → a i < a i') :
    IsAxial (spreadConfig c) := by
  have hin : ∀ i, |a i| + w i ≤ 1 := fun i => by
    simpa [ha, hw, abs_of_pos (hw0 i)] using c.inside i
  have hmap : ∀ i (x : ℝ), complexMap (spreadConfig c) i x = spreadMap (a i) (w i) x :=
    fun i x => by
    rw [complexMap_spreadConfig, ha, hw]
  refine ⟨hm, fun i x => ?_, fun i x y hxy => ?_, fun i i' hi e x y => ?_⟩
  · obtain ⟨u, hu, -⟩ := spreadMap_ofReal (hw0 i) (hin i) x
    rw [hmap, hu, Complex.ofReal_im]
  · obtain ⟨u, hu, hu'⟩ := spreadMap_ofReal (hw0 i) (hin i) x
    obtain ⟨v, hv, hv'⟩ := spreadMap_ofReal (hw0 i) (hin i) y
    simp only [hmap, hu, hv, Complex.ofReal_re]
    refine strictMono_div_sqrt.lt_iff_lt.1 ?_
    rw [hu', hv']
    gcongr _ + w i * ?_
    exacts [hw0 i, strictMono_div_sqrt hxy]
  · obtain ⟨u, hu, hu'⟩ := spreadMap_ofReal (hw0 i) (hin i) x
    obtain ⟨v, hv, hv'⟩ := spreadMap_ofReal (hw0 i') (hin i') y
    simp only [hmap, hu, hv, Complex.ofReal_re]
    refine strictMono_div_sqrt.lt_iff_lt.1 ?_
    rw [hu', hv']
    have hs := c.separated i i' hi.ne e
    simp only [ha, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw0 i),
      abs_of_pos (hw0 i'), ← Complex.ofReal_sub] at hs
    rw [abs_of_neg (sub_neg.2 (hlt i i' hi e))] at hs
    have hb : ∀ x : ℝ, |x / √(1 + x ^ 2)| < 1 := fun x => by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ← squeeze_ofReal]
      exact norm_squeeze_one_lt _
    nlinarith [abs_lt.1 (hb x), abs_lt.1 (hb y), hw0 i, hw0 i']

end FactorizationHomology.Bridge

end
