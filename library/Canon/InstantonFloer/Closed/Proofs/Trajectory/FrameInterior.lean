/-
The interior estimate for the linearised curvature along a path of frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.VelocitySlices
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.InteriorAbsorption
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingFrame

/-!
# The interior estimate along a path of frames

Let `S` be the inverse of the matrix of a moving frame times its cofactors, so that in the
components of a fixed frame the time dependent equation is `B' = S (*F_B + G)`.  Near a time `τ`
the system `w ↦ (d^* w, *d (S w))` is, in the frame of `τ`, the extended Hessian of the trivial
connection up to a small multiple of one order more.  So the interior estimate and the elliptic
estimate hold for it, uniformly along a path of frames that is constant outside a compact set of
times.

* `FarTopology.InstantonClosed.frameStar`: the field `S`.
* `FarTopology.InstantonClosed.exists_integral_formJet_frameStar_le`: the interior estimate.
* `FarTopology.InstantonClosed.exists_formJet_succ_frameStar_le`: the elliptic estimate.
-/

open Set Filter Topology Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The inverse of the matrix of `f` in `e` times its cofactors. -/
def frameStar (e f : OrientedFrame o) (x : M) : Matrix (Fin 3) (Fin 3) ℝ :=
  f.transition e x * cofactorField e f x

omit [IsManifold (𝓡 3) ∞ M] in
/-- A member of a smooth family of functions is smooth. -/
theorem contMDiff_family_member {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {φ : W → M → ℝ}
    (hφ : ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : W × M => φ p.1 p.2) (τ : W) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (φ τ) :=
  hφ.comp (contMDiff_const.prodMk contMDiff_id)

section Families

variable (e : OrientedFrame o) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : W → OrientedFrame o} (hF : ∀ a b, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : W × M => e.transition (F p.1) p.2 a b)

include hF

/-- The cofactors along a family of frames vary smoothly. -/
theorem contMDiff_cofactorField_family (a b : Fin 3) :
    ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : W × M => cofactorField e (F p.1) p.2 a b := by
  simp only [cofactorField_apply]
  exact ((hF _ _).mul (hF _ _)).sub ((hF _ _).mul (hF _ _))

/-- The fields `frameStar` along a family of frames vary smoothly. -/
theorem contMDiff_frameStar_family (a b : Fin 3) :
    ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : W × M => frameStar e (F p.1) p.2 a b := by
  simp only [frameStar, Matrix.mul_apply]
  exact contMDiff_finsetSum fun c _ =>
    (contMDiff_transition_symm hF a c).mul (contMDiff_cofactorField_family e hF c b)

end Families

/-- A smooth path moved by the fields `frameStar` is a smooth path. -/
theorem isSmoothPath_matForm_frameStar (e : OrientedFrame o) {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {w : ℝ → Form M}
    (hw : IsSmoothPath w) : IsSmoothPath fun t => matForm (frameStar e (F t)) (w t) := fun a =>
  contMDiff_finsetSum fun b _ => (contMDiff_frameStar_family e hF a b).smul (hw b)

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth field of matrices moves smooth imaginary forms to such forms. -/
theorem isConnection_matForm_of_smooth {T : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => T x a b) {w : Form M} (hw : IsConnection w) :
    IsConnection (matForm T w) := fun a =>
  ⟨contMDiff_finsetSum fun b _ => (hT a b).smul (hw b).1,
    fun x => by simp [matForm, Fin.sum_univ_three, (hw 0).2 x, (hw 1).2 x, (hw 2).2 x]⟩

/-- The field `frameStar` moves connections to connections. -/
theorem isConnection_matForm_frameStar (e f : OrientedFrame o) {w : Form M}
    (hw : IsConnection w) : IsConnection (matForm (frameStar e f) w) := by
  rw [show frameStar e f = fun x => f.transition e x * cofactorField e f x from rfl,
    ← matForm_matForm]
  exact isConnection_matForm f e (isConnection_matForm_cofactor e f hw)

/-- The rotation in another frame, for a form moved by the cofactors. -/
theorem starCovCurl_matForm_cofactor (e f : OrientedFrame o) {w : Form M} (hw : IsConnection w) :
    starCovCurl f 0 (matForm (cofactorField e f) w) =
      matForm (cofactorField e f) (starCovCurl e 0 (matForm (frameStar e f) w)) := by
  have h := starCovCurl_matForm_transition e f 0
    (fun l => (isConnection_matForm_frameStar e f hw l).1)
  have h0 : matForm (e.transition f) (0 : Form M) = 0 := by funext a x; simp [matForm]
  have h1 : matForm (e.transition f) (matForm (frameStar e f) w) =
      matForm (cofactorField e f) w := by
    conv_rhs => rw [← matForm_transition_symm f e (matForm (cofactorField e f) w)]
    simp only [matForm_matForm, frameStar]
  rwa [h0, h1] at h

section Linear

variable {e : OrientedFrame o}

/-- The rotation of the trivial connection is the second component of the extended Hessian on a
pair with vanishing function. -/
theorem snd_extendedHessian_zero (b : Form M) :
    (extendedHessian e 0 ((0 : M → ℍ[ℝ]), b)).2 = starCovCurl e 0 b := by
  funext a x
  have h0 : e.deriv a (0 : M → ℍ[ℝ]) x = 0 := Manifold.frameDeriv_fun_const e.toFun a (0 : ℍ[ℝ]) x
  simp [extendedHessian, covDeriv, Ring.lie_def, h0]

/-- The rotation of the trivial connection keeps smooth imaginary forms. -/
theorem isConnection_starCovCurl_zero {b : Form M} (hb : IsConnection b) :
    IsConnection (starCovCurl e 0 b) := by
  obtain ⟨-, -, h⟩ := isSmoothPair_extendedHessian (e := e) isConnection_trivial
    (u := ((0 : M → ℍ[ℝ]), b)) ⟨contMDiff_const, fun _ => by simp, hb⟩
  rwa [snd_extendedHessian_zero] at h

/-- The rotation of the trivial connection is additive. -/
theorem starCovCurl_zero_add {f g : Form M} (hf : IsConnection f) (hg : IsConnection g) :
    starCovCurl e 0 (f + g) = starCovCurl e 0 f + starCovCurl e 0 g := by
  have h' := congrArg Prod.snd (extendedHessian_add e 0
    (u := ((0 : M → ℍ[ℝ]), f)) (v := ((0 : M → ℍ[ℝ]), g))
    ⟨contMDiff_const, fun _ => by simp, hf⟩ ⟨contMDiff_const, fun _ => by simp, hg⟩)
  rwa [Prod.snd_add, snd_extendedHessian_zero, snd_extendedHessian_zero, Prod.mk_add_mk, add_zero,
    snd_extendedHessian_zero] at h'

end Linear

/-- A smooth path of frames is the constant family of paths. -/
theorem IsSmoothFramePath.const_family {e : OrientedFrame o} {F : ℝ → OrientedFrame o}
    (hF : IsSmoothFramePath e F) (a b : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.2) p.2 a b := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (F p.1) p.2 a b := hF.smooth a b
  have hq : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : (ℝ × ℝ) × M => (p.1.2, p.2) := by
    refine ContMDiff.prodMk ?_ contMDiff_snd
    exact contDiff_snd.contMDiff.comp contMDiff_fst
  have hc := h.comp hq
  simp only [Function.comp_def] at hc
  exact hc

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

section Norms

variable (e : OrientedFrame o)

/-- The jet norm of zero vanishes. -/
theorem jetNorm_zero_fun (k : ℕ) : jetNorm e.toFun k (0 : M → ℍ[ℝ]) = 0 := by
  simpa using jetNorm_sum_le (F := ℍ[ℝ]) e.isFrame k (∅ : Finset (Fin 1))
    (f := fun _ => 0) (fun _ => contMDiff_const) |>.antisymm (by simpa using jetNorm_nonneg _ _)

/-- A family of smooth fields of matrices is bounded in every order. -/
theorem exists_formJet_matForm_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Set W}
    (hK : IsCompact K) {T : W → M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : W × M => T p.1 p.2 a b)
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ w : Form M, IsConnection w →
      formJet e k (matForm (T t) w) ≤ C * formJet e k w := by
  choose C hC hC' using fun a b =>
    exists_jetNorm_family_smul_le (P := ℍ[ℝ]) e hK (φ := fun t x => T t x a b) (hT a b) k
  refine ⟨∑ a, ∑ b, C a b, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hC a b,
    fun t ht w hw => ?_⟩
  rw [Finset.sum_mul, formJet]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_mul, show matForm (T t) w a = ∑ b, fun x => T t x a b • w b x by
    funext x; simp [matForm]]
  refine (jetNorm_sum_le e.isFrame k _ fun b =>
    (contMDiff_family_member (φ := fun t x => T t x a b) (hT a b) _).smul (hw b).1).trans
    (Finset.sum_le_sum fun b _ => ?_)
  exact (hC' a b t ht _ (hw b).1).trans
    (mul_le_mul_of_nonneg_left (jetNorm_le_formJet k w b) (hC a b))

/-- A path of smooth fields of matrices costs its supremum in the top order. -/
theorem exists_formJet_succ_matForm_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set W} (hK : IsCompact K) {T : W → M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : W × M => T p.1 p.2 a b)
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ ε : ℝ, 0 ≤ ε → (∀ x a b, |T t x a b| ≤ ε) →
      ∀ w : Form M, IsConnection w →
        formJet e (k + 1) (matForm (T t) w) ≤
          3 * ε * formJet e (k + 1) w + C * formJet e k w := by
  choose C hC hC' using fun a b =>
    exists_jetNorm_succ_smul_le (P := ℍ[ℝ]) e hK (φ := fun t x => T t x a b) (hT a b) k
  refine ⟨∑ a, ∑ b, C a b, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hC a b,
    fun t ht ε hε hb w hw => ?_⟩
  rw [show 3 * ε * formJet e (k + 1) w = ∑ _a : Fin 3, ε * formJet e (k + 1) w by simp; ring,
    Finset.sum_mul, ← Finset.sum_add_distrib, formJet]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [show matForm (T t) w a = ∑ b, fun x => T t x a b • w b x by funext x; simp [matForm],
    formJet, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (jetNorm_sum_le e.isFrame (k + 1) _
    fun b => (contMDiff_family_member (φ := fun t x => T t x a b) (hT a b) _).smul (hw b).1).trans
      (Finset.sum_le_sum fun b _ => ?_)
  exact (hC' a b t ht ε hε (fun x => hb x a b) _ (hw b).1).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (jetNorm_le_formJet k w b) (hC a b)))

/-- A fixed smooth field of matrices is bounded in every order. -/
theorem exists_formJet_const_matForm_le {T : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => T x a b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Form M, IsConnection w →
      formJet e k (matForm T w) ≤ C * formJet e k w := by
  obtain ⟨C, hC, h⟩ := exists_formJet_matForm_le e (W := ℝ) isCompact_singleton (K := {0})
    (T := fun _ => T) (fun a b => (hT a b).comp contMDiff_snd) k
  exact ⟨C, hC, fun w hw => h 0 rfl w hw⟩

/-- The rotation of the trivial connection loses one order. -/
theorem exists_formJet_starCovCurl_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Form M, IsConnection b →
    formJet e k (starCovCurl e 0 b) ≤ C * formJet e (k + 1) b := by
  obtain ⟨A, hA, hA'⟩ := exists_formJet_le_pairVec (e := e) k
  obtain ⟨B, hB, hB'⟩ := exists_jetNorm_firstOrder_le e.isFrame k
    (Z := fun i _ => hessianSymbol i) (fun _ => contMDiff_const)
    (contMDiff_zeroOrder e (B := (0 : Form M)) fun _ => contMDiff_const)
  obtain ⟨C, hC, hC'⟩ := exists_jetNorm_pairVec_le (e := e) (k + 1)
  refine ⟨A * (B * C), by positivity, fun b hb => ?_⟩
  set u : Pair M := ((0 : M → ℍ[ℝ]), b)
  have hu : IsSmoothPair u := ⟨contMDiff_const, fun _ => by simp [u], hb⟩
  obtain ⟨h1, -, h2⟩ := isSmoothPair_extendedHessian (e := e) isConnection_trivial hu
  rw [← snd_extendedHessian_zero b]
  refine (hA' _ _ h1 fun a => (h2 a).1).trans ?_
  rw [mul_assoc A, mul_assoc B, show pairVec ((extendedHessian e 0 u).1,
    (extendedHessian e 0 u).2) = fun x => (∑ i, hessianSymbol i
      (Manifold.frameDeriv e.toFun i (pairVec u) x)) + zeroOrder e 0 x (pairVec u x) from
    funext fun x => pairVec_extendedHessian_eq e 0 hu.1 (fun a => (hb a).1) x]
  refine mul_le_mul_of_nonneg_left ((hB' _ (contMDiff_pairVec hu.1 fun a => (hb a).1)).trans
    (mul_le_mul_of_nonneg_left ?_ hB)) hA
  refine (hC' (0 : M → ℍ[ℝ]) _ contMDiff_const fun a => (hb a).1).trans_eq ?_
  rw [jetNorm_zero_fun, zero_add]

variable (f : OrientedFrame o)

/-- The jet norms of two frames are equivalent. -/
theorem exists_jetNorm_frame_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ u →
      jetNorm f.toFun k u ≤ C * jetNorm e.toFun k u := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isLocallyFiniteMeasure_frameVolume f.isFrame
  have hm : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M → V, Continuous u →
      meanNorm f.toFun u ≤ C * meanNorm e.toFun u := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (Manifold.contMDiff_frameRatio e.isFrame f.isFrame).continuous.continuousOn
    refine ⟨√|B|, Real.sqrt_nonneg _, fun u hu => ?_⟩
    refine le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg) ?_
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), meanNorm_sq f.isFrame hu, meanNorm_sq e.isFrame hu,
      Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame f.isFrame,
      ← integral_const_mul]
    refine integral_mono
      (((Manifold.contMDiff_frameRatio e.isFrame f.isFrame).continuous.smul
        (hu.norm.fun_pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((integrable_of_continuous e.isFrame (hu.norm.fun_pow 2)).const_mul _) fun x => ?_
    rw [smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hB x trivial).trans (le_abs_self B)))
      (sq_nonneg _)
  obtain ⟨C₀, hC₀, hm⟩ := hm
  induction k with
  | zero => exact ⟨C₀, hC₀, fun u hu => hm u hu.continuous⟩
  | succ k ih =>
    obtain ⟨C, hC, hC'⟩ := ih
    choose D hD hD' using fun a b => exists_jetNorm_family_smul_le (P := V) e
      (isCompact_singleton (x := (0 : ℝ))) (φ := fun _ x => e.transition f x a b)
      ((contMDiff_transition e f a b).comp contMDiff_snd) k
    refine ⟨C₀ + C * ∑ a, ∑ b, D a b, add_nonneg hC₀ (mul_nonneg hC (Finset.sum_nonneg
      fun a _ => Finset.sum_nonneg fun b _ => hD a b)), fun u hu => ?_⟩
    rw [add_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine add_le_add ((hm u hu.continuous).trans
      (mul_le_mul_of_nonneg_left (meanNorm_le_jetNorm _ _) hC₀))
      (Finset.sum_le_sum fun a _ => ?_)
    refine (hC' _ (contMDiff_frameDeriv' f.isFrame a hu)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hsm : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞
        fun x => e.transition f x a b • Manifold.frameDeriv e.toFun b u x := fun b =>
      (contMDiff_transition e f a b).smul (contMDiff_frameDeriv' e.isFrame b hu)
    rw [show Manifold.frameDeriv f.toFun a u =
        ∑ b, fun x => e.transition f x a b • Manifold.frameDeriv e.toFun b u x by
      funext x
      rw [Manifold.frameDeriv_eq_sum_frameMatrix_smul e.isFrame f.toFun a u x, Finset.sum_apply]
      rfl, Finset.sum_mul]
    refine (jetNorm_sum_le e.isFrame k _ hsm).trans (Finset.sum_le_sum fun b _ => ?_)
    exact (hD' a b 0 rfl _ (contMDiff_frameDeriv' e.isFrame b hu)).trans
      (mul_le_mul_of_nonneg_left (jetNorm_frameDeriv_le k u b) (hD a b))

end Norms

variable [T2Space M]

/-- The adjoint in another frame, for a form moved by the cofactors. -/
theorem covAdjoint_matForm_cofactor (e f : OrientedFrame o) {w : Form M} (hw : IsConnection w) :
    covAdjoint f 0 (matForm (cofactorField e f) w) =
      fun x => (e.transition f x).det • covAdjoint e 0 w x := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have h0 := isConnection_trivial (M := M)
  set u := matForm (cofactorField e f) w
  have hu : IsConnection u := isConnection_matForm_cofactor e f hw
  obtain ⟨hls, hlr⟩ := contMDiff_covAdjoint_and_re (e := f) h0 hu
  obtain ⟨hrs, hrr⟩ := contMDiff_covAdjoint_and_re (e := e) h0 hw
  have hdet : ∀ x, 0 < (e.transition f x).det := det_transition_pos e f
  -- the adjoint tested on an imaginary function
  have key : ∀ (g : OrientedFrame o) {v : Form M}, IsConnection v → ∀ ξ : M → ℍ[ℝ],
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ →
        ∫ x, ⟪covAdjoint g 0 v x, ξ x⟫ ∂Manifold.frameVolume g.toFun =
          l2Inner g v (covDeriv g 0 ξ) := fun g v hv ξ hξ => by
    have h := integral_inner_extendedHessian g 0 h0 ((0 : M → ℍ[ℝ]), v) (ξ, 0) contMDiff_const
      (fun a => (hv a).1) hξ fun _ => contMDiff_const
    have hc : ∀ a x, starCovCurl g 0 (0 : Form M) a x = 0 := fun a x => by
      simp [starCovCurl, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
        Ring.lie_def]
      exact sub_self _
    simpa [pairInner, extendedHessian, hc, l2Inner] using h
  set d : M → ℍ[ℝ] := fun x =>
    covAdjoint f 0 u x - (e.transition f x).det • covAdjoint e 0 w x
  have hdets : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (e.transition f x).det :=
    Manifold.contMDiff_det_frameMatrix e.isFrame f.isFrame
  have hds : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ d := hls.sub (hdets.smul hrs)
  have h1 : l2Inner f u (covDeriv f 0 d) = l2Inner e w (covDeriv e 0 d) := by
    rw [show covDeriv f 0 d = matForm (e.transition f) (covDeriv e 0 d) by
      rw [← covDeriv_matForm e f 0 d,
        show matForm (e.transition f) (0 : Form M) = 0 by funext a x; simp [matForm]]]
    simp only [l2Inner]
    rw [Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame f.isFrame]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [u, real_inner_comm (matForm (e.transition f) (covDeriv e 0 d) _ x)]
    unfold cofactorField
    rw [sum_inner_matForm_cofactor (covDeriv e 0 d) w x (hdet x).ne']
    simp only [Manifold.frameRatio, ← transition_eq_frameMatrix, abs_of_pos (hdet x), smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (hdet x).ne', one_mul]
    exact Finset.sum_congr rfl fun a _ => real_inner_comm _ _
  rw [← key f hu d hds, ← key e hw d hds,
    Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame f.isFrame] at h1
  have hr : Continuous (Manifold.frameRatio e.isFrame f.toFun) :=
    (Manifold.contMDiff_frameRatio e.isFrame f.isFrame).continuous
  have hI1 : Continuous fun x =>
      Manifold.frameRatio e.isFrame f.toFun x • ⟪covAdjoint f 0 u x, d x⟫ :=
    hr.smul (hls.continuous.inner hds.continuous)
  have hI2 : Continuous fun x => ⟪covAdjoint e 0 w x, d x⟫ :=
    hrs.continuous.inner hds.continuous
  have h2 : ∫ x, Manifold.frameRatio e.isFrame f.toFun x * ⟪d x, d x⟫
      ∂Manifold.frameVolume e.toFun = 0 := by
    rw [← sub_eq_zero.2 h1, ← integral_sub (integrable_of_continuous e.isFrame hI1)
      (integrable_of_continuous e.isFrame hI2)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Manifold.frameRatio, ← transition_eq_frameMatrix, abs_of_pos (hdet x), smul_eq_mul,
      d, inner_sub_left, real_inner_smul_left, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ (hdet x).ne', one_mul]
  have hc : Continuous fun x => Manifold.frameRatio e.isFrame f.toFun x * ⟪d x, d x⟫ :=
    hr.mul (hds.continuous.inner hds.continuous)
  have hz := (integral_eq_zero_iff_of_nonneg (fun x =>
    mul_nonneg (Manifold.frameRatio_pos e.isFrame f.isFrame x).le real_inner_self_nonneg)
    (integrable_of_continuous e.isFrame hc)).1 h2
  refine funext fun x => sub_eq_zero.1 ?_
  have hx := congrFun ((hc.ae_eq_iff_eq (Manifold.frameVolume e.toFun) continuous_const).1 hz) x
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 hx).resolve_left
    (Manifold.frameRatio_pos e.isFrame f.isFrame x).ne')

variable (e : OrientedFrame o)

section Near

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : W → OrientedFrame o}
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : W × M => e.transition (F p.1) p.2 a b)
  {K : Set W} (hK : IsCompact K)

include hF hK

omit [T2Space M] in
/-- The rotations at two times differ by the distance of the fields in the top order. -/
theorem exists_formJet_curl_sub_le (τ : W) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K, ∀ η : ℝ, 0 ≤ η →
    (∀ x a b, |frameStar e (F s) x a b - frameStar e (F τ) x a b| ≤ η) →
      ∀ w : Form M, IsConnection w →
        formJet e k (starCovCurl e 0 (matForm (frameStar e (F s)) w) -
            starCovCurl e 0 (matForm (frameStar e (F τ)) w)) ≤
          C * (η * formJet e (k + 1) w + formJet e k w) := by
  obtain ⟨D, hD, hD'⟩ := exists_formJet_starCovCurl_le e k
  set T := fun s x => frameStar e (F s) x - frameStar e (F τ) x
  have hT : ∀ a b, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : W × M => T p.1 p.2 a b := fun a b =>
    ((contMDiff_frameStar_family e hF a b).sub
      ((contMDiff_frameStar_family e hF a b).comp
        (contMDiff_const (c := τ) |>.prodMk contMDiff_snd))).congr
      fun p => by simp [T]
  obtain ⟨C, hC, hC'⟩ := exists_formJet_succ_matForm_le e hK hT k
  refine ⟨D * (3 + C), by positivity, fun s hs η hη hb w hw => ?_⟩
  have hTc : IsConnection (matForm (T s) w) :=
    isConnection_matForm_of_smooth
      (fun a b => contMDiff_family_member (φ := fun t x => T t x a b) (hT a b) _) hw
  have hsplit : matForm (frameStar e (F s)) w =
      matForm (T s) w + matForm (frameStar e (F τ)) w := by
    funext a x
    simp [T, matForm, sub_smul, Finset.sum_sub_distrib]
  rw [hsplit, starCovCurl_zero_add hTc (isConnection_matForm_frameStar e (F τ) hw),
    add_sub_cancel_right]
  refine (hD' _ hTc).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hC' s hs η hη (fun x a b => by simpa [T] using hb x a b)
    w hw).trans ?_) hD
  have h1 := mul_nonneg hη (formJet_nonneg (e := e) (k + 1) w)
  have h2 := formJet_nonneg (e := e) k w
  nlinarith [mul_nonneg hC h1]

/-- **The two components of the frozen system.** -/
theorem exists_jetNorm_frozen_le (τ : W) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K, ∀ η : ℝ, 0 ≤ η →
    (∀ x a b, |frameStar e (F s) x a b - frameStar e (F τ) x a b| ≤ η) →
      ∀ v w : Form M, IsConnection v → IsConnection w →
        jetNorm (F τ).toFun k (pairVec ((0 : M → ℍ[ℝ]), matForm (cofactorField e (F τ)) v) -
            systemApply hessianSymbol (zeroOrder (F τ) 0) (F τ).toFun
              (pairVec (0, matForm (cofactorField e (F τ)) w))) ≤
          C * (jetNorm e.toFun k (covAdjoint e 0 w) +
            formJet e k (v - starCovCurl e 0 (matForm (frameStar e (F s)) w)) +
              η * formJet e (k + 1) w + formJet e k w) := by
  set f := F τ
  obtain ⟨N, hN, hN'⟩ := exists_jetNorm_frame_le (V := PairValue) e f k
  obtain ⟨J, hJ, hJ'⟩ := exists_jetNorm_pairVec_le (e := e) k
  obtain ⟨Q, hQ, hQ'⟩ := exists_formJet_const_matForm_le e
    (T := cofactorField e f) (fun a b =>
      contMDiff_family_member (φ := fun t x => cofactorField e (F t) x a b)
        (contMDiff_cofactorField_family e hF a b) τ)
    k
  obtain ⟨D, hD, hD'⟩ := exists_jetNorm_family_smul_le (P := ℍ[ℝ]) e
    (isCompact_singleton (x := (0 : ℝ))) (φ := fun _ x => (e.transition f x).det)
    ((Manifold.contMDiff_det_frameMatrix e.isFrame f.isFrame).comp contMDiff_snd) k
  obtain ⟨C, hC, hC'⟩ := exists_formJet_curl_sub_le e hF hK τ k
  refine ⟨N * J * (D + Q * (1 + C)), by positivity, fun s hs η hη hb v w hv hw => ?_⟩
  have hu := isConnection_matForm_cofactor e f hw
  have hcurl : ∀ g, IsConnection g → IsConnection (starCovCurl e 0 g) := fun g hg =>
    isConnection_starCovCurl_zero hg
  set r : Form M := v - starCovCurl e 0 (matForm (frameStar e f) w)
  have hr : IsConnection r := by
    have h := hv.add ((hcurl _ (isConnection_matForm_frameStar e f hw)).smul (-1))
    rwa [show v + (-1 : ℝ) • starCovCurl e 0 (matForm (frameStar e f) w) = r by
      simp only [r]; module] at h
  obtain ⟨hls, -⟩ := contMDiff_covAdjoint_and_re (e := e) isConnection_trivial hw
  set γ : M → ℍ[ℝ] := fun x => -((e.transition f x).det • covAdjoint e 0 w x)
  have hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ :=
    ((Manifold.contMDiff_det_frameMatrix e.isFrame f.isFrame).smul hls).neg
  have heq : pairVec ((0 : M → ℍ[ℝ]), matForm (cofactorField e f) v) -
      systemApply hessianSymbol (zeroOrder f 0) f.toFun
        (pairVec (0, matForm (cofactorField e f) w)) =
      pairVec (γ, matForm (cofactorField e f) r) := by
    rw [systemApply_pairVec fun a => (hu a).1, covAdjoint_matForm_cofactor e f hw,
      starCovCurl_matForm_cofactor e f hw]
    funext x
    ext j : 1
    fin_cases j <;> simp [pairVec, γ, r, matForm, smul_sub, Finset.sum_sub_distrib]
  rw [heq]
  refine (hN' _ (contMDiff_pairVec hγ fun a => (isConnection_matForm_cofactor e f hr a).1)).trans ?_
  rw [mul_assoc N J, mul_assoc N]
  refine mul_le_mul_of_nonneg_left
    ((hJ' _ _ hγ fun a => (isConnection_matForm_cofactor e f hr a).1).trans ?_) hN
  rw [mul_assoc J]
  refine mul_le_mul_of_nonneg_left ?_ hJ
  have hγle : jetNorm e.toFun k γ ≤ D * jetNorm e.toFun k (covAdjoint e 0 w) := by
    have hds : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun x => (e.transition f x).det • covAdjoint e 0 w x :=
      (Manifold.contMDiff_det_frameMatrix e.isFrame f.isFrame).smul hls
    rw [show γ = (-1 : ℝ) • fun x => (e.transition f x).det • covAdjoint e 0 w x by
      funext x; simp [γ], jetNorm_const_smul _ k hds e.isFrame]
    simpa using hD' 0 rfl _ hls
  set rs : Form M := v - starCovCurl e 0 (matForm (frameStar e (F s)) w)
  set dr : Form M := starCovCurl e 0 (matForm (frameStar e (F s)) w) -
    starCovCurl e 0 (matForm (frameStar e f) w)
  have hrs : IsConnection rs := by
    have h := hv.add ((hcurl _ (isConnection_matForm_frameStar e (F s) hw)).smul (-1))
    rwa [show v + (-1 : ℝ) • starCovCurl e 0 (matForm (frameStar e (F s)) w) = rs by
      simp only [rs]; module] at h
  have hdr : IsConnection dr := by
    have h := hr.add (hrs.smul (-1))
    rwa [show r + (-1 : ℝ) • rs = dr by simp only [r, rs, dr]; module] at h
  have hrle : formJet e k r ≤
      formJet e k rs + C * (η * formJet e (k + 1) w + formJet e k w) := by
    rw [show r = rs + dr by simp only [r, rs, dr]; abel]
    exact (formJet_add_le k (fun a => (hrs a).1) fun a => (hdr a).1).trans
      (add_le_add le_rfl (hC' s hs η hη hb w hw))
  have h1 := jetNorm_nonneg (e := e.toFun) k (covAdjoint e 0 w)
  have h2 := formJet_nonneg (e := e) k rs
  have h3 := mul_nonneg hη (formJet_nonneg (e := e) (k + 1) w)
  have h4 := formJet_nonneg (e := e) k w
  nlinarith [mul_le_mul_of_nonneg_left hrle hQ, hQ' r hr, hγle, mul_nonneg hD h2,
    mul_nonneg hD h3, mul_nonneg hD h4, mul_nonneg hQ h1, mul_nonneg (mul_nonneg hQ hC) h1,
    mul_nonneg (mul_nonneg hQ hC) h2, mul_nonneg hQ h3, mul_nonneg hQ h4]

omit [T2Space M] in
omit hK in
/-- A form and its components in the frozen frame. -/
theorem exists_formJet_le_frozen (τ : W) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Form M, IsConnection w →
    formJet e k w ≤
        C * jetNorm (F τ).toFun k (pairVec ((0 : M → ℍ[ℝ]), matForm (cofactorField e (F τ)) w)) ∧
      jetNorm (F τ).toFun k (pairVec ((0 : M → ℍ[ℝ]), matForm (cofactorField e (F τ)) w)) ≤
        C * formJet e k w := by
  set f := F τ
  obtain ⟨N, hN, hN'⟩ := exists_jetNorm_frame_le (V := PairValue) e f k
  obtain ⟨N₁, hN₁, hN₁'⟩ := exists_jetNorm_frame_le (V := PairValue) f e k
  obtain ⟨J, hJ, hJ'⟩ := exists_jetNorm_pairVec_le (e := e) k
  obtain ⟨I, hI, hI'⟩ := exists_formJet_le_pairVec (e := e) k
  obtain ⟨Q, hQ, hQ'⟩ := exists_formJet_const_matForm_le e
    (T := cofactorField e f) (fun a b =>
      contMDiff_family_member (φ := fun t x => cofactorField e (F t) x a b)
        (contMDiff_cofactorField_family e hF a b) τ)
    k
  obtain ⟨Q₁, hQ₁, hQ₁'⟩ := exists_formJet_const_matForm_le e
    (T := cofactorField f e) (fun a b => by
      simp only [cofactorField_apply]
      exact ((contMDiff_transition f e _ _).mul (contMDiff_transition f e _ _)).sub
        ((contMDiff_transition f e _ _).mul (contMDiff_transition f e _ _))) k
  refine ⟨Q₁ * I * N₁ + N * J * Q, by positivity, fun w hw => ?_⟩
  have hu := isConnection_matForm_cofactor e f hw
  set u := matForm (cofactorField e f) w
  set U := pairVec ((0 : M → ℍ[ℝ]), u)
  have hU : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ U :=
    contMDiff_pairVec (u := ((0 : M → ℍ[ℝ]), u)) contMDiff_const fun a => (hu a).1
  refine ⟨?_, ?_⟩
  · rw [add_mul]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (jetNorm_nonneg _ _))
    conv_lhs => rw [show w = matForm (cofactorField f e) u from
      (matForm_cofactorField_symm e f w).symm]
    refine (hQ₁' _ hu).trans ?_
    rw [mul_assoc Q₁, mul_assoc Q₁]
    refine mul_le_mul_of_nonneg_left
      ((hI' (0 : M → ℍ[ℝ]) _ contMDiff_const fun a => (hu a).1).trans ?_) hQ₁
    rw [mul_assoc I]
    exact mul_le_mul_of_nonneg_left (hN₁' _ hU) hI
  · rw [add_mul]
    refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (formJet_nonneg _ _)) ?_
    refine (hN' _ hU).trans ?_
    rw [mul_assoc N, mul_assoc N]
    refine mul_le_mul_of_nonneg_left
      ((hJ' (0 : M → ℍ[ℝ]) _ contMDiff_const fun a => (hu a).1).trans ?_) hN
    rw [jetNorm_zero_fun, zero_add, mul_assoc J]
    exact mul_le_mul_of_nonneg_left (hQ' w hw) hJ

/-- **The estimate near one time.** -/
theorem exists_integral_formJet_le_near (τ : W) (k : ℕ) : ∃ η > 0, ∀ δ > 0, ∃ C : ℝ, 0 ≤ C ∧
    ∀ Φ : ℝ → OrientedFrame o, (∀ i j, IsSmoothFamily fun t x => e.transition (Φ t) x i j) →
    ∀ w : ℝ → Form M, IsSmoothPath w → (∀ t, IsConnection (w t)) → ∀ a b : ℝ, a + 2 * δ ≤ b →
      b ≤ a + 1 → (∀ t ∈ Icc a b, ∃ s ∈ K, Φ t = F s ∧
        ∀ x i j, |frameStar e (F s) x i j - frameStar e (F τ) x i j| ≤ η) →
      ∫ t in (a + δ)..(b - δ),
          (formJet e (k + 1) (w t) ^ 2 + formJet e k (formVelocity w t) ^ 2) ≤
        C * ∫ t in a..b, (jetNorm e.toFun k (covAdjoint e 0 (w t)) ^ 2 +
          formJet e k (formVelocity w t - starCovCurl e 0 (matForm (frameStar e (Φ t)) (w t))) ^ 2 +
            formJet e k (w t) ^ 2) := by
  set f := F τ
  obtain ⟨ε, hε, hest⟩ := exists_integral_jetNorm_le_of_small f
    (contMDiff_zeroOrder f (B := (0 : Form M)) fun _ => contMDiff_const)
    (fun _ _ hg hg' => integral_inner_systemApply_zeroOrder hg hg') inner_hessianSymbol
    hessianSymbol_clifford k 1
  obtain ⟨D, hD, hD'⟩ := exists_jetNorm_frozen_le e hF hK τ k
  obtain ⟨Q, hQ, hQ'⟩ := exists_formJet_le_frozen e hF τ (k + 1)
  obtain ⟨Q₀, hQ₀, hQ₀'⟩ := exists_formJet_le_frozen e hF τ k
  refine ⟨ε / (D * Q + 1), by positivity, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hC'⟩ := hest δ hδ
  refine ⟨(Q ^ 2 + Q₀ ^ 2) * (C * (3 * D ^ 2 + Q₀ ^ 2)), by positivity,
    fun Φ hΦ w hw hw' a b hab hb1 hclose => ?_⟩
  set u : ℝ → M → PairValue := fun t => pairVec ((0 : M → ℍ[ℝ]), matForm (cofactorField e f) (w t))
  have hus : IsSmoothPath fun t => matForm (cofactorField e f) (w t) := fun a =>
    show ContMDiff _ _ _ fun p : ℝ × M => ∑ b, cofactorField e f p.2 a b • w p.1 b p.2 from
      contMDiff_finsetSum fun b _ =>
        ((contMDiff_cofactorField_family e hF a b).comp
          (contMDiff_const (c := τ) |>.prodMk contMDiff_snd)).smul (hw b)
  have hu : IsSmoothFamily u := isSmoothFamily_pairVec hus
  have hv : ∀ t, IsConnection (formVelocity w t) := isConnection_formVelocity hw hw'
  have hdu : ∀ t, timePartial u t =
      pairVec ((0 : M → ℍ[ℝ]), matForm (cofactorField e f) (formVelocity w t)) := fun t => by
    refine (timePartial_pairVec hus t).trans (congrArg (fun b => pairVec ((0 : M → ℍ[ℝ]), b)) ?_)
    funext i x
    exact (HasDerivAt.fun_sum fun b _ =>
      (hasDerivAt_formVelocity hw t b x).fun_const_smul (cofactorField e f x i b)).deriv
  set rest : ℝ → Form M := fun t =>
    formVelocity w t - starCovCurl e 0 (matForm (frameStar e (Φ t)) (w t))
  have hrest : IsSmoothPath rest := fun c =>
    (isSmoothPath_formVelocity hw c).sub
      ((isSmoothFamily_covAdjoint_starCovCurl (e := e)
        (isSmoothPath_matForm_frameStar e hΦ hw)).2 c)
  set A : ℝ → ℝ := fun t => jetNorm e.toFun k (covAdjoint e 0 (w t))
  have hA : Continuous A :=
    continuous_jetNorm e (isSmoothFamily_covAdjoint_starCovCurl (e := e) hw).1 k
  set R : ℝ → ℝ := fun t => D * (A t + formJet e k (rest t) + formJet e k (w t))
  have hRc : Continuous R :=
    ((hA.add (continuous_formJet hrest k)).add (continuous_formJet hw k)).const_mul D
  have hR0 : ∀ t, 0 ≤ R t := fun t => mul_nonneg hD (add_nonneg (add_nonneg
    (jetNorm_nonneg _ _) (formJet_nonneg _ _)) (formJet_nonneg _ _))
  have hdef : ∀ t ∈ Icc a b, jetNorm f.toFun k
      (evolutionDefect f hessianSymbol (zeroOrder f 0) u t) ≤
        ε * jetNorm f.toFun (k + 1) (u t) + R t := fun t ht => by
    obtain ⟨s, hs, hFs, hsη⟩ := hclose t ht
    rw [evolutionDefect, hdu]
    refine (hD' s hs _ (by positivity) hsη _ _ (hv t) (hw' t)).trans ?_
    rw [← hFs]
    have h1 := (hQ' (w t) (hw' t)).1
    have hsmall : D * (ε / (D * Q + 1) * formJet e (k + 1) (w t)) ≤
        ε * jetNorm f.toFun (k + 1) (u t) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hD).trans ?_
      rw [show D * (ε / (D * Q + 1) * (Q * jetNorm f.toFun (k + 1) (u t))) =
        D * Q / (D * Q + 1) * (ε * jetNorm f.toFun (k + 1) (u t)) by ring]
      refine mul_le_of_le_one_left (mul_nonneg hε.le (jetNorm_nonneg _ _)) ?_
      rw [div_le_one (by positivity)]
      linarith
    simp only [R, A, rest]
    linarith
  have h := hC' u hu a b hab hb1 R hRc hR0 hdef
  set q : ℝ → ℝ := fun t => jetNorm f.toFun (k + 1) (u t) ^ 2 +
    jetNorm f.toFun k (timePartial u t) ^ 2
  set T : ℝ → ℝ := fun t => A t ^ 2 + formJet e k (rest t) ^ 2 + formJet e k (w t) ^ 2
  have hTc : Continuous T := ((hA.pow 2).add ((continuous_formJet hrest k).pow 2)).add
    ((continuous_formJet hw k).pow 2)
  have hqc : Continuous q := ((continuous_jetNorm f hu _).pow 2).add
    ((continuous_jetNorm f (contMDiff_timeDeriv hu) _).pow 2)
  calc ∫ t in (a + δ)..(b - δ), (formJet e (k + 1) (w t) ^ 2 + formJet e k (formVelocity w t) ^ 2)
      ≤ ∫ t in (a + δ)..(b - δ), (Q ^ 2 + Q₀ ^ 2) * q t := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((((continuous_formJet hw _).pow 2).add ((continuous_formJet
            (isSmoothPath_formVelocity hw) _).pow 2)).intervalIntegrable _ _)
          ((continuous_const.mul hqc).intervalIntegrable _ _) fun t _ => ?_
        have h1 := pow_le_pow_left₀ (formJet_nonneg _ _) (hQ' (w t) (hw' t)).1 2
        have h2 := pow_le_pow_left₀ (formJet_nonneg _ _) (hQ₀' _ (hv t)).1 2
        rw [mul_pow] at h1 h2
        simp only [q, hdu]
        nlinarith [mul_nonneg (sq_nonneg Q₀) (sq_nonneg (jetNorm f.toFun (k + 1) (u t))),
          mul_nonneg (sq_nonneg Q) (sq_nonneg (jetNorm f.toFun k
            (pairVec ((0 : M → ℍ[ℝ]), matForm (cofactorField e f) (formVelocity w t)))))]
    _ ≤ (Q ^ 2 + Q₀ ^ 2) * (C * ∫ t in a..b, (R t ^ 2 + jetNorm f.toFun k (u t) ^ 2)) := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (Q ^ 2 + Q₀ ^ 2) * (C * ∫ t in a..b, (3 * D ^ 2 + Q₀ ^ 2) * T t) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC) (by positivity)
        refine intervalIntegral.integral_mono_on (by linarith)
          (((hRc.pow 2).add ((continuous_jetNorm f hu k).pow 2)).intervalIntegrable _ _)
          ((continuous_const.mul hTc).intervalIntegrable _ _) fun t _ => ?_
        have h1 := pow_le_pow_left₀ (jetNorm_nonneg _ _) (hQ₀' _ (hw' t)).2 2
        rw [mul_pow] at h1
        have h3 : (A t + formJet e k (rest t) + formJet e k (w t)) ^ 2 ≤ 3 * T t := by
          simp only [T]
          nlinarith [sq_nonneg (A t - formJet e k (rest t)), sq_nonneg (A t - formJet e k (w t)),
            sq_nonneg (formJet e k (rest t) - formJet e k (w t))]
        have h4 : formJet e k (w t) ^ 2 ≤ T t :=
          le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
        simp only [R, mul_pow, u]
        nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg D),
          mul_le_mul_of_nonneg_left h4 (sq_nonneg Q₀)]
    _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        ring

/-- The elliptic estimate near one time. -/
theorem exists_formJet_succ_le_near (τ : W) (k : ℕ) : ∃ η > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K,
    (∀ x i j, |frameStar e (F s) x i j - frameStar e (F τ) x i j| ≤ η) →
      ∀ w : Form M, IsConnection w → formJet e (k + 1) w ≤
        C * (jetNorm e.toFun k (covAdjoint e 0 w) +
          formJet e k (starCovCurl e 0 (matForm (frameStar e (F s)) w)) + formJet e k w) := by
  set f := F τ
  obtain ⟨G, hG, hG'⟩ := jetNorm_succ_le_of_diracType f.isFrame inner_hessianSymbol
    hessianSymbol_clifford (contMDiff_zeroOrder f (B := (0 : Form M)) fun _ => contMDiff_const)
    k
  obtain ⟨D, hD, hD'⟩ := exists_jetNorm_frozen_le e hF hK τ k
  obtain ⟨Q, hQ, hQ'⟩ := exists_formJet_le_frozen e hF τ (k + 1)
  obtain ⟨Q₀, hQ₀, hQ₀'⟩ := exists_formJet_le_frozen e hF τ k
  refine ⟨1 / (2 * (Q * G * D + 1)), by positivity, 2 * (Q * G * (D + Q₀)), by positivity,
    fun s hs hη w hw => ?_⟩
  set u := pairVec ((0 : M → ℍ[ℝ]), matForm (cofactorField e f) w)
  have hz : pairVec ((0 : M → ℍ[ℝ]), matForm (cofactorField e f) (0 : Form M)) = 0 := by
    funext x
    ext j : 1
    fin_cases j <;> simp [pairVec, matForm]
  have h := hD' s hs _ (by positivity) hη 0 w isConnection_trivial hw
  rw [hz, zero_sub] at h
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ u :=
    contMDiff_pairVec (u := ((0 : M → ℍ[ℝ]), _)) contMDiff_const
      fun a => (isConnection_matForm_cofactor e f hw a).1
  have hsys : jetNorm f.toFun k (systemApply hessianSymbol (zeroOrder f 0) f.toFun u) ≤
      D * (jetNorm e.toFun k (covAdjoint e 0 w) +
        formJet e k (starCovCurl e 0 (matForm (frameStar e (F s)) w)) +
          1 / (2 * (Q * G * D + 1)) * formJet e (k + 1) w + formJet e k w) := by
    have hY := contMDiff_zeroOrder f (B := (0 : Form M)) fun _ => contMDiff_const
    rw [show -systemApply hessianSymbol (zeroOrder f 0) f.toFun u =
      (-1 : ℝ) • systemApply hessianSymbol (zeroOrder f 0) f.toFun u by simp,
      jetNorm_const_smul _ k (contMDiff_systemApply f.isFrame hY hu) f.isFrame, abs_neg, abs_one,
      one_mul] at h
    have hneg : formJet e k ((0 : Form M) - starCovCurl e 0 (matForm (frameStar e (F s)) w)) =
        formJet e k (starCovCurl e 0 (matForm (frameStar e (F s)) w)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show ((0 : Form M) - starCovCurl e 0 (matForm (frameStar e (F s)) w)) a =
        (-1 : ℝ) • starCovCurl e 0 (matForm (frameStar e (F s)) w) a by funext x; simp,
        jetNorm_const_smul _ k (isConnection_starCovCurl_zero
          (isConnection_matForm_frameStar e (F s) hw) a).1 e.isFrame, abs_neg, abs_one, one_mul]
    rwa [hneg] at h
  have h1 := ((hQ' w hw).1).trans (mul_le_mul_of_nonneg_left ((hG' u hu).trans
    (mul_le_mul_of_nonneg_left (add_le_add hsys (hQ₀' w hw).2) hG)) hQ)
  set X := formJet e (k + 1) w
  set S₀ := jetNorm e.toFun k (covAdjoint e 0 w) +
    formJet e k (starCovCurl e 0 (matForm (frameStar e (F s)) w))
  have hX : 0 ≤ X := formJet_nonneg _ _
  have hS : 0 ≤ S₀ := add_nonneg (jetNorm_nonneg _ _) (formJet_nonneg _ _)
  have hw0 := formJet_nonneg (e := e) k w
  have hsmall : Q * G * D * (1 / (2 * (Q * G * D + 1)) * X) ≤ X / 2 := by
    rw [show Q * G * D * (1 / (2 * (Q * G * D + 1)) * X) =
      Q * G * D / (Q * G * D + 1) * (X / 2) by rw [one_div, mul_inv]; ring]
    refine mul_le_of_le_one_left (by linarith) ?_
    rw [div_le_one (by positivity)]
    linarith
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hQ hG) hQ₀) hS]

end Near

section Path

variable {F : ℝ → ℝ → OrientedFrame o}
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
  {J : Set ℝ} (hJ : IsCompact J) {R : ℝ} (hR : 0 ≤ R)
  (hFR : ∀ s ∈ J, ∀ t, F s t = F s (max (-R) (min R t)))

include hF hJ hR hFR

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- Finitely many parameters and times serve as centres for all short intervals. -/
theorem exists_centres {η : ℝ × ℝ → ℝ} (hη : ∀ τ, 0 < η τ) :
    ∃ (T : Finset (ℝ × ℝ)) (r : ℝ), 0 < r ∧ ∀ s ∈ J, ∀ a, ∃ τ ∈ T, ∀ t, |t - a| < r →
      ∀ x i j, |frameStar e (F s t) x i j - frameStar e (F τ.1 τ.2) x i j| ≤ η τ := by
  have hS := contMDiff_frameStar_family e (F := fun q : ℝ × ℝ => F q.1 q.2) hF
  have hc₀ : ∀ i j, Continuous fun p : (ℝ × ℝ) × M => frameStar e (F p.1.1 p.1.2) p.2 i j :=
    fun i j => (hS i j).continuous
  have hslice : ∀ (τ : ℝ × ℝ) i j, Continuous fun x => frameStar e (F τ.1 τ.2) x i j :=
    fun τ i j => by
      have h := (hc₀ i j).comp (Continuous.prodMk_right τ)
      simpa [Function.comp_def] using h
  set U : ℝ × ℝ → Set (ℝ × ℝ) := fun τ =>
    {q | ∀ x i j, |frameStar e (F q.1 q.2) x i j - frameStar e (F τ.1 τ.2) x i j| < η τ}
  have hU : ∀ τ, IsOpen (U τ) := fun τ => by
    rw [isOpen_iff_eventually]
    intro q hq
    have hP : ∀ x ∈ (univ : Set M), ∀ᶠ z in 𝓝 (q, x), ∀ i j : Fin 3,
        |frameStar e (F z.1.1 z.1.2) z.2 i j - frameStar e (F τ.1 τ.2) z.2 i j| < η τ :=
      fun x _ => by
      rw [eventually_all]
      intro i
      rw [eventually_all]
      intro j
      have hc := hc₀ i j
      have hc' : Continuous fun p : (ℝ × ℝ) × M => frameStar e (F τ.1 τ.2) p.2 i j :=
        (hslice τ i j).comp' continuous_snd
      exact ((hc.sub hc').abs).continuousAt.eventually_lt continuousAt_const (hq x i j)
    have hev := IsCompact.eventually_forall_of_forall_eventually (P := fun (p : ℝ × ℝ) (x : M) =>
      ∀ i j : Fin 3, |frameStar e (F p.1 p.2) x i j - frameStar e (F τ.1 τ.2) x i j| < η τ)
      (isCompact_univ (X := M)) hP
    exact hev.mono fun p hp x => hp x trivial
  obtain ⟨T, hT⟩ := (hJ.prod (isCompact_Icc (a := -R) (b := R))).elim_finite_subcover U hU
    fun q _ => mem_iUnion.2 ⟨q, fun x i j => by simpa using hη q⟩
  obtain ⟨r, hr, hr'⟩ := lebesgue_number_lemma_of_metric (c := fun τ : T => U τ)
    (hJ.prod (isCompact_Icc (a := -R) (b := R))) (fun τ => hU τ) fun q hq => by
      obtain ⟨τ, hτ, hq⟩ := mem_iUnion₂.1 (hT hq)
      exact mem_iUnion.2 ⟨⟨τ, hτ⟩, hq⟩
  refine ⟨T, r, hr, fun s hs a => ?_⟩
  obtain ⟨⟨τ, hτ⟩, hsub⟩ := hr' (s, max (-R) (min R a))
    ⟨hs, le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨τ, hτ, fun t ht x i j => ?_⟩
  have hmem : (s, max (-R) (min R t)) ∈ Metric.ball (s, max (-R) (min R a)) r := by
    rw [Metric.mem_ball, dist_prod_same_left, Real.dist_eq]
    refine lt_of_le_of_lt ((abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)))) ht
  have h := hsub hmem
  simp only [U, mem_ofPred_eq] at h
  rw [hFR s hs t]
  exact (h x i j).le

/-- **The interior estimate along paths of frames**, in every order and uniformly in the
parameter. -/
theorem exists_integral_formJet_frameStar_le (k : ℕ) (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ J, ∀ w : ℝ → Form M, IsSmoothPath w → (∀ t, IsConnection (w t)) →
      ∀ a b : ℝ, a + 2 * δ ≤ b → b ≤ a + L →
        ∫ t in (a + δ)..(b - δ),
            (formJet e (k + 1) (w t) ^ 2 + formJet e k (formVelocity w t) ^ 2) ≤
          C * ∫ t in a..b, (jetNorm e.toFun k (covAdjoint e 0 (w t)) ^ 2 +
            formJet e k (formVelocity w t -
              starCovCurl e 0 (matForm (frameStar e (F s t)) (w t))) ^ 2 +
                formJet e k (w t) ^ 2) := by
  choose η hη hnear using fun τ => exists_integral_formJet_le_near e
    (F := fun q : ℝ × ℝ => F q.1 q.2) hF (hJ.prod (isCompact_Icc (a := -R) (b := R))) τ k
  obtain ⟨T, r, hr, hcentre⟩ := exists_centres e hF hJ hR hFR hη
  set h := min δ (min (r / 3) (1 / 3))
  have hh : 0 < h := lt_min hδ (lt_min (by linarith) (by norm_num))
  have hhδ : h ≤ δ := min_le_left _ _
  have hhr : h ≤ r / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hh1 : h ≤ 1 / 3 := (min_le_right _ _).trans (min_le_right _ _)
  choose C hC hC' using fun τ => hnear τ (h / 2) (half_pos hh)
  set C' := ∑ τ ∈ T, C τ
  have hC0 : 0 ≤ C' := Finset.sum_nonneg fun τ _ => hC τ
  obtain ⟨n, hn⟩ := exists_nat_ge (L / h)
  refine ⟨n * C', by positivity, fun s hs w hw hw' a b hab hbL => ?_⟩
  have hFs := (isSmoothFramePath_member hF s).smooth
  set Q : ℝ → ℝ := fun t => formJet e (k + 1) (w t) ^ 2 + formJet e k (formVelocity w t) ^ 2
  set S : ℝ → ℝ := fun t => jetNorm e.toFun k (covAdjoint e 0 (w t)) ^ 2 +
    formJet e k (formVelocity w t - starCovCurl e 0 (matForm (frameStar e (F s t)) (w t))) ^ 2 +
      formJet e k (w t) ^ 2
  have hQc : Continuous Q := ((continuous_formJet hw _).pow 2).add
    ((continuous_formJet (isSmoothPath_formVelocity hw) _).pow 2)
  have hSc : Continuous S := by
    refine ((Continuous.pow ?_ 2).add ((continuous_formJet (fun c => ?_) k).pow 2)).add
      ((continuous_formJet hw k).pow 2)
    · exact continuous_jetNorm e ((isSmoothFamily_covAdjoint_starCovCurl (e := e) hw).1) k
    · exact (isSmoothPath_formVelocity hw c).sub
        ((isSmoothFamily_covAdjoint_starCovCurl (e := e)
        (isSmoothPath_matForm_frameStar e hFs hw)).2 c)
  have hS0 : ∀ t, 0 ≤ S t := fun t => by positivity
  have hI : 0 ≤ ∫ t in a..b, S t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => hS0 t
  have hpiece : ∀ p q, a + δ ≤ p → p ≤ q → q ≤ b - δ → q - p ≤ h →
      ∫ t in p..q, Q t ≤ C' * ∫ t in a..b, S t := fun p q hp hpq hq hqp => by
    obtain ⟨τ, hτ, hclose⟩ := hcentre s hs p
    have h1 := hC' τ _ hFs w hw hw' (p - h / 2) (q + h / 2) (by linarith) (by linarith)
      fun t ht => by
      refine ⟨(s, max (-R) (min R t)),
        ⟨hs, le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, hFR s hs t, ?_⟩
      simp only
      rw [← hFR s hs t]
      exact hclose t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [sub_add_cancel, add_sub_cancel_right] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (Eventually.of_forall hS0) (hSc.intervalIntegrable a b)) (hC τ)).trans ?_)
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun τ _ => hC τ) hτ) hI
  have hind : ∀ m : ℕ, ∀ p q, a + δ ≤ p → p ≤ q → q ≤ b - δ → q - p ≤ m * h →
      ∫ t in p..q, Q t ≤ m * C' * ∫ t in a..b, S t := by
    intro m
    induction m with
    | zero =>
      intro p q _ hpq _ hqp
      simp only [Nat.cast_zero, zero_mul] at hqp ⊢
      rw [show q = p by linarith, intervalIntegral.integral_same]
    | succ m ih =>
      intro p q hp hpq hq hqp
      set c := max p (q - h)
      have hc1 : p ≤ c := le_max_left _ _
      have hc2 : c ≤ q := max_le hpq (by linarith)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hQc.intervalIntegrable p c)
        (hQc.intervalIntegrable c q), Nat.cast_succ, add_mul, add_mul, one_mul]
      refine add_le_add (ih p c hp hc1 (by linarith) ?_)
        (hpiece c q (by linarith) hc2 hq (by linarith [le_max_right p (q - h)]))
      push_cast at hqp
      rcases le_total p (q - h) with hle | hle
      · rw [show c = q - h from max_eq_right hle]; linarith
      · rw [show c = p from max_eq_left hle, sub_self]; positivity
  refine hind n _ _ le_rfl (by linarith) le_rfl ?_
  rw [div_le_iff₀ hh] at hn
  linarith

/-- **The elliptic estimate along paths of frames**, uniformly in the parameter and the time. -/
theorem exists_formJet_succ_frameStar_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ J, ∀ t (w : Form M),
    IsConnection w → formJet e (k + 1) w ≤ C * (jetNorm e.toFun k (covAdjoint e 0 w) +
      formJet e k (starCovCurl e 0 (matForm (frameStar e (F s t)) w)) + formJet e k w) := by
  choose η hη C hC hC' using fun τ => exists_formJet_succ_le_near e
    (F := fun q : ℝ × ℝ => F q.1 q.2) hF (hJ.prod (isCompact_Icc (a := -R) (b := R))) τ k
  obtain ⟨T, r, hr, hcentre⟩ := exists_centres e hF hJ hR hFR hη
  refine ⟨∑ τ ∈ T, C τ, Finset.sum_nonneg fun τ _ => hC τ, fun s hs t w hw => ?_⟩
  obtain ⟨τ, hτ, hclose⟩ := hcentre s hs t
  have h := hC' τ (s, max (-R) (min R t))
    ⟨hs, le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    (by simp only; rw [← hFR s hs t]; exact hclose t (by simpa using hr)) w hw
  simp only at h
  rw [← hFR s hs t] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun τ _ => hC τ) hτ)
    (add_nonneg (add_nonneg (jetNorm_nonneg _ _) (formJet_nonneg _ _)) (formJet_nonneg _ _)))

end Path

end FarTopology.InstantonClosed
