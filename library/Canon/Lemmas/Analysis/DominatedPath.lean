/-
Paths of functions whose derivatives of every order are dominated by one function.
-/
import Canon.Lemmas.Riemannian.FlowLimit.SmoothLimit
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# Dominated families and paths

A family of functions is dominated by a function `b` if the derivatives of every order are at most a
multiple of `b`, uniformly in the family. A smooth function of a time and a point, with derivatives
dominated by a function of the point, is the same as a path of functions whose derivatives in time
and errors of linearisation are dominated. So a linear operator that keeps dominated families keeps
such functions.

## Main definitions

* `DominatedFamily.IsDominated`: dominated families.
* `DominatedFamily.IsPath`: a path with its derivatives in time.

## Main results

* `DominatedFamily.IsPath.contDiff`, `DominatedFamily.exists_isPath`: paths are smooth functions.
* `DominatedFamily.contDiff_map`: **linear operators on dominated families** keep smooth functions
  of the time and the point.
-/

open Filter Function Topology
open scoped ContDiff

noncomputable section

namespace DominatedFamily

universe u

variable {E F G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {b : E → ℝ} {ι : Type*}

/-- The functions of the family are smooth, and their derivatives of every order are at most a
multiple of `b`, uniformly in the family. -/
def IsDominated (b : E → ℝ) (g : ι → E → F) : Prop :=
  (∀ i, ContDiff ℝ ∞ (g i)) ∧ ∀ n : ℕ, ∃ C, ∀ i x, ‖iteratedFDeriv ℝ n (g i) x‖ ≤ C * b x

/-- Sums of dominated families are dominated. -/
theorem IsDominated.add {g g' : ι → E → F} (h : IsDominated b g) (h' : IsDominated b g') :
    IsDominated b fun i x => g i x + g' i x := by
  refine ⟨fun i => (h.1 i).add (h'.1 i), fun n => ?_⟩
  obtain ⟨C, hC⟩ := h.2 n
  obtain ⟨C', hC'⟩ := h'.2 n
  refine ⟨C + C', fun i x => ?_⟩
  have h1 : iteratedFDeriv ℝ n (fun x => g i x + g' i x) x =
      iteratedFDeriv ℝ n (g i) x + iteratedFDeriv ℝ n (g' i) x :=
    iteratedFDeriv_add_apply ((h.1 i).contDiffAt.of_le (by exact_mod_cast le_top))
      ((h'.1 i).contDiffAt.of_le (by exact_mod_cast le_top))
  rw [h1, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC i x) (hC' i x))

/-- Bounded operators keep dominated families. -/
theorem IsDominated.clm_comp {g : ι → E → F} (h : IsDominated b g) (L : F →L[ℝ] G) :
    IsDominated b fun i x => L (g i x) := by
  refine ⟨fun i => L.contDiff.comp (h.1 i), fun n => ?_⟩
  obtain ⟨C, hC⟩ := h.2 n
  refine ⟨‖L‖ * C, fun i x => ?_⟩
  rw [mul_assoc]
  exact (L.norm_iteratedFDeriv_comp_left (f := g i) (h.1 i).contDiffAt
    (by exact_mod_cast le_top)).trans (mul_le_mul_of_nonneg_left (hC i x) (norm_nonneg L))

/-- Families dominated by a function are dominated by larger ones. -/
theorem IsDominated.mono {g : ι → E → F} (h : IsDominated b g) (hb : ∀ x, 0 ≤ b x) {b' : E → ℝ}
    {K : ℝ} (hb' : ∀ x, b x ≤ K * b' x) : IsDominated b' g := by
  refine ⟨h.1, fun n => ?_⟩
  obtain ⟨C, hC⟩ := h.2 n
  refine ⟨|C| * K, fun i x => (hC i x).trans ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (hb x)).trans
    (mul_le_mul_of_nonneg_left (hb' x) (abs_nonneg C))

/-- Reflections of a dominated family are dominated. -/
theorem IsDominated.comp_neg {g : ι → E → F} (h : IsDominated b g) (hb : ∀ x, b (-x) = b x) :
    IsDominated b fun i x => g i (-x) := by
  refine ⟨fun i => (h.1 i).comp contDiff_neg, fun n => (h.2 n).imp fun C hC i x => ?_⟩
  rw [← hb]
  exact ((LinearIsometryEquiv.neg ℝ).norm_iteratedFDeriv_comp_right (g i) x n).trans_le (hC i (-x))

/-- The derivatives of a dominated family are dominated. -/
theorem IsDominated.fderiv {g : ι → E → F} (h : IsDominated b g) :
    IsDominated b fun i => fderiv ℝ (g i) := by
  refine ⟨fun i => (h.1 i).fderiv_right (by simp), fun n => ?_⟩
  obtain ⟨C, hC⟩ := h.2 (n + 1)
  exact ⟨C, fun i x => norm_iteratedFDeriv_fderiv.trans_le (hC i x)⟩

/-- A path of functions with its derivatives in time: all are dominated, and so are the errors of
linearisation. -/
structure IsPath (b : E → ℝ) (w : ℕ → ℝ → E → F) : Prop where
  isDominated (k : ℕ) : IsDominated b (w k)
  taylor (k : ℕ) : IsDominated b fun (p : ℝ × ℝ) x =>
    ((p.1 - p.2) ^ 2)⁻¹ • (w k p.1 x - w k p.2 x - (p.1 - p.2) • w (k + 1) p.2 x)

variable {w : ℕ → ℝ → E → F}

/-- The derivatives in time of a path. -/
theorem IsPath.hasDerivAt (h : IsPath b w) (k : ℕ) (t : ℝ) (x : E) :
    HasDerivAt (fun s => w k s x) (w (k + 1) t x) t := by
  obtain ⟨C, hC⟩ := (h.taylor k).2 0
  have h1 : ∀ s, ‖w k s x - w k t x - (s - t) • w (k + 1) t x‖ ≤ C * b x * ‖s - t‖ ^ 2 := by
    intro s
    rcases eq_or_ne s t with rfl | hst
    · simp
    · have h2 := hC (s, t) x
      have h3 : 0 < (s - t) ^ 2 := by positivity [sub_ne_zero.2 hst]
      rw [norm_iteratedFDeriv_zero, norm_smul, norm_inv, Real.norm_of_nonneg h3.le,
        inv_mul_le_iff₀ h3] at h2
      rw [Real.norm_eq_abs, sq_abs]
      linarith
  rw [hasDerivAt_iff_isLittleO]
  refine (Asymptotics.IsBigO.of_bound (C * b x) (Eventually.of_forall fun s => ?_)).trans_isLittleO
    (g := fun s => ‖s - t‖ ^ 2) ?_
  · rw [norm_pow, norm_norm]
    exact h1 s
  · have h2 : Tendsto (fun s => s - t) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto (f := fun s : ℝ => s - t) t
    exact ((Asymptotics.isLittleO_norm_pow_id one_lt_two).comp_tendsto h2)

/-- Dominated families are bounded if `b` is. -/
theorem IsDominated.exists_norm_le {g : ι → E → F} (h : IsDominated b g) (hb0 : ∀ x, 0 ≤ b x)
    (hb : ∀ x, b x ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖g i x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.2 0
  refine ⟨|C|, abs_nonneg C, fun i x => ?_⟩
  have h1 := hC i x
  rw [norm_iteratedFDeriv_zero] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (hb0 x)).trans
    (mul_le_of_le_one_right (abs_nonneg C) (hb x)))

/-- The function of a path is continuous in the time and the point. -/
theorem IsPath.continuous (h : IsPath b w) (hb0 : ∀ x, 0 ≤ b x) (hb : ∀ x, b x ≤ 1) (k : ℕ) :
    Continuous fun p : ℝ × E => w k p.1 p.2 := by
  obtain ⟨C, hC0, hC⟩ := (h.isDominated (k + 1)).exists_norm_le hb0 hb
  refine continuous_prod_of_continuous_lipschitzWith _ C.toNNReal
    (fun t => ((h.isDominated k).1 t).continuous) fun x => .of_dist_le_mul fun s t => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal C hC0]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (h.hasDerivAt k r x).hasDerivWithinAt) (fun r _ => hC r x) (Set.mem_univ t)
    (Set.mem_univ s)

/-- The derivatives in time and in the point together. -/
def derivativePath (w : ℕ → ℝ → E → F) (k : ℕ) (t : ℝ) (x : E) : ℝ × E →L[ℝ] F :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × E) F (ContinuousLinearMap.fst ℝ ℝ E) (w (k + 1) t x) +
    (ContinuousLinearMap.compL ℝ (ℝ × E) E F).flip (ContinuousLinearMap.snd ℝ ℝ E)
      (fderiv ℝ (w k t) x)

/-- The derivatives of a path are a path. -/
theorem IsPath.derivativePath (h : IsPath b w) : IsPath b (derivativePath w) := by
  refine ⟨fun k => ((h.isDominated (k + 1)).clm_comp _).add ((h.isDominated k).fderiv.clm_comp _),
    fun k => ?_⟩
  have h1 := ((h.taylor (k + 1)).clm_comp
    (ContinuousLinearMap.smulRightL ℝ (ℝ × E) F (ContinuousLinearMap.fst ℝ ℝ E))).add
    ((h.taylor k).fderiv.clm_comp
      ((ContinuousLinearMap.compL ℝ (ℝ × E) E F).flip (ContinuousLinearMap.snd ℝ ℝ E)))
  convert h1 using 3 with p x
  have hd : ∀ k t, DifferentiableAt ℝ (w k t) x := fun k t =>
    ((h.isDominated k).1 t).differentiable (by simp) x
  rw [fderiv_fun_const_smul (((hd _ _).fun_sub (hd _ _)).fun_sub ((hd _ _).fun_const_smul _)),
    fderiv_fun_sub ((hd _ _).fun_sub (hd _ _)) ((hd _ _).fun_const_smul _),
    fderiv_fun_sub (hd _ _) (hd _ _), fderiv_fun_const_smul (hd _ _)]
  simp only [DominatedFamily.derivativePath, map_smul, map_sub, smul_sub, smul_add]
  abel

/-- The derivative of the function of a path. -/
theorem IsPath.hasFDerivAt (h : IsPath b w) (hb0 : ∀ x, 0 ≤ b x) (hb : ∀ x, b x ≤ 1) (k : ℕ)
    (p : ℝ × E) : HasFDerivAt (fun p : ℝ × E => w k p.1 p.2)
      (DominatedFamily.derivativePath w k p.1 p.2) p := by
  have h1 : Continuous fun p : ℝ × E => fderiv ℝ (w k p.1) p.2 := by
    have h2 := h.derivativePath.continuous hb0 hb k
    have h3 : (fun p : ℝ × E => fderiv ℝ (w k p.1) p.2) = fun p =>
        (DominatedFamily.derivativePath w k p.1 p.2).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
      funext p
      ext v
      simp [DominatedFamily.derivativePath]
    rw [h3]
    exact h2.clm_comp continuous_const
  have h2 := hasStrictFDerivAt_uncurry_coprod (f := w k) (u := p)
    (f₁ := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (w (k + 1) t x))
    (f₂ := fun t x => fderiv ℝ (w k t) x)
    (Eventually.of_forall fun q => (h.hasDerivAt k q.1 q.2).hasFDerivAt)
    (Eventually.of_forall fun q =>
      (((h.isDominated k).1 q.1).differentiable (by simp) q.2).hasFDerivAt)
    ((ContinuousLinearMap.toSpanSingletonCLE.continuous.comp
      (h.continuous hb0 hb (k + 1))).continuousAt) h1.continuousAt
  refine h2.hasFDerivAt.congr_fderiv ?_
  ext v <;> simp [DominatedFamily.derivativePath, Function.HasUncurry.uncurry]

/-- **Paths are smooth functions** of the time and the point with dominated derivatives. -/
theorem IsPath.contDiff (h : IsPath b w) (hb0 : ∀ x, 0 ≤ b x) (hb : ∀ x, b x ≤ 1) :
    ContDiff ℝ ∞ (fun p : ℝ × E => w 0 p.1 p.2) ∧ ∀ n : ℕ, ∃ C, ∀ p : ℝ × E,
      ‖iteratedFDeriv ℝ n (fun p : ℝ × E => w 0 p.1 p.2) p‖ ≤ C * b p.2 := by
  have h1 : ∀ n : ℕ, ContDiff ℝ n (fun p : ℝ × E => w 0 p.1 p.2) ∧ ∃ C, ∀ p : ℝ × E,
      ‖iteratedFDeriv ℝ n (fun p : ℝ × E => w 0 p.1 p.2) p‖ ≤ C * b p.2 := by
    intro n
    induction n generalizing F with
    | zero =>
      refine ⟨contDiff_zero.2 (h.continuous hb0 hb 0), ?_⟩
      obtain ⟨C, hC⟩ := (h.isDominated 0).2 0
      exact ⟨C, fun p => by simpa only [norm_iteratedFDeriv_zero] using hC p.1 p.2⟩
    | succ n ih =>
      obtain ⟨h2, C, hC⟩ := ih h.derivativePath
      have h3 := h.hasFDerivAt hb0 hb 0
      refine ⟨contDiff_succ_iff_hasFDerivAt.2 ⟨_, h2, h3⟩, C, fun p => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, funext fun q => (h3 q).fderiv]
      exact hC p
  exact ⟨contDiff_infty.2 fun n => (h1 n).1, fun n => (h1 n).2⟩

/-- A function is linear up to the square of the distance where its second derivative is bounded. -/
theorem norm_sub_sub_smul_le {φ φ' φ'' : ℝ → F} (h : ∀ r, HasDerivAt φ (φ' r) r)
    (h' : ∀ r, HasDerivAt φ' (φ'' r) r) {M : ℝ} (hM : ∀ r, ‖φ'' r‖ ≤ M) (s t : ℝ) :
    ‖φ s - φ t - (s - t) • φ' t‖ ≤ M * (s - t) ^ 2 := by
  have h1 : ∀ r ∈ Set.uIcc t s, ‖φ' r - φ' t‖ ≤ M * |s - t| := fun r hr => by
    refine (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (h' r).hasDerivWithinAt) (fun r _ => hM r) (Set.mem_univ t)
      (Set.mem_univ r)).trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hM 0)))
    exact Set.abs_sub_left_of_mem_uIcc hr
  have h2 := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => φ r - r • φ' t) (f' := fun r => φ' r - φ' t)
    (fun r _ => by
      simpa using ((h r).fun_sub ((hasDerivAt_id r).smul_const (φ' t))).hasDerivWithinAt) h1
    Set.left_mem_uIcc Set.right_mem_uIcc
  refine (le_of_eq (congrArg norm ?_)).trans (h2.trans_eq ?_)
  · rw [sub_smul]
    abel
  · rw [Real.norm_eq_abs, mul_assoc, ← sq, sq_abs]

/-- The functions of the point that a smooth function of the time and the point gives. -/
theorem IsDominated.slice {f : ℝ × E → F}
    (h : IsDominated (fun p : ℝ × E => b p.2) fun _ : Unit => f) :
    IsDominated b fun t x => f (t, x) := by
  refine ⟨fun t => (h.1 ()).comp (contDiff_prodMk_right t), fun n => ?_⟩
  obtain ⟨C, hC⟩ := h.2 n
  refine ⟨C, fun t x => ?_⟩
  have h1 : (fun x => f (t, x)) =
      (fun p => f (p + (t, 0))) ∘ ContinuousLinearMap.inr ℝ ℝ E := by
    funext x
    simp
  have h2 : ContDiff ℝ ∞ fun p => f (p + (t, 0)) := (h.1 ()).comp (contDiff_id.add contDiff_const)
  simp only [h1]
  rw [(ContinuousLinearMap.inr ℝ ℝ E).iteratedFDeriv_comp_right h2 x
    (by exact_mod_cast le_top), iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h3 := hC () (ContinuousLinearMap.inr ℝ ℝ E x + (t, 0))
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h3.trans_eq (by simp))
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ =>
    ContinuousLinearMap.norm_inr_le_one ℝ ℝ E

/-- **Smooth functions are paths.** -/
theorem exists_isPath {f : ℝ → E → F}
    (h : IsDominated (fun p : ℝ × E => b p.2) fun _ : Unit => fun p : ℝ × E => f p.1 p.2) :
    ∃ w, w 0 = f ∧ IsPath b w := by
  set D : (ℝ × E → F) → ℝ × E → F := fun g p => fderiv ℝ g p (1, 0)
  set g : ℕ → ℝ × E → F := fun k => D^[k] fun p => f p.1 p.2
  have hg : ∀ k, IsDominated (fun p : ℝ × E => b p.2) fun _ : Unit => g k := fun k => by
    induction k with
    | zero => exact h
    | succ k ih =>
      simp only [g, Function.iterate_succ_apply']
      exact ih.fderiv.clm_comp (ContinuousLinearMap.apply ℝ F (1, 0))
  have hd : ∀ k t x, HasDerivAt (fun s => g k (s, x)) (g (k + 1) (t, x)) t := fun k t x => by
    have h1 : DifferentiableAt ℝ (g k) (t, x) := ((hg k).1 ()).differentiable (by simp) (t, x)
    have h2 := (h1.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x)).hasDerivAt
    simpa [g, D, Function.iterate_succ_apply', Function.comp_def] using h2
  refine ⟨fun k t x => g k (t, x), rfl, fun k => (hg k).slice, fun k => ⟨fun p => ?_, fun n => ?_⟩⟩
  · exact contDiff_const.smul ((((hg k).slice.1 _).sub ((hg k).slice.1 _)).sub
      (contDiff_const.smul ((hg (k + 1)).slice.1 _)))
  · obtain ⟨C, hC⟩ := (hg (k + 2)).slice.2 n
    refine ⟨C, fun p x => ?_⟩
    have h1 : ∀ j r, HasDerivAt (fun s => iteratedFDeriv ℝ n (fun x => g j (s, x)) x)
        (iteratedFDeriv ℝ n (fun x => g (j + 1) (r, x)) x) r := fun j r =>
      (SmoothLimit.hasDerivAt_iteratedFDeriv (f := fun t x => g j (t, x))
        (f' := fun t x => g (j + 1) (t, x)) isOpen_univ isOpen_univ ((hg j).1 ()).contDiffOn
        (fun t _ x _ => hd j t x) n).2 r (Set.mem_univ r) x (Set.mem_univ x)
    have h2 := norm_sub_sub_smul_le (h1 k) (h1 (k + 1)) (fun r => hC r x) p.1 p.2
    have h3 : ∀ j t, ContDiffAt ℝ n (fun x => g j (t, x)) x := fun j t =>
      ((hg j).slice.1 t).contDiffAt.of_le (by exact_mod_cast le_top)
    have h4 := h3 (k + 1) p.2 |>.const_smul (p.1 - p.2)
    rw [iteratedFDeriv_const_smul_apply' (ContDiffAt.sub (ContDiffAt.sub (h3 _ _) (h3 _ _)) h4),
      fun_iteratedFDeriv_sub_apply (ContDiffAt.sub (h3 _ _) (h3 _ _)) h4,
      fun_iteratedFDeriv_sub_apply (h3 _ _) (h3 _ _), iteratedFDeriv_const_smul_apply' (h3 _ _),
      norm_smul, norm_inv, Real.norm_of_nonneg (sq_nonneg _)]
    rcases eq_or_ne p.1 p.2 with h5 | h5
    · rw [h5, sub_self, zero_pow two_ne_zero, inv_zero, zero_mul]
      exact (norm_nonneg _).trans (hC 0 x)
    · rw [inv_mul_le_iff₀ (by positivity [sub_ne_zero.2 h5]), mul_comm]
      exact h2

/-- **Linear operators on dominated families** keep smooth functions of the time and the point with
dominated derivatives. -/
theorem contDiff_map {b' : E → ℝ} (hb0 : ∀ x, 0 ≤ b' x) (hb : ∀ x, b' x ≤ 1)
    {T : (E → F) → E → G}
    (hT : ∀ {ι : Type} {g : ι → E → F}, IsDominated b g → IsDominated b' fun i => T (g i))
    (hadd : ∀ {g g' : E → F}, IsDominated b (fun _ : Unit => g) →
      IsDominated b (fun _ : Unit => g') →
        ∀ r : ℝ, (T fun x => g x + r • g' x) = fun x => T g x + r • T g' x)
    {f : ℝ → E → F}
    (h : IsDominated (fun p : ℝ × E => b p.2) fun _ : Unit => fun p : ℝ × E => f p.1 p.2) :
    IsDominated (fun p : ℝ × E => b' p.2) fun _ : Unit => fun p : ℝ × E => T (f p.1) p.2 := by
  obtain ⟨w, rfl, hw⟩ := exists_isPath h
  suffices h1 : IsPath b' fun k t => T (w k t) from
    ⟨fun _ => (h1.contDiff hb0 hb).1, fun n => (h1.contDiff hb0 hb).2 n |>.imp fun C hC _ => hC⟩
  have h1 : ∀ k t, IsDominated b fun _ : Unit => w k t := fun k t =>
    ⟨fun _ => (hw.isDominated k).1 t, fun n => ((hw.isDominated k).2 n).imp fun C hC _ => hC t⟩
  have h2 : IsDominated b fun _ : Unit => fun _ : E => (0 : F) :=
    ⟨fun _ => contDiff_const, fun n => ⟨0, fun _ x => by simp [iteratedFDeriv_fun_zero]⟩⟩
  have h3 : T (fun _ => 0) = fun _ => 0 := by simpa using hadd h2 h2 (-1)
  have h4 : ∀ {g : E → F}, IsDominated b (fun _ : Unit => g) → ∀ r : ℝ,
      (T fun x => r • g x) = fun x => r • T g x := fun hg r => by simpa [h3] using hadd h2 hg r
  refine ⟨fun k => hT (hw.isDominated k), fun k => ?_⟩
  convert hT (hw.taylor k) using 2 with p
  have h5 := (h1 k p.1).add ((h1 k p.2).clm_comp ((-1 : ℝ) • ContinuousLinearMap.id ℝ F))
  have h6 := h5.add ((h1 (k + 1) p.2).clm_comp (-(p.1 - p.2) • ContinuousLinearMap.id ℝ F))
  have h7 := h4 h6 ((p.1 - p.2) ^ 2)⁻¹
  have h8 := hadd h5 (h1 (k + 1) p.2) (-(p.1 - p.2))
  have h9 := hadd (h1 k p.1) (h1 k p.2) (-1)
  simp only [smul_apply, ContinuousLinearMap.id_apply] at h7 h8 h9
  rw [h8, h9] at h7
  simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h7
  exact h7.symm

end DominatedFamily
