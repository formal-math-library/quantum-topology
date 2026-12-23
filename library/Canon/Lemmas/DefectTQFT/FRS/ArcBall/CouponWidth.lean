/-
A diffeomorphism of space which narrows a band across the axis inside the unit ball.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.RadialSqueeze
import Canon.Lemmas.Clasper.TreeSurgery.CurveOps
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.RibbonGraph.InManifold

/-!
# Narrowing the coupon of an arc ball

For `k ∈ (0, 1]` a diffeomorphism of space multiplies the first coordinate of the points with
`|x| ≤ 1 / 2`, `y = 0`, `|z| ≤ 1 / 4` by `k`.  It moves nothing outside the open unit ball and
nothing on the axis, where its differential keeps the vectors without first component.

## Main results

* `DefectTQFT.ArcBall.exists_resizing`: from one width of the coupon to another.
-/

open RibbonGraphB Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.ArcBall

/-- The time of the squeeze over a point of the plane across the first axis. -/
def narrowTime (q : ℝ × ℝ) : ℝ :=
  Real.smoothTransition ((9 / 25 - (q.1 ^ 2 + q.2 ^ 2)) / (1 / 4))

/-- The map which narrows. -/
def narrow (k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Net.squeezeFactor (1 / 2) (4 / 5) k (narrowTime p.2) (p.1 ^ 2) * p.1, p.2)

variable {k : ℝ}

theorem contDiff_narrow : ContDiff ℝ ∞ (narrow k) := by
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => narrowTime p.2 :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact ((Net.contDiff_squeezeFactor.comp (ht.prodMk (contDiff_fst.pow 2))).mul
    contDiff_fst).prodMk contDiff_snd

/-- Along a line parallel to the first axis the map increases with positive derivative. -/
theorem exists_hasDerivAt_narrow (hk0 : 0 < k) (hk : k ≤ 1) (s x : ℝ) :
    ∃ m > (0 : ℝ), HasDerivAt
      (fun x => Net.squeezeFactor (1 / 2) (4 / 5) k s (x ^ 2) * x) m x := by
  set f := Net.squeezeFactor (1 / 2) (4 / 5) k s
  have hf : HasDerivAt f (deriv f (x ^ 2)) (x ^ 2) :=
    ((Net.contDiff_squeezeFactor.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasDerivAt
  have h0 : 0 ≤ deriv f (x ^ 2) :=
    (Net.monotone_squeezeFactor (by norm_num) (by norm_num) hk s).deriv_nonneg
  refine ⟨2 * x ^ 2 * deriv f (x ^ 2) + f (x ^ 2), add_pos_of_nonneg_of_pos
    (mul_nonneg (by positivity) h0) (hk0.trans_le (Net.le_squeezeFactor hk s _)), ?_⟩
  refine ((HasDerivAt.comp (h := fun σ : ℝ => σ ^ 2) x hf (hasDerivAt_pow 2 x)).mul
    (hasDerivAt_id x)).congr_deriv ?_
  simp only [id, Function.comp_apply]
  push_cast
  ring

/-- The differential at a point maps only vectors along the first axis to that axis. -/
theorem injective_fderiv_narrow (hk0 : 0 < k) (hk : k ≤ 1) (p : ℝ × ℝ × ℝ) :
    Function.Injective (fderiv ℝ (narrow k) p) := by
  have hd := (contDiff_narrow.differentiable (by simp) p).hasFDerivAt (f := narrow k)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h2 : (fderiv ℝ (narrow k) p v).2 = v.2 :=
    congrArg (fun L => L v) ((hd.snd.unique (hasFDerivAt_snd (p := p))))
  rw [hv] at h2
  obtain ⟨m, hm, hline⟩ := exists_hasDerivAt_narrow hk0 hk (narrowTime p.2) p.1
  have hι : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ × ℝ)) p.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hd' : HasFDerivAt (narrow k) (fderiv ℝ (narrow k) p) (p.1, p.2) := hd
  have hc : HasDerivAt (fun x => narrow k (x, p.2)) (fderiv ℝ (narrow k) p (1, 0)) p.1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, p.2)) (l := narrow k) p.1 hd' hι
  have h1 : (fderiv ℝ (narrow k) p (1, 0)).1 = m :=
    (show HasDerivAt (fun x => (narrow k (x, p.2)).1) _ p.1 from hc.fst).unique hline
  have hv' : v = v.1 • ((1 : ℝ), (0 : ℝ × ℝ)) := Prod.ext (by simp) (by simp [← h2])
  have h3 : (0 : ℝ) = v.1 * m := by
    have := congrArg Prod.fst hv
    rw [hv', map_smul] at this
    simpa [h1] using this.symm
  rw [hv', (mul_eq_zero.1 h3.symm).resolve_right hm.ne', zero_smul]

theorem injective_narrow (hk0 : 0 < k) (hk : k ≤ 1) : Function.Injective (narrow k) := by
  intro p q h
  obtain ⟨h1, h2⟩ : Net.squeezeFactor (1 / 2) (4 / 5) k (narrowTime p.2) (p.1 ^ 2) * p.1 =
      Net.squeezeFactor (1 / 2) (4 / 5) k (narrowTime q.2) (q.1 ^ 2) * q.1 ∧ p.2 = q.2 :=
    Prod.mk.inj h
  rw [h2] at h1
  refine Prod.ext ?_ h2
  have hm : StrictMono fun x =>
      Net.squeezeFactor (1 / 2) (4 / 5) k (narrowTime q.2) (x ^ 2) * x :=
    strictMono_of_hasDerivAt_pos
      (fun x => (exists_hasDerivAt_narrow hk0 hk _ x).choose_spec.2)
      fun x => (exists_hasDerivAt_narrow hk0 hk _ x).choose_spec.1
  exact hm.injective h1

/-- Outside the open unit ball nothing moves. -/
theorem narrow_eq_self {p : ℝ × ℝ × ℝ} (hp : 1 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) :
    narrow k p = p := by
  refine Prod.ext ?_ rfl
  show _ * p.1 = p.1
  rcases le_or_gt ((4 / 5 : ℝ) ^ 2) (p.1 ^ 2) with h | h
  · rw [Net.squeezeFactor, Real.smoothTransition.one_of_one_le
      ((one_le_div (by norm_num)).2 (by linarith)), sub_self, mul_zero, add_zero, one_mul]
  · have ht : narrowTime p.2 = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
        (by norm_num))
    rw [ht, Net.squeezeFactor, Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul, zero_mul,
      add_zero, one_mul]

/-- On the coupon the first coordinate is multiplied by `k`. -/
theorem narrow_coupon {x z : ℝ} (hx : |x| ≤ 1 / 2) (hz : |z| ≤ 1 / 4) :
    narrow k (x, 0, z) = (k * x, 0, z) := by
  refine Prod.ext ?_ rfl
  show Net.squeezeFactor _ _ k (narrowTime (0, z)) (x ^ 2) * x = k * x
  have hz2 : z ^ 2 ≤ 1 / 16 := by nlinarith [sq_abs z, abs_nonneg z]
  have ht : narrowTime (0, z) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 (by simp; linarith))
  rw [ht, Net.squeezeFactor_of_le (by norm_num) (by nlinarith [sq_abs x, abs_nonneg x]),
    Real.smoothTransition.one_of_one_le le_rfl]
  ring

/-- On the axis the differential keeps the vectors without first component. -/
theorem fderiv_narrow_axis (z : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (narrow k) (0, 0, z) ((0 : ℝ), v) = ((0 : ℝ), v) := by
  have hd := (contDiff_narrow.differentiable (by simp) (0, 0, z)).hasFDerivAt (f := narrow k)
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have he : narrow k ∘ L = L := funext fun q => Prod.ext (mul_zero _) rfl
  have h := hd.comp ((0, z) : ℝ × ℝ) (L.hasFDerivAt)
  exact congrArg (fun A => A v) ((he ▸ h : HasFDerivAt L _ _).unique L.hasFDerivAt)

/-- The narrowing. -/
theorem exists_narrowing (hk0 : 0 < k) (hk : k ≤ 1) :
    ∃ Φ : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) Φ) ∧
      (∀ p, 1 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 → Φ p = p) ∧
      (∀ x z, |x| ≤ 1 / 2 → |z| ≤ 1 / 4 → Φ (x, 0, z) = (k * x, 0, z)) ∧
      ∀ z v, Φ (0, 0, z) = (0, 0, z) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ (0, 0, z) ((0 : ℝ), v) = ((0 : ℝ), v) := by
  have hout : ∀ t, ∀ p ∉ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1),
      narrow (1 + Real.smoothTransition t * (k - 1)) p = p := fun t p hp => by
    refine narrow_eq_self ?_
    simp only [mem_prod, mem_Icc] at hp
    by_contra hlt
    push Not at hlt
    exact hp ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
      ⟨by nlinarith, by nlinarith⟩⟩
  have hkt : ∀ t, 0 < 1 + Real.smoothTransition t * (k - 1) ∧
      1 + Real.smoothTransition t * (k - 1) ≤ 1 := fun t => by
    constructor <;> nlinarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t]
  obtain ⟨ψ, -, hψ⟩ := Clasper.SupportedIsotopy.exists_ofFamily
    (κ := fun t p => narrow (1 + Real.smoothTransition t * (k - 1)) p)
    (by unfold narrow narrowTime Net.squeezeFactor; fun_prop)
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
    (fun p => Prod.ext (by simp [narrow, Net.squeezeFactor]) rfl)
    hout (fun t => injective_narrow (hkt t).1 (hkt t).2)
    (fun t p => injective_fderiv_narrow (hkt t).1 (hkt t).2 p)
  have h1 : ψ.toFun 1 = narrow k := funext fun p => by
    rw [hψ, Real.smoothTransition.one_of_one_le le_rfl, one_mul, add_sub_cancel]
  refine ⟨ψ.diffeo 1, ?_, fun p hp => ?_, fun x z hx hz => ?_, fun z v => ⟨?_, ?_⟩⟩
  · exact ψ.preservesAt _ 1
  · show ψ.toFun 1 p = p
    rw [h1, narrow_eq_self hp]
  · show ψ.toFun 1 _ = _
    rw [h1, narrow_coupon hx hz]
  · show ψ.toFun 1 _ = _
    rw [h1]
    exact Prod.ext (mul_zero _) rfl
  · show mfderiv _ _ (ψ.toFun 1) _ _ = _
    rw [h1, mfderiv_eq_fderiv]
    exact fderiv_narrow_axis z v

/-- **A coupon of one width becomes one of another width.** -/
theorem exists_resizing {δ δ' : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hδ' : δ' ∈ Ioo (0 : ℝ) 1) :
    ∃ Φ : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) Φ) ∧
      (∀ p, 1 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 → Φ p = p) ∧
      (∀ q : unitSquare,
        Φ (δ * ((q : ℝ × ℝ).1 - 1 / 2), 0, (1 / 4) * (1 - 2 * (q : ℝ × ℝ).2)) =
          (δ' * ((q : ℝ × ℝ).1 - 1 / 2), 0, (1 / 4) * (1 - 2 * (q : ℝ × ℝ).2))) ∧
      ∀ z v, Φ (0, 0, z) = (0, 0, z) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ (0, 0, z) ((0 : ℝ), v) = ((0 : ℝ), v) := by
  have key : ∀ {a b : ℝ}, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → ∀ q : unitSquare,
      |a * ((q : ℝ × ℝ).1 - 1 / 2)| ≤ 1 / 2 ∧ |(1 / 4) * (1 - 2 * (q : ℝ × ℝ).2)| ≤ 1 / 4 ∧
      b / a * (a * ((q : ℝ × ℝ).1 - 1 / 2)) = b * ((q : ℝ × ℝ).1 - 1 / 2) := fun {a b} ha _ q => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ :
        ((q : ℝ × ℝ).1 ∈ Icc (0 : ℝ) 1) ∧ (q : ℝ × ℝ).2 ∈ Icc (0 : ℝ) 1 := q.2
    exact ⟨abs_le.2 ⟨by nlinarith [ha.1, ha.2], by nlinarith [ha.1, ha.2]⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, by field_simp [ha.1.ne']⟩
  rcases le_total δ' δ with h | h
  · obtain ⟨Φ, ho, hout, hc, hax⟩ :=
      exists_narrowing (div_pos hδ'.1 hδ.1) ((div_le_one hδ.1).2 h)
    refine ⟨Φ, ho, hout, fun q => ?_, hax⟩
    obtain ⟨h1, h2, h3⟩ := key hδ hδ' q
    rw [hc _ _ h1 h2, h3]
  · obtain ⟨Φ, ho, hout, hc, hax⟩ :=
      exists_narrowing (div_pos hδ.1 hδ'.1) ((div_le_one hδ'.1).2 h)
    refine ⟨Φ.symm, ho.diffeomorph_symm, fun p hp => Φ.symm_apply_eq.2 (hout p hp).symm, fun q => ?_,
      fun z v => ⟨Φ.symm_apply_eq.2 (hax z 0).1.symm, ?_⟩⟩
    · obtain ⟨h1, h2, h3⟩ := key hδ' hδ q
      refine Φ.symm_apply_eq.2 (Eq.symm ?_)
      exact (hc _ _ h1 h2).trans (Prod.ext h3 rfl)
    · have hz : Φ.symm (0, 0, z) = (0, 0, z) := Φ.symm_apply_eq.2 (hax z 0).1.symm
      refine (Φ.mfderivToContinuousLinearEquiv (by simp) (Φ.symm (0, 0, z))).injective ?_
      show mfderiv _ _ Φ (Φ.symm (0, 0, z)) _ = mfderiv _ _ Φ (Φ.symm (0, 0, z)) _
      refine (mfderiv_comp_apply (0, 0, z) (Φ.mdifferentiable (by simp) _)
        (Φ.symm.mdifferentiable (by simp) _) _).symm.trans ?_
      rw [show Φ ∘ Φ.symm = id from funext Φ.apply_symm_apply, mfderiv_id, hz]
      exact (hax z v).2.symm

end DefectTQFT.ArcBall

end
