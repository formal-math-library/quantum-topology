import Canon.AlgebraicTopology.InstantonFloer.Sutured.KnotHomology
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Set TensorProduct
open scoped Real

namespace InstantonFloer

section Torus

/-- The core of the tube around `C` is the coordinate circle `C = S¹ × 1 × 1`.
Catalogue: qt-con-the-3-manifold-t-k-3-associated-to-a-framed-knot. -/
theorem coordinateTube_zero (z : Circle) : coordinateTube (z, 0) = (z, 1, 1) := by
  simp [coordinateTube, Circle.exp_zero]

/-- The tube around `C` is injective on `S¹ × D²`: an honest tubular neighbourhood.
Catalogue: qt-con-the-3-manifold-t-k-3-associated-to-a-framed-knot. -/
theorem coordinateTube_injOn : InjOn coordinateTube (univ ×ˢ Metric.closedBall (0 : ℂ) 1) := by
  have key : ∀ w : ℂ, w ∈ Metric.closedBall (0 : ℂ) 1 →
      w.re / 2 ∈ Icc (-1 : ℝ) 1 ∧ w.im / 2 ∈ Icc (-1 : ℝ) 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    obtain ⟨r1, r2⟩ := abs_le.mp ((Complex.abs_re_le_norm w).trans hw)
    obtain ⟨i1, i2⟩ := abs_le.mp ((Complex.abs_im_le_norm w).trans hw)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rintro ⟨z, w⟩ ⟨-, hw⟩ ⟨z', w'⟩ ⟨-, hw'⟩ h
  simp only [coordinateTube, Prod.mk.injEq] at h
  obtain ⟨rfl, h1, h2⟩ := h
  have hπ : (1 : ℝ) - -1 < 2 * π := by linarith [Real.two_le_pi]
  obtain ⟨a1, a2⟩ := key w hw
  obtain ⟨b1, b2⟩ := key w' hw'
  have e1 := Circle.exp_injOn_Icc hπ a1 b1 h1
  have e2 := Circle.exp_injOn_Icc hπ a2 b2 h2
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> linarith

variable {N : OrientedThreeManifold} {K : FramedKnot N} (S : TorusSurgery K)

/-- The boundary torus `τ(S¹ × S¹)` lies in the knot exterior, not in the open tube.
Catalogue: qt-con-the-3-manifold-t-k-3-associated-to-a-framed-knot. -/
theorem FramedKnot.tube_not_mem_openTube (K : FramedKnot N) (a b : Circle) :
    K.tube (a, b) ∉ K.openTube := by
  rintro ⟨⟨z, w⟩, ⟨-, hw⟩, he⟩
  have hin := K.isEmbedding.injective
    (a₁ := ⟨(z, w), ⟨trivial, Metric.ball_subset_closedBall hw⟩⟩)
    (a₂ := ⟨(a, b), ⟨trivial, by simp [Circle.norm_coe]⟩⟩) he
  have hn := congrArg (fun p : ↥(univ ×ˢ Metric.closedBall (0 : ℂ) 1) => ‖(p.1.2 : ℂ)‖) hin
  simp only [Circle.norm_coe] at hn
  rw [Metric.mem_ball, dist_zero_right] at hw
  linarith

/-- In `T³_K` the framing longitude `z ↦ τ(z, 1)` of `K` is glued to the meridian of `C`.
Catalogue: qt-con-the-3-manifold-t-k-3-associated-to-a-framed-knot. -/
theorem TorusSurgery.longitude_eq_meridian (z : Circle) :
    S.inclKnot (K.tube (z, 1)) = S.inclTorus (coordinateTube (1, z)) := by
  simpa using S.glue z 1

/-- In `T³_K` the meridian `w ↦ τ(1, w)` of `K` is glued to the longitude of `C`.
Catalogue: qt-con-the-3-manifold-t-k-3-associated-to-a-framed-knot. -/
theorem TorusSurgery.meridian_eq_longitude (w : Circle) :
    S.inclKnot (K.tube (1, w)) = S.inclTorus (coordinateTube (w, 1)) := by
  simpa using S.glue 1 w

/-- `ω₁` meets `R` in exactly one point, `(1, -1, -1)`.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
theorem torusModelR_inter_circleModelOmegaOne :
    torusModelR ∩ circleModelOmegaOne = {(1, Circle.exp π, Circle.exp π)} := by
  ext ⟨a, b, c⟩
  simp only [torusModelR, circleModelOmegaOne, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff,
    Prod.mk.injEq]
  tauto

/-- `R` is parallel to `C`: it contains the translate `z ↦ (z, 1, -1)` of `C`.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
theorem translate_mem_torusModelR (z : Circle) : (z, 1, Circle.exp π) ∈ torusModelR := rfl

/-- `e^{it/2} ≠ e^{iπ}` for `|t| ≤ 1`.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
private theorem exp_half_ne_exp_pi {t : ℝ} (ht : |t| ≤ 1) : Circle.exp (t / 2) ≠ Circle.exp π := by
  intro hx
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hx
  obtain ⟨i1, i2⟩ := abs_le.mp ht
  rcases le_or_gt 0 m with hm0 | hm0
  · have h0 : (0 : ℝ) ≤ m := by exact_mod_cast hm0
    nlinarith [mul_nonneg h0 Real.pi_pos.le, Real.two_le_pi]
  · have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith [mul_le_mul_of_nonneg_right h1 Real.pi_pos.le, Real.two_le_pi]

/-- `R` is disjoint from the closed tube around `C`.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
theorem disjoint_torusModelR_coordinateTube :
    Disjoint torusModelR (coordinateTube '' (univ ×ˢ Metric.closedBall 0 1)) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
  simp only [torusModelR, coordinateTube, mem_ofPred_eq] at hx
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  exact exp_half_ne_exp_pi ((Complex.abs_im_le_norm w).trans hw) hx

/-- In `T³_K` the curve of `(T³_K, ω₁)` meets `R` in exactly one point.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
theorem TorusSurgery.curve_inter_torusR (h : S.OmegaOneAdmissible) :
    (S.withOmegaOne h).1.curve ∩ S.torusR = {S.inclTorus (1, Circle.exp π, Circle.exp π)} := by
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, hpq⟩⟩
    have hq' : q ∉ coordinateTube '' (univ ×ˢ Metric.ball 0 1) := fun hq' =>
      disjoint_torusModelR_coordinateTube.ne_of_mem hq
        (image_mono (prod_mono subset_rfl Metric.ball_subset_closedBall) hq') rfl
    have hp' : p ∉ coordinateTube '' (univ ×ˢ Metric.ball 0 1) := by
      rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact exp_half_ne_exp_pi ((Complex.abs_re_le_norm w).trans hw.le) hp.2
    have e := congrArg Subtype.val
      (S.isClosedEmbedding_torus.injective (a₁ := ⟨q, hq'⟩) (a₂ := ⟨p, hp'⟩) hpq)
    simp only at e
    subst e
    have hmem : q ∈ torusModelR ∩ circleModelOmegaOne := ⟨hq, hp⟩
    rw [torusModelR_inter_circleModelOmegaOne] at hmem
    rw [mem_singleton_iff.mp hmem]
    rfl
  · rintro rfl
    exact ⟨⟨_, ⟨rfl, rfl⟩, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- A class dual to `[R]` is trivial on every loop missing `R`.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
theorem TorusSurgery.IsDualToR.apply_eq_one {S : TorusSurgery K}
    {h : FundamentalGroup S.Y S.basePoint →* Multiplicative (ZMod 2)} (hh : S.IsDualToR h)
    (γ : Path S.basePoint S.basePoint) (hγ : γ ⁻¹' S.torusR = ∅) :
    h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  rw [hh γ (by rw [hγ]; exact finite_empty) (by rw [hγ]; intro t ht; exact ht.elim), hγ]
  simp

/-- The class dual to `[R]` lies in `ψ`.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
theorem TorusSurgery.mem_psi {h : FundamentalGroup S.Y S.basePoint →* Multiplicative (ZMod 2)}
    (hh : S.IsDualToR h) : h ∈ S.psi :=
  Subgroup.subset_closure hh

/-- `ψ` is generated by dual classes only: with none, `ψ` is trivial.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
theorem TorusSurgery.psi_eq_bot (hh : ∀ h, ¬ S.IsDualToR h) : S.psi = ⊥ := by
  have : {h | S.IsDualToR h} = ∅ := by
    ext h
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact hh h
  rw [TorusSurgery.psi, this, Subgroup.closure_empty]

/-- A path touching `R` tangentially at `1/2`, with collar coordinate `(s - 1/2)²`, does not cross
`R` there: the collar coordinate of a crossing is strictly monotone.
Catalogue: qt-def-the-torus-r-subgroup-and-circle-1-in-t-k-3. -/
theorem TorusSurgery.not_isCrossingR_of_tangent (γ : unitInterval → S.Y)
    (hγ : ∀ s : unitInterval,
      γ s = S.inclTorus (1, Circle.exp π, Circle.exp (π + ((s : ℝ) - 1 / 2) ^ 2))) :
    ¬ S.IsCrossingR γ ⟨1 / 2, by constructor <;> norm_num⟩ := by
  rintro ⟨U, hU, u, r, hcol, hmono⟩
  have off : ∀ (a b : Circle) (x : ℝ), |x| < 1 →
      (a, b, Circle.exp (π + x)) ∉ coordinateTube '' (univ ×ˢ Metric.ball 0 1) := by
    rintro a b x hx ⟨⟨z, w⟩, ⟨-, hw⟩, he⟩
    simp only [coordinateTube, Prod.mk.injEq] at he
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp he.2.2
    rw [Metric.mem_ball, dist_zero_right] at hw
    obtain ⟨i1, i2⟩ := abs_le.mp ((Complex.abs_im_le_norm w).trans hw.le)
    obtain ⟨x1, x2⟩ := abs_lt.mp hx
    rcases le_or_gt 0 m with hm0 | hm0
    · have h0 : (0 : ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith [mul_nonneg h0 Real.pi_pos.le, Real.two_le_pi]
    · have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      nlinarith [mul_le_mul_of_nonneg_right h1 Real.pi_pos.le, Real.two_le_pi]
  have hr : ∀ s ∈ U, r s = ((s : ℝ) - 1 / 2) ^ 2 := by
    intro s hs
    obtain ⟨e, hrs⟩ := hcol s hs
    rw [hγ s] at e
    obtain ⟨s0, s1⟩ := s.2
    have hsq : |((s : ℝ) - 1 / 2) ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have e' := congrArg Subtype.val (S.isClosedEmbedding_torus.injective
      (a₁ := ⟨_, off 1 (Circle.exp π) _ hsq⟩) (a₂ := ⟨_, off (u s).1 (u s).2 _ hrs⟩) e)
    simp only [Prod.mk.injEq] at e'
    have hπ : π + 1 - (π - 1) < 2 * π := by linarith [Real.two_le_pi]
    obtain ⟨r1, r2⟩ := abs_lt.mp hrs
    obtain ⟨q1, q2⟩ := abs_lt.mp hsq
    have := Circle.exp_injOn_Icc hπ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ e'.2.2
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hδ0 : 0 < min (ε / 2) (1 / 4 : ℝ) := lt_min (by linarith) (by norm_num)
  have hδ4 : min (ε / 2) (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
  have hδε : min (ε / 2) (1 / 4 : ℝ) < ε := (min_le_left _ _).trans_lt (by linarith)
  have htU : (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval) ∈ U := mem_of_mem_nhds hU
  rcases hmono with hm | hm
  · have hsU : (⟨1 / 2 - min (ε / 2) (1 / 4), by constructor <;> linarith⟩ : unitInterval) ∈ U :=
      hball (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        show |(1 / 2 - min (ε / 2) (1 / 4) : ℝ) - 1 / 2| < ε
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ0]
        exact hδε)
    have := hm hsU htU (Subtype.mk_lt_mk.mpr (by linarith))
    rw [hr _ hsU, hr _ htU] at this
    nlinarith
  · have hsU : (⟨1 / 2 + min (ε / 2) (1 / 4), by constructor <;> linarith⟩ : unitInterval) ∈ U :=
      hball (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        show |(1 / 2 + min (ε / 2) (1 / 4) : ℝ) - 1 / 2| < ε
        rw [add_sub_cancel_left, abs_of_pos hδ0]
        exact hδε)
    have := hm htU hsU (Subtype.mk_lt_mk.mpr (by linarith))
    rw [hr _ hsU, hr _ htU] at this
    nlinarith

end Torus

section KHI

/-- `ℤ[1/2]`, the ring over which `µ(point)` acts. -/
local notation "ℤ½" => Localization.Away (2 : ℤ)

variable {R : Type} [CommRing R] [Algebra ℤ½ R] {I : InstantonFunctor}
  {W : InstantonFunctorW I} (μ : PointOperator W)

/-- `2` is a unit in a `ℤ[1/2]`-algebra.
Catalogue: qt-def-instanton-knot-homology-khi. -/
private theorem isUnit_two : IsUnit (2 : R) := by
  have := (IsLocalization.Away.algebraMap_isUnit (2 : ℤ) (S := ℤ½)).map (algebraMap ℤ½ R)
  rwa [map_ofNat, map_ofNat] at this

omit [Algebra ℤ½ R] in
/-- A vector of the generalized `b`-eigenspace that is an `a`-eigenvector, `a - b` a unit,
is zero.
Catalogue: qt-def-instanton-knot-homology-khi. -/
private theorem eq_zero_of_mem_maxGenEigenspace {M : Type} [AddCommGroup M] [Module R M]
    (f : Module.End R M) {a b : R} (hab : IsUnit (a - b)) {v : M}
    (hv : v ∈ f.maxGenEigenspace b) (hf : f v = a • v) : v = 0 := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hv
  have e : ∀ n : ℕ, ((f - b • 1) ^ n) v = ((a - b) ^ n) • v := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply, hf,
        LinearMap.smul_apply, Module.End.one_apply, ← sub_smul, smul_smul, pow_succ', mul_comm]
  exact ((hab.pow k).smul_eq_zero).mp ((e k).symm.trans hk)

omit [Algebra ℤ½ R] in
/-- If `f v - b v` is a `b`-eigenvector, `v` lies in the generalized `b`-eigenspace.
Catalogue: qt-def-instanton-knot-homology-khi. -/
private theorem mem_maxGenEigenspace_of_apply {M : Type} [AddCommGroup M] [Module R M]
    (f : Module.End R M) (b : R) {v : M} (hv : f (f v - b • v) = b • (f v - b • v)) :
    v ∈ f.maxGenEigenspace b :=
  (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨2, by
    simp only [pow_two, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply]
    rw [hv, sub_self]⟩

omit [Algebra ℤ½ R] in
/-- The generalized `a`-eigenspace of `-f` is the generalized `-a`-eigenspace of `f`.
Catalogue: qt-def-instanton-knot-homology-khi. -/
private theorem maxGenEigenspace_neg {M : Type} [AddCommGroup M] [Module R M]
    (f : Module.End R M) (a : R) : (-f).maxGenEigenspace a = f.maxGenEigenspace (-a) := by
  ext v
  simp only [Module.End.mem_maxGenEigenspace]
  refine exists_congr fun k => ?_
  rw [show -f - a • 1 = (-1 : R) • (f - (-a) • 1) by module, smul_pow,
    LinearMap.smul_apply, (isUnit_one.neg.pow k).smul_eq_zero]

omit [Algebra ℤ½ R] in
/-- If `ε f = -(f ε)`, then `ε` maps the generalized `a`-eigenspace of `f` into the `-a`
one.
Catalogue: qt-def-instanton-knot-homology-khi. -/
private theorem apply_mem_maxGenEigenspace_neg {M : Type} [AddCommGroup M] [Module R M]
    (f ε : Module.End R M) (hε : ε * f = -(f * ε)) (a : R) {v : M}
    (hv : v ∈ f.maxGenEigenspace a) : ε v ∈ f.maxGenEigenspace (-a) := by
  rw [Module.End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  refine ⟨k, ?_⟩
  have semi : SemiconjBy ε (f - a • 1) ((-1 : R) • (f - (-a) • 1)) := by
    simp only [SemiconjBy, mul_sub, hε, mul_smul_comm, mul_one, smul_sub, sub_mul,
      smul_mul_assoc, one_mul]
    module
  have e := LinearMap.congr_fun (semi.pow_right k) v
  rw [Module.End.mul_apply, Module.End.mul_apply, hk, map_zero, smul_pow,
    LinearMap.smul_apply] at e
  exact ((isUnit_one.neg.pow k).smul_eq_zero).mp e.symm

/-- The grading involution `1 ⊗ ε` of `ℤ[1/2] ⊗ I^ω(Y)`, as a `ℤ[1/2]`-linear map.
Catalogue: qt-def-instanton-knot-homology-khi. -/
def PointOperator.gradingSignHalf (X : {X : ThreeManifoldWithCurve // X.IsNonIntegral}) :
    Module.End ℤ½ (ℤ½ ⊗[ℤ] InstantonFloerHomology (I.floer ⟨X.1.1, W.bundle X, W.isNonIntegral X⟩))
    where
  toFun := LinearMap.lTensor ℤ½ (μ.gradingSign X)
  map_add' := map_add _
  map_smul' a v := by
    induction v using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul b m =>
      rw [RingHom.id_apply, TensorProduct.smul_tmul', LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul, TensorProduct.smul_tmul']
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- `1 ⊗ ε` anticommutes with `µ(point)` (the law `gradingSign_mul`, as an operator identity).
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem PointOperator.gradingSignHalf_mul (X : {X : ThreeManifoldWithCurve // X.IsNonIntegral}) :
    μ.gradingSignHalf X * μ.toEnd X = -(μ.toEnd X * μ.gradingSignHalf X) :=
  LinearMap.ext fun v => μ.gradingSign_mul X v

/-- `1 ⊗ ε` is an involution.
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem PointOperator.gradingSignHalf_mul_self (X : {X : ThreeManifoldWithCurve // X.IsNonIntegral}) :
    μ.gradingSignHalf X * μ.gradingSignHalf X = 1 := by
  refine LinearMap.ext fun v => ?_
  change (LinearMap.lTensor ℤ½ (μ.gradingSign X)) (LinearMap.lTensor ℤ½ (μ.gradingSign X) v) = v
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← Module.End.mul_eq_comp,
    μ.gradingSign_mul_self, Module.End.one_eq_id, LinearMap.lTensor_id, LinearMap.id_apply]

/-- `µ(point)` has degree `4`: the grading involution `ε` exchanges the `+2` and `-2` generalized
eigenspaces, so it maps `KHI(Y, K)` isomorphically onto the `-2` part.
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem PointOperator.map_gradingSign_knotHomology {N : OrientedThreeManifold}
    {K : FramedKnot N} (S : TorusSurgery K) (h : S.OmegaOneAdmissible) :
    (knotHomology R μ S h).map ((μ.gradingSignHalf (S.withOmegaOne h)).baseChange R) =
      Module.End.maxGenEigenspace ((μ.toEnd (S.withOmegaOne h)).baseChange R) (-2) := by
  have e := congrArg (LinearMap.baseChange R) (μ.gradingSignHalf_mul (S.withOmegaOne h))
  rw [LinearMap.baseChange_mul, LinearMap.baseChange_neg, LinearMap.baseChange_mul] at e
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact apply_mem_maxGenEigenspace_neg _ _ e 2 hv
  · intro v hv
    refine Submodule.mem_map.mpr
      ⟨(μ.gradingSignHalf (S.withOmegaOne h)).baseChange R v, ?_, ?_⟩
    · have := apply_mem_maxGenEigenspace_neg _ _ e (-2) hv
      rwa [neg_neg] at this
    · rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul, μ.gradingSignHalf_mul_self,
        LinearMap.baseChange_one, Module.End.one_apply]

set_option maxHeartbeats 400000 in
-- the group of a non-integral object is unfolded through the subtype
/-- No `µ(point)` vanishes after base change to a nonzero `R ⊗ I^ω(Y)`: `0² - 4` is a unit, not
nilpotent.
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem PointOperator.baseChange_ne_zero (X : {X : ThreeManifoldWithCurve // X.IsNonIntegral})
    [Nontrivial (R ⊗[ℤ½]
      (ℤ½ ⊗[ℤ] InstantonFloerHomology (I.floer ⟨X.1.1, W.bundle X, W.isNonIntegral X⟩)))] :
    (μ.toEnd X).baseChange R ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := μ.isNilpotent X
  have h4 : (4 : Module.End ℤ½
      (ℤ½ ⊗[ℤ] InstantonFloerHomology (I.floer ⟨X.1.1, W.bundle X, W.isNonIntegral X⟩))) =
      (4 : ℤ½) • 1 := by
    rw [ofNat_smul_eq_nsmul, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  have h0' := LinearMap.congr_fun h0
  simp only [LinearMap.zero_apply] at h0'
  have key : ∀ (m : ℕ) w, (((μ.toEnd X ^ 2 - 4) ^ m).baseChange R) w = ((-4 : R) ^ m) • w := by
    intro m
    induction m with
    | zero => intro w; rw [pow_zero, pow_zero, LinearMap.baseChange_one, one_smul]; rfl
    | succ m ih =>
      intro w
      rw [pow_succ', LinearMap.baseChange_mul, Module.End.mul_apply, ih, map_smul, h4,
        LinearMap.baseChange_sub, LinearMap.baseChange_pow, LinearMap.sub_apply, sq,
        Module.End.mul_apply]
      simp only [h0', LinearMap.baseChange_smul, LinearMap.baseChange_one, zero_sub,
        LinearMap.smul_apply, Module.End.one_apply]
      simp only [ofNat_smul_eq_nsmul (R := ℤ½)]
      rw [pow_succ]
      module
  obtain ⟨v, hv⟩ := exists_ne
    (0 : R ⊗[ℤ½] (ℤ½ ⊗[ℤ] InstantonFloerHomology (I.floer ⟨X.1.1, W.bundle X, W.isNonIntegral X⟩)))
  have e := key n v
  simp only [hn, LinearMap.baseChange_zero, LinearMap.zero_apply] at e
  have hu : IsUnit ((-4 : R) ^ n) := by
    refine IsUnit.pow n ?_
    rw [show (-4 : R) = -(2 * 2) by norm_num]
    exact (isUnit_two.mul isUnit_two).neg
  exact hv (hu.smul_eq_zero.mp e.symm)

/-- The sign-reversed `µ(point)`: `-µ` with the same involution `ε` satisfies the law.
Catalogue: qt-def-instanton-knot-homology-khi. -/
def PointOperator.neg : PointOperator W where
  toEnd X := -μ.toEnd X
  gradingSign := μ.gradingSign
  isNilpotent X := by rw [neg_sq (μ.toEnd X)]; exact μ.isNilpotent X
  gradingSign_mul_self := μ.gradingSign_mul_self
  gradingSign_mul X v := by rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg,
    μ.gradingSign_mul]
  map_comp c hc := by
    rcases μ.map_comp c hc with e | e <;> [left; right] <;>
    · have e' := congrArg AddCommGrpCat.Hom.hom e
      apply AddCommGrpCat.hom_ext
      refine AddMonoidHom.ext fun x => ?_
      have := DFunLike.congr_fun e' x
      simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_neg, AddMonoidHom.neg_apply,
        AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.neg_apply,
        map_neg] at this ⊢
      rw [this]

/-- `KHI` of the sign-reversed `µ(point)` is the `-2` part of `µ`: `KHI` is the `+2` part.
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem knotHomology_neg {N : OrientedThreeManifold} {K : FramedKnot N} (S : TorusSurgery K)
    (h : S.OmegaOneAdmissible) :
    knotHomology R μ.neg S h =
      Module.End.maxGenEigenspace ((μ.toEnd (S.withOmegaOne h)).baseChange R) (-2) := by
  rw [knotHomology, PointOperator.neg, LinearMap.baseChange_neg]
  exact maxGenEigenspace_neg _ 2

variable {N : OrientedThreeManifold} {K : FramedKnot N} (S : TorusSurgery K)
  (h : S.OmegaOneAdmissible)

/-- A `-2`-eigenvector of `µ(point)` in `KHI(Y, K)` is zero: `KHI` is the `+2` part.
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem knotHomology_inf_eigenspace_negTwo :
    knotHomology R μ S h ⊓
      Module.End.eigenspace ((μ.toEnd (S.withOmegaOne h)).baseChange R) (-2) = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨hv, hμ⟩
  refine (Submodule.mem_bot R).mpr (eq_zero_of_mem_maxGenEigenspace _ ?_ hv
    ((Module.End.mem_eigenspace_iff).mp hμ))
  rw [show (-2 - 2 : R) = -(2 * 2) by ring]
  exact (isUnit_two.mul isUnit_two).neg

/-- If `µ(point) v - 2v` is a `+2`-eigenvector, `v ∈ KHI(Y, K)`: generalized, not honest,
eigenvectors.
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem mem_knotHomology_of_apply {v : R ⊗[ℤ½] (ℤ½ ⊗[ℤ] floerKnotHomology W S h)}
    (hv : (μ.toEnd (S.withOmegaOne h)).baseChange R
        ((μ.toEnd (S.withOmegaOne h)).baseChange R v - (2 : R) • v) =
      (2 : R) • ((μ.toEnd (S.withOmegaOne h)).baseChange R v - (2 : R) • v)) :
    v ∈ knotHomology R μ S h :=
  mem_maxGenEigenspace_of_apply _ _ hv

end KHI

section Inhabitants

/-- `ℤ[1/2]`. -/
local notation "ℤ½" => Localization.Away (2 : ℤ)

namespace SuturedKnotHomologySanity

/-- `µ(point)` on `I^Floer(S³, U; ℤ[1/2]) ≅ ℤ[1/2]²`: `diag(2, -2)` — eigenvalue `2` on the first
generator (the `KHI(U) ≅ ℤ` part) and `-2` on the second.
Catalogue: qt-def-instanton-knot-homology-khi. -/
noncomputable def muUnknot : Module.End ℤ½ (ℤ½ × ℤ½) :=
  LinearMap.prodMap ((2 : ℤ½) • LinearMap.id) ((-2 : ℤ½) • LinearMap.id)

/-- The grading involution `ε = (-1)^⌊deg/4⌋` of `I^{ω₁}(T³)`: the two generators sit in degrees
differing by `4` in the relative `ℤ/8` grading, so `ε` swaps them.
Catalogue: qt-def-instanton-knot-homology-khi. -/
noncomputable def epsUnknot : Module.End ℤ½ (ℤ½ × ℤ½) :=
  (LinearEquiv.prodComm ℤ½ ℤ½ ℤ½).toLinearMap

/-- `µ (a, b) = (2a, -2b)`.
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem muUnknot_apply (v : ℤ½ × ℤ½) : muUnknot v = ((2 : ℤ½) • v.1, (-2 : ℤ½) • v.2) := rfl

/-- `ε (a, b) = (b, a)`.
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem epsUnknot_apply (v : ℤ½ × ℤ½) : epsUnknot v = (v.2, v.1) := rfl

/-- `4 = 4 • 1` in `End(ℤ[1/2]²)`.
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem four_eq_smul_one : (4 : Module.End ℤ½ (ℤ½ × ℤ½)) = (4 : ℤ½) • 1 := by
  rw [ofNat_smul_eq_nsmul, nsmul_eq_mul, mul_one, Nat.cast_ofNat]

/-- The law `isNilpotent` of `PointOperator`, in its strongest form: `µ² = 4` exactly.
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem muUnknot_sq_sub_four : muUnknot ^ 2 - 4 = 0 := by
  refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;>
    (simp only [LinearMap.sub_apply, sq, Module.End.mul_apply, muUnknot_apply, four_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, LinearMap.zero_apply]
     simp
     ring)

/-- The law `isNilpotent` of `PointOperator` for the model: `µ² - 4` is nilpotent.
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem isNilpotent_muUnknot : IsNilpotent (muUnknot ^ 2 - 4) :=
  ⟨1, by rw [pow_one, muUnknot_sq_sub_four]⟩

/-- The law `gradingSign_mul_self` of `PointOperator` for the model: `ε² = 1`.
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem epsUnknot_mul_self : epsUnknot * epsUnknot = 1 :=
  LinearMap.ext fun v => by
    rw [Module.End.mul_apply, epsUnknot_apply, epsUnknot_apply, Module.End.one_apply]

/-- The law `gradingSign_mul` of `PointOperator` for the model: `ε µ = -µ ε`.
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem epsUnknot_mul_muUnknot : epsUnknot * muUnknot = -(muUnknot * epsUnknot) := by
  refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;>
    (simp only [Module.End.mul_apply, LinearMap.neg_apply, epsUnknot_apply, muUnknot_apply]
     simp
     ring)

/-- The first generator is a `+2`-eigenvector (it spans the model of `KHI(U) ≅ ℤ`).
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem muUnknot_e₁ : muUnknot ((1, 0) : ℤ½ × ℤ½) = (2 : ℤ½) • (1, 0) := by
  rw [muUnknot_apply]
  ext <;> simp

/-- The second generator is a `-2`-eigenvector.
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem muUnknot_e₂ : muUnknot ((0, 1) : ℤ½ × ℤ½) = (-2 : ℤ½) • (0, 1) := by
  rw [muUnknot_apply]
  ext <;> simp

/-- The first generator lies in the generalized `+2`-eigenspace (the model of `KHI(U)`).
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem e₁_mem_maxGenEigenspace : ((1, 0) : ℤ½ × ℤ½) ∈ muUnknot.maxGenEigenspace 2 :=
  (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, by
    rw [pow_one, LinearMap.sub_apply, muUnknot_e₁, LinearMap.smul_apply, Module.End.one_apply,
      sub_self]⟩

/-- The second generator does not: the `+2` part is a proper, non-zero summand of the rank-2
module (`KHI(U; ℚ)` has rank 1 inside `I^Floer(S³, U; ℚ)` of rank 2).
Catalogue: qt-def-instanton-knot-homology-khi. -/
theorem e₂_notMem_maxGenEigenspace : ((0, 1) : ℤ½ × ℤ½) ∉ muUnknot.maxGenEigenspace 2 := by
  intro hv
  have : IsDomain ℤ½ := Localization.Away.isDomain two_ne_zero
  have hu : IsUnit ((-2 : ℤ½) - 2) := by
    rw [show (-2 - 2 : ℤ½) = -(2 * 2) by ring]
    exact ((isUnit_two (R := ℤ½)).mul (isUnit_two (R := ℤ½))).neg
  have h := eq_zero_of_mem_maxGenEigenspace muUnknot hu hv muUnknot_e₂
  rw [Prod.mk_eq_zero] at h
  exact one_ne_zero h.2

end SuturedKnotHomologySanity

end Inhabitants

end InstantonFloer

