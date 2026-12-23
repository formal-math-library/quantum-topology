/-
Tests for the preferred reducible connection of an oriented link.
-/
import Canon.InstantonFloer.PreferredReducible
import Canon.Lemmas.InstantonFloer.KinkTube
import Canon.Lemmas.InstantonFloer.TorusTube
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for `InstantonFloer.preferredReducibleConnection`

On a tube the form is `β(r) η / 4` times `diag(i, -i)`, outside the tubes it vanishes, and it
commutes with the diagonal matrices, so the connection is reducible.  On a small positive
meridian it takes the value `diag(i, -i) / 4`, whose exponential over the period `2π` is
`diag(i, -i)`, the limiting holonomy of `B(Y, K)`.  The example is a coordinate circle of the
flat three-torus.
-/

noncomputable section

namespace InstantonFloer.PreferredReducibleSanity

open Set Function
open scoped Manifold ContDiff Real

section Properties

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {n : ℕ} {o : Manifold.Orientation (𝓡 3) Y} {c : Fin n → Circle → Y}
  (T : LinkTube o c)

/-- The differential of a tube, as a map of the model spaces. -/
abbrev tubeDeriv (i : Fin n) (p : Circle × ℂ) :
    EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  modelDifferential (T.tube i) p

/-- Property. The differential of a tube is invertible at every point. -/
theorem isInvertible_tubeDeriv (i : Fin n) (p : Circle × ℂ) : (tubeDeriv T i p).IsInvertible := by
  set A := tubeDeriv T i p
  let B : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
    Fintype.linearCombination ℝ ![(circleVelocity p.1, (0 : ℂ)), (0, 1), (0, Complex.I)]
  have hdet : frameDet (T.tube i) p ≠ 0 := fun h0 => by
    have := T.frameDet_pos i p
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j k =>
    A (![(circleVelocity p.1, (0 : ℂ)), (0, 1), (0, Complex.I)] k) j
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hdet)
  have hAB : ∀ u, (A (B u) : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 (M.mulVec u) := fun u => by
    ext j
    have : B u = u 0 • (circleVelocity p.1, (0 : ℂ)) + u 1 • (0, 1) + u 2 • (0, Complex.I) := by
      simp [B, Fintype.linearCombination_apply, Fin.sum_univ_three]
    rw [this, map_add, map_add, map_smul, map_smul, map_smul]
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  have hsurj : Surjective A := fun w => by
    obtain ⟨u, hu⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 hM) (WithLp.ofLp w)
    exact ⟨B u, by rw [hAB, hu]⟩
  have hinj : Injective A := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) ?_).2 hsurj
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
    by ext x <;> rfl⟩

variable [T2Space Y] [CompactSpace Y] (β : ℝ → ℝ) (hβ : IsCutoff β) (a : Fin n → Circle → ℝ)
  (ha : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (a i))

/-- The connection at a point, on a tangent vector read in the model space. -/
def thetaAt (y : ↥(⋃ i, range (c i))ᶜ) (v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  preferredReducibleConnection T β hβ a ha y v

open Classical in
/-- The connection on a vector is the sum of the contributions of the tubes. -/
theorem thetaAt_eq_sum (y : ↥(⋃ i, range (c i))ᶜ) (v : EuclideanSpace ℝ (Fin 3)) :
    thetaAt T β hβ a ha y v = ∑ i, (if (y : Y) ∈ range (T.tube i) then
      ((β ‖(invFun (T.tube i) y).2‖ / 4) * tubeAngularForm (a i) (invFun (T.tube i) y)
        ((tubeDeriv T i (invFun (T.tube i) y)).inverse v)) • diagI else 0) := by
  refine (sum_apply (F := EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) _ _ _).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

/-- Value. On a tube the form is `β(r) η / 4` times `diag(i, -i)`. -/
theorem thetaAt_tube (i : Fin n) (p : Circle × ℂ) (hy : T.tube i p ∈ (⋃ i, range (c i))ᶜ)
    (ξ : EuclideanSpace ℝ (Fin 1) × ℂ) :
    thetaAt T β hβ a ha ⟨T.tube i p, hy⟩ (tubeDeriv T i p ξ) =
      (β ‖p.2‖ / 4 * tubeAngularForm (a i) p ξ) • diagI := by
  have hp : invFun (T.tube i) (T.tube i p) = p :=
    leftInverse_invFun (T.isOpenEmbedding_tube i).injective p
  have hno : ∀ j ≠ i, T.tube i p ∉ range (T.tube j) := fun j hj hmem =>
    (T.disjoint_range hj).ne_of_mem hmem (mem_range_self p) rfl
  rw [thetaAt_eq_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun j _ hj => if_neg (hno j hj)), if_pos (mem_range_self p)]
  simp only [hp, (isInvertible_tubeDeriv T i p).inverse_apply_self]

/-- Value. Outside the tubes the form vanishes: there the connection is the product one. -/
theorem thetaAt_eq_zero (y : ↥(⋃ i, range (c i))ᶜ) (hy : ∀ i, (y : Y) ∉ range (T.tube i))
    (v : EuclideanSpace ℝ (Fin 3)) : thetaAt T β hβ a ha y v = 0 := by
  rw [thetaAt_eq_sum]
  exact Finset.sum_eq_zero fun i _ => if_neg (hy i)

/-- Value. From radius `1` on the form vanishes. -/
theorem thetaAt_tube_eq_zero (i : Fin n) (p : Circle × ℂ) (hp : 1 ≤ ‖p.2‖)
    (hy : T.tube i p ∈ (⋃ i, range (c i))ᶜ) (v : EuclideanSpace ℝ (Fin 3)) :
    thetaAt T β hβ a ha ⟨T.tube i p, hy⟩ v = 0 := by
  obtain ⟨e, he⟩ := isInvertible_tubeDeriv T i p
  obtain ⟨ξ, hξ⟩ := e.surjective v
  have hA : tubeDeriv T i p ξ = v := by rw [← he]; exact hξ
  rw [← hA, thetaAt_tube, hβ.2.2 _ hp, zero_div, zero_mul, zero_smul]

/-- Value. On the velocity of a small positive meridian the form is `diag(i, -i) / 4`. -/
theorem thetaAt_meridian : ∃ ε > 0, ∀ (i : Fin n) (p : Circle × ℂ)
    (hy : T.tube i p ∈ (⋃ i, range (c i))ᶜ), p.2 ≠ 0 → ‖p.2‖ ≤ ε →
      thetaAt T β hβ a ha ⟨T.tube i p, hy⟩ (tubeDeriv T i p (0, Complex.I * p.2)) =
        (1 / 4 : ℝ) • diagI := by
  obtain ⟨ε, hε, h1⟩ := hβ.2.1
  refine ⟨ε, hε, fun i p hy hne hp => ?_⟩
  have hη : tubeAngularForm (a i) p (0, Complex.I * p.2) = 1 := by
    have h0 : Complex.normSq p.2 ≠ 0 := Complex.normSq_pos.2 hne |>.ne'
    simp [tubeAngularForm, Complex.angularForm]
    field_simp
    rw [Complex.normSq_apply]
    ring
  rw [thetaAt_tube, h1 _ hp, hη, mul_one]

/-- Property. The values commute with the diagonal matrices: the connection is reducible. -/
theorem thetaAt_commute (y : ↥(⋃ i, range (c i))ᶜ) (v : EuclideanSpace ℝ (Fin 3)) (u : Fin 2 → ℂ) :
    Commute (thetaAt T β hβ a ha y v) (Matrix.diagonal u) := by
  rw [thetaAt_eq_sum]
  refine Commute.sum_left _ _ _ fun i _ => ?_
  split_ifs
  · refine Commute.smul_left ?_ _
    simp only [diagI]
    exact Matrix.commute_diagonal _ _
  · exact Commute.zero_left _

/-- Property. The values lie in `su(2)`: they are skew-Hermitian of trace zero. -/
theorem thetaAt_mem_su2 (y : ↥(⋃ i, range (c i))ᶜ) (v : EuclideanSpace ℝ (Fin 3)) :
    (thetaAt T β hβ a ha y v).trace = 0 ∧
      star (thetaAt T β hβ a ha y v) = -thetaAt T β hβ a ha y v := by
  rw [thetaAt_eq_sum]
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs
    · simp [diagI, Matrix.trace, Fin.sum_univ_two]
    · simp
  · rw [star_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · ext j k
      fin_cases j <;> fin_cases k <;> simp [diagI]
    · simp

end Properties

/-- Value. The meridian value integrated over the period `2π` exponentiates to `diag(i, -i)`. -/
theorem exp_meridian : NormedSpace.exp ((2 * π) • ((1 / 4 : ℝ) • diagI)) = diagI := by
  rw [smul_smul]
  have h : (2 * π * (1 / 4)) • diagI =
      Matrix.diagonal ![(π / 2 : ℝ) * Complex.I, -((π / 2 : ℝ) * Complex.I)] := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [diagI] <;> ring
  rw [h, Matrix.exp_diagonal, diagI]
  congr 1
  funext j
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  fin_cases j
  · simp [Complex.exp_pi_div_two_mul_I]
  · simp [Complex.exp_neg, Complex.exp_pi_div_two_mul_I]

/-- Value. The angle form measures `1` on the counterclockwise unit vector of the circle, so that
the connection form `a` is the coefficient of `ds` in `η`. -/
theorem circleAngle_circleVelocity (s : Circle) : circleAngle s (circleVelocity s) = 1 := by
  set t : ℝ := Complex.arg s with ht
  have hs : Circle.exp t = s := Circle.exp_arg s
  have hc : HasDerivAt (fun u : ℝ => ((Circle.exp u : Circle) : ℂ))
      (Complex.I * (Circle.exp t : ℂ)) t := by
    simp only [Circle.coe_exp]
    simpa [mul_comm] using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp
  have h1 := mfderiv_comp t
    ((Manifold.contMDiff_circle_coe (Circle.exp t)).mdifferentiableAt (n := ∞) (by simp))
    (Manifold.mdifferentiableAt_circleExp t)
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((fun z : Circle => (z : ℂ)) ∘ Circle.exp) t (1 : ℝ) =
      Complex.I * (Circle.exp t : ℂ) := by
    rw [mfderiv_eq_fderiv]
    refine (DFunLike.congr_fun (hc.hasFDerivAt.fderiv) (1 : ℝ)).trans ?_
    simp
  rw [h1, hs] at h2
  show Complex.angularForm s (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) s
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ))) = 1
  rw [show mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) s
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ)) = Complex.I * (s : ℂ) from h2]
  have hn := Circle.normSq_coe s
  simp [Complex.angularForm, hn]
  rw [Complex.normSq_apply] at hn
  linarith

/-- Example. A cut-off: `1` up to radius `1/2`, `0` from radius `1` on. -/
theorem isCutoff_smoothTransition : IsCutoff fun r => Real.smoothTransition (2 - 2 * r) :=
  ⟨Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)),
    ⟨1 / 2, by norm_num, fun r hr => Real.smoothTransition.one_of_one_le (by linarith)⟩,
    fun r hr => Real.smoothTransition.zero_of_nonpos (by linarith)⟩

/-- Non-example. The constant `1` is not a cut-off: it does not vanish away from the link. -/
theorem not_isCutoff_one : ¬ IsCutoff fun _ => 1 := fun h => one_ne_zero (h.2.2 1 le_rfl)

section Torus

/-- The standard orientation of the flat three-torus: `e₀, e₁, e₂` is positive at every point. -/
def torusOrientation : Manifold.Orientation (𝓡 3) (Manifold.FlatTorus 3) where
  toFun _ := (Manifold.Orientation.euclidean 3).toFun 0
  locally_const x₀ := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x₀] with x hx
    refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)), fun v => ?_, ?_⟩
    · rw [Manifold.FlatTorus.tangentCoordChange_eq_id (mem_extChartAt_source x) hx]
      rfl
    · exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
        (M := EuclideanSpace ℝ (Fin 3)) _) _

/-- Value. The standard basis is positive for the standard orientation and negative for the
opposite one. -/
theorem basisSign_torusOrientation (q : Manifold.FlatTorus 3) :
    basisSign torusOrientation q = 1 ∧ basisSign (-torusOrientation) q = -1 :=
  ⟨if_pos rfl, if_neg fun h => Module.Ray.ne_neg_self _ h.symm⟩


/-- Value. The frame determinant of the tube around the circle of the torus is positive. -/
theorem frameDet_tube_pos (p : Circle × ℂ) : 0 < frameDet TorusTube.tube p :=
  TorusTube.det_tube_pos p

/-- Example. The coordinate circle of the torus with its tube, for the standard orientation. -/
def torusTube : LinkTube torusOrientation (fun _ : Fin 1 => TorusAxis.circle 0 0) where
  tube _ := TorusTube.tube
  contMDiff_tube _ := TorusTube.contMDiff_tube
  isOpenEmbedding_tube _ := TorusTube.isOpenEmbedding_tube
  disjoint_range := Subsingleton.pairwise
  tube_zero _ := TorusTube.tube_zero
  frameDet_pos _ p := by
    simpa [(basisSign_torusOrientation _).1] using frameDet_tube_pos p

/-- Non-example. For the opposite orientation of the torus the same tube is not compatible with
the orientations: its meridians turn negatively. -/
theorem not_exists_linkTube_reverse :
    ¬ ∃ T : LinkTube (-torusOrientation) (fun _ : Fin 1 => TorusAxis.circle 0 0),
      ∀ i, T.tube i = TorusTube.tube := by
  rintro ⟨T, hT⟩
  have h := T.frameDet_pos 0 (1, 0)
  rw [hT 0] at h
  rw [(basisSign_torusOrientation _).2] at h
  linarith [frameDet_tube_pos (1, 0)]

/-- Non-example. A closed curve that is differentiable but not smooth has no tube, although an
open embedding of the solid torus with positive determinant runs along it. -/
theorem not_nonempty_linkTube_kink :
    ¬ Nonempty (LinkTube torusOrientation (fun _ : Fin 1 => KinkTube.core)) := by
  rintro ⟨T⟩
  refine KinkTube.not_contMDiff_core ?_
  rw [show KinkTube.core = fun s => T.tube 0 (s, 0) from funext fun s => (T.tube_zero 0 s).symm]
  exact (T.contMDiff_tube 0).comp (contMDiff_id.prodMk contMDiff_const)

/-- The point of the torus at normal coordinate `1/4` over the base point is off the circle. -/
theorem tube_quarter_notMem :
    TorusTube.tube (1, (1 / 4 : ℂ)) ∈ (⋃ _ : Fin 1, range (TorusAxis.circle 0 0))ᶜ := by
  simp only [mem_compl_iff, mem_iUnion, not_exists]
  rintro - ⟨s, hs⟩
  rw [← TorusTube.tube_zero] at hs
  have h := congrArg Prod.snd (TorusTube.tube_injective hs)
  norm_num at h

/-- Example. On the circle of the torus with the cut-off `smoothTransition (2 - 2 r)` and the
flat connection on the normal bundle, the meridian through normal coordinate `1/4` gets the
value `diag(i, -i) / 4`, and the direction of the circle gets `0`. -/
theorem thetaAt_torus :
    (thetaAt torusTube _ isCutoff_smoothTransition (fun _ _ => 0) (fun _ => contMDiff_const)
      ⟨TorusTube.tube (1, (1 / 4 : ℂ)), tube_quarter_notMem⟩
      (tubeDeriv torusTube 0 (1, (1 / 4 : ℂ)) (0, Complex.I * (1 / 4))) =
        (1 / 4 : ℝ) • diagI) ∧
    thetaAt torusTube _ isCutoff_smoothTransition (fun _ _ => 0) (fun _ => contMDiff_const)
      ⟨TorusTube.tube (1, (1 / 4 : ℂ)), tube_quarter_notMem⟩
      (tubeDeriv torusTube 0 (1, (1 / 4 : ℂ)) (circleVelocity 1, 0)) = 0 := by
  have hβ : Real.smoothTransition (2 - 2 * (1 / 4 : ℝ)) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  constructor
  · refine (thetaAt_tube torusTube _ isCutoff_smoothTransition _ _ 0 (1, (1 / 4 : ℂ))
      tube_quarter_notMem _).trans ?_
    rw [show ‖(1 / 4 : ℂ)‖ = 1 / 4 by simp, hβ]
    congr 1
    simp [tubeAngularForm, Complex.angularForm]
  · refine (thetaAt_tube torusTube _ isCutoff_smoothTransition _ _ 0 (1, (1 / 4 : ℂ))
      tube_quarter_notMem _).trans ?_
    simp [tubeAngularForm]

/-- Example. With any packaging of the coordinate tube, the positive meridian of the torus circle
gets the value `diag(i, -i) / 4`. -/
theorem thetaAt_torus_meridian :
    ∀ (T : LinkTube torusOrientation (fun _ : Fin 1 => TorusAxis.circle 0 0)),
      T.tube = (fun _ => TorusTube.tube) →
      ∀ (hβ : IsCutoff fun r => Real.smoothTransition (2 - 2 * r))
        (hy : TorusTube.tube (1, (1 / 4 : ℂ)) ∈ (⋃ _ : Fin 1, range (TorusAxis.circle 0 0))ᶜ),
      (show EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ from
        preferredReducibleConnection T _ hβ (fun _ _ => 0) (fun _ => contMDiff_const)
          ⟨TorusTube.tube (1, (1 / 4 : ℂ)), hy⟩)
        (modelDifferential TorusTube.tube (1, (1 / 4 : ℂ)) (0, Complex.I * (1 / 4))) =
          (1 / 4 : ℝ) • diagI := by
  rintro ⟨t, _, _, _, _, _⟩ hT hβ hy
  subst hT
  exact thetaAt_torus.1

end Torus

end InstantonFloer.PreferredReducibleSanity

end
