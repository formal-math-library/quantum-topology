/-
The invariant form of a level has integral characteristic numbers.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.ChernSimons.CircleLevel.Witness
import Canon.Lemmas.ChernSimons.CircleLevel.TorusPeriod
import Canon.Lemmas.ChernSimons.CurvatureSquare
import Canon.Lemmas.FurtherTheory.ChernSimons.SimplexVolume
import Canon.Lemmas.ChernSimons.Universal.Classifying
import Canon.Lemmas.ChernSimons.Universal.StableForm
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Manifold.Integral.SmoothFundamentalCycle

/-!
# Normalised forms from levels

Let the invariant form `κ / (8π²)` be the form of an integral class of degree four on the
classifying space of a Lie group.  Then `(1/8π²) ∫ κ (F ∧ F)` is an integer for every connection
over a closed oriented four-manifold.  For the circle this holds of the form with the value two on
the derivative of the exponential, and a bundle over the torus shows that no multiple of it is
normalised besides the integral and the half-integral ones.

## Main definitions

* `CircleLevel.basicForm`: the form of the circle with the value two on the derivative of the
  exponential.
* `CircleLevel.torusConnection`: a connection over the four-dimensional torus.

## Main results

* `ChernSimons.IsFormOfLevel.isNormalisedForm`: the form of a level is normalised.
* `CircleLevel.isNormalisedForm_basicForm`: the example of the circle.
* `CircleLevel.characteristicNumber_torusConnection`: characteristic numbers that are not zero.
* `CircleLevel.exists_int_of_isNormalisedForm_smul`: which multiples can be normalised.
-/

open scoped Manifold ContDiff Real

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- **The form of a level is normalised.** -/
theorem IsFormOfLevel.isNormalisedForm {κ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
    (hs : κ.IsSymm)
    (hκ : ∀ (g : G) (a b : GroupLieAlgebra I G),
      κ (LieGroup.adjoint I G g a) (LieGroup.adjoint I G g b) = κ a b)
    {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
    (h : IsFormOfLevel I G ξ lam ((8 * π ^ 2)⁻¹ • CurvatureSquare.invariantForm κ hs hκ)) :
    PrincipalBundle.IsNormalisedForm.{0} I κ := by
  refine ⟨hs, hκ, fun X _ _ _ _ _ _ _ o Q _ _ hQ Θ => ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, by
      simp [PrincipalBundle.characteristicNumber, Manifold.integral, finsum_of_isEmpty]⟩
  set Ω := Q.curvatureSquareForm I (𝓡 4) ((𝓡 4).prod I) κ Θ
  have hΩ : Manifold.pullback ((𝓡 4).prod I) (𝓡 4) Q.proj Ω =
      LieGroup.invariantForms.chernWeilForm I ((𝓡 4).prod I)
        (CurvatureSquare.invariantForm κ hs hκ) Θ.1 := by
    funext p
    ext w
    rw [Manifold.pullback_apply, ← CurvatureSquare.curvatureSquare_eq hs hκ Θ p w]
    exact CurvatureSquare.curvatureSquareForm_apply hs hκ Θ p w
  obtain ⟨z, -, hz, hint⟩ := Manifold.exists_isFundamentalCycle_integral_eq o
  let _ : MulAction G Q.E := MulAction.compHom Q.E (MulEquiv.inv' G).toMonoidHom
  obtain ⟨γ, hγ⟩ := h.1.exists_isClassifyingMap Q.isPrincipalBundle_inv
  obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ lam
  have e := h.2 X o ((𝓡 4).prod I) Q hQ Θ.1 Θ.2 ((8 * π ^ 2)⁻¹ • Ω)
    (by rw [Manifold.pullback_smul, hΩ, LieGroup.chernWeilForm_smul]) γ hγ z hz α hα
  refine ⟨_, Eq.trans ?_ e⟩
  rw [Manifold.chainIntegral_const_smul, PrincipalBundle.characteristicNumber,
    hint Ω (CurvatureSquare.isSmoothForm_curvatureSquareForm hs hκ Θ), div_eq_inv_mul]

end ChernSimons

namespace CircleLevel

/-- The bilinear form on the Lie algebra of the circle with the value two on the derivative of the
exponential. -/
def basicForm : LinearMap.BilinForm ℝ (GroupLieAlgebra (𝓡 1) Circle) :=
  (2 : ℝ) • LinearMap.BilinForm.linMulLin levelCoord.toLinearMap levelCoord.toLinearMap

/-- Its values. -/
theorem basicForm_apply (y z : GroupLieAlgebra (𝓡 1) Circle) :
    basicForm y z = 2 * (levelCoord y * levelCoord z) :=
  rfl

/-- The form is symmetric. -/
theorem isSymm_smul_basicForm (c : ℝ) : (c • basicForm).IsSymm := ⟨fun y z => by
  show c * basicForm y z = c * basicForm z y
  rw [basicForm_apply, basicForm_apply, mul_comm (levelCoord y)]⟩

/-- The form is invariant. -/
theorem smul_basicForm_adjoint (c : ℝ) (g : Circle) (a b : GroupLieAlgebra (𝓡 1) Circle) :
    (c • basicForm) (LieGroup.adjoint (𝓡 1) Circle g a) (LieGroup.adjoint (𝓡 1) Circle g b) =
      (c • basicForm) a b := by
  rw [ChernSimons.CircleTorus.adjoint_circle]
  rfl

/-- The invariant form of a multiple. -/
theorem invariantForm_smul_basicForm (c : ℝ) :
    ChernSimons.CurvatureSquare.invariantForm (c • basicForm) (isSymm_smul_basicForm c)
      (smul_basicForm_adjoint c) = (8 * π ^ 2 * c) • levelForm := by
  refine Subtype.ext (MultilinearMap.ext fun v => ?_)
  show c * (2 * (levelCoord (v 0) * levelCoord (v 1))) = 8 * π ^ 2 * c * levelForm.1 v
  rw [show levelForm.1 v = levelForm.1 ![v 0, v 1] from
    congrArg _ (funext fun i => by fin_cases i <;> rfl), levelForm_apply]
  field_simp
  ring

/-- **The form with the value two is normalised.** -/
theorem isNormalisedForm_basicForm : PrincipalBundle.IsNormalisedForm.{0} (𝓡 1) basicForm := by
  have h := ChernSimons.IsFormOfLevel.isNormalisedForm (isSymm_smul_basicForm 1)
    (smul_basicForm_adjoint 1) (ξ := MilnorJoin.proj Circle)
    (lam := Submodule.Quotient.mk (windingSquare MilnorJoin.isPrincipalBundle_proj)) (by
      rw [invariantForm_smul_basicForm, mul_one, inv_smul_smul₀ (by positivity)]
      exact isFormOfLevel_windingSquare)
  rwa [one_smul] at h

open TorusBundle Manifold AlgebraicTopology

/-- Twice the volume form of the torus has the period two. -/
theorem chainIntegral_squareForm {c : SmoothSimplex (𝓡 4) (FlatTorus 4) 4 →₀ ℤ}
    (hc : IsFundamentalCycle (FlatTorus.orientation 4) (toSingularChain 4 c)) :
    chainIntegral (𝓡 4) squareForm c = 2 := by
  let _ : MulAction Circle circleLoop.bundle.E :=
    MulAction.compHom circleLoop.bundle.E (MulEquiv.inv' Circle).toMonoidHom
  obtain ⟨γ, hγ⟩ := isUniversalPrincipalBundle_circle.exists_isClassifyingMap
    circleLoop.bundle.isPrincipalBundle_inv
  have hz : IsFundamentalCycle (FlatTorus.orientation 4) (toSingularChain 4 cubeChain) := by
    rw [toSingularChain_cubeChain]
    exact FlatTorus.isFundamentalCycle_cubeCycle 3
  have h := isFormOfLevel_windingSquare.2 (FlatTorus 4) (FlatTorus.orientation 4) model
    circleLoop.bundle circleLoop.isSmooth circleLoop.connection circleLoop.isConnection
    squareForm pullback_squareForm γ hγ
  have hsum : ∀ (a : singularCochain (FlatTorus 4) ℤ 4)
      (z : SmoothSimplex (𝓡 4) (FlatTorus 4) 4 →₀ ℤ), (z.sum fun σ m => m * a σ.toSingular) =
        Finsupp.linearCombination ℤ a (toSingularChain 4 z) := fun a z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [Finsupp.sum_add_index' (by simp) (by intros; ring), hx, hy, map_add, map_add]
    | single σ m => simp [toSingularChain_single]
  obtain ⟨w, hw⟩ := hz.exists_boundary_eq_sub hc
  set α := windingSquare (MilnorJoin.isPrincipalBundle_proj (G := Circle))
  have h0 : Finsupp.linearCombination ℤ (singularCochainMap ℤ ℤ 4 γ α.1)
      (singularChainBoundary (FlatTorus 4) (4 + 1) w) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := ℤ), ← singularCochainMap_singularCoboundary,
      show singularCoboundary ℤ _ ℤ 4 α.1 = 0 from α.2, map_zero, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  rw [hw, map_sub, sub_eq_zero] at h0
  rw [h c hc _ rfl, hsum, h0, ← hsum, ← h cubeChain hz _ rfl,
    chainIntegral_cubeChain, FurtherTheory.volume_affineSimplex]
  norm_num [Nat.factorial]

/-- The connection of the twisted bundle over the torus. -/
def torusConnection : circleLoop.bundle.connections (𝓡 1) model circleLoop.isSmooth :=
  ⟨circleLoop.connection, circleLoop.isConnection⟩

/-- **A characteristic number that is not zero**: on a bundle over the four-dimensional torus the
multiple by `c` of the form has the number `2 * c`. -/
theorem characteristicNumber_torusConnection (c : ℝ) :
    PrincipalBundle.characteristicNumber (𝓡 4) (FlatTorus.orientation 4)
      (circleLoop.bundle.curvatureSquareForm (𝓡 1) (𝓡 4) model (c • basicForm) torusConnection) =
      2 * c := by
  set Ω := circleLoop.bundle.curvatureSquareForm (𝓡 1) (𝓡 4) model (c • basicForm) torusConnection
  have hΩ : Ω = (8 * π ^ 2 * c) • squareForm := by
    refine sub_eq_zero.1 (eq_zero_of_pullback_eq_zero circleLoop.bundle.surjective_proj
      (fun p => circleLoop.isSmooth.surjective_mfderiv_proj p) ?_)
    funext p
    ext w
    have h := DFunLike.congr_fun (congrFun pullback_squareForm p) w
    have h' := ChernSimons.CurvatureSquare.curvatureSquareForm_apply (isSymm_smul_basicForm c)
      (smul_basicForm_adjoint c) torusConnection p w
    rw [ChernSimons.CurvatureSquare.curvatureSquare_eq (isSymm_smul_basicForm c)
      (smul_basicForm_adjoint c), invariantForm_smul_basicForm, LieGroup.chernWeilForm_smul] at h'
    rw [pullback_apply] at h ⊢
    exact sub_eq_zero.2 (h'.trans (congrArg (8 * π ^ 2 * c * ·) h.symm))
  obtain ⟨z, -, hz, hint⟩ := exists_isFundamentalCycle_integral_eq (FlatTorus.orientation 4)
  rw [PrincipalBundle.characteristicNumber, hint Ω
    (ChernSimons.CurvatureSquare.isSmoothForm_curvatureSquareForm (isSymm_smul_basicForm c)
      (smul_basicForm_adjoint c) torusConnection), hΩ, chainIntegral_const_smul,
    chainIntegral_squareForm hz]
  field_simp

/-- **The multiples of the form that are normalised** are integral or half-integral. -/
theorem exists_int_of_isNormalisedForm_smul {c : ℝ}
    (h : PrincipalBundle.IsNormalisedForm.{0} (𝓡 1) (c • basicForm)) : ∃ n : ℤ, 2 * c = n := by
  obtain ⟨n, hn⟩ := h.integral_closed (FlatTorus 4) (FlatTorus.orientation 4) circleLoop.bundle
    circleLoop.isSmooth torusConnection
  exact ⟨n, (characteristicNumber_torusConnection c).symm.trans hn⟩

end CircleLevel
