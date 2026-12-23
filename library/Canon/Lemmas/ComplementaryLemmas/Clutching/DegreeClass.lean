import Canon.Lemmas.ComplementaryLemmas.Clutching.Degree
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.ChernSimons.Universal.StableForm
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush

/-!
# The transgression for the circle

For the circle the transgression of a linear form on the Lie algebra is a multiple of the degree of
loops, and the transgression of an invariant polynomial of higher degree is zero.
-/

open Set MulOpposite CategoryTheory Simplicial AlgebraicTopology Manifold CircleLevel Metric
  FurtherTheory.FirstChernClass
open scoped Real ContDiff

noncomputable section

namespace ComplementaryLemmas.Clutching

/-- The degree is constant in a path-connected family of loops. -/
theorem degree_eq_of_pathConnectedSpace {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (f : C(X, basedLoops Circle)) (x y : X) : Circle.degree (f x).1 = Circle.degree (f y).1 := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined x y
  refine Circle.degree_eq_of_homotopic
    ⟨⟨⟨fun p => (f (γ p.1)).1 p.2, ?_⟩, fun u => ?_, fun u => ?_⟩⟩
  · exact (continuous_subtype_val.comp (f.continuous.comp (γ.continuous.comp continuous_fst))).eval
      continuous_snd
  · simp
  · simp

/-- The degree of loops in the circle, as a cocycle. -/
def degreeCocycle : singularCocyclesB ℝ (basedLoops Circle) ℝ 0 :=
  ⟨fun σ => (Circle.degree (pointOf σ).1 : ℝ), LinearMap.mem_ker.2 (funext fun σ => by
    have h : Circle.degree (pointOf ((TopCat.toSSet.obj (TopCat.of (basedLoops Circle))).δ 0 σ)).1 =
        Circle.degree (pointOf ((TopCat.toSSet.obj (TopCat.of (basedLoops Circle))).δ 1 σ)).1 :=
      degree_eq_of_pathConnectedSpace (SingularSimplex.toMap σ) _ _
    simp [singularCoboundary, Fin.sum_univ_two, h])⟩

/-- The class of the degree of loops in the circle. -/
def degreeClass : singularCohomologyB ℝ (basedLoops Circle) ℝ 0 :=
  Submodule.Quotient.mk degreeCocycle

/-- The degree is additive under the multiplication of loops. -/
theorem map_mulMap_degreeClass :
    singularCohomologyB.map ℝ ℝ 0 (basedLoops.mulMap Circle) degreeClass =
      singularCohomologyB.map ℝ ℝ 0 .fst degreeClass +
        singularCohomologyB.map ℝ ℝ 0 .snd degreeClass := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
  have h (f g : C(Circle, Circle)) : Circle.degree (f * g) = Circle.degree f + Circle.degree g := by
    have h := Circle.degree_zpow_mul_zpow f g 1 1
    simp only [zpow_one, one_mul] at h
    exact h
  exact (congrArg Int.cast (h (pointOf σ).1.1 (pointOf σ).2.1)).trans (Int.cast_add _ _)

/-- A cocycle of degree zero is determined by its class. -/
theorem eq_of_mk_eq {X : Type} [TopologicalSpace X] {α β : singularCocyclesB ℝ X ℝ 0}
    (h : (Submodule.Quotient.mk α : singularCohomologyB ℝ X ℝ 0) = Submodule.Quotient.mk β) :
    α = β :=
  sub_eq_zero.1 (Subtype.ext ((Submodule.Quotient.eq _).1 h))

/-- The value of a cocycle whose class is zero on a cycle. -/
theorem sum_eq_zero_of_mk_eq_zero {X : Type} [TopologicalSpace X] {n : ℕ}
    {α : singularCocyclesB ℝ X ℝ (n + 1)}
    (hα : (Submodule.Quotient.mk α : singularCohomologyB ℝ X ℝ (n + 1)) = 0)
    {y : singularChain X (n + 1)} (hy : singularChainBoundary X (n + 1) y = 0) :
    (y.sum fun σ m => m * α.1 σ) = 0 := by
  obtain ⟨β, hβ⟩ := (Submodule.Quotient.mk_eq_zero _).1 hα
  have h := linearCombination_singularCoboundary_eq (R := ℝ) n β y
  rw [hy, map_zero, hβ, Finsupp.linearCombination_apply] at h
  simpa only [zsmul_eq_mul, Submodule.subtype_apply] using h

/-- The ratio of a linear form on the Lie algebra of the circle to the first Chern form. -/
def chernRatio : LieGroup.invariantForms (𝓡 1) Circle 1 →ₗ[ℝ] ℝ where
  toFun P := 2 * π * P.1 fun _ => expVector
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_left_comm _ _ _

/-- Every linear form on the Lie algebra of the circle is a multiple of the first Chern form. -/
theorem chernRatio_smul (P : LieGroup.invariantForms (𝓡 1) Circle 1) :
    chernRatio P • chernForm = P := by
  refine Subtype.ext (MultilinearMap.ext fun x => ?_)
  have hx : x = fun _ => levelCoord (x 0) • expVector :=
    funext fun i => by rw [Subsingleton.elim i 0]; exact eq_levelCoord_smul _
  have h : P.1 x = levelCoord (x 0) * P.1 fun _ => expVector := by
    conv_lhs => rw [hx]
    rw [MultilinearMap.map_smul_univ, Fin.prod_univ_one, smul_eq_mul]
  rw [h]
  show 2 * π * P.1 (fun _ => expVector) * (1 / (2 * π) * levelCoord (x 0)) = _
  field_simp

/-- **The transgression for the circle.** In degree zero it is minus the degree, times the ratio of
the linear form to the first Chern form, and in higher degree it is zero. -/
def circleChernWeil : Representation.LoopGroupChernWeil (𝓡 1) Circle where
  transgression
    | 0 => -chernRatio.smulRight degreeClass
    | _ + 1 => 0
  transgression_mul
    | 0, P => by
      show singularCohomologyB.map ℝ ℝ 0 (basedLoops.mulMap Circle)
        (-(chernRatio P • degreeClass)) = singularCohomologyB.map ℝ ℝ 0 .fst
          (-(chernRatio P • degreeClass)) + singularCohomologyB.map ℝ ℝ 0 .snd
          (-(chernRatio P • degreeClass))
      rw [map_neg, map_neg, map_neg, map_smul, map_smul, map_smul, map_mulMap_degreeClass, smul_add,
        neg_add]
    | _ + 1, P => by
      show singularCohomologyB.map ℝ ℝ _ _ 0 = singularCohomologyB.map ℝ ℝ _ _ 0 +
        singularCohomologyB.map ℝ ℝ _ _ 0
      rw [map_zero, map_zero, map_zero, add_zero]
  chainIntegral_eq d P M _ _ _ _ _ o f EQ HQ _ _ _ IQ Q _ _ hQ Θ χ z y α hg hΘ hχ hz hy hα := by
    cases d with
    | zero =>
      have : Subsingleton (EuclideanSpace ℝ (Fin (2 * 0))) :=
        Module.finrank_zero_iff.1 (finrank_euclideanSpace_fin (𝕜 := ℝ))
      obtain ⟨Ω, -, hΩ⟩ := FurtherTheory.ChernWeil.exists_baseForm hΘ chernForm
      have h1 : χ = chernRatio P • Ω := ChernSimons.Universal.eq_of_pullback_proj_eq hQ (by
        rw [pullback_smul, hΩ, ← LieGroup.chernWeilForm_smul, chernRatio_smul]
        exact hχ)
      have h2 : α = -(chernRatio P • singularCocycleMap ℝ ℝ 0 f degreeCocycle) := eq_of_mk_eq hα
      rw [h1, chainIntegral_const_smul]
      refine (congrArg _ (chainIntegral_eq_sum_degree hg hΘ hΩ hz hy)).trans ?_
      rw [h2, mul_neg, Finsupp.mul_sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      show -(chernRatio P * (y σ * (Circle.degree (f (pointOf σ)).1 : ℝ))) =
        y σ * -(chernRatio P * (Circle.degree (f (pointOf σ)).1 : ℝ))
      ring
    | succ d =>
      refine (chainIntegral_eq_zero_of_isGluedAlong hg hΘ (Nat.succ_pos d) P hχ
        (chainBoundary_eq_zero hz.boundary_eq_zero)).trans ?_
      exact (sum_eq_zero_of_mk_eq_zero (n := 2 * d + 1) (hα.trans (map_zero _))
        hy.boundary_eq_zero).symm

end ComplementaryLemmas.Clutching
