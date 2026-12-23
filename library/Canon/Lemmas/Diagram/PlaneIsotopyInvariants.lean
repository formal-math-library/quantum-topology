/-
Plane isotopy of diagrams: an equivalence relation preserving crossing number and writhe.
-/
import Canon.Diagram.PlaneIsotopy
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneCurves
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Diagram.PlaneNested
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Knot.SmoothAmbientIsotopic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Invariants of plane isotopy

Plane isotopy of diagrams is an equivalence relation, and plane isotopic diagrams have the same
number of crossings and the same writhe.  This is proved first for the isotopies which carry the
`i`-th curve onto the `i`-th curve (`Diagram.PlaneDiagram.NumberedIsotopic`), and then for plane
isotopy (`Diagram.PlaneDiagram.PlaneIsotopic`), which disregards the numbering of the curves, and
for plane isotopy of undirected diagrams (`Diagram.PlaneDiagram.UnorientedPlaneIsotopic`), which
disregards their directions as well.  In the sections on the first relation *plane isotopic*
means: by such an isotopy, curve by curve.

The diffeomorphisms of an ambient isotopy of the plane preserve the orientation, because their
Jacobian determinant depends continuously on the time, never vanishes and is `1` at time `0`
(`Diagram.planeDet_fderiv_isotopy_pos`); together with the fact that changes of parameter of the
circles have positive derivative this shows that the sign of a crossing is carried along.

## Main results

* `Diagram.PlaneDiagram.NumberedIsotopic.refl`, `Diagram.PlaneDiagram.NumberedIsotopic.symm`,
  `Diagram.PlaneDiagram.NumberedIsotopic.trans`
* `Diagram.smoothAmbientIsotopic_add_const`, `Diagram.smoothAmbientIsotopic_planeRot`: a map into
  the plane is smoothly ambient isotopic to its translates and to its rotated copies.
* `Diagram.PlaneDiagram.NumberedIsotopic.crossingNumber_eq`
* `Diagram.PlaneDiagram.NumberedIsotopic.writhe_eq`
* `Diagram.PlaneDiagram.NumberedIsotopic.not_roundCurve_neg`: plane isotopy keeps the direction of a
  round circle.
* `Diagram.PlaneDiagram.NumberedIsotopic.reindex`, `Diagram.PlaneDiagram.NumberedIsotopic.reorient`:
  renumbering, or reversing, the curves of both diagrams in the same way.
* `Diagram.PlaneDiagram.PlaneIsotopic.refl`, `Diagram.PlaneDiagram.PlaneIsotopic.symm`,
  `Diagram.PlaneDiagram.PlaneIsotopic.trans`, `Diagram.PlaneDiagram.planeIsotopic_reindex`,
  `Diagram.PlaneDiagram.PlaneIsotopic.crossingNumber_eq`,
  `Diagram.PlaneDiagram.PlaneIsotopic.writhe_eq`: plane isotopy is an equivalence relation, relates
  a diagram to its renumberings and keeps the number of crossings and the writhe;
  `Diagram.PlaneDiagram.planeIsotopic_iff_numberedIsotopic`: for one curve it is the first relation.
* `Diagram.PlaneDiagram.UnorientedPlaneIsotopic.refl`,
  `Diagram.PlaneDiagram.UnorientedPlaneIsotopic.symm`,
  `Diagram.PlaneDiagram.UnorientedPlaneIsotopic.trans`,
  `Diagram.PlaneDiagram.UnorientedPlaneIsotopic.crossingNumber_eq`: the same for undirected
  diagrams.
-/

open scoped Manifold ContDiff Topology

open Set Filter

namespace Diagram

variable {n : ℕ}

/-! ### Changes of parameter of the circle -/

/-- The identity is a change of parameter of the circle. -/
theorem isCircleReparam_id : IsCircleReparam id :=
  ⟨contDiff_id, fun _ => rfl, fun t => by simp⟩

/-- A change of parameter of the circle is strictly increasing. -/
theorem IsCircleReparam.strictMono {φ : ℝ → ℝ} (h : IsCircleReparam φ) : StrictMono φ :=
  strictMono_of_deriv_pos h.2.2

/-- A change of parameter of the circle commutes with the translations by multiples of `2π`. -/
theorem IsCircleReparam.add_int_mul {φ : ℝ → ℝ} (h : IsCircleReparam φ) (t : ℝ) (k : ℤ) :
    φ (t + k * (2 * Real.pi)) = φ t + k * (2 * Real.pi) :=
  Knot.Link.add_int_mul_two_pi_of_add_two_pi h.2.1 t k

/-- The composition of two changes of parameter of the circle is one. -/
theorem IsCircleReparam.comp {φ φ' : ℝ → ℝ} (h : IsCircleReparam φ) (h' : IsCircleReparam φ') :
    IsCircleReparam (φ ∘ φ') := by
  refine ⟨h.1.comp h'.1, fun t => ?_, fun t => ?_⟩
  · simp only [Function.comp_apply]
    rw [h'.2.1, h.2.1]
  · have h1 : DifferentiableAt ℝ φ (φ' t) := h.1.differentiable (by simp) _
    have h2 : DifferentiableAt ℝ φ' t := h'.1.differentiable (by simp) _
    rw [deriv_comp t h1 h2]
    exact mul_pos (h.2.2 _) (h'.2.2 _)

/-- A change of parameter of the circle is onto. -/
theorem IsCircleReparam.surjective {φ : ℝ → ℝ} (h : IsCircleReparam φ) : Function.Surjective φ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine h.1.continuous.surjective ?_ ?_
  · refine h.strictMono.monotone.tendsto_atTop_atTop fun b => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ((b - φ 0) / (2 * Real.pi))
    refine ⟨0 + ((k : ℤ) : ℝ) * (2 * Real.pi), ?_⟩
    rw [h.add_int_mul]
    have := (div_lt_iff₀ hpi).1 hk
    push_cast
    linarith
  · refine h.strictMono.monotone.tendsto_atBot_atBot fun b => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ((φ 0 - b) / (2 * Real.pi))
    refine ⟨0 + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi), ?_⟩
    rw [h.add_int_mul]
    have := (div_lt_iff₀ hpi).1 hk
    push_cast
    linarith

/-- A change of parameter of the circle composed with its inverse is the identity. -/
theorem IsCircleReparam.apply_invFun {φ : ℝ → ℝ} (h : IsCircleReparam φ) (t : ℝ) :
    φ (Function.invFun φ t) = t :=
  MonotoneInterpolation.apply_invFun (h.surjective t)

/-- The inverse of a change of parameter of the circle is a change of parameter of the circle. -/
theorem IsCircleReparam.invFun {φ : ℝ → ℝ} (h : IsCircleReparam φ) :
    IsCircleReparam (Function.invFun φ) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun s =>
    MonotoneInterpolation.contDiffAt_invFun h.1 h.2.2 (h.surjective s), fun t => ?_, fun t =>
    MonotoneInterpolation.deriv_invFun_pos h.1 h.2.2 (h.surjective t)⟩
  apply h.strictMono.injective
  rw [h.apply_invFun, h.2.1, h.apply_invFun]

/-- The conjugate `t ↦ -φ (-t)` of a change of parameter of the circle by the reversal of the
circle is a change of parameter of the circle. -/
theorem IsCircleReparam.neg_comp_neg {φ : ℝ → ℝ} (h : IsCircleReparam φ) :
    IsCircleReparam fun t => -φ (-t) := by
  refine ⟨(h.1.comp contDiff_neg).neg, fun t => ?_, fun t => ?_⟩
  · show -φ (-(t + 2 * Real.pi)) = -φ (-t) + 2 * Real.pi
    have h1 := h.2.1 (-(t + 2 * Real.pi))
    rw [neg_add, neg_add_cancel_right] at h1
    rw [neg_add]
    linarith
  · have h1 : deriv (fun t => -φ (-t)) t = deriv φ (-t) := by
      rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    rw [h1]
    exact h.2.2 (-t)

/-- Changes of parameter of the circles preserve and reflect the relation of being the same point
of the circles. -/
theorem sameParam_reparam_iff {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, IsCircleReparam (φ i)) {i j : Fin n}
    {s t : ℝ} : SameParam i j (φ i s) (φ j t) ↔ SameParam i j s t := by
  constructor
  · rintro ⟨rfl, k, hk⟩
    refine ⟨rfl, k, ?_⟩
    have h1 : φ i s = φ i (t + k * (2 * Real.pi)) := by
      rw [(hφ i).add_int_mul]
      linarith
    have := (hφ i).strictMono.injective h1
    linarith
  · rintro ⟨rfl, k, hk⟩
    refine ⟨rfl, k, ?_⟩
    have h1 : s = t + k * (2 * Real.pi) := by linarith
    rw [h1, (hφ i).add_int_mul]
    ring

/-! ### Determinants and orientation -/

/-- The determinant of two plane vectors, expanded in a pair of vectors. -/
theorem planeDet_combo (a b c d : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    planeDet (a • x + b • y) (c • x + d • y) = (a * d - b * c) * planeDet x y := by
  simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A linear map of the plane multiplies the determinant of two vectors by the determinant of the
images of the two vectors of the standard basis. -/
theorem planeDet_map (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet (A u) (A v) =
      planeDet (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1)) *
      planeDet u v := by
  have hu : ∀ w : EuclideanSpace ℝ (Fin 2),
      w = w 0 • EuclideanSpace.single 0 (1 : ℝ) + w 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    intro w
    ext i
    fin_cases i <;> simp
  have hA : ∀ w : EuclideanSpace ℝ (Fin 2),
      A w = w 0 • A (EuclideanSpace.single 0 1) + w 1 • A (EuclideanSpace.single 1 1) := by
    intro w
    conv_lhs => rw [hu w]
    rw [map_add, map_smul, map_smul]
  rw [hA u, hA v, planeDet_combo]
  simp only [planeDet]
  ring

/-- The determinant of two plane vectors is continuous. -/
theorem continuous_planeDet :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => planeDet p.1 p.2 := by
  unfold planeDet
  fun_prop

/-- Along a smooth isotopy of the plane starting at the identity, every diffeomorphism preserves
the orientation: its differential carries the standard basis to a positively oriented pair. -/
theorem planeDet_fderiv_isotopy_pos
    (ψ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2)
    (hψ0 : ψ 0 = Diffeomorph.refl _ _ _) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < planeDet (fderiv ℝ (ψ t) x (EuclideanSpace.single 0 1))
      (fderiv ℝ (ψ t) x (EuclideanSpace.single 1 1)) := by
  set Ψ : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p => ψ p.1 p.2 with hΨ
  have hΨc : ContDiff ℝ ∞ Ψ := contDiff_of_contMDiff_line_prod_plane hψ
  have hfd : ∀ u : ℝ, fderiv ℝ (ψ u) x =
      (fderiv ℝ Ψ (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) := by
    intro u
    have h1 : DifferentiableAt ℝ Ψ (u, x) := hΨc.differentiable (by simp) _
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => (u, y))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) x := hasFDerivAt_prodMk_right u x
    have h3 := (h1.hasFDerivAt.comp x h2).fderiv
    exact h3
  set J : ℝ → ℝ := fun u => planeDet (fderiv ℝ (ψ u) x (EuclideanSpace.single 0 1))
      (fderiv ℝ (ψ u) x (EuclideanSpace.single 1 1)) with hJ
  have hJc : Continuous J := by
    have hc : Continuous fun u : ℝ => fderiv ℝ Ψ (u, x) :=
      (hΨc.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
    have hc' : ∀ w : ℝ × EuclideanSpace ℝ (Fin 2), Continuous fun u : ℝ => fderiv ℝ Ψ (u, x) w :=
      fun w => (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) w).continuous.comp hc
    have : J = fun u => planeDet (fderiv ℝ Ψ (u, x) (0, EuclideanSpace.single 0 1))
        (fderiv ℝ Ψ (u, x) (0, EuclideanSpace.single 1 1)) := by
      funext u
      simp only [hJ, hfd u]
      rfl
    rw [this]
    exact continuous_planeDet.comp ((hc' _).prodMk (hc' _))
  have hJne : ∀ u, J u ≠ 0 := by
    intro u
    apply planeDet_ne_zero_of_linearIndependent
    have hli : LinearIndependent ℝ ![EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hab
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hab
      simp at h0 h1
      exact ⟨h0, h1⟩
    have := hli.map' (fderiv ℝ (ψ u) x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (LinearMap.ker_eq_bot.2 (injective_fderiv_diffeomorph (ψ u) x))
    have heq : (⇑(fderiv ℝ (ψ u) x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘
        ![EuclideanSpace.single (0 : Fin 2) (1 : ℝ), EuclideanSpace.single (1 : Fin 2) (1 : ℝ)]) =
        ![fderiv ℝ (ψ u) x (EuclideanSpace.single 0 1),
          fderiv ℝ (ψ u) x (EuclideanSpace.single 1 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [heq] at this
    exact this
  have hJ0 : J 0 = 1 := by
    have : (⇑(ψ 0) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = id := by
      rw [hψ0]
      rfl
    simp only [hJ, this, fderiv_id, ContinuousLinearMap.coe_id', id_eq, planeDet]
    simp
  have hclopen : IsClopen {u | 0 < J u} := by
    refine ⟨?_, isOpen_lt continuous_const hJc⟩
    have : {u | 0 < J u} = {u | 0 ≤ J u} := by
      ext u
      exact ⟨fun (h : 0 < J u) => le_of_lt h, fun (h : 0 ≤ J u) => lt_of_le_of_ne h (hJne u).symm⟩
    rw [this]
    exact isClosed_le continuous_const hJc
  have huniv : {u | 0 < J u} = univ :=
    hclopen.eq_univ ⟨0, by simp [hJ0]⟩
  have : t ∈ {u | 0 < J u} := by rw [huniv]; trivial
  exact this

/-! ### Translations and rotations as ambient isotopies

A translation of a normed space and a rotation of the Euclidean plane are the ends of smooth
families of diffeomorphisms starting at the identity: translate by `t • v`, rotate by the angle
`t * θ`. -/

/-- Smoothness of a map from the product of the line and a normed space, for the product manifold
structure, follows from smoothness in the usual sense. -/
theorem contMDiff_line_prod_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → E} (h : ContDiff ℝ ∞ f) : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ f := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contMDiff_iff_contDiff.2 h

/-- The translation of a normed space by the vector `v`, as a diffeomorphism. -/
noncomputable def translation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E where
  toFun x := x + v
  invFun x := x - v
  left_inv x := add_sub_cancel_right x v
  right_inv x := sub_add_cancel x v
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

/-- The translation by `v` adds `v`. -/
theorem translation_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v x : E) :
    translation v x = x + v := rfl

/-- A map into a normed space is smoothly ambient isotopic to each of its translates. -/
theorem smoothAmbientIsotopic_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} (f : X → E) (v : E) :
    Knot.SmoothAmbientIsotopic 𝓘(ℝ, E) f fun x => f x + v := by
  refine ⟨inferInstance, inferInstance, fun t => translation (t • v), ?_, ?_, ?_⟩
  · refine contMDiff_line_prod_of_contDiff ?_
    exact contDiff_snd.add (contDiff_fst.smul contDiff_const)
  · ext x
    rw [translation_apply, zero_smul, add_zero]
    rfl
  · funext x
    show f x + (1 : ℝ) • v = f x + v
    rw [one_smul]

/-- The rotation of the plane about the origin by the angle `θ`, counterclockwise. -/
noncomputable def planeRot (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]

/-- The rotation by the angle zero is the identity. -/
theorem planeRot_zero (x : EuclideanSpace ℝ (Fin 2)) : planeRot 0 x = x := by
  ext i
  fin_cases i <;> simp [planeRot]

/-- The rotation by the angle `π` is the reflection in the origin. -/
theorem planeRot_pi (x : EuclideanSpace ℝ (Fin 2)) : planeRot Real.pi x = -x := by
  ext i
  fin_cases i <;> simp [planeRot]

/-- Rotating back undoes a rotation. -/
theorem planeRot_neg_planeRot (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeRot (-θ) (planeRot θ x) = x := by
  have h := Real.sin_sq_add_cos_sq θ
  ext i
  fin_cases i
  · simp only [planeRot, Real.cos_neg, Real.sin_neg]
    show Real.cos θ * (Real.cos θ * x 0 - Real.sin θ * x 1) -
      -Real.sin θ * (Real.sin θ * x 0 + Real.cos θ * x 1) = x 0
    linear_combination x 0 * h
  · simp only [planeRot, Real.cos_neg, Real.sin_neg]
    show -Real.sin θ * (Real.cos θ * x 0 - Real.sin θ * x 1) +
      Real.cos θ * (Real.sin θ * x 0 + Real.cos θ * x 1) = x 1
    linear_combination x 1 * h

/-- The rotations of the plane depend smoothly on the angle and the point. -/
theorem contDiff_planeRot :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => planeRot p.1 p.2 := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 0 :=
    (contDiff_euclidean.1 contDiff_snd) 0
  have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 1 :=
    (contDiff_euclidean.1 contDiff_snd) 1
  have hc : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => Real.cos p.1 :=
    Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => Real.sin p.1 :=
    Real.contDiff_sin.comp contDiff_fst
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (hc.mul h0).sub (hs.mul h1)
  · exact (hs.mul h0).add (hc.mul h1)

/-- Each rotation of the plane is smooth. -/
theorem contDiff_planeRot_right (θ : ℝ) : ContDiff ℝ ∞ (planeRot θ) := by
  have h : ContDiff ℝ ∞ ((fun p : ℝ × EuclideanSpace ℝ (Fin 2) => planeRot p.1 p.2) ∘
      fun x : EuclideanSpace ℝ (Fin 2) => (θ, x)) :=
    contDiff_planeRot.comp (contDiff_const.prodMk contDiff_id)
  exact h

/-- The rotation of the plane by the angle `θ`, as a diffeomorphism. -/
noncomputable def planeRotDiffeo (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯
      EuclideanSpace ℝ (Fin 2) where
  toFun := planeRot θ
  invFun := planeRot (-θ)
  left_inv := planeRot_neg_planeRot θ
  right_inv x := by
    have h := planeRot_neg_planeRot (-θ) x
    rwa [neg_neg] at h
  contMDiff_toFun := (contDiff_planeRot_right θ).contMDiff
  contMDiff_invFun := (contDiff_planeRot_right (-θ)).contMDiff

/-- The diffeomorphism `planeRotDiffeo θ` is the rotation by `θ`. -/
theorem planeRotDiffeo_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeRotDiffeo θ x = planeRot θ x := rfl

/-- A map into the plane is smoothly ambient isotopic to each of its rotated copies. -/
theorem smoothAmbientIsotopic_planeRot {X : Type*} (f : X → EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f fun x => planeRot θ (f x) := by
  refine ⟨inferInstance, inferInstance, fun t => planeRotDiffeo (t * θ), ?_, ?_, ?_⟩
  · refine contMDiff_line_prod_of_contDiff ?_
    have h : ContDiff ℝ ∞ ((fun p : ℝ × EuclideanSpace ℝ (Fin 2) => planeRot p.1 p.2) ∘
        fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (p.1 * θ, p.2)) :=
      contDiff_planeRot.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
    exact h
  · refine Diffeomorph.ext fun x => ?_
    rw [planeRotDiffeo_apply, zero_mul, planeRot_zero]
    rfl
  · funext x
    have h : planeRotDiffeo (1 * θ) (f x) = planeRot θ (f x) := by
      rw [planeRotDiffeo_apply, one_mul]
    exact h

/-! ### The direction of the round circle

An orientation preserving diffeomorphism of the plane that maps the unit circle onto itself maps
the unit disc onto itself, so it carries the inner normal of the circle to a vector pointing
inwards; having positive Jacobian determinant, it then keeps the direction of the circle. -/

/-- Every point of the unit circle is a point of the round curve. -/
theorem exists_roundCurve_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    ∃ t, roundCurve t = x := by
  have h1 : x 0 ^ 2 + x 1 ^ 2 = 1 := by rw [← plane_norm_sq, hx, one_pow]
  have h2 : ‖(⟨x 0, x 1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, show x 0 * x 0 + x 1 * x 1 = 1 by nlinarith,
      Real.sqrt_one]
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 h2
  refine ⟨θ, ?_⟩
  have hre := congrArg Complex.re hθ
  have him := congrArg Complex.im hθ
  rw [Complex.exp_ofReal_mul_I_re] at hre
  rw [Complex.exp_ofReal_mul_I_im] at him
  ext i
  fin_cases i
  · exact hre
  · exact him

/-- A homeomorphism of the plane that maps the unit circle onto itself maps the closed unit disc
into itself. -/
theorem norm_apply_le_one_of_circle (g : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    (hS : ∀ x, ‖g x‖ = 1 ↔ ‖x‖ = 1) {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 1) :
    ‖g x‖ ≤ 1 := by
  have hB : g '' Metric.ball 0 1 ⊆ Metric.ball 0 1 := by
    have hpre : IsPreconnected (g '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_ball 0 1).isPreconnected.image g g.continuous.continuousOn
    have hE : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖} :=
      isOpen_lt continuous_const continuous_norm
    have hdisj : Disjoint (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) {x | 1 < ‖x‖} := by
      rw [Set.disjoint_left]
      intro x hx hx'
      rw [mem_ball_zero_iff] at hx
      exact lt_asymm hx hx'
    have hsub : g '' Metric.ball 0 1 ⊆ Metric.ball 0 1 ∪ {x | 1 < ‖x‖} := by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_ball_zero_iff] at hx
      rcases lt_trichotomy ‖g x‖ 1 with h1 | h1 | h1
      · left
        rwa [mem_ball_zero_iff]
      · exact absurd ((hS x).1 h1) hx.ne
      · right
        exact h1
    rcases hpre.subset_or_subset Metric.isOpen_ball hE hdisj hsub with h1 | h1
    · exact h1
    · exfalso
      have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        Metric.mem_closedBall_self zero_le_one
      have h0mem' : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        Metric.mem_ball_self zero_lt_one
      have hcomp : IsCompact (g '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        (isCompact_closedBall 0 1).image g.continuous
      obtain ⟨y, hy, hmax⟩ := hcomp.exists_isMaxOn ⟨g 0, 0, h0mem, rfl⟩
        continuous_norm.continuousOn
      obtain ⟨x, hx, rfl⟩ := hy
      have h0 : 1 < ‖g 0‖ := h1 ⟨0, h0mem', rfl⟩
      have hgx : 1 < ‖g x‖ := lt_of_lt_of_le h0 (hmax ⟨0, h0mem, rfl⟩)
      have hx1 : ‖x‖ < 1 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        refine lt_of_le_of_ne hx fun hx' => ?_
        rw [(hS x).2 hx'] at hgx
        exact lt_irrefl _ hgx
      have hopen : IsOpen (g '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        g.isOpenMap _ Metric.isOpen_ball
      have hmem : g x ∈ g '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        ⟨x, by rwa [mem_ball_zero_iff], rfl⟩
      have hcont : ContinuousAt (fun δ : ℝ => (1 + δ) • g x) 0 :=
        ((continuous_const.add continuous_id).smul continuous_const).continuousAt
      have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), (1 + δ) • g x ∈ g '' Metric.ball 0 1 := by
        refine hcont.preimage_mem_nhds (hopen.mem_nhds ?_)
        rw [add_zero, one_smul]
        exact hmem
      obtain ⟨δ, hδ, hδpos⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      have hδ' : (1 + δ) • g x ∈ g '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        Set.image_mono Metric.ball_subset_closedBall hδ
      have hle : ‖(1 + δ) • g x‖ ≤ ‖g x‖ := hmax hδ'
      have hδ0 : (0 : ℝ) < δ := hδpos
      rw [norm_smul, Real.norm_of_nonneg (by linarith)] at hle
      nlinarith
  have hx' : x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [closure_ball 0 one_ne_zero, Metric.mem_closedBall, dist_zero_right]
    exact hx
  have h1 : g x ∈ closure (g '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    image_closure_subset_closure_image g.continuous ⟨x, hx', rfl⟩
  have h2 := closure_mono hB h1
  rw [closure_ball 0 one_ne_zero, Metric.mem_closedBall, dist_zero_right] at h2
  exact h2

/-- **An orientation preserving diffeomorphism of the plane cannot reverse the round circle.**
If a differentiable homeomorphism `g` of the plane has positive Jacobian determinant, then it does
not carry the counterclockwise unit circle, after any change of parameter of the circle, to the
clockwise unit circle. -/
theorem not_apply_roundCurve_eq_roundCurve_neg
    (g : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) (hg : Differentiable ℝ g)
    (hpos : ∀ x, 0 < planeDet (fderiv ℝ g x (EuclideanSpace.single 0 1))
      (fderiv ℝ g x (EuclideanSpace.single 1 1)))
    {φ : ℝ → ℝ} (hφ : IsCircleReparam φ) :
    ¬ ∀ t, g (roundCurve (φ t)) = roundCurve (-t) := by
  intro h
  have hS : ∀ x, ‖g x‖ = 1 ↔ ‖x‖ = 1 := by
    intro x
    constructor
    · intro hx
      obtain ⟨u, hu⟩ := exists_roundCurve_eq hx
      have h1 : g x = g (roundCurve (φ (-u))) := by rw [h, neg_neg, hu]
      rw [g.injective h1]
      exact norm_roundCurve _
    · intro hx
      obtain ⟨s, hs⟩ := exists_roundCurve_eq hx
      obtain ⟨t, ht⟩ := hφ.surjective s
      rw [← hs, ← ht, h]
      exact norm_roundCurve _
  set s := φ 0 with hs
  set p := roundCurve s with hp
  set A := fderiv ℝ g p with hA
  have hp1 : ‖p‖ = 1 := norm_roundCurve s
  have hgp : g p = roundCurve 0 := by
    have := h 0
    rwa [neg_zero] at this
  -- the radial derivative of `g` at `p` does not point into the image disc
  have hrad : 0 ≤ A p 0 := by
    have hmax : IsMaxOn (fun x => ‖g x‖ ^ 2)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) p := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have h1 := norm_apply_le_one_of_circle g hS hx
      have h2 : ‖g p‖ = 1 := (hS p).2 hp1
      show ‖g x‖ ^ 2 ≤ ‖g p‖ ^ 2
      rw [h2]
      nlinarith [norm_nonneg (g x)]
    have hder := ((hg p).hasFDerivAt.norm_sq).hasFDerivWithinAt
      (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    have hcone : -p ∈ posTangentConeAt (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) p := by
      apply mem_posTangentConeAt_of_segment_subset
      rw [add_neg_cancel]
      refine (convex_closedBall 0 1).segment_subset ?_ (Metric.mem_closedBall_self zero_le_one)
      rw [Metric.mem_closedBall, dist_zero_right, hp1]
    have hle := hmax.localize.hasFDerivWithinAt_nonpos hder hcone
    rw [hgp] at hle
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
      Function.comp_apply, map_neg, nsmul_eq_mul, innerSL_apply_apply] at hle
    have hin : inner ℝ (roundCurve 0) (A p) = A p 0 := by
      simp [roundCurve, PiLp.inner_apply, Fin.sum_univ_two]
    rw [← hA, hin] at hle
    norm_num at hle
    exact hle
  -- the tangential derivative of `g` at `p`
  have hφ' : HasDerivAt φ (deriv φ 0) 0 := (hφ.1.differentiable (by simp) 0).hasDerivAt
  have hround : HasDerivAt (fun t => roundCurve (φ t))
      (deriv φ 0 • (!₂[-Real.sin s, Real.cos s] : EuclideanSpace ℝ (Fin 2))) 0 :=
    (hasDerivAt_roundCurve s).scomp 0 hφ'
  have hleft : HasDerivAt (fun t => g (roundCurve (φ t)))
      (A (deriv φ 0 • (!₂[-Real.sin s, Real.cos s] : EuclideanSpace ℝ (Fin 2)))) 0 :=
    (hg p).hasFDerivAt.comp_hasDerivAt 0 hround
  have hright : HasDerivAt (fun t : ℝ => roundCurve (-t))
      ((-1 : ℝ) • (!₂[-Real.sin (-0), Real.cos (-0)] : EuclideanSpace ℝ (Fin 2))) 0 :=
    (hasDerivAt_roundCurve (-0)).scomp 0 (hasDerivAt_neg 0)
  have hfun : (fun t => g (roundCurve (φ t))) = fun t : ℝ => roundCurve (-t) := funext h
  rw [hfun] at hleft
  have heq := hleft.unique hright
  rw [map_smul] at heq
  set T : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sin s, Real.cos s] with hT
  have h0 : deriv φ 0 * A T 0 = 0 := by
    have := congrFun (congrArg WithLp.ofLp heq) 0
    simpa using this
  have h1 : deriv φ 0 * A T 1 = -1 := by
    have := congrFun (congrArg WithLp.ofLp heq) 1
    simpa using this
  have hdet : planeDet (A T) (A p) = planeDet (A (EuclideanSpace.single 0 1))
      (A (EuclideanSpace.single 1 1)) * planeDet T p := planeDet_map A T p
  have hTp : planeDet T p = -1 := by
    simp only [planeDet, hT, hp, roundCurve]
    have := Real.sin_sq_add_cos_sq s
    simp
    nlinarith
  rw [hTp] at hdet
  have hJ := hpos p
  rw [← hA] at hJ
  have hneg : planeDet (A T) (A p) < 0 := by rw [hdet]; linarith
  have hd := hφ.2.2 0
  have hnonneg : 0 ≤ deriv φ 0 * planeDet (A T) (A p) := by
    have : deriv φ 0 * planeDet (A T) (A p) = A p 0 := by
      simp only [planeDet]
      linear_combination A p 1 * h0 - A p 0 * h1
    rw [this]
    exact hrad
  nlinarith

namespace PlaneDiagram

/-! ### Plane isotopy is an equivalence relation -/

/-- Every plane diagram is plane isotopic to itself. -/
theorem NumberedIsotopic.refl (D : PlaneDiagram n) : D.NumberedIsotopic D :=
  ⟨fun _ => id, fun _ => isCircleReparam_id,
    ⟨inferInstance, inferInstance, fun _ => Diffeomorph.refl _ _ _, contMDiff_snd, rfl, rfl⟩,
    fun _ _ => Iff.rfl⟩

/-- Plane isotopy of diagrams is transitive. -/
theorem NumberedIsotopic.trans {D D' D'' : PlaneDiagram n} (h : D.NumberedIsotopic D')
    (h' : D'.NumberedIsotopic D'') : D.NumberedIsotopic D'' := by
  obtain ⟨φ, hφ, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, hover⟩ := h
  obtain ⟨φ', hφ', ⟨-, -, ψ', hψ', hψ'0, hψ'1⟩, hover'⟩ := h'
  refine ⟨fun i => φ i ∘ φ' i, fun i => (hφ i).comp (hφ' i),
    ⟨inferInstance, inferInstance, fun t => (ψ t).trans (ψ' t), ?_, ?_, ?_⟩, fun i t => ?_⟩
  · exact hψ'.comp (contMDiff_fst.prodMk hψ)
  · show (ψ 0).trans (ψ' 0) = _
    rw [hψ0, hψ'0]
    ext x
    rfl
  · funext x
    have h1 := congrFun hψ1 (x.1, φ' x.1 x.2)
    have h2 := congrFun hψ'1 x
    simp only [Function.comp_apply] at h1 h2 ⊢
    rw [← h2, ← h1]
    rfl
  · rw [hover', hover]
    rfl

/-- Plane isotopy of diagrams is symmetric: run the isotopy of the plane backwards and invert the
changes of parameter. -/
theorem NumberedIsotopic.symm {D D' : PlaneDiagram n} (h : D.NumberedIsotopic D') :
    D'.NumberedIsotopic D := by
  obtain ⟨φ, hφ, hψ, hover⟩ := h
  refine ⟨fun i => Function.invFun (φ i), fun i => (hφ i).invFun, ?_, fun i t => ?_⟩
  · have h1 := hψ.symm.comp_right fun x : Fin n × ℝ => (x.1, Function.invFun (φ x.1) x.2)
    have h2 : ((fun x : Fin n × ℝ => D x.1 (φ x.1 x.2)) ∘
        fun x : Fin n × ℝ => (x.1, Function.invFun (φ x.1) x.2)) = fun x => D x.1 x.2 := by
      funext x
      simp only [Function.comp_apply]
      rw [(hφ x.1).apply_invFun]
    rw [h2] at h1
    exact h1
  · rw [hover, (hφ i).apply_invFun]

/-! ### Crossings and their signs under a change of parameter and a map of the plane -/

/-- If the curves of `D'` are the images, under an injective map `g` of the plane, of the curves of
`D` with changed parameters, then the crossings of `D'` are the images of the crossings of `D`. -/
theorem crossings_eq_image {D D' : PlaneDiagram n} {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, IsCircleReparam (φ i))
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : Function.Injective g)
    (hD' : ∀ i t, D' i t = g (D i (φ i t))) : D'.crossings = g '' D.crossings := by
  ext p'
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    rw [hD'] at h1 h2
    refine ⟨D i (φ i s), ⟨i, j, φ i s, φ j t, rfl, hg (h2.trans h1.symm), ?_⟩, h1⟩
    exact fun h => hne ((sameParam_reparam_iff hφ).1 h)
  · rintro ⟨p, ⟨i, j, s, t, h1, h2, hne⟩, rfl⟩
    obtain ⟨s', rfl⟩ := (hφ i).surjective s
    obtain ⟨t', rfl⟩ := (hφ j).surjective t
    refine ⟨i, j, s', t', ?_, ?_, fun h => hne ((sameParam_reparam_iff hφ).2 h)⟩
    · rw [hD', h1]
    · rw [hD', h2]

/-- If the curves of `D'` are the images, under an orientation preserving smooth injective map `g`
of the plane, of the curves of `D` with changed parameters, and the overcrossings correspond, then
the sign of the image of a point is the sign of the point. -/
theorem localWrithe_image {D D' : PlaneDiagram n} {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, IsCircleReparam (φ i))
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : Function.Injective g)
    (hgd : Differentiable ℝ g)
    (hpos : ∀ x, 0 < planeDet (fderiv ℝ g x (EuclideanSpace.single 0 1))
      (fderiv ℝ g x (EuclideanSpace.single 1 1)))
    (hD' : ∀ i t, D' i t = g (D i (φ i t)))
    (hover : ∀ i t, D'.IsOver i t ↔ D.IsOver i (φ i t)) (p : EuclideanSpace ℝ (Fin 2)) :
    D'.localWrithe (g p) = D.localWrithe p := by
  have hcr := crossings_eq_image hφ hg hD'
  by_cases hp : p ∈ D.crossings
  · obtain ⟨i, j, s, t, rfl, h2, hne, ho, hu⟩ := D.exists_over_of_mem_crossings hp
    obtain ⟨s', rfl⟩ := (hφ i).surjective s
    obtain ⟨t', rfl⟩ := (hφ j).surjective t
    have h : D i (φ i s') = D j (φ j t') := h2.symm
    have hne' : ¬ SameParam i j s' t' := fun h' => hne ((sameParam_reparam_iff hφ).2 h')
    have e1 : D' i s' = g (D i (φ i s')) := hD' i s'
    have e2 : D' j t' = g (D j (φ j t')) := hD' j t'
    have h3 := D'.localWrithe_of_over (e1.trans ((congrArg g h).trans e2.symm)) hne'
      ((hover i s').2 ho)
    rw [e1] at h3
    rw [h3, D.localWrithe_of_over h hne ho]
    have hderiv : ∀ (k : Fin n) (u : ℝ), deriv (D' k) u =
        fderiv ℝ g (D k (φ k u)) (deriv (φ k) u • deriv (D k) (φ k u)) := by
      intro k u
      have hfun : D' k = g ∘ fun v => D k (φ k v) := funext fun v => hD' k v
      have h1 : HasDerivAt (fun v => D k (φ k v)) (deriv (φ k) u • deriv (D k) (φ k u)) u := by
        have hD1 : HasDerivAt (D k) (deriv (D k) (φ k u)) (φ k u) :=
          ((D.contDiff k).differentiable (by simp) _).hasDerivAt
        have hφ1 : HasDerivAt (φ k) (deriv (φ k) u) u :=
          ((hφ k).1.differentiable (by simp) _).hasDerivAt
        exact hD1.scomp u hφ1
      rw [hfun]
      exact ((hgd _).hasFDerivAt.comp_hasDerivAt u h1).deriv
    rw [hderiv i s', hderiv j t', h2, planeDet_map]
    have hdet : planeDet (deriv (φ i) s' • deriv (D i) (φ i s'))
        (deriv (φ j) t' • deriv (D j) (φ j t')) =
        deriv (φ i) s' * deriv (φ j) t' *
          planeDet (deriv (D i) (φ i s')) (deriv (D j) (φ j t')) := by
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hdet]
    have hc : 0 < planeDet (fderiv ℝ g (D i (φ i s')) (EuclideanSpace.single 0 1))
        (fderiv ℝ g (D i (φ i s')) (EuclideanSpace.single 1 1)) *
        (deriv (φ i) s' * deriv (φ j) t') :=
      mul_pos (hpos _) (mul_pos ((hφ i).2.2 _) ((hφ j).2.2 _))
    have hiff : 0 < planeDet (fderiv ℝ g (D i (φ i s')) (EuclideanSpace.single 0 1))
        (fderiv ℝ g (D i (φ i s')) (EuclideanSpace.single 1 1)) *
        (deriv (φ i) s' * deriv (φ j) t' * planeDet (deriv (D i) (φ i s')) (deriv (D j) (φ j t'))) ↔
        0 < planeDet (deriv (D i) (φ i s')) (deriv (D j) (φ j t')) := by
      rw [← mul_assoc]
      exact mul_pos_iff_of_pos_left hc
    simp only [hiff]
  · have hp' : g p ∉ D'.crossings := by
      rw [hcr]
      rintro ⟨q, hq, hqp⟩
      exact hp (hg hqp ▸ hq)
    rw [D.localWrithe_eq_zero hp, D'.localWrithe_eq_zero hp']

/-! ### Invariance under plane isotopy -/

/-- Plane isotopic diagrams have the same number of crossings. -/
theorem NumberedIsotopic.crossingNumber_eq {D D' : PlaneDiagram n} (h : D.NumberedIsotopic D') :
    D'.crossingNumber = D.crossingNumber := by
  obtain ⟨φ, hφ, ⟨-, -, ψ, -, -, hψ1⟩, -⟩ := h
  have hD' : ∀ i t, D' i t = ψ 1 (D i (φ i t)) := fun i t => (congrFun hψ1 (i, t)).symm
  unfold crossingNumber
  rw [crossings_eq_image hφ (ψ 1).injective hD']
  exact Set.ncard_image_of_injective _ (ψ 1).injective

/-- Plane isotopic diagrams have the same writhe. -/
theorem NumberedIsotopic.writhe_eq {D D' : PlaneDiagram n} (h : D.NumberedIsotopic D') :
    D'.writhe = D.writhe := by
  obtain ⟨φ, hφ, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, hover⟩ := h
  have hD' : ∀ i t, D' i t = ψ 1 (D i (φ i t)) := fun i t => (congrFun hψ1 (i, t)).symm
  unfold writhe
  rw [crossings_eq_image hφ (ψ 1).injective hD',
    finsum_mem_image ((ψ 1).injective.injOn)]
  refine finsum_mem_congr rfl fun p _ => ?_
  exact localWrithe_image hφ (ψ 1).injective ((ψ 1).contDiff.differentiable (by simp))
    (planeDet_fderiv_isotopy_pos ψ hψ hψ0 1) hD' hover p

/-- **Plane isotopy keeps the direction of a round circle.**  A diagram with a component that is
the unit circle run counterclockwise is not plane isotopic to a diagram whose component with the
same number is the unit circle run clockwise. -/
theorem NumberedIsotopic.not_roundCurve_neg {D D' : PlaneDiagram n} (h : D.NumberedIsotopic D')
    (i : Fin n) (hD : ∀ t, D i t = roundCurve t) : ¬ ∀ t, D' i t = roundCurve (-t) := by
  intro hD'
  obtain ⟨φ, hφ, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, -⟩ := h
  refine not_apply_roundCurve_eq_roundCurve_neg (ψ 1).toHomeomorph
    ((ψ 1).contDiff.differentiable (by simp)) (planeDet_fderiv_isotopy_pos ψ hψ hψ0 1) (hφ i)
    fun t => ?_
  have h1 := congrFun hψ1 (i, t)
  simp only [Function.comp_apply] at h1
  rw [hD, hD'] at h1
  exact h1

/-! ### Renumbering and reversal of components -/

/-- An isotopy of the plane that carries each component onto the component with the same number
does so after the same relabelling of both diagrams. -/
theorem NumberedIsotopic.reindex {D D' : PlaneDiagram n} (h : D.NumberedIsotopic D')
    (σ : Equiv.Perm (Fin n)) : (D.reindex σ).NumberedIsotopic (D'.reindex σ) := by
  obtain ⟨φ, hφ, hψ, hover⟩ := h
  exact ⟨fun i => φ (σ i), fun i => hφ (σ i),
    hψ.comp_right fun x : Fin n × ℝ => (σ x.1, x.2), fun i t => hover (σ i) t⟩

/-- An isotopy of the plane that carries each component onto the component with the same number
does so after the reversal of the same components of both diagrams. -/
theorem NumberedIsotopic.reorient {D D' : PlaneDiagram n} (h : D.NumberedIsotopic D')
    (ε : Fin n → Bool) : (D.reorient ε).NumberedIsotopic (D'.reorient ε) := by
  obtain ⟨φ, hφ, hψ, hover⟩ := h
  have hflip : ∀ (i : Fin n) (t : ℝ),
      flipParam (ε i) (flipParam (ε i) (φ i (flipParam (ε i) t))) = φ i (flipParam (ε i) t) :=
    fun i t => flipParam_flipParam _ _
  refine ⟨fun i t => flipParam (ε i) (φ i (flipParam (ε i) t)), fun i => ?_, ?_, fun i t => ?_⟩
  · show IsCircleReparam fun t => flipParam (ε i) (φ i (flipParam (ε i) t))
    cases ε i
    · exact hφ i
    · exact (hφ i).neg_comp_neg
  · have h1 := hψ.comp_right fun x : Fin n × ℝ => (x.1, flipParam (ε x.1) x.2)
    have h2 : (fun x : Fin n × ℝ => D.reorient ε x.1
        (flipParam (ε x.1) (φ x.1 (flipParam (ε x.1) x.2)))) =
        (fun x : Fin n × ℝ => D x.1 (φ x.1 x.2)) ∘
          fun x : Fin n × ℝ => (x.1, flipParam (ε x.1) x.2) := by
      funext x
      show D x.1 (flipParam (ε x.1) (flipParam (ε x.1) (φ x.1 (flipParam (ε x.1) x.2)))) = _
      rw [hflip]
      rfl
    rw [h2]
    exact h1
  · show D'.IsOver i (flipParam (ε i) t) ↔
      D.IsOver i (flipParam (ε i) (flipParam (ε i) (φ i (flipParam (ε i) t))))
    rw [hflip]
    exact hover i _

/-! ### Plane isotopy -/

/-- An isotopy of the plane that carries each component onto the component with the same number is
a plane isotopy. -/
theorem NumberedIsotopic.planeIsotopic {D D' : PlaneDiagram n} (h : D.NumberedIsotopic D') :
    D.PlaneIsotopic D' :=
  ⟨1, by rwa [reindex_one]⟩

/-- A plane isotopy of diagrams with one component carries the component onto the component. -/
theorem PlaneIsotopic.numberedIsotopic {D D' : PlaneDiagram 1} (h : D.PlaneIsotopic D') :
    D.NumberedIsotopic D' := by
  obtain ⟨σ, h⟩ := h
  rwa [Subsingleton.elim σ 1, reindex_one] at h

/-- For diagrams with one component, plane isotopy is isotopy of the component. -/
theorem planeIsotopic_iff_numberedIsotopic {D D' : PlaneDiagram 1} :
    D.PlaneIsotopic D' ↔ D.NumberedIsotopic D' :=
  ⟨PlaneIsotopic.numberedIsotopic, NumberedIsotopic.planeIsotopic⟩

/-- Every plane diagram is plane isotopic to itself. -/
theorem PlaneIsotopic.refl (D : PlaneDiagram n) : D.PlaneIsotopic D :=
  (NumberedIsotopic.refl D).planeIsotopic

/-- A diagram is plane isotopic to the same diagram with its components relabelled: the numbering
of the components is not part of the diagram. -/
theorem planeIsotopic_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    D.PlaneIsotopic (D.reindex σ) :=
  ⟨σ, NumberedIsotopic.refl _⟩

/-- Plane isotopy of diagrams is transitive. -/
theorem PlaneIsotopic.trans {D D' D'' : PlaneDiagram n} (h : D.PlaneIsotopic D')
    (h' : D'.PlaneIsotopic D'') : D.PlaneIsotopic D'' := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨τ, h'⟩ := h'
  refine ⟨σ * τ, ?_⟩
  rw [← reindex_reindex]
  exact (h.reindex τ).trans h'

/-- Plane isotopy of diagrams is symmetric. -/
theorem PlaneIsotopic.symm {D D' : PlaneDiagram n} (h : D.PlaneIsotopic D') :
    D'.PlaneIsotopic D := by
  obtain ⟨σ, h⟩ := h
  refine ⟨σ⁻¹, ?_⟩
  have h1 := h.symm.reindex σ⁻¹
  rwa [reindex_reindex, mul_inv_cancel, reindex_one] at h1

/-- Plane isotopic diagrams have the same number of crossings. -/
theorem PlaneIsotopic.crossingNumber_eq {D D' : PlaneDiagram n} (h : D.PlaneIsotopic D') :
    D'.crossingNumber = D.crossingNumber := by
  obtain ⟨σ, h⟩ := h
  rw [h.crossingNumber_eq, crossingNumber_reindex]

/-- Plane isotopic diagrams have the same writhe. -/
theorem PlaneIsotopic.writhe_eq {D D' : PlaneDiagram n} (h : D.PlaneIsotopic D') :
    D'.writhe = D.writhe := by
  obtain ⟨σ, h⟩ := h
  rw [h.writhe_eq, writhe_reindex]

/-! ### Plane isotopy of diagrams without directions -/

/-- Plane isotopic diagrams are plane isotopic as diagrams without directions. -/
theorem PlaneIsotopic.unorientedPlaneIsotopic {D D' : PlaneDiagram n} (h : D.PlaneIsotopic D') :
    D.UnorientedPlaneIsotopic D' :=
  ⟨fun _ => false, by rwa [reorient_false]⟩

/-- Every plane diagram is plane isotopic to itself as a diagram without directions. -/
theorem UnorientedPlaneIsotopic.refl (D : PlaneDiagram n) : D.UnorientedPlaneIsotopic D :=
  (PlaneIsotopic.refl D).unorientedPlaneIsotopic

/-- A plane isotopy stays one after the reversal of corresponding components of both diagrams: if
the components of `D`, in the order `σ`, are carried onto those of `D'`, reverse the components of
`D'` marked by `ε` and the components of `D` that are carried onto them. -/
theorem PlaneIsotopic.exists_reorient {D D' : PlaneDiagram n} (h : D.PlaneIsotopic D')
    (ε : Fin n → Bool) : ∃ ε' : Fin n → Bool, (D.reorient ε').PlaneIsotopic (D'.reorient ε) := by
  obtain ⟨σ, h⟩ := h
  refine ⟨fun i => ε (σ.symm i), σ, ?_⟩
  have e : (D.reorient fun i => ε (σ.symm i)).reindex σ = (D.reindex σ).reorient ε := by
    refine ext (fun i t => ?_) fun i t => ?_
    · show D (σ i) (flipParam (ε (σ.symm (σ i))) t) = D (σ i) (flipParam (ε i) t)
      rw [Equiv.symm_apply_apply]
    · show D.IsOver (σ i) (flipParam (ε (σ.symm (σ i))) t) ↔ D.IsOver (σ i) (flipParam (ε i) t)
      rw [Equiv.symm_apply_apply]
  rw [e]
  exact h.reorient ε

/-- Plane isotopy of diagrams without directions is symmetric. -/
theorem UnorientedPlaneIsotopic.symm {D D' : PlaneDiagram n} (h : D.UnorientedPlaneIsotopic D') :
    D'.UnorientedPlaneIsotopic D := by
  obtain ⟨ε, h⟩ := h
  obtain ⟨ε', h'⟩ := h.symm.exists_reorient ε
  rw [reorient_reorient] at h'
  exact ⟨ε', h'⟩

/-- Plane isotopy of diagrams without directions is transitive. -/
theorem UnorientedPlaneIsotopic.trans {D D' D'' : PlaneDiagram n}
    (h : D.UnorientedPlaneIsotopic D') (h' : D'.UnorientedPlaneIsotopic D'') :
    D.UnorientedPlaneIsotopic D'' := by
  obtain ⟨ε, h⟩ := h
  obtain ⟨ε', h'⟩ := h'
  obtain ⟨ε'', h''⟩ := h.exists_reorient ε'
  rw [reorient_reorient_xor] at h''
  exact ⟨_, h''.trans h'⟩

/-- Diagrams that are plane isotopic as diagrams without directions have the same number of
crossings. -/
theorem UnorientedPlaneIsotopic.crossingNumber_eq {D D' : PlaneDiagram n}
    (h : D.UnorientedPlaneIsotopic D') : D'.crossingNumber = D.crossingNumber := by
  obtain ⟨ε, h⟩ := h
  rw [h.crossingNumber_eq, crossingNumber_reorient]

end PlaneDiagram

end Diagram
