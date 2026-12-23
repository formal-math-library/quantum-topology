/-
Straightening a crossing of a plane diagram by an isotopy of the plane.
-/
import Canon.Lemmas.Diagram.CrossingExtension
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.PlanarDomain.Diffeo.Basic

/-!
# Straightening a crossing of a plane diagram

At a crossing of a plane diagram the two branches are smooth curves with linearly independent
tangents.  This file shows that an isotopy of the plane makes them straight near the crossing:
after a diffeomorphism of the plane which is the end of a smooth family starting at the identity,
the two branches run, at constant speed, along the two coordinate axes through the crossing, and
no other part of the diagram enters a small square about the crossing.

The diffeomorphism is a composite.  A rotation followed by a shear carries the two tangents to
positive multiples of `(1, 0)` and `± (0, 1)`; both are joined to the identity through rotations
and shears.  In the new coordinates the map `(x, y) ↦ γ₁ x + γ₂ y`, with `γ₁`, `γ₂` the two
branches run at unit speed, fixes the origin and has the identity as derivative there, so it
differs from the identity by a map with vanishing first jet.  Cut off near the origin, the
difference has Lipschitz constant `1 / 2`; the identity plus the cut-off difference is then a
diffeomorphism of the plane, joined to the identity by the straight isotopy, and its inverse
straightens the two branches.

## Main results

* `SmoothPerturbation.exists_diffeomorph_family_eq_near`: a smooth map fixing a point, with the
  identity as derivative there, is inverted near the point by the end of a smooth family of
  diffeomorphisms starting at the identity.
* `Diagram.exists_diffeomorph_family_straighten`: two smooth curves of the plane through a point
  with independent velocities are carried to the coordinate axes, near the point, by the end of a
  smooth family of diffeomorphisms.
* `Diagram.PlaneDiagram.mapDiffeo`: the image of a plane diagram under a diffeomorphism of the
  plane.
* `Diagram.PlaneDiagram.exists_straighten_crossing`: straightening a crossing of a plane diagram.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Function Metric

noncomputable section

namespace SmoothPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Cutting off a map with vanishing first jet.** A smooth map `h` of a finite-dimensional
normed space that vanishes at `a` together with its derivative agrees on a closed ball about `a`
with a smooth map of Lipschitz constant `1 / 2`. -/
theorem exists_lipschitzWith_eq_near {h : E → E} (hh : ContDiff ℝ ∞ h) {a : E} (ha : h a = 0)
    (hd : fderiv ℝ h a = 0) :
    ∃ δ, 0 < δ ∧ ∃ g : E → E, ContDiff ℝ ∞ g ∧ LipschitzWith (1 / 2) g ∧
      ∀ z, dist z a ≤ δ → g z = h z := by
  obtain ⟨χ, K, hχ, hK, h1, h0, hb⟩ :=
    PlaneDiffeo.exists_lipschitz_cutoff (E := E) one_pos one_lt_two
  have hcpos : 0 < (2 + 4 * K)⁻¹ := by positivity
  have hcont : ContinuousAt (fderiv ℝ h) a := (hh.continuous_fderiv (by simp)).continuousAt
  have hsmall : ∀ᶠ z in 𝓝 a, ‖fderiv ℝ h z‖₊ ≤ (2 + 4 * K)⁻¹ := by
    have h' : ∀ᶠ z in 𝓝 a, ‖fderiv ℝ h z‖₊ < (2 + 4 * K)⁻¹ := by
      refine hcont.nnnorm.eventually_lt continuousAt_const ?_
      rw [hd, nnnorm_zero]
      exact hcpos
    exact h'.mono fun z hz => hz.le
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  have hδ : 0 < r / 3 := by positivity
  have hsub : closedBall a (2 * (r / 3)) ⊆ ball a r := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith
  have hLip : LipschitzOnWith (2 + 4 * K)⁻¹ h (closedBall a (2 * (r / 3))) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z _ => hh.differentiable (by simp) z)
      (fun z hz => hball z (hsub hz)) (convex_closedBall a _)
  have hL := PlaneDiffeo.lipschitzWith_cutoff_smul_of_lipschitzOnWith (D := h) hδ hK h0 hb ha hLip
  have hc1 : (2 + 4 * K)⁻¹ * (1 + 2 * K) = 1 / 2 := by
    rw [show (2 + 4 * K : ℝ≥0) = 2 * (1 + 2 * K) by ring, mul_inv, mul_assoc,
      inv_mul_cancel₀ (by positivity), mul_one, one_div]
  rw [hc1] at hL
  refine ⟨r / 3, hδ, fun z => χ ((r / 3)⁻¹ • (z - a)) • h z, ?_, hL, fun z hz => ?_⟩
  · exact (hχ.comp ((contDiff_id.sub contDiff_const).const_smul _)).smul hh
  · have e : χ ((r / 3)⁻¹ • (z - a)) = 1 := by
      refine h1 _ ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le, ← dist_eq_norm, inv_mul_le_iff₀ hδ]
      linarith
    simp only [e, one_smul]

/-- **The straight isotopy, run backwards.** For a smooth map `g` of Lipschitz constant `1 / 2`
there is a smooth family of diffeomorphisms, starting at the identity, whose last member is the
inverse of `x ↦ x + g x`. -/
theorem exists_diffeomorph_family_symm {g : E → E} (hg : ContDiff ℝ ∞ g)
    (hL : LipschitzWith (1 / 2) g) :
    ∃ ψ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ContDiff ℝ ∞ (fun p : ℝ × E => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧ ∀ x, ψ 1 (x + g x) = x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hτL : ∀ s : ℝ, LipschitzWith (1 / 2) fun x => Real.smoothTransition s • g x := by
    intro s
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_smul₀, Real.norm_of_nonneg (Real.smoothTransition.nonneg s)]
    calc Real.smoothTransition s * dist (g x) (g y) ≤ 1 * dist (g x) (g y) :=
          mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one s) dist_nonneg
      _ = dist (g x) (g y) := one_mul _
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x y := hL.dist_le_mul x y
  have hhalf : (1 / 2 : ℝ≥0) < 1 := NNReal.half_lt_self one_ne_zero
  let P : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := fun s =>
    diffeomorph (fun x => Real.smoothTransition s • g x) (hτL s) hhalf (contDiff_const.smul hg)
  have hP : ∀ s x, P s x = x + Real.smoothTransition s • g x := fun s x => rfl
  refine ⟨fun u => (P 1).symm.trans (P (1 - u)), ?_, ?_, fun x => ?_⟩
  · have h1 : ContDiff ℝ ∞ (P 1).symm := (P 1).symm.contDiff
    have h2 : ContDiff ℝ ∞ fun p : ℝ × E => (P 1).symm p.2 +
        Real.smoothTransition (1 - p.1) • g ((P 1).symm p.2) :=
      (h1.comp contDiff_snd).add
        ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_fst)).smul
          (hg.comp (h1.comp contDiff_snd)))
    exact h2
  · refine Diffeomorph.ext fun x => ?_
    show P (1 - 0) ((P 1).symm x) = x
    rw [sub_zero]
    exact (P 1).apply_symm_apply x
  · show P (1 - 1) ((P 1).symm (x + g x)) = x
    have h1 : x + g x = P 1 x := by
      rw [hP, Real.smoothTransition.one, one_smul]
    rw [h1, (P 1).symm_apply_apply, sub_self, hP, Real.smoothTransition.zero, zero_smul, add_zero]

/-- **Undoing a local diffeomorphism tangent to the identity.** Let `H` be a smooth map of a
finite-dimensional normed space with `H a = a` whose derivative at `a` is the identity.  Then
there is a smooth family of diffeomorphisms `ψ u`, starting at the identity, such that `ψ 1`
inverts `H` on a closed ball about `a`. -/
theorem exists_diffeomorph_family_eq_near {H : E → E} (hH : ContDiff ℝ ∞ H) {a : E}
    (ha : H a = a) (hd : fderiv ℝ H a = ContinuousLinearMap.id ℝ E) :
    ∃ δ, 0 < δ ∧ ∃ ψ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      ContDiff ℝ ∞ (fun p : ℝ × E => ψ p.1 p.2) ∧ ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧
      ∀ z, dist z a ≤ δ → ψ 1 (H z) = z := by
  have hh : ContDiff ℝ ∞ fun z => H z - z := hH.sub contDiff_id
  have hha : (fun z => H z - z) a = 0 := by
    simp only [ha, sub_self]
  have hhd : fderiv ℝ (fun z => H z - z) a = 0 := by
    have h : HasFDerivAt (fun z => H z - z) (fderiv ℝ H a - ContinuousLinearMap.id ℝ E) a :=
      (hH.differentiable (by simp) a).hasFDerivAt.sub (hasFDerivAt_id a)
    rw [h.fderiv, hd, sub_self]
  obtain ⟨δ, hδ, g, hg, hL, hnear⟩ := exists_lipschitzWith_eq_near hh hha hhd
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := exists_diffeomorph_family_symm hg hL
  refine ⟨δ, hδ, ψ, hψ, hψ0, fun z hz => ?_⟩
  have h := hψ1 z
  rw [hnear z hz, add_sub_cancel] at h
  exact h

end SmoothPerturbation

namespace Diagram

/-! ### Shears of the plane -/

/-- The shear `(x, y) ↦ (x + c y, y)` of the plane. -/
def planeShear (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0 + c * x 1, x 1]

/-- The shear with coefficient zero is the identity. -/
theorem planeShear_zero (x : EuclideanSpace ℝ (Fin 2)) : planeShear 0 x = x := by
  ext i
  fin_cases i <;> simp [planeShear]

/-- Shearing back undoes a shear. -/
theorem planeShear_neg_planeShear (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeShear (-c) (planeShear c x) = x := by
  ext i
  fin_cases i <;> simp [planeShear]

/-- The shears of the plane depend smoothly on the coefficient and the point. -/
theorem contDiff_planeShear :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => planeShear p.1 p.2 := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 0 :=
    (contDiff_euclidean.1 contDiff_snd) 0
  have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 1 :=
    (contDiff_euclidean.1 contDiff_snd) 1
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact h0.add (contDiff_fst.mul h1)
  · exact h1

/-- Each shear of the plane is smooth. -/
theorem contDiff_planeShear_right (c : ℝ) : ContDiff ℝ ∞ (planeShear c) := by
  have h : ContDiff ℝ ∞ ((fun p : ℝ × EuclideanSpace ℝ (Fin 2) => planeShear p.1 p.2) ∘
      fun x : EuclideanSpace ℝ (Fin 2) => (c, x)) :=
    contDiff_planeShear.comp (contDiff_const.prodMk contDiff_id)
  exact h

/-- The shear of the plane with coefficient `c`, as a diffeomorphism. -/
def planeShearDiffeo (c : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯
      EuclideanSpace ℝ (Fin 2) where
  toFun := planeShear c
  invFun := planeShear (-c)
  left_inv := planeShear_neg_planeShear c
  right_inv x := by
    have h := planeShear_neg_planeShear (-c) x
    rwa [neg_neg] at h
  contMDiff_toFun := (contDiff_planeShear_right c).contMDiff
  contMDiff_invFun := (contDiff_planeShear_right (-c)).contMDiff

/-- The diffeomorphism `planeShearDiffeo c` is the shear with coefficient `c`. -/
theorem planeShearDiffeo_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeShearDiffeo c x = planeShear c x := rfl

/-- The first coordinate of a rotated and sheared vector. -/
theorem planeShear_planeRot_apply_zero (c φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeShear c (planeRot φ x) 0 = Real.cos φ * x 0 - Real.sin φ * x 1 +
      c * (Real.sin φ * x 0 + Real.cos φ * x 1) := rfl

/-- The second coordinate of a rotated and sheared vector. -/
theorem planeShear_planeRot_apply_one (c φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeShear c (planeRot φ x) 1 = Real.sin φ * x 0 + Real.cos φ * x 1 := rfl

/-- A rotation followed by a shear carries the velocity of a curve to the velocity of the image
curve. -/
theorem hasDerivAt_planeShear_planeRot {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (h : HasDerivAt f f' t) (c φ : ℝ) :
    HasDerivAt (fun s => planeShear c (planeRot φ (f s))) (planeShear c (planeRot φ f')) t := by
  have h0 := (Knot.hasDerivAt_euclidean_iff.1 h) 0
  have h1 := (Knot.hasDerivAt_euclidean_iff.1 h) 1
  rw [Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · exact ((h0.const_mul (Real.cos φ)).sub (h1.const_mul (Real.sin φ))).add
      (((h0.const_mul (Real.sin φ)).add (h1.const_mul (Real.cos φ))).const_mul c)
  · exact (h0.const_mul (Real.sin φ)).add (h1.const_mul (Real.cos φ))

/-- **A rotation and a shear normalise a frame.** For two vectors `a`, `b` of the plane with
nonzero determinant there are a rotation, a shear, speeds `v₁`, `v₂` and a sign `σ` such that the
rotation followed by the shear carries `a / v₁` to `(1, 0)` and `σ b / v₂` to `(0, 1)`. -/
theorem exists_planeShear_planeRot_eq {a b : EuclideanSpace ℝ (Fin 2)} (h : planeDet a b ≠ 0) :
    ∃ c φ v₁ v₂ σ : ℝ, 0 < v₁ ∧ 0 < v₂ ∧ |σ| = 1 ∧
      planeShear c (planeRot φ (v₁⁻¹ • a)) = !₂[1, 0] ∧
      planeShear c (planeRot φ ((σ / v₂) • b)) = !₂[0, 1] := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact h (by simp [planeDet])
  have hv : 0 < ‖a‖ := norm_pos_iff.2 ha
  obtain ⟨α, hα⟩ := exists_roundCurve_eq (x := ‖a‖⁻¹ • a) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv.ne'])
  have h0 : ‖a‖⁻¹ * a 0 = Real.cos α :=
    (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hα).symm
  have h1 : ‖a‖⁻¹ * a 1 = Real.sin α :=
    (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hα).symm
  have hcs := Real.cos_sq_add_sin_sq α
  set d : ℝ := Real.cos α * b 1 - Real.sin α * b 0 with hd
  have hd0 : d ≠ 0 := by
    intro hd0
    apply h
    have e0 : a 0 = ‖a‖ * Real.cos α := by
      rw [← h0, mul_inv_cancel_left₀ hv.ne']
    have e1 : a 1 = ‖a‖ * Real.sin α := by
      rw [← h1, mul_inv_cancel_left₀ hv.ne']
    show a 0 * b 1 - a 1 * b 0 = 0
    rw [e0, e1]
    linear_combination ‖a‖ * hd0
  have habs : 0 < |d| := abs_pos.2 hd0
  have hκ : d / |d| / |d| * d = 1 := by
    rw [div_div, div_mul_eq_mul_div, ← sq, ← sq, sq_abs, div_self (pow_ne_zero 2 hd0)]
  have hc : -(Real.cos α * b 0 + Real.sin α * b 1) / d * d =
      -(Real.cos α * b 0 + Real.sin α * b 1) := div_mul_cancel₀ _ hd0
  refine ⟨-(Real.cos α * b 0 + Real.sin α * b 1) / d, -α, ‖a‖, |d|, d / |d|, hv, habs, ?_, ?_, ?_⟩
  · rw [abs_div, abs_abs, div_self habs.ne']
  · ext i
    fin_cases i
    · show planeShear _ (planeRot (-α) (‖a‖⁻¹ • a)) 0 = 1
      rw [planeShear_planeRot_apply_zero, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, Real.cos_neg, Real.sin_neg, h0, h1]
      linear_combination hcs
    · show planeShear _ (planeRot (-α) (‖a‖⁻¹ • a)) 1 = 0
      rw [planeShear_planeRot_apply_one, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, Real.cos_neg, Real.sin_neg, h0, h1]
      ring
  · ext i
    fin_cases i
    · show planeShear _ (planeRot (-α) ((d / |d| / |d|) • b)) 0 = 0
      rw [planeShear_planeRot_apply_zero, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, Real.cos_neg, Real.sin_neg]
      linear_combination (d / |d| / |d|) * hc
    · show planeShear _ (planeRot (-α) ((d / |d| / |d|) • b)) 1 = 1
      rw [planeShear_planeRot_apply_one, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, Real.cos_neg, Real.sin_neg]
      linear_combination hκ

/-! ### Straightening two transversal branches -/

/-- The sum of two curves, one run along each coordinate of the plane, has the identity as
derivative at the origin if the curves start with the velocities `(1, 0)` and `(0, 1)`. -/
theorem hasFDerivAt_coord_add_coord {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h₁ : HasDerivAt γ₁ !₂[1, 0] 0) (h₂ : HasDerivAt γ₂ !₂[0, 1] 0) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => γ₁ (w 0) + γ₂ (w 1))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
  have e₁ : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => γ₁ (w 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).comp
        (EuclideanSpace.proj (0 : Fin 2))) 0 :=
    HasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2)) (g := γ₁) h₁.hasFDerivAt
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have e₂ : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => γ₂ (w 1))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))).comp
        (EuclideanSpace.proj (1 : Fin 2))) 0 :=
    HasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2)) (g := γ₂) h₂.hasFDerivAt
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  refine (e₁.add e₂).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  ext i
  fin_cases i <;> simp

/-- The norm of a vector on the first axis of the plane. -/
theorem norm_vec_zero_right (x : ℝ) : ‖(!₂[x, 0] : EuclideanSpace ℝ (Fin 2))‖ = |x| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.sqrt_sq_eq_abs]

/-- The norm of a vector on the second axis of the plane. -/
theorem norm_vec_zero_left (y : ℝ) : ‖(!₂[0, y] : EuclideanSpace ℝ (Fin 2))‖ = |y| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.sqrt_sq_eq_abs]

/-- **Straightening two transversal branches.** Let `c₁`, `c₂` be smooth curves in the plane
through one point at the parameter `0`, with linearly independent velocities there.  Then a
smooth family of diffeomorphisms `ψ u` of the plane, starting at the identity, ends with a
diffeomorphism `ψ 1` which fixes the point and carries the two curves, near the parameter `0`,
to the two coordinate axes through the point, run at constant speeds `v₁` and `v₂`: the first
axis in its direction, the second in the direction given by the sign `σ`. -/
theorem exists_diffeomorph_family_straighten {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc₁ : ContDiff ℝ ∞ c₁) (hc₂ : ContDiff ℝ ∞ c₂) (h0 : c₁ 0 = c₂ 0)
    (hdet : planeDet (deriv c₁ 0) (deriv c₂ 0) ≠ 0) :
    ∃ (ψ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)) (ρ v₁ v₂ σ : ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞ ∧
      0 < ρ ∧ 0 < v₁ ∧ 0 < v₂ ∧ |σ| = 1 ∧
      (∀ ϑ, |ϑ| ≤ ρ → ψ 1 (c₁ ϑ) = c₁ 0 + !₂[v₁ * ϑ, 0]) ∧
      ∀ ϑ, |ϑ| ≤ ρ → ψ 1 (c₂ ϑ) = c₁ 0 + !₂[0, σ * v₂ * ϑ] := by
  obtain ⟨c, φ, v₁, v₂, σ, hv₁, hv₂, hσ, ha, hb⟩ := exists_planeShear_planeRot_eq hdet
  have hσσ : σ * σ = 1 := by
    rcases (abs_eq (zero_le_one' ℝ)).1 hσ with h | h <;> rw [h] <;> norm_num
  -- the two branches in the normalised coordinates, run at unit speed
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x => planeShear c (planeRot φ (c₁ (v₁⁻¹ * x) - c₁ 0))
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun y => planeShear c (planeRot φ (c₂ (σ / v₂ * y) - c₁ 0))
  have hM : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => planeShear c (planeRot φ x) :=
    (contDiff_planeShear_right c).comp (contDiff_planeRot_right φ)
  have hsm₁ : ContDiff ℝ ∞ γ₁ :=
    hM.comp ((hc₁.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)
  have hsm₂ : ContDiff ℝ ∞ γ₂ :=
    hM.comp ((hc₂.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)
  have hM0 : planeShear c (planeRot φ 0) = 0 := by
    ext i
    fin_cases i
    · show planeShear c (planeRot φ 0) 0 = 0
      rw [planeShear_planeRot_apply_zero]
      simp
    · show planeShear c (planeRot φ 0) 1 = 0
      rw [planeShear_planeRot_apply_one]
      simp
  have hγ₁0 : γ₁ 0 = 0 := by
    show planeShear c (planeRot φ (c₁ (v₁⁻¹ * 0) - c₁ 0)) = 0
    rw [mul_zero, sub_self, hM0]
  have hγ₂0 : γ₂ 0 = 0 := by
    show planeShear c (planeRot φ (c₂ (σ / v₂ * 0) - c₁ 0)) = 0
    rw [mul_zero, h0, sub_self, hM0]
  have hd₁ : HasDerivAt γ₁ !₂[1, 0] 0 := by
    have h2 : HasDerivAt c₁ (deriv c₁ 0) (v₁⁻¹ * 0) := by
      rw [mul_zero]
      exact (hc₁.differentiable (by simp) 0).hasDerivAt
    have h3 : HasDerivAt (fun x : ℝ => v₁⁻¹ * x) v₁⁻¹ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul v₁⁻¹
    have h1 : HasDerivAt (fun x => c₁ (v₁⁻¹ * x) - c₁ 0) (v₁⁻¹ • deriv c₁ 0) 0 :=
      (h2.scomp 0 h3).sub_const (c₁ 0)
    rw [← ha]
    exact hasDerivAt_planeShear_planeRot h1 c φ
  have hd₂ : HasDerivAt γ₂ !₂[0, 1] 0 := by
    have h2 : HasDerivAt c₂ (deriv c₂ 0) (σ / v₂ * 0) := by
      rw [mul_zero]
      exact (hc₂.differentiable (by simp) 0).hasDerivAt
    have h3 : HasDerivAt (fun y : ℝ => σ / v₂ * y) (σ / v₂) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (σ / v₂)
    have h1 : HasDerivAt (fun y => c₂ (σ / v₂ * y) - c₁ 0) ((σ / v₂) • deriv c₂ 0) 0 :=
      (h2.scomp 0 h3).sub_const (c₁ 0)
    rw [← hb]
    exact hasDerivAt_planeShear_planeRot h1 c φ
  have hΘ : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => γ₁ (w 0) + γ₂ (w 1) :=
    (hsm₁.comp ((contDiff_euclidean.1 contDiff_id) 0)).add
      (hsm₂.comp ((contDiff_euclidean.1 contDiff_id) 1))
  have hΘ0 : (fun w : EuclideanSpace ℝ (Fin 2) => γ₁ (w 0) + γ₂ (w 1)) 0 = 0 := by
    show γ₁ 0 + γ₂ 0 = 0
    rw [hγ₁0, hγ₂0, add_zero]
  obtain ⟨δ, hδ, χ, hχ, hχ0, hχ1⟩ := SmoothPerturbation.exists_diffeomorph_family_eq_near hΘ hΘ0
    (hasFDerivAt_coord_add_coord hd₁ hd₂).fderiv
  have hρ : 0 < min (δ / v₁) (δ / v₂) := lt_min (div_pos hδ hv₁) (div_pos hδ hv₂)
  refine ⟨fun u => (translation (-c₁ 0)).trans ((planeRotDiffeo (u * φ)).trans
    ((planeShearDiffeo (u * c)).trans ((χ u).trans (translation (c₁ 0))))),
    min (δ / v₁) (δ / v₂), v₁, v₂, σ, ?_, ?_, hρ, hv₁, hv₂, hσ, fun ϑ hϑ => ?_, fun ϑ hϑ => ?_⟩
  · have h : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
        χ p.1 (planeShear (p.1 * c) (planeRot (p.1 * φ) (p.2 + -c₁ 0))) + c₁ 0 :=
      (hχ.comp (contDiff_fst.prodMk (contDiff_planeShear.comp
        ((contDiff_fst.mul contDiff_const).prodMk (contDiff_planeRot.comp
          ((contDiff_fst.mul contDiff_const).prodMk (contDiff_snd.add contDiff_const))))))).add
        contDiff_const
    exact h
  · refine Diffeomorph.ext fun x => ?_
    show χ 0 (planeShear (0 * c) (planeRot (0 * φ) (x + -c₁ 0))) + c₁ 0 = x
    rw [zero_mul, zero_mul, planeRot_zero, planeShear_zero, hχ0]
    show x + -c₁ 0 + c₁ 0 = x
    rw [neg_add_cancel_right]
  · show χ 1 (planeShear (1 * c) (planeRot (1 * φ) (c₁ ϑ + -c₁ 0))) + c₁ 0 = c₁ 0 + !₂[v₁ * ϑ, 0]
    have h1 : planeShear (1 * c) (planeRot (1 * φ) (c₁ ϑ + -c₁ 0)) =
        γ₁ ((!₂[v₁ * ϑ, 0] : EuclideanSpace ℝ (Fin 2)) 0) +
          γ₂ ((!₂[v₁ * ϑ, 0] : EuclideanSpace ℝ (Fin 2)) 1) := by
      show _ = γ₁ (v₁ * ϑ) + γ₂ 0
      rw [hγ₂0, add_zero, one_mul, one_mul, ← sub_eq_add_neg]
      show _ = planeShear c (planeRot φ (c₁ (v₁⁻¹ * (v₁ * ϑ)) - c₁ 0))
      rw [inv_mul_cancel_left₀ hv₁.ne']
    have h2 : dist (!₂[v₁ * ϑ, 0] : EuclideanSpace ℝ (Fin 2)) 0 ≤ δ := by
      rw [dist_zero_right, norm_vec_zero_right, abs_mul, abs_of_pos hv₁]
      have := hϑ.trans (min_le_left _ _)
      rwa [le_div_iff₀ hv₁, mul_comm] at this
    rw [h1, hχ1 _ h2, add_comm]
  · show χ 1 (planeShear (1 * c) (planeRot (1 * φ) (c₂ ϑ + -c₁ 0))) + c₁ 0 =
      c₁ 0 + !₂[0, σ * v₂ * ϑ]
    have h1 : planeShear (1 * c) (planeRot (1 * φ) (c₂ ϑ + -c₁ 0)) =
        γ₁ ((!₂[0, σ * v₂ * ϑ] : EuclideanSpace ℝ (Fin 2)) 0) +
          γ₂ ((!₂[0, σ * v₂ * ϑ] : EuclideanSpace ℝ (Fin 2)) 1) := by
      show _ = γ₁ 0 + γ₂ (σ * v₂ * ϑ)
      rw [hγ₁0, zero_add, one_mul, one_mul, ← sub_eq_add_neg]
      show _ = planeShear c (planeRot φ (c₂ (σ / v₂ * (σ * v₂ * ϑ)) - c₁ 0))
      have e : σ / v₂ * (σ * v₂ * ϑ) = ϑ := by
        field_simp
        linear_combination ϑ * hσσ
      rw [e]
    have h2 : dist (!₂[0, σ * v₂ * ϑ] : EuclideanSpace ℝ (Fin 2)) 0 ≤ δ := by
      rw [dist_zero_right, norm_vec_zero_left, abs_mul, abs_mul, hσ, one_mul, abs_of_pos hv₂]
      have := hϑ.trans (min_le_right _ _)
      rwa [le_div_iff₀ hv₂, mul_comm] at this
    rw [h1, hχ1 _ h2, add_comm]

namespace PlaneDiagram

variable {n : ℕ}

/-- The image of a plane diagram under a diffeomorphism of the plane: the curves are carried
along, with their parameters and their overcrossings. -/
def mapDiffeo (D : PlaneDiagram n)
    (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)) : PlaneDiagram n where
  toFun i t := g (D i t)
  contDiff' i := g.contDiff.comp (D.contDiff i)
  periodic' i t := congrArg g (D.periodic i t)
  deriv_ne_zero' i t h0 := by
    have hd : HasDerivAt (fun s => g (D i s)) (fderiv ℝ g (D i t) (deriv (D i) t)) t :=
      (g.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((D.contDiff i).differentiable (by simp) t).hasDerivAt
    rw [hd.deriv] at h0
    exact D.deriv_ne_zero i t (injective_fderiv_diffeomorph g _ (h0.trans (map_zero _).symm))
  transversal' i j s t h hne := by
    have hp : D i s = D j t := g.injective h
    have hd : ∀ k u, deriv (fun s => g (D k s)) u = fderiv ℝ g (D k u) (deriv (D k) u) :=
      fun k u => ((g.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
        ((D.contDiff k).differentiable (by simp) u).hasDerivAt).deriv
    rw [hd i s, hd j t, ← hp]
    have hli := (D.transversal hp hne).map' (fderiv ℝ g (D i s)).toLinearMap
      (LinearMap.ker_eq_bot.2 (injective_fderiv_diffeomorph g _))
    have e : ![fderiv ℝ g (D i s) (deriv (D i) s), fderiv ℝ g (D i s) (deriv (D j) t)] =
        ⇑(fderiv ℝ g (D i s)).toLinearMap ∘ ![deriv (D i) s, deriv (D j) t] := by
      funext k
      fin_cases k <;> rfl
    rw [e]
    exact hli
  no_triple' i j k s t u h h' := D.no_triple (g.injective h) (g.injective h')
  IsOver := D.IsOver
  isOver_periodic' := D.isOver_periodic
  isOver_crossing' i s h := by
    obtain ⟨j, t, h1, h2⟩ := D.isOver_crossing h
    exact ⟨j, t, congrArg g h1, h2⟩
  isOver_xor' i j s t h hne := D.isOver_xor (g.injective h) hne

/-- **Straightening a crossing.** Let `(i₁, θ₁)` and `(i₂, θ₂)` be the two parameter points of a
crossing of the plane diagram `D`.  Then a smooth family `ψ u` of diffeomorphisms of the plane,
starting at the identity, carries `D` to a diagram `D₁ = ψ 1 ∘ D`, with the same parameters and
the same overcrossings, whose two branches through the crossing `x₀` are straight near it: for
`|ϑ| ≤ ρ` the first branch is `x₀ + (v₁ ϑ, 0)` and the second is `x₀ + (0, σ v₂ ϑ)`, with speeds
`v₁, v₂ > 0` and a sign `σ`.  Moreover every parameter point of `D₁` in the closed square of
half-side `r₀ ≤ v₁ ρ, v₂ ρ` about `x₀` lies, up to a multiple of the period, in one of the two
windows `|ϑ| ≤ ρ`. -/
theorem exists_straighten_crossing (D : PlaneDiagram n) {i₁ i₂ : Fin n} {θ₁ θ₂ : ℝ}
    (hx : D i₁ θ₁ = D i₂ θ₂) (hne : ¬ SameParam i₁ i₂ θ₁ θ₂) :
    ∃ (ψ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)) (D₁ : PlaneDiagram n)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (ρ v₁ v₂ σ r₀ : ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞ ∧
      (∀ i t, D₁ i t = ψ 1 (D i t)) ∧ (∀ i t, D₁.IsOver i t ↔ D.IsOver i t) ∧
      ψ 1 (D i₁ θ₁) = x₀ ∧ 0 < ρ ∧ 0 < v₁ ∧ 0 < v₂ ∧ |σ| = 1 ∧ 0 < r₀ ∧ r₀ ≤ v₁ * ρ ∧
      r₀ ≤ v₂ * ρ ∧
      (∀ ϑ, |ϑ| ≤ ρ → D₁ i₁ (θ₁ + ϑ) = x₀ + !₂[v₁ * ϑ, 0]) ∧
      (∀ ϑ, |ϑ| ≤ ρ → D₁ i₂ (θ₂ + ϑ) = x₀ + !₂[0, σ * v₂ * ϑ]) ∧
      ∀ i θ, |D₁ i θ 0 - x₀ 0| ≤ r₀ → |D₁ i θ 1 - x₀ 1| ≤ r₀ →
        ∃ (ϑ : ℝ) (k : ℤ), |ϑ| ≤ ρ ∧ ((i = i₁ ∧ θ = θ₁ + ϑ + k * (2 * Real.pi)) ∨
          (i = i₂ ∧ θ = θ₂ + ϑ + k * (2 * Real.pi))) := by
  classical
  -- the two branches through the crossing
  have hc₁ : ContDiff ℝ ∞ fun s => D i₁ (θ₁ + s) :=
    (D.contDiff i₁).comp (contDiff_const.add contDiff_id)
  have hc₂ : ContDiff ℝ ∞ fun s => D i₂ (θ₂ + s) :=
    (D.contDiff i₂).comp (contDiff_const.add contDiff_id)
  have hdet : planeDet (deriv (fun s => D i₁ (θ₁ + s)) 0) (deriv (fun s => D i₂ (θ₂ + s)) 0) ≠
      0 := by
    rw [deriv_comp_const_add, deriv_comp_const_add, add_zero, add_zero]
    exact D.planeDet_deriv_ne_zero hx hne
  obtain ⟨ψ, ρ, v₁, v₂, σ, hψ, hψ0, hρ, hv₁, hv₂, hσ, h1, h2⟩ :=
    exists_diffeomorph_family_straighten hc₁ hc₂ (by simp only [add_zero]; exact hx) hdet
  simp only [add_zero] at h1 h2
  have hfix : ψ 1 (D i₁ θ₁) = D i₁ θ₁ := by
    have h := h1 0 (by rw [abs_zero]; exact hρ.le)
    rw [add_zero, mul_zero] at h
    rw [h]
    ext i
    fin_cases i <;> simp
  -- nothing else of the diagram comes near the crossing
  obtain ⟨U, hU, hpU, hsep⟩ := exists_open_forall_near_of_finset (γ := fun i => D i)
    (fun i => (D.contDiff i).continuous) (fun i => D.periodic i) (D i₁ θ₁)
    {(i₁, θ₁), (i₂, θ₂)} (by
      intro i s h
      rcases D.no_triple h hx with h' | h' | h'
      · exact ⟨(i₁, θ₁), by simp, h'.1.symm, h'.2⟩
      · exact absurd h' hne
      · exact ⟨(i₂, θ₂), by simp, h'.1.symm, h'.2⟩) hρ
  have hV : ψ 1 '' U ∈ 𝓝 (D i₁ θ₁) := by
    have h := ((ψ 1).toHomeomorph.isOpenMap U hU).mem_nhds ⟨_, hpU, rfl⟩
    rwa [show (ψ 1).toHomeomorph (D i₁ θ₁) = D i₁ θ₁ from hfix] at h
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  have hr₀ : 0 < min (r / 2) (min (v₁ * ρ) (v₂ * ρ)) :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨ψ, D.mapDiffeo (ψ 1), D i₁ θ₁, ρ, v₁, v₂, σ, min (r / 2) (min (v₁ * ρ) (v₂ * ρ)),
    contMDiff_line_prod_of_contDiff hψ, hψ0, fun _ _ => rfl, fun _ _ => Iff.rfl, hfix, hρ, hv₁,
    hv₂, hσ, hr₀, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), h1, h2, fun i θ h0 h1' => ?_⟩
  have hr2 : min (r / 2) (min (v₁ * ρ) (v₂ * ρ)) ≤ r / 2 := min_le_left _ _
  have h0 : |ψ 1 (D i θ) 0 - D i₁ θ₁ 0| ≤ r / 2 := h0.trans hr2
  have h1' : |ψ 1 (D i θ) 1 - D i₁ θ₁ 1| ≤ r / 2 := h1'.trans hr2
  have hmem : ψ 1 (D i θ) ∈ Metric.ball (D i₁ θ₁) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq := plane_norm_sq (ψ 1 (D i θ) - D i₁ θ₁)
    have e0 : (ψ 1 (D i θ) - D i₁ θ₁) 0 = ψ 1 (D i θ) 0 - D i₁ θ₁ 0 := rfl
    have e1 : (ψ 1 (D i θ) - D i₁ θ₁) 1 = ψ 1 (D i θ) 1 - D i₁ θ₁ 1 := rfl
    have b0 : (ψ 1 (D i θ) 0 - D i₁ θ₁ 0) ^ 2 ≤ (r / 2) ^ 2 :=
      sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2
    have b1 : (ψ 1 (D i θ) 1 - D i₁ θ₁ 1) ^ 2 ≤ (r / 2) ^ 2 :=
      sq_le_sq' (abs_le.1 h1').1 (abs_le.1 h1').2
    rw [e0, e1] at hsq
    have hn := norm_nonneg (ψ 1 (D i θ) - D i₁ θ₁)
    nlinarith
  obtain ⟨y, hyU, hy⟩ := hrV hmem
  have hyD : y = D i θ := (ψ 1).injective hy
  obtain ⟨q, hq, hqi, k, hk⟩ := hsep (D i θ) (hyD ▸ hyU) i θ rfl
  rw [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · exact ⟨θ - k * (2 * Real.pi) - θ₁, k, hk.le, Or.inl ⟨hqi.symm, by ring⟩⟩
  · exact ⟨θ - k * (2 * Real.pi) - θ₂, k, hk.le, Or.inr ⟨hqi.symm, by ring⟩⟩

end PlaneDiagram

end Diagram
