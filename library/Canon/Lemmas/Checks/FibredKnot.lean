/-
For links with one component, fibred oriented links are fibred knots.
-/
import Canon.Knot.Fibred
import Canon.Knot.FibredLink
import Canon.Lemmas.Knot.OrientedSurfaceOfSphere
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.TrefoilFibration
import Canon.Lemmas.Lasagna.DiffeoIsotopy.Rotation

/-!
# Fibred knots as fibred oriented links

A fibred link is an oriented link that is the oriented boundary of the fibres of a fibration of
its complement over the circle.  A fibred knot is asked less: its direction does not enter.  Every
Seifert surface of a knot of the 3-sphere has a unit normal field, and one of its two orientations
induces the direction of the knot.  So for a knot the two notions are the same.

## Main results

* `Checks.FibredKnot.isOrientedSurface_iff_isSeifertSurface`: the oriented surfaces bounded by a
  knot are its Seifert surfaces;
* `Checks.FibredKnot.isFibred_iff`: a knot is a fibred link exactly when it is a fibred knot;
* `Checks.FibredKnot.isFibred_torusKnot_three_two`: the trefoil, with a fibre of genus one, is a
  fibred link.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Checks.FibredKnot

open Knot

/-- A linear isometry of `ℝ⁴` multiplies all determinants by the same sign. -/
theorem exists_sign_det (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∀ a b c e : EuclideanSpace ℝ (Fin 4),
      (Matrix.of ![(A a).ofLp, (A b).ofLp, (A c).ofLp, (A e).ofLp]).det =
        d * (Matrix.of ![a.ofLp, b.ofLp, c.ofLp, e.ofLp]).det := by
  set e₄ := EuclideanSpace.basisFun (Fin 4) ℝ
  have h4 : ∀ a b c e : EuclideanSpace ℝ (Fin 4),
      e₄.toBasis.det ![a, b, c, e] = (Matrix.of ![a.ofLp, b.ofLp, c.ofLp, e.ofLp]).det :=
    fun a b c e => by
      rw [Module.Basis.det_apply, ← Matrix.det_transpose]
      congr 1
      ext i j
      fin_cases i <;> rfl
  refine ⟨LinearMap.det A.toLinearEquiv.toLinearMap, ?_, fun a b c e => ?_⟩
  · have h := e₄.det_to_matrix_orthonormalBasis_real (e₄.map A)
    have h2 := e₄.toBasis.det_comp A.toLinearEquiv.toLinearMap e₄.toBasis
    rw [Module.Basis.det_self, mul_one] at h2
    rw [← h2]
    exact h
  · rw [← h4, ← h4, ← Module.Basis.det_comp]
    congr 1
    ext i
    fin_cases i <;> rfl

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- **Seifert surfaces of knots are oriented surfaces.**  A Seifert surface of a knot of the
3-sphere has a smooth unit normal field for which the boundary runs in the direction of the
knot. -/
theorem isOrientedSurface_of_isSeifertSurface
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {G : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsSeifertSurface K G) :
    Link.IsFibred.IsOrientedSurface K G := by
  -- a rotation carries a point off the surface to the pole
  obtain ⟨q, hq⟩ : ∃ q, q ∉ G := by
    by_contra! hall
    exact h.ne_univ (eq_univ_of_forall hall)
  obtain ⟨B, hB, -⟩ := Link.exists_isometry_pole_forall_isotopic
    (q : EuclideanSpace ℝ (Fin 4)) (by simp)
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      ∀ x, A x = EuclideanSpace.single 3 1 → x = q :=
    ⟨B.symm, fun x hx => by rw [← hB, ← hx, LinearIsometryEquiv.apply_symm_apply]⟩
  obtain ⟨d, hd, hdet⟩ := exists_sign_det A
  set Φ := Manifold.sphereDiffeomorph (n := 3) A with hΦ
  have hpole : spherePole ∉ Φ '' G := by
    rintro ⟨x, hx, hxp⟩
    have h1 : A (x : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 1 :=
      congrArg Subtype.val hxp
    exact hq (Subtype.ext (hA _ h1) ▸ hx)
  have hLG : IsSeifertSurface (K.rotate A) (Φ '' G) :=
    h.image Φ (by simp) (Link.carrier_map _ _ _ _ _)
  obtain ⟨k, hk⟩ := Lasagna.exists_toSphere_eq (K.rotate A) fun i t hp =>
    hpole (hp ▸ hLG.carrier_subset (Link.apply_mem_carrier _ i t))
  rw [← hk] at hLG
  have hF := hLG.of_toSphere hpole
  obtain ⟨g, hg⟩ := hF.1
  obtain ⟨ν, -, ⟨-, -, -, hνs, hν1, hνo⟩, -⟩ := hF.exists_isSeifertMatrixOn hg
  set D := fun x => fderiv ℝ
    (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x with hD
  -- the points of the surface, read through the projection
  have hpt : ∀ x ∈ G, stereoInv (stereoProj (A x)) ∈ Φ '' G ∧
      (stereoInv (stereoProj (A x)) : EuclideanSpace ℝ (Fin 4)) = A x := fun x hx => by
    have h1 : stereoInv (stereoProj (Φ x : EuclideanSpace ℝ (Fin 4))) = Φ x :=
      stereoInv_stereoProj_of_ne_spherePole fun h' => hpole (h' ▸ mem_image_of_mem Φ hx)
    exact ⟨h1 ▸ mem_image_of_mem Φ hx, congrArg Subtype.val h1⟩
  -- the field, read through the projection, extends to a smooth field
  set f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y =>
    (d * ((‖stereoProj (A y)‖ ^ 2 + 1) / 2)) •
      A.symm (D (stereoProj (A y)) (ν (stereoProj (A y)))) with hf
  set U : Set (EuclideanSpace ℝ (Fin 4)) := {y | (A y) 3 ≠ 1} with hU
  have hUo : IsOpen U := isOpen_ne_fun (by fun_prop) continuous_const
  have hGU : Subtype.val '' G ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    change (A x) 3 ≠ 1
    rw [← (hpt x hx).2]
    exact stereoInv_apply_three_ne_one _
  have hp : ContDiffOn ℝ ∞ (fun y => stereoProj (A y)) U :=
    contDiffOn_stereoProj.comp A.contDiff.contDiffOn fun y hy => hy
  have hfU : ContDiffOn ℝ ∞ f U := by
    have hDs : ContDiff ℝ ∞ D := contDiff_coe_stereoInv.fderiv_right (by simp)
    exact (contDiffOn_const.mul (((hp.norm_sq ℝ).add contDiffOn_const).div_const _)).smul
      (A.symm.contDiff.comp_contDiffOn
        ((hDs.comp_contDiffOn hp).clm_apply (hνs.comp_contDiffOn hp)))
  obtain ⟨N, hN, hNf⟩ : ∃ N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ ∞ N ∧ ∀ x ∈ G, N x = f x := by
    obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (n := ⊤) hUo.isClosed_compl
      (h.isCompact.image continuous_subtype_val).isClosed (disjoint_compl_left.mono_right hGU)
    refine ⟨fun y => χ y • f y, contDiff_iff_contDiffAt.2 fun y => ?_, fun x hx => ?_⟩
    · by_cases hy : y ∈ U
      · exact (contMDiffAt_iff_contDiffAt.1 χ.contMDiff.contMDiffAt).smul
          (hfU.contDiffAt (hUo.mem_nhds hy))
      · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq
          ((h0.filter_mono (nhds_le_nhdsSet hy)).mono fun z hz => by simp [hz])
    · have h2 := (h1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem Subtype.val hx))).self_of_nhds
      simp [h2]
  refine ⟨h.1, h.2.1, h.2.2, N, hN, fun x hx => ?_, fun γ w hγ hw => ?_⟩
  · obtain ⟨hy, hyA⟩ := hpt x hx
    rw [hNf x hx]
    set y := stereoProj (A x) with hydef
    have hf' : f x = (d * ((‖y‖ ^ 2 + 1) / 2)) • A.symm (D y (ν y)) := rfl
    constructor
    · have h1 := norm_fderiv_stereoInv_sq y (ν y)
      rw [hν1 y hy] at h1
      have hd2 : |d| = 1 := by rcases hd with rfl | rfl <;> simp
      rw [hf', norm_smul, Real.norm_eq_abs, abs_mul, hd2, one_mul, abs_of_pos (by positivity),
        LinearIsometryEquiv.norm_map, ← sq_eq_sq₀ (by positivity) zero_le_one, mul_pow, h1]
      field_simp
      norm_num
    · rw [hf', inner_smul_left, A.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, ← hyA,
        real_inner_comm, inner_stereoInv_fderiv, mul_zero]
  · obtain ⟨x, hx, hx0⟩ := hγ 0 le_rfl
    obtain ⟨hy, hyA⟩ := hpt x hx
    have hx0' : γ 0 ∈ U := hGU (hγ 0 le_rfl)
    -- the curve read through the projection
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ → EuclideanSpace ℝ (Fin 3), ∀ s, δ s = stereoProj (A (γ s)) :=
      ⟨_, fun _ => rfl⟩
    have hδF : ∀ s, 0 ≤ s → δ s ∈ stereoInv ⁻¹' (Φ '' G) := fun s hs => by
      obtain ⟨z, hz, hzs⟩ := hγ s hs
      rw [mem_preimage, hδ, ← hzs]
      exact (hpt z hz).1
    obtain ⟨u, hu⟩ : ∃ u, HasDerivWithinAt δ u (Ici 0) 0 :=
      ⟨_, ((((hp.contDiffAt (hUo.mem_nhds hx0')).differentiableAt
        (by simp)).hasFDerivAt).comp_hasDerivWithinAt (0 : ℝ) hw).congr (fun s _ => hδ s) (hδ 0)⟩
    have hDu : D (δ 0) u = A w := by
      have h1 : HasDerivWithinAt (fun s => (stereoInv (δ s) : EuclideanSpace ℝ (Fin 4)))
          (D (δ 0) u) (Ici 0) 0 :=
        (contDiff_coe_stereoInv.differentiable (by simp) (δ 0)).hasFDerivAt.comp_hasDerivWithinAt
          (0 : ℝ) hu
      have h2 : HasDerivWithinAt (fun s => A (γ s)) (A w) (Ici 0) 0 :=
        A.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hw
      refine (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 (h2.congr (fun s hs => ?_) ?_)
      · obtain ⟨z, hz, hzs⟩ := hγ s hs
        rw [hδ, ← hzs]
        exact (hpt z hz).2
      · rw [hδ, ← hx0]
        exact hyA
    have hN0 : N (γ 0) = (d * ((‖δ 0‖ ^ 2 + 1) / 2)) • A.symm (D (δ 0) (ν (δ 0))) := by
      rw [← hx0, hNf x hx, hδ, ← hx0]
    obtain ⟨ho, hor⟩ := hνo δ u hδF hu
    refine ⟨?_, fun i t hit => ?_⟩
    · rw [hN0, inner_smul_left, A.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, ← hDu,
        inner_fderiv_stereoInv, ho, mul_zero, mul_zero]
    · have hKk : ∀ s, A (K i s : EuclideanSpace ℝ (Fin 4)) = stereoInv (k i s) := fun s => by
        rw [← Link.toSphere_apply, hk, Link.coe_rotate_apply]
      have hδk : δ 0 = k i t := by rw [hδ, hit, hKk, stereoProj_stereoInv]
      have hv : A (deriv (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) t) =
          D (δ 0) (deriv (k i) t) := by
        have h1 : HasDerivAt (fun s => A.symm (stereoInv (k i s) : EuclideanSpace ℝ (Fin 4)))
            (A.symm (D (δ 0) (deriv (k i) t))) t := by
          rw [hδk]
          exact A.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
            ((contDiff_coe_stereoInv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
              ((k.contDiff i).differentiable (by simp) t).hasDerivAt)
        refine (A.symm_apply_eq.1 (h1.deriv.symm.trans ?_)).symm
        exact congrArg (fun c => deriv c t) (funext fun s => by rw [← hKk, A.symm_apply_apply])
      have hA0 : A (γ 0) = stereoInv (δ 0) := by rw [hit, hKk, hδk]
      have hAN : A (N (γ 0)) = D (δ 0) ((d * ((‖δ 0‖ ^ 2 + 1) / 2)) • ν (δ 0)) := by
        rw [hN0, map_smul, A.apply_symm_apply, map_smul]
      obtain ⟨J, hJ, hfr⟩ := det_stereoInv_frame (δ 0)
      have h1 := hdet (γ 0) w (N (γ 0)) (deriv (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) t)
      have h2 : (Matrix.of ![u.ofLp, ((d * ((‖δ 0‖ ^ 2 + 1) / 2)) • ν (δ 0)).ofLp,
          (deriv (k i) t).ofLp]).det = d * ((‖δ 0‖ ^ 2 + 1) / 2 *
            (Matrix.of ![u.ofLp, (ν (δ 0)).ofLp, (deriv (k i) t).ofLp]).det) := by
        simp [Matrix.det_fin_three]
        ring
      rw [hA0, ← hDu, hAN, hv, hfr, h2] at h1
      have hd0 : d ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
      rw [mul_left_comm] at h1
      rw [← mul_left_cancel₀ hd0 h1]
      exact mul_nonneg hJ.le (mul_nonneg (by positivity) (hor i t hδk))

/-- **The oriented surfaces bounded by a knot are its Seifert surfaces.** -/
theorem isOrientedSurface_iff_isSeifertSurface
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {G : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    Link.IsFibred.IsOrientedSurface K G ↔ IsSeifertSurface K G :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, isOrientedSurface_of_isSeifertSurface⟩

/-- **A knot of the 3-sphere is a fibred link exactly when it is a fibred knot.** -/
theorem isFibred_iff (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    K.IsFibred ↔ Knot.IsFibred K :=
  exists_congr fun _ => and_congr_right fun _ => forall_congr' fun _ =>
    isOrientedSurface_iff_isSeifertSurface

/-- The trefoil, which bounds no disc, is a fibred link: the fibres have genus one. -/
theorem isFibred_torusKnot_three_two (h : Int.gcd 3 2 = 1) :
    (torusKnot 3 2 h).IsFibred ∧ genus (torusKnot 3 2 h) = 1 :=
  ⟨(isFibred_iff _).2 (TrefoilFibre.isFibred_torusKnot_three_two h),
    TrefoilFibre.genus_torusKnot_three_two h⟩

end Checks.FibredKnot
