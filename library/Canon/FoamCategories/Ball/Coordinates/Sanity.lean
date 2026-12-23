/-
Tests for coordinates on the region between nested balls.
-/
import Canon.FoamCategories.Ball.Coordinates
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.FoamCategories.Ball.BareCobordism
import Canon.Lemmas.FoamCategories.Ball.BareShellChart
import Canon.Lemmas.FoamCategories.Ball.RadialCobordism
import Canon.Lemmas.FoamCategories.Ball.ShellChart
import Canon.Lemmas.FoamCategories.Ball.TiltedStandard
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.FoamCategories.Ball.TurnedShell
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Knot.Standard
import Canon.Lemmas.Manifold.InverseFunction

/-!
# Tests for coordinates

* Stereographic projection and its translates are charts of the sphere minus the north pole;
  after a reflection, or a change of one coordinate that is not smooth, it is none, and it is
  none of the sphere minus another point.
* The radial shell is product coordinates for the morphisms of the bare ball with an empty or a
  small spherical surface; upside down, with the other orientation of the sphere, with the square
  of the height, or with a height that is not smooth, it is not.
* The empty cobordism of `ℝ³` is the empty surface in these coordinates and no small sphere;
  it is none through a reflected projection or in coordinates upside down.
* For the radial annulus over the round circle the shell is product coordinates, in which the
  annulus is the product cobordism; coordinates that turn with the height near the ends are not.
* The annulus tilted more the higher it is, is the track of the turned circle: height `0` is the
  inner end.
* A chart is an open embedding.  The coordinates determine the cobordism on the slab, its
  orientation and its links at both ends.
-/

noncomputable section

namespace FoamCat.Coordinates.Sanity

open scoped Manifold ContDiff
open Set Metric Module Manifold FoamCat.UnitBall FoamCat.BareShell

/-- Stereographic projection is a chart of the sphere minus the north pole. -/
theorem isSphereChart_stereoInv : IsSphereChart Knot.spherePole Knot.stereoInv :=
  ⟨Knot.contMDiff_stereoInv, Knot.stereoInv_injective, Knot.range_stereoInv_eq_compl_pole,
    Knot.preserves_stereoInv⟩

/-- So is every translate of it. -/
theorem isSphereChart_translate (a : EuclideanSpace ℝ (Fin 3)) :
    IsSphereChart Knot.spherePole fun x => Knot.stereoInv (x + a) := by
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x : EuclideanSpace ℝ (Fin 3) => x + a :=
    (contDiff_id.add contDiff_const).contMDiff
  refine ⟨Knot.contMDiff_stereoInv.comp hs,
    fun x y h => add_right_cancel (Knot.stereoInv_injective h), ?_, fun x => ?_⟩
  · show range (Knot.stereoInv ∘ fun x => x + a) = _
    rw [(add_right_surjective a).range_comp]
    exact Knot.range_stereoInv_eq_compl_pole
  · refine (preservesAt_euclidean_sphereOrientation_iff 3
      ((Knot.contMDiff_stereoInv.comp hs).mdifferentiableAt (by simp))).2 ?_
    have h := (preservesAt_euclidean_sphereOrientation_iff 3
      (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))).1 (Knot.preserves_stereoInv (x + a))
    simp only [Function.comp_apply]
    rwa [fderiv_comp_add_right (𝕜 := ℝ)
      (f := fun y => (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4))) a]

/-- After a reflection of `ℝ³` the projection is no chart, whatever the point left out. -/
theorem not_isSphereChart_reflected : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    ¬ IsSphereChart q fun x => Knot.stereoInv (-x) := by
  rintro q ⟨hs, -, -, hp⟩
  have h := (preservesAt_euclidean_sphereOrientation_iff 3
    ((hs 0).mdifferentiableAt (by simp))).1 (hp 0)
  have h' := (preservesAt_euclidean_sphereOrientation_iff 3
    (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))).1 (Knot.preserves_stereoInv (-0))
  set e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  set P : EuclideanSpace ℝ (Fin 4) := (Knot.stereoInv (-0) : EuclideanSpace ℝ (Fin 4))
  set D := fun j : Fin 3 => fderiv ℝ
    (fun y : EuclideanSpace ℝ (Fin 3) => (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4))) (-0)
      (EuclideanSpace.single j (1 : ℝ))
  have hD : (fun j : Fin 3 => fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
      (Knot.stereoInv (-y) : EuclideanSpace ℝ (Fin 4))) 0 (EuclideanSpace.single j (1 : ℝ))) =
      fun j => (-1 : ℝ) • D j := funext fun j => by
    have hc := ((Knot.contDiff_coe_stereoInv.differentiable (by simp)) (-0)).hasFDerivAt.comp
      (0 : EuclideanSpace ℝ (Fin 3)) (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 3))).neg
    rw [(show HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) =>
      (Knot.stereoInv (-y) : EuclideanSpace ℝ (Fin 4))) _ 0 from hc).fderiv, neg_one_smul]
    simp [D]
  rw [hD] at h
  have hflip : e.det (Fin.cons P fun j => (-1 : ℝ) • D j) = -e.det (Fin.cons P D) := by
    show e.det.curryLeft P (fun j => (-1 : ℝ) • D j) = -e.det.curryLeft P D
    rw [AlternatingMap.map_smul_univ]
    simp
    ring
  have h1 : 0 < e.det (Fin.cons P fun j => (-1 : ℝ) • D j) := h
  have h2 : 0 < e.det (Fin.cons P D) := h'
  linarith

/-- The function `t ^ (3 / 2)` is differentiable but not smooth on the unit interval. -/
theorem not_contDiffOn_rpow : ¬ ContDiffOn ℝ ∞ (fun t : ℝ => t ^ (3 / 2 : ℝ)) (Icc 0 1) := by
  intro hc
  have hI := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have e : ∀ t ∈ Icc (0 : ℝ) 1,
      √t = 2 / 3 * derivWithin (fun t : ℝ => t ^ (3 / 2 : ℝ)) (Icc 0 1) t := fun t ht => by
    rw [(Real.hasDerivAt_rpow_const (Or.inr (by norm_num))).hasDerivWithinAt.derivWithin (hI t ht),
      Real.sqrt_eq_rpow]
    ring_nf
  have hd := ((((contDiffOn_infty_iff_derivWithin hI).1 hc).2.differentiableOn (by simp) 0
    (by simp)).const_mul (2 / 3)).congr e (e 0 (by simp)) |>.hasDerivWithinAt
  simpa using (hI 0 (by simp)).eq_deriv _ ((hd.mul hd).congr (f₁ := id)
    (fun t ht => (Real.mul_self_sqrt ht.1).symm) (by simp)) (hasDerivWithinAt_id 0 _)

/-- After a change of the first coordinate that is not smooth the projection is no chart. -/
theorem not_isSphereChart_rough : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    ¬ IsSphereChart q fun x =>
      Knot.stereoInv (x + EuclideanSpace.single 0 (x 0 ^ (3 / 2 : ℝ))) := by
  rintro q ⟨h, -⟩
  have hs : ContDiff ℝ ∞ fun t : ℝ => (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 3)) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp [contDiff_const, contDiff_fun_id]
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hv := contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4))
    (n := 3)).comp (h.comp hs.contMDiff))
  have hi (i : Fin 4) := (contDiff_piLp_apply 2 (i := i)).comp hv
  refine not_contDiffOn_rpow (((((contDiff_const (c := (1 : ℝ))).sub (hi 3)).inv fun t =>
    sub_ne_zero.2 (Knot.stereoInv_apply_three_ne_one _).symm).mul (hi 0)).sub
      contDiff_id |>.contDiffOn.congr fun t _ => ?_)
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) (Knot.stereoProj_stereoInv
    (EuclideanSpace.single 0 t + EuclideanSpace.single 0 (t ^ (3 / 2 : ℝ))))
  simp [Knot.stereoProj] at this ⊢
  linarith

/-- The point left out is missed, so it is determined by the chart. -/
theorem sphereChart_ne : ∀ (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (τ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    IsSphereChart q τ → ∀ x, τ x ≠ q := fun _ _ h x hx =>
  (h.2.2.1.le (mem_range_self x)) hx

/-- The same projection is no chart of the sphere minus another point. -/
theorem not_isSphereChart_origin : ¬ IsSphereChart (Knot.stereoInv 0) Knot.stereoInv := fun h =>
  sphereChart_ne _ _ h 0 rfl

/-- A chart is a homeomorphism onto the sphere minus the point left out, an open subset. -/
theorem isOpenEmbedding_of_isSphereChart {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {τ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsSphereChart q τ) : Topology.IsOpenEmbedding τ :=
  .of_continuous_injective_isOpenMap h.1.continuous h.2.1
    (isOpenMap_of_bijective_mfderiv (h.1.of_le (by simp)) fun x => by
      obtain ⟨A, hA, -⟩ := h.2.2.2 x
      exact (funext hA : ⇑A = _) ▸ A.bijective)

/-- A small surface inside the shell is a product near both ends in radial coordinates. -/
theorem isAnnulusChart_shell (S : OrientedSurface (𝓡∂ 4) Pt)
    (hS : ∀ q ∈ S.carrier, 9 / 16 ≤ ‖(q : EuclideanSpace ℝ (Fin 4))‖ ∧
      ‖(q : EuclideanSpace ℝ (Fin 4))‖ ≤ 15 / 16)
    (hb : S.boundary = ∅) : (BareShell.cobordism S hS hb).IsAnnulusChart shell := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := shell_props
  exact ⟨h1, h2, h3, h4, h5, h6, exists_product_near S hS hb⟩

/-- The radial shell is product coordinates for the morphism with no surface. -/
theorem isAnnulusChart_emptyCobordism : emptyCobordism.IsAnnulusChart shell :=
  isAnnulusChart_shell _ _ _

/-- The radial shell is product coordinates for the morphism with a small sphere. -/
theorem isAnnulusChart_sphereCobordism : sphereCobordism.IsAnnulusChart shell :=
  isAnnulusChart_shell _ _ _

/-- The top of product coordinates consists of boundary points. -/
theorem annulusChart_top : ∀ {X Y : BallLink} (f : BallCobordism X Y)
    (Θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Y.space),
    f.IsAnnulusChart Θ → ∀ p, (𝓡∂ 4).IsBoundaryPoint (Θ (p, 1)) := fun _ _ h p =>
  h.2.2.2.2.1.2.2.1.le ⟨p, rfl⟩

/-- Upside down the shell is no product coordinates. -/
theorem not_isAnnulusChart_upsideDown :
    ¬ emptyCobordism.IsAnnulusChart fun q => shell (q.1, 1 - q.2) := fun h => by
  let p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Knot.spherePole
  have hb : (𝓡∂ 4).IsBoundaryPoint (shell (p, 1 - 1)) :=
    annulusChart_top _ _ h p
  have hn : ‖val (shell (p, 1 - 1))‖ = 1 := (isBoundaryPoint_iff _).1 hb
  have hn' : ‖val (shell (p, 1 - 1))‖ = 1 / 2 + 1 / 2 * (1 - 1) :=
    norm_radialCollar (q := (p, 1 - 1)) (by norm_num) (by norm_num)
  exact absurd (hn.symm.trans hn') (by norm_num)

/-- With the square of the height the shell is no product coordinates: it is smooth and bijective,
but its differential at the inner sphere is not. -/
theorem not_isAnnulusChart_square :
    ¬ emptyCobordism.IsAnnulusChart fun q => shell (q.1, q.2 ^ 2) := by
  rintro ⟨-, -, h, -⟩
  let D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) := univ ×ˢ Icc 0 1
  let q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ := (Knot.spherePole, 0)
  let G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → _ := fun q => (q.1, q.2 ^ 2)
  have hm : D ⊆ G ⁻¹' D := fun x hx => ⟨mem_univ _, sq_nonneg _, pow_le_one₀ hx.2.1 hx.2.2⟩
  have hq : q ∈ D := ⟨mem_univ _, le_rfl, zero_le_one⟩
  have hG : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) G q _ :=
    (hasMFDerivAt_fst q).prodMk
      ((hasDerivAt_pow 2 q.2).hasFDerivAt.hasMFDerivAt.comp q (hasMFDerivAt_snd q))
  have hs := ((shell_props.1 _ (hm hq)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hu := (uniqueMDiffWithinAt_univ (𝓡 3)).prod (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (uniqueDiffOn_Icc zero_lt_one q.2 hq.2)) (x := q.1)
  let L : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) shell D (G q)
  have e (t : ℝ) : _ = L 0 := (DFunLike.congr_fun
    ((hs.comp q hG.hasMFDerivWithinAt hm).mfderivWithin hu)
    ((0, t) : EuclideanSpace ℝ (Fin 3) × ℝ)).trans (congrArg L (Prod.ext rfl
      (show t • ((2 : ℕ) * q.2 ^ (2 - 1) : ℝ) = 0 by simp [q])))
  exact zero_ne_one (congrArg Prod.snd ((h q hq).1 ((e 0).trans (e 1).symm)))

/-- With a height that is differentiable but not smooth the shell is no product coordinates. -/
theorem not_isAnnulusChart_rough :
    ¬ emptyCobordism.IsAnnulusChart fun q => shell (q.1, (q.2 + q.2 ^ (3 / 2 : ℝ)) / 2) := by
  rintro ⟨h, -⟩
  have hk : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ fun t : ℝ => (Knot.spherePole, t) :=
    contMDiff_const.prodMk contMDiff_id
  have h1 := (contDiff_piLp_apply 2 (i := (3 : Fin 4))).comp_contDiffOn
    (contMDiffOn_iff_contDiffOn.1 (contMDiff_val.comp_contMDiffOn
      (h.comp hk.contMDiffOn fun t ht => ⟨mem_univ _, ht⟩)))
  refine not_contDiffOn_rpow ((((contDiffOn_const (c := (4 : ℝ))).mul h1).sub
    ((contDiffOn_const (c := (2 : ℝ))).add contDiffOn_id)).congr fun t ht => ?_)
  have h0 : (t + t ^ (3 / 2 : ℝ)) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.1, Real.rpow_nonneg ht.1 (3 / 2)],
      by linarith [ht.2, Real.rpow_le_one ht.1 ht.2 (by norm_num : (0 : ℝ) ≤ 3 / 2)]⟩
  have e : val (shell (Knot.spherePole, (t + t ^ (3 / 2 : ℝ)) / 2)) 3 = _ :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3)
      (coe_radialCollar (shell_radius h0).1.le (shell_radius h0).2)
  show _ = 4 * val (shell (Knot.spherePole, (t + t ^ (3 / 2 : ℝ)) / 2)) 3 - (2 + t)
  rw [e]
  simp [Knot.spherePole]
  ring

/-- With the other orientation of the sphere the top is not the boundary. -/
theorem not_isBoundary_neg : ∀ {X Y : BallLink} (f : BallCobordism X Y)
    (Θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Y.space),
    f.IsAnnulusChart Θ →
      ¬ (-sphereOrientation 3).IsBoundary (fun p => Θ (p, 1)) Y.orientation := fun _ _ h hn =>
  Module.Ray.ne_neg_self _ (h.2.2.2.2.1.toFun_eq hn Knot.spherePole)

/-- In the shell the empty cobordism of `ℝ³` is the empty surface. -/
theorem isCobordismInCoordinates_empty :
    emptyCobordism.IsCobordismInCoordinates shell Knot.stereoInv
      (Knot.LinkCobordism.cylinder noLink3) := by
  refine ⟨isAnnulusChart_emptyCobordism,
    ⟨Knot.spherePole, isSphereChart_stereoInv, fun _ _ h => h⟩, fun i => i.elim0,
    fun i => i.elim0, fun x t _ => iff_of_false (fun h => ?_) fun h => h,
    fun V φ hφ v hv => ?_⟩
  · exact (mem_iUnion.1 h).elim fun i _ => i.elim0
  · exact (mem_iUnion.1 (hφ.mapsTo hv)).elim fun i _ => i.elim0

/-- It is not the small sphere turned to the south, which the segment over the north pole
misses. -/
theorem not_isCobordismInCoordinates_sphere :
    ¬ southCobordism.IsCobordismInCoordinates shell Knot.stereoInv
      (Knot.LinkCobordism.cylinder noLink3) := by
  rintro ⟨-, -, -, -, h, -⟩
  let s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let z₀ : Pt := sphereEmb ((ModelChange.equiv _ _ _) s)
  let z : Pt := twist 1 z₀
  have hz : val z₀ = EuclideanSpace.single 3 (3 / 4) +
      (1 / 16 : ℝ) • include3 (EuclideanSpace.single 0 1) := by
    refine (coe_retract ?_).trans ?_
    · exact ((norm_le _).2.trans (by norm_num))
    · simp [s]
  have hnz : ‖val z‖ = ‖val z₀‖ := norm_twist 1 z₀
  have hn1 : 11 / 16 ≤ ‖val z‖ := hnz ▸ (norm_sphereEmb ((ModelChange.equiv _ _ _) s)).1
  have hn2 : ‖val z‖ ≤ 13 / 16 := hnz ▸ (norm_sphereEmb ((ModelChange.equiv _ _ _) s)).2
  have hne : ‖val z‖ ≠ 0 := by
    intro h0
    linarith [show ‖val z‖ ≥ 11 / 16 from hn1]
  let u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨‖val z‖⁻¹ • val z, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]⟩
  have hu : u ≠ Knot.spherePole := fun he => by
    have h1 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (p : EuclideanSpace ℝ (Fin 4)) 1) he
    have hz1 : val z 1 = 1 / 16 := by
      refine (twist_sphereEmb_coords ((ModelChange.equiv _ _ _) s)).2.trans ?_
      show val z₀ 1 = _
      rw [hz]
      simp [include3]
    simp [u, Knot.spherePole, hz1, hne] at h1
  obtain ⟨x, hx⟩ : u ∈ range Knot.stereoInv := by
    rw [Knot.range_stereoInv_eq_compl_pole]
    exact hu
  have ht : 2 * ‖val z‖ - 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [show ‖val z‖ ≥ 11 / 16 from hn1],
      by linarith [show ‖val z‖ ≤ 13 / 16 from hn2]⟩
  have he : shell (Knot.stereoInv x, 2 * ‖val z‖ - 1) = z := val_injective (by
    refine (coe_radialCollar (shell_radius ht).1.le (shell_radius ht).2).trans ?_
    rw [hx, show (1 / 2 : ℝ) + 1 / 2 * (2 * ‖val z‖ - 1) = ‖val z‖ by ring]
    show ‖val z‖ • (‖val z‖⁻¹ • val z) = val z
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul])
  have hm := (h x _ ht).2 (he.symm ▸ ⟨z₀, mem_range_self _, rfl⟩)
  exact (mem_iUnion.1 hm).elim fun i _ => i.elim0

/-- The radial shell is product coordinates for the radial cylinder over a link. -/
theorem isAnnulusChart_radial {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (BallCobordism.radial K).IsAnnulusChart shell := by
  rw [show shell = _ from funext BallCobordism.radialCollar_half]
  exact BallCobordism.isAnnulusChart_radial K

/-- A turned point over the round circle is off the annulus when the angle is in `(0, π)`. -/
theorem turned_notMem_annulus {a : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h0 : 0 < a ((1 / 2 + 1 / 2 * t) ^ 2)) (h1 : a ((1 / 2 + 1 / 2 * t) ^ 2) ≤ 1) :
    turnedShell a (Knot.stereoInv (Knot.unknot 0 0), t) ∉
      (BallCobordism.radial Knot.unknot).surface.carrier := by
  intro hmem
  set p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Knot.stereoInv (Knot.unknot 0 0)
  obtain ⟨i, s, ρ, -, e⟩ := (range_annuliMap Knot.unknot).le hmem
  have hn : ∀ j s, ‖(Knot.unknot j s : EuclideanSpace ℝ (Fin 3))‖ = 1 := fun j s => by
    simp [Knot.unknot, Knot.Link.ofContDiff, Knot.unknotCurve, EuclideanSpace.norm_eq,
      Fin.sum_univ_three]
  have hc : sphereCurve Knot.unknot i s 3 = 0 := by
    simp [sphereCurve, Knot.stereoInv_of_norm_eq_one (hn i s)]
  have hp : (p : EuclideanSpace ℝ (Fin 4)) 0 = 1 ∧ (p : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
    simp [p, Knot.stereoInv_of_norm_eq_one (hn 0 0)]
    simp [Knot.unknot, Knot.Link.ofContDiff, Knot.unknotCurve]
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) e
  simp only [coe_turnedShell a p ht] at h3
  simp [turn, hc, hp.1, hp.2] at h3
  have hs : 0 < Real.sin (a ((1 / 2 + 1 / 2 * t) ^ 2)) :=
    Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_gt_three])
  rcases h3 with h3 | h3
  · norm_num at hs h3 ⊢
    linarith
  · linarith [ht.1]

/-- Coordinates that keep turning up to the inner sphere are no product coordinates for the
annulus over the round circle. -/
theorem not_isAnnulusChart_turnedLow :
    ¬ (BallCobordism.radial Knot.unknot).IsAnnulusChart (turnedShell lowAngle) := by
  intro h
  obtain ⟨-, -, -, -, -, -, ε, hε, hc⟩ := h
  obtain ⟨t, ht0, htε, ht1⟩ : ∃ t : ℝ, 0 < t ∧ t < ε ∧ t ≤ 1 / 4 :=
    ⟨min ε (1 / 2) / 2, half_pos (lt_min hε one_half_pos),
      (half_lt_self (lt_min hε one_half_pos)).trans_le (min_le_left _ _),
      by linarith [min_le_right ε (1 / 2)]⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, by linarith⟩
  have hu1 : 1 / 4 < (1 / 2 + 1 / 2 * t) ^ 2 := by nlinarith
  have hu2 : (1 / 2 + 1 / 2 * t) ^ 2 ≤ 25 / 64 := by nlinarith
  have hst := Real.smoothTransition.le_one (4 * (11 / 20 - (1 / 2 + 1 / 2 * t) ^ 2))
  have hst' : 0 < Real.smoothTransition (4 * (11 / 20 - (1 / 2 + 1 / 2 * t) ^ 2)) :=
    Real.smoothTransition.pos_of_pos (by linarith)
  have h0 : 0 < lowAngle ((1 / 2 + 1 / 2 * t) ^ 2) := by
    rw [lowAngle]
    exact mul_pos (by linarith) hst'
  have h1 : lowAngle ((1 / 2 + 1 / 2 * t) ^ 2) ≤ 1 := by
    rw [lowAngle]
    exact mul_le_one₀ (by linarith) hst'.le hst
  refine turned_notMem_annulus ht h0 h1 (((hc _ t ht).1 htε).2
      ⟨UnitBall.link Knot.unknot 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩,
        (((turnedShell_props lowAngle_props).2.2.2.2.1 _).1.trans
          (BallCobordism.radialCollar_zero_stereoInv Knot.unknot 0 0)).symm⟩)

/-- Coordinates that keep turning up to the outer sphere are no product coordinates for the
annulus over the round circle. -/
theorem not_isAnnulusChart_turnedHigh :
    ¬ (BallCobordism.radial Knot.unknot).IsAnnulusChart (turnedShell highAngle) := by
  intro h
  obtain ⟨-, -, -, -, -, -, ε, hε, hc⟩ := h
  obtain ⟨t, ht0, htε, ht1⟩ : ∃ t : ℝ, 7 / 10 ≤ t ∧ 1 - ε < t ∧ t < 1 :=
    ⟨1 - min ε (3 / 10) / 2,
      by linarith [min_le_right ε (3 / 10), lt_min hε (by norm_num : (0 : ℝ) < 3 / 10)],
      by linarith [min_le_left ε (3 / 10)],
      by linarith [lt_min hε (by norm_num : (0 : ℝ) < 3 / 10)]⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, ht1.le⟩
  have hu1 : (1 / 2 + 1 / 2 * t) ^ 2 < 1 := by nlinarith
  have hu2 : 6 / 10 < (1 / 2 + 1 / 2 * t) ^ 2 := by nlinarith
  have hst := Real.smoothTransition.le_one (4 * ((1 / 2 + 1 / 2 * t) ^ 2 - 6 / 10))
  have hst' : 0 < Real.smoothTransition (4 * ((1 / 2 + 1 / 2 * t) ^ 2 - 6 / 10)) :=
    Real.smoothTransition.pos_of_pos (by linarith)
  have h0 : 0 < highAngle ((1 / 2 + 1 / 2 * t) ^ 2) := by
    rw [highAngle]
    exact mul_pos (by linarith) hst'
  have h1 : highAngle ((1 / 2 + 1 / 2 * t) ^ 2) ≤ 1 := by
    rw [highAngle]
    exact mul_le_one₀ (by linarith) hst'.le hst
  refine turned_notMem_annulus ht h0 h1 (((hc _ t ht).2 htε).2
      (mem_iUnion.2 ⟨0, 0, (((turnedShell_props highAngle_props).2.2.2.2.1 _).2.trans
        (BallCobordism.radialCollar_one_stereoInv Knot.unknot 0 0)).symm⟩))

/-- In the radial coordinates the radial cylinder is the product cobordism, with its orientation. -/
theorem isCobordismInCoordinates_radial :
    (BallCobordism.radial Knot.unknot).IsCobordismInCoordinates
      (fun q => retract (((1 + q.2) / 2) • (q.1 : EuclideanSpace ℝ (Fin 4)))) Knot.stereoInv
      (Knot.LinkCobordism.cylinder Knot.unknot) :=
  (BallCobordism.isStandard_radial Knot.unknot).2.2.2

/-- In the radial coordinates the cylinder over a link tilted more the higher it is, is the track
of the turned link, from the link at the inner sphere to the turned link at the outer one. -/
theorem isCobordismInCoordinates_tilted :
    (BallCobordism.tilted Knot.unknot).IsCobordismInCoordinates
      (fun q => retract (((1 + q.2) / 2) • (q.1 : EuclideanSpace ℝ (Fin 4)))) Knot.stereoInv
      (PlaneTurn.track Knot.unknot) :=
  (BallCobordism.isStandard_tilted Knot.unknot).2.2.2

/-- That track is not symmetric in the height: it passes over a point at the top and not at the
bottom. -/
theorem track_unknot_asymmetric : ∃ x, (x, (1 : ℝ)) ∈ (PlaneTurn.track Knot.unknot).carrier ∧
    (x, (0 : ℝ)) ∉ (PlaneTurn.track Knot.unknot).carrier := by
  refine ⟨PlaneTurn.family Knot.unknot 1 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩, fun h => ?_⟩
  obtain ⟨i, s, h⟩ := mem_iUnion.1 h
  obtain rfl := Subsingleton.elim i 0
  have h2 : PlaneTurn.family Knot.unknot 0 0 s 2 = PlaneTurn.family Knot.unknot 1 0 0 2 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  rw [PlaneTurn.family_apply, PlaneTurn.family_apply, PlaneTurn.angle_of_le (t := 0) (by norm_num),
    PlaneTurn.angle_of_ge (t := 1) (by norm_num), PlaneTurn.turn_zero, PlaneTurn.turn_apply,
    show Knot.unknot 0 s = !₂[Real.cos s, Real.sin s, 0] from rfl,
    show Knot.unknot 0 0 = !₂[Real.cos 0, Real.sin 0, 0] from rfl] at h2
  simp at h2
  exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])).ne' h2.symm

/-- Read through a reflected projection, or upside down, the empty surface is no cobordism of
`ℝ³`: the coordinates must be those of the annulus and the projection a chart. -/
theorem not_isCobordismInCoordinates_reflected :
    ¬ emptyCobordism.IsCobordismInCoordinates shell (fun x => Knot.stereoInv (-x))
        (Knot.LinkCobordism.cylinder noLink3) ∧
      ¬ emptyCobordism.IsCobordismInCoordinates (fun q => shell (q.1, 1 - q.2)) Knot.stereoInv
        (Knot.LinkCobordism.cylinder noLink3) :=
  ⟨fun h => h.2.1.elim fun q hq => not_isSphereChart_reflected q hq.1,
    fun h => not_isAnnulusChart_upsideDown h.1⟩

/-- The coordinates determine the cobordism on the slab. -/
theorem carrier_eq_of_isCobordismInCoordinates {X Y : BallLink} {f : BallCobordism X Y}
    {Θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Y.space}
    {τ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) Y.numComponents}
    {S S' : Knot.LinkCobordism K K'} (h : f.IsCobordismInCoordinates Θ τ S)
    (h' : f.IsCobordismInCoordinates Θ τ S') : S.surface = S'.surface := by
  ext ⟨x, t⟩
  exact and_congr_left fun ht => (h.2.2.2.2.1 x t ht).trans (h'.2.2.2.2.1 x t ht).symm

/-- A positive basis of a surface is not positive in the other order. -/
theorem swap_notMem_frames {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] (S : OrientedSurface I W)
    {p : TangentBundle I W × TangentBundle I W} (hp : p ∈ S.frames) : p.swap ∉ S.frames := by
  obtain ⟨S', _, _, _, _, _, oS, ι, -, hinj, hd, -, -, hF⟩ := S.exists_parametrization'
  rw [hF] at hp ⊢
  obtain ⟨s, b, hb, rfl⟩ := hp
  rintro ⟨t, c, hc, e⟩
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e
  obtain ⟨e0, e1⟩ := e
  obtain rfl : s = t := hinj (congrArg Bundle.TotalSpace.proj e0)
  have h0 : b 1 = c 0 := hd s (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e0).2)
  have h1 : b 0 = c 1 := hd s (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e1).2)
  have hpos : 0 < b.det c := (b.orientation_eq_iff_det_pos c).1 (hb.trans hc.symm)
  rw [Basis.det_apply, Matrix.det_fin_two] at hpos
  simp only [Basis.toMatrix_apply, ← h0, ← h1, Basis.repr_self] at hpos
  norm_num at hpos

/-- The differential of a map of the plane after an exchange of the two parameters. -/
theorem mfderiv_comp_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] (F : ℝ × ℝ → W) (v w : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I (F ∘ Prod.swap) v.swap w : E) = mfderiv 𝓘(ℝ, ℝ × ℝ) I F v w.swap := by
  have hs (u : ℝ × ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Prod.swap u
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt
  by_cases h : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I F v
  · rw [(HasMFDerivAt.comp v.swap (g := F) h.hasMFDerivAt (hs v.swap)).mfderiv]
    rfl
  · have h' : ¬ MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (F ∘ Prod.swap) v.swap := fun h' =>
      h (h'.comp v (hs v).mdifferentiableAt)
    rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt h']
    rfl

/-- The coordinates determine the orientation of the cobordism: a positive chart of it is not
positive, with its parameters exchanged, for any cobordism that is the same surface in them. -/
theorem not_isPositiveChart_swap {X Y : BallLink} {f : BallCobordism X Y}
    {Θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Y.space}
    {τ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) Y.numComponents}
    {S S' : Knot.LinkCobordism K K'} (h : f.IsCobordismInCoordinates Θ τ S)
    (h' : f.IsCobordismInCoordinates Θ τ S') {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hφ : Knot.IsPositiveChart S.carrier S.coframe V φ)
    {v : ℝ × ℝ} (hv : v ∈ V) (ht : (φ v).2 ∈ Ioo (0 : ℝ) 1) :
    ¬ Knot.IsPositiveChart S'.carrier S'.coframe (Prod.swap ⁻¹' V) (φ ∘ Prod.swap) := by
  intro hφ'
  have e := mfderiv_comp_swap (I := 𝓡∂ 4) (fun w => Θ (τ (φ w).1, (φ w).2)) v
  have h2 := h'.2.2.2.2.2 _ _ hφ' v.swap (by simpa using hv) (by simpa using ht)
  let p (a b : EuclideanSpace ℝ (Fin 4)) :
      TangentBundle (𝓡∂ 4) Y.space × TangentBundle (𝓡∂ 4) Y.space :=
    (⟨Θ (τ (φ v).1, (φ v).2), a⟩, ⟨Θ (τ (φ v).1, (φ v).2), b⟩)
  refine swap_notMem_frames _ (h.2.2.2.2.2 V φ hφ v hv ht) ?_
  show p _ _ ∈ _
  exact (congrArg₂ p (e (0, 1)) (e (1, 0))) ▸ h2

/-- The coordinates determine the links at both ends of the cobordism, with their parameters. -/
theorem ends_eq_of_isCobordismInCoordinates {X Y : BallLink} {f : BallCobordism X Y}
    {Θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Y.space}
    {τ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {K L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    {K' L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) Y.numComponents}
    {S : Knot.LinkCobordism K K'} {T : Knot.LinkCobordism L L'}
    (h : f.IsCobordismInCoordinates Θ τ S) (h' : f.IsCobordismInCoordinates Θ τ T) :
    K = L ∧ K' = L' := by
  obtain ⟨q, hq, -⟩ := h.2.1
  have key {x y : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
      (e : Θ (τ x, t) = Θ (τ y, t)) : x = y :=
    hq.2.1 (congrArg Prod.fst (h.1.2.1 ⟨mem_univ _, ht⟩ ⟨mem_univ _, ht⟩ e))
  exact ⟨Knot.Link.ext fun i s => key (by simp) ((h.2.2.1 i s).trans (h'.2.2.1 i s).symm),
    Knot.Link.ext fun i s => key (by simp) ((h.2.2.2.1 i s).trans (h'.2.2.2.1 i s).symm)⟩

end FoamCat.Coordinates.Sanity

end
