/-
Tests for the unknot of the 3-sphere.
-/
import Canon.Knot.SphereUnknot
import Canon.Knot.Tame
import Canon.Knot.Ambient
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Knot.Peripheral
import Canon.Manifold3.DehnSurgeryAlong
import Canon.Surface.Curve
import Canon.Lemmas.Knot.OpenBook
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.StandardTube
import Canon.Lemmas.Knot.StandardTubeExterior
import Canon.Lemmas.Knot.TameOfTube
import Canon.Lemmas.Knot.SphereTrefoil
import Canon.Lemmas.Knot.RoundCircle
import Canon.Lemmas.Knot.SolidTorusOpen
import Canon.Lemmas.Surgery.UnknotTubeSurgery
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Mathlib.Topology.Separation.Connected

/-!
# Tests for `Knot.sphereUnknot`

Values (the four coordinate axes), the link with the parametrised unknot of `ℝ³` and with the
great circle of the lemma library, properties that single out the trivial knot (it is a tame
simple closed curve, it bounds a disc, its complement is an open solid torus with infinite cyclic
fundamental group, the exterior of a tube is a solid torus), the surgeries along it (the slopes
`μ + q λ` give the 3-sphere, the slope `p μ + q λ` a space whose first homology group is cyclic
of order `|p|`), non-examples (finite sets, a
great 2-sphere and the trefoil on the Clifford torus are not equivalent to it), and the
independence of the choice of the circle (every round circle of the 3-sphere is equivalent to it).
-/

namespace Knot

open Metric

/-- Value. The point `(1, 0, 0, 0)` lies on the unknot. -/
theorem single_zero_mem_sphereUnknot :
    (⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      sphereUnknot := by
  constructor <;> simp

/-- Value. The point `(0, 1, 0, 0)` lies on the unknot. -/
theorem single_one_mem_sphereUnknot :
    (⟨EuclideanSpace.single 1 (1 : ℝ), by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      sphereUnknot := by
  constructor <;> simp

/-- Value. The point `(0, 0, 1, 0)` does not lie on the unknot. -/
theorem single_two_notMem_sphereUnknot :
    (⟨EuclideanSpace.single 2 (1 : ℝ), by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉
      sphereUnknot := by
  intro h
  have h2 := h.1
  simp at h2

/-- Value. The point `(0, 0, 0, 1)`, the pole of the stereographic projection, does not lie on
the unknot. -/
theorem single_three_notMem_sphereUnknot :
    (⟨EuclideanSpace.single 3 (1 : ℝ), by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉
      sphereUnknot := by
  intro h
  have h2 := h.2
  simp at h2

/-- Property. The unknot is the axis of the open book of the 3-sphere. -/
theorem sphereUnknot_eq_axis : sphereUnknot = OpenBook.axis :=
  Set.ext fun _ => OpenBook.mem_axis_iff.symm

/-- Property. The unknot is the great circle whose complement is studied in the lemma library. -/
theorem sphereUnknot_eq_greatCircle : sphereUnknot = Sphere3.greatCircle := rfl

/-- Property. The unknot is the set of the points `(cos t, sin t, 0, 0)`. -/
theorem mem_sphereUnknot_iff_exists_cos_sin (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ sphereUnknot ↔
      ∃ t : ℝ, (x : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0] := by
  rw [sphereUnknot_eq_axis]
  exact OpenBook.mem_axis_iff_exists

/-- Property. The unknot of `ℝ³`, the unit circle of the plane `z = 0`, is carried by the inverse
stereographic projection onto the unknot of the 3-sphere. -/
theorem carrier_toSphere_unknot_eq_sphereUnknot : unknot.toSphere.carrier = sphereUnknot := by
  ext x
  rw [mem_sphereUnknot_iff_exists_cos_sin]
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨t, Link.coe_unknot_toSphere_apply i t⟩
  · rintro ⟨t, ht⟩
    exact ⟨0, t, Subtype.ext ((Link.coe_unknot_toSphere_apply 0 t).trans ht.symm)⟩

/-- Property. The unknot is the equator of the equator: the image, under the inclusion of the
equatorial plane `(a, b, c) ↦ (a, b, c, 0)`, of the equator `c = 0` of the unit sphere of `ℝ³`. -/
theorem sphereUnknot_eq_equator_of_equator :
    sphereUnknot = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (y : EuclideanSpace ℝ (Fin 3)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) =
        !₂[(y : EuclideanSpace ℝ (Fin 3)) 0, (y : EuclideanSpace ℝ (Fin 3)) 1,
          (y : EuclideanSpace ℝ (Fin 3)) 2, 0]} := by
  ext x
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨⟨!₂[(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1, 0], ?_⟩,
      by simp, ?_⟩
    · have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.1 x.2]; norm_num
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, h2, h3] at hx
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp
      simpa using hx
    · ext i
      fin_cases i <;> simp [h2, h3]
  · rintro ⟨y, hy, hx⟩
    exact ⟨by simp [hx, hy], by simp [hx]⟩

/-- Property (the cone on the standard unknot). The cone of the unknot with vertex the origin is
the flat unit disc of the plane of the first two coordinates, properly embedded in the 4-ball. -/
theorem cone_sphereUnknot_eq_disc :
    {v : EuclideanSpace ℝ (Fin 4) | ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ x ∈ sphereUnknot,
        v = r • (x : EuclideanSpace ℝ (Fin 4))} =
      {v | ‖v‖ ≤ 1 ∧ v 2 = 0 ∧ v 3 = 0} := by
  ext v
  constructor
  · rintro ⟨r, hr, x, hx, rfl⟩
    refine ⟨?_, by simp [hx.1], by simp [hx.2]⟩
    rw [norm_smul, mem_sphere_zero_iff_norm.1 x.2, Real.norm_of_nonneg hr.1, mul_one]
    exact hr.2
  · rintro ⟨hv, h2, h3⟩
    rcases eq_or_ne v 0 with rfl | h0
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, _, single_zero_mem_sphereUnknot, by simp⟩
    · refine ⟨‖v‖, ⟨norm_nonneg v, hv⟩, ⟨‖v‖⁻¹ • v, ?_⟩, ⟨by simp [h2], by simp [h3]⟩, ?_⟩
      · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
      · simp [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0)]

/-- Property. The unknot is a closed subset of the 3-sphere. -/
theorem isClosed_sphereUnknot : IsClosed sphereUnknot := by
  rw [sphereUnknot_eq_axis]
  exact OpenBook.isClosed_axis

/-- Property. The standard tube of the great circle maps the core circle of the solid torus onto
the unknot. -/
theorem image_sphereTube_core_eq_sphereUnknot :
    sphereTube '' {p | (p.2 : ℂ) = 0} = sphereUnknot := by
  ext x
  rw [mem_sphereUnknot_iff_exists_cos_sin]
  have key : (x : EuclideanSpace ℝ (Fin 4)) ∈
      (fun p => (sphereTube p : EuclideanSpace ℝ (Fin 4))) '' {p | (p.2 : ℂ) = 0} ↔
      x ∈ sphereTube '' {p | (p.2 : ℂ) = 0} := by
    constructor
    · rintro ⟨p, hp, hpx⟩
      exact ⟨p, hp, Subtype.ext hpx⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  rw [← key, coe_sphereTube_image_core]
  simp only [Set.mem_range]
  exact ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩

/-- Example. The unknot is a tame knot: it is the core of a tube. -/
theorem sphereUnknot_isTame : IsTame sphereUnknot :=
  IsTame.of_isEmbedding (continuous_sphereTube.isClosedEmbedding injective_sphereTube).isEmbedding
    image_sphereTube_core_eq_sphereUnknot

/-- Example. The unknot is a simple closed curve in the 3-sphere. -/
theorem isSimpleClosedCurve_sphereUnknot : Surface.IsSimpleClosedCurve sphereUnknot := by
  have hc : Continuous fun z : Circle => sphereTube (z, ⟨0, by simp⟩) :=
    continuous_sphereTube.comp (continuous_id.prodMk continuous_const)
  have hi : Function.Injective fun z : Circle => sphereTube (z, ⟨0, by simp⟩) := fun z z' h =>
    (Prod.ext_iff.1 (injective_sphereTube h)).1
  refine ⟨_, (hc.isClosedEmbedding hi).isEmbedding, ?_⟩
  rw [← image_sphereTube_core_eq_sphereUnknot]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, rfl, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, congrArg sphereTube (Prod.ext rfl (Subtype.ext (Eq.symm hp)))⟩

/-- Property. The unknot bounds a disc in the 3-sphere: a page of the open book. -/
theorem boundsDisk_sphereUnknot : Surface.BoundsDisk sphereUnknot := by
  have hc : Continuous (OpenBook.lift 1) :=
    OpenBook.continuous_lift.comp (Continuous.prodMk continuous_const continuous_id)
  have hi : Function.Injective (OpenBook.lift 1) := fun w w' h => by
    apply Subtype.ext
    rw [← OpenBook.z₁_lift 1 w, ← OpenBook.z₁_lift 1 w', h]
  refine ⟨OpenBook.lift 1, (hc.isClosedEmbedding hi).isEmbedding, ?_⟩
  rw [sphereUnknot_eq_axis]
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (OpenBook.lift_mem_axis_iff 1 w).2 hw
  · intro hx
    exact ⟨⟨OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4)),
      mem_closedBall_zero_iff.2 (OpenBook.norm_z₁_le x)⟩, OpenBook.mem_axis_iff_norm_z₁.1 hx,
      OpenBook.lift_z₁ (OpenBook.axis_subset_page 1 hx)⟩

/-- Property. The complement of the unknot is an open solid torus: it is homeomorphic to the
product of the circle and the open unit disc. -/
theorem nonempty_compl_sphereUnknot_homeomorph :
    Nonempty (↥(sphereUnknotᶜ) ≃ₜ Circle × ball (0 : ℂ) 1) :=
  ⟨(Homeomorph.setCongr (congrArg compl sphereUnknot_eq_axis)).trans OpenBook.homeomorph⟩

/-- Property. The fundamental group of the complement of the unknot is infinite cyclic, at every
base point. -/
theorem nonempty_fundamentalGroup_compl_sphereUnknot_mulEquiv (x : ↥(sphereUnknotᶜ)) :
    Nonempty (FundamentalGroup ↥(sphereUnknotᶜ) x ≃* Multiplicative ℤ) :=
  ⟨Sphere3.fundamentalGroupGreatCircleCompl x⟩

/-- Property (Kegel, Example 3.2). The unknot has a tube whose exterior, the complement of the
open tube, is again a solid torus. -/
theorem exists_tube_exterior_homeomorph_solidTorus :
    ∃ ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsEmbedding ν ∧ ν '' {p | (p.2 : ℂ) = 0} = sphereUnknot ∧
        Nonempty (↥((ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ) ≃ₜ Circle × closedBall (0 : ℂ) 1) :=
  ⟨sphereTube, (continuous_sphereTube.isClosedEmbedding injective_sphereTube).isEmbedding,
    image_sphereTube_core_eq_sphereUnknot, nonempty_sphereTube_exterior_homeomorph⟩

/-- Value (Kegel, Example 3.2 and Remark 3.3: surgeries along the unknot). The unknot has a tube
`ν`, with meridian `μ : u ↦ ν (1, u)` and longitude `λ : u ↦ ν (u, 1)`, such that: the Dehn
surgery along `ν` with slope `μ + q λ` gives exactly the spaces homeomorphic to the 3-sphere, for
every integer `q` (for `q = 0` this is the trivial surgery, which glues the tube back); the
surgery with slope `p μ + q λ` gives the 3-sphere exactly for `p = ± 1`; and the first integral
homology group of every space obtained by the surgery with slope `p μ + q λ` is cyclic of order
`|p|`, infinite cyclic for `p = 0`. -/
theorem exists_isTube_sphereUnknot_isDehnSurgeryAlong :
    ∃ ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsTube sphereUnknot ν ∧
      (∀ (q : ℤ) (W : Type) [TopologicalSpace W], Manifold3.IsDehnSurgeryAlong ν 1 q W ↔
        Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ W)) ∧
      (∀ p q : ℤ, Manifold3.IsDehnSurgeryAlong ν p q
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔ p = 1 ∨ p = -1) ∧
      ∀ (p q : ℤ) (W : Type) [TopologicalSpace W], Manifold3.IsDehnSurgeryAlong ν p q W →
        Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of W)) ≃ₗ[ℤ] ZMod p.natAbs) := by
  have hemb := Surgery.Unknot.isEmbedding_radialTube
  have hopen : IsOpen (Surgery.Unknot.radialTube '' {x | ‖(x.2 : ℂ)‖ < 1}) :=
    isOpen_image_openSolidTorus_of_chartedSpace hemb.continuous hemb.injective
  refine ⟨Surgery.Unknot.radialTube, Surgery.Unknot.isTube_radialTube, fun q W _ => ⟨fun h => ?_,
    fun h => ?_⟩, fun p q => ⟨fun h => ?_, fun h => ?_⟩, fun p q W _ h => ?_⟩
  · exact (Surgery.Unknot.exists_isDehnFilling_radialTube_one_int_iff q W).1 h.2.2.2
  · exact ⟨hemb, hopen, isCoprime_one_left,
      (Surgery.Unknot.exists_isDehnFilling_radialTube_one_int_iff q W).2 h⟩
  · exact (Surgery.Unknot.exists_isDehnFilling_radialTube_sphere_iff p q).1 h.2.2.2
  · refine ⟨hemb, hopen, ?_, (Surgery.Unknot.exists_isDehnFilling_radialTube_sphere_iff p q).2 h⟩
    rcases h with rfl | rfl
    · exact isCoprime_one_left
    · exact isCoprime_one_left.neg_left
  · exact Surgery.Unknot.nonempty_homologyOne_linearEquiv_of_isDehnFilling_radialTube h.2.2.2
      (LinearEquiv.refl ℤ ℤ)

/-- Property. The complement of the unknot is connected. -/
theorem isPreconnected_compl_sphereUnknot : IsPreconnected (sphereUnknotᶜ) := by
  obtain ⟨e⟩ := nonempty_compl_sphereUnknot_homeomorph
  have h1 : PreconnectedSpace (ball (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_ball (0 : ℂ) 1).isPreconnected
  have h2 : PreconnectedSpace ↥(sphereUnknotᶜ) :=
    e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  exact isPreconnected_iff_preconnectedSpace.2 h2

/-- Property. The unknot is connected. -/
theorem isConnected_sphereUnknot : IsConnected sphereUnknot := by
  obtain ⟨γ, hγ, hr⟩ := isSimpleClosedCurve_sphereUnknot
  rw [← hr]
  exact isConnected_range hγ.continuous

/-- Property. The unknot is an infinite set. -/
theorem infinite_sphereUnknot : sphereUnknot.Infinite :=
  IsPreconnected.infinite_of_nontrivial isConnected_sphereUnknot.isPreconnected
    ⟨_, single_zero_mem_sphereUnknot, _, single_one_mem_sphereUnknot, fun h => by
      have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (x : EuclideanSpace ℝ (Fin 4)) 0) h
      simp at h2⟩

/-- Non-example. No finite set of points of the 3-sphere, in particular neither the empty set nor
a pair of antipodal points, is coarsely equivalent to the unknot. -/
theorem not_coarseEquivalent_sphereUnknot_of_finite
    {s : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hs : s.Finite) :
    ¬ CoarseEquivalent sphereUnknot s := by
  rintro ⟨f, rfl⟩
  exact infinite_sphereUnknot (hs.of_finite_image f.injective.injOn)

/-- Non-example. The great 2-sphere cut out by the vanishing of the last coordinate is not
coarsely equivalent to the unknot: its complement is not connected. -/
theorem not_coarseEquivalent_sphereUnknot_greatSphere :
    ¬ CoarseEquivalent sphereUnknot
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} := by
  rintro ⟨f, hf⟩
  have h1 : f '' sphereUnknotᶜ =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}ᶜ := by
    rw [Set.image_compl_eq f.bijective, hf]
  have h2 : IsPreconnected
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}ᶜ) := by
    rw [← h1]
    exact isPreconnected_compl_sphereUnknot.image f f.continuous.continuousOn
  have hc : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 3 := by fun_prop
  have ha : (⟨EuclideanSpace.single 3 (-1 : ℝ), by simp⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}ᶜ) := by
    simp
  have hb : (⟨EuclideanSpace.single 3 (1 : ℝ), by simp⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}ᶜ) := by
    simp
  have h3 := h2.intermediate_value ha hb hc.continuousOn
  have h4 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h5 : (0 : ℝ) ∈ (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 3) ''
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}ᶜ) := by
    apply h3
    simp
  obtain ⟨x, hx, hx0⟩ := h5
  exact hx hx0

/-- Non-example. The trefoil `s ↦ (s², s³) / √2` on the Clifford torus is a tame knot of the
3-sphere that is not coarsely equivalent to the unknot: no homeomorphism of the 3-sphere maps it
onto the unknot, because the fundamental group of its complement is not commutative. -/
theorem isTame_trefoil_and_not_coarseEquivalent_sphereUnknot :
    IsTame {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ s : Circle,
        (⟨x.1 0, x.1 1⟩ : ℂ) = (s : ℂ) ^ 2 / ((Real.sqrt 2 : ℝ) : ℂ) ∧
          (⟨x.1 2, x.1 3⟩ : ℂ) = (s : ℂ) ^ 3 / ((Real.sqrt 2 : ℝ) : ℂ)} ∧
      ¬ CoarseEquivalent {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ s : Circle,
        (⟨x.1 0, x.1 1⟩ : ℂ) = (s : ℂ) ^ 2 / ((Real.sqrt 2 : ℝ) : ℂ) ∧
          (⟨x.1 2, x.1 3⟩ : ℂ) = (s : ℂ) ^ 3 / ((Real.sqrt 2 : ℝ) : ℂ)} sphereUnknot := by
  have hset : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ s : Circle,
      (⟨x.1 0, x.1 1⟩ : ℂ) = (s : ℂ) ^ 2 / ((Real.sqrt 2 : ℝ) : ℂ) ∧
        (⟨x.1 2, x.1 3⟩ : ℂ) = (s : ℂ) ^ 3 / ((Real.sqrt 2 : ℝ) : ℂ)} =
      Set.range SphereTrefoil.curve := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    refine exists_congr fun s => ?_
    constructor
    · rintro ⟨h1, h2⟩
      apply Subtype.ext
      have h1r := congrArg Complex.re h1
      have h1i := congrArg Complex.im h1
      have h2r := congrArg Complex.re h2
      have h2i := congrArg Complex.im h2
      simp only [Complex.div_ofReal_re, Complex.div_ofReal_im] at h1r h1i h2r h2i
      ext i
      fin_cases i <;> simp [SphereTrefoil.curve, SphereTrefoil.pt, h1r, h1i, h2r, h2i]
    · rintro rfl
      constructor <;> apply Complex.ext <;>
        simp [SphereTrefoil.curve, SphereTrefoil.pt, Complex.div_ofReal_re, Complex.div_ofReal_im]
  rw [hset]
  exact ⟨IsTame.of_isEmbedding SphereTrefoil.isEmbedding_tube SphereTrefoil.tube_image_core,
    SphereTrefoil.not_exists_homeomorph_image_range_curve⟩

/-- Property. The choice of the great circle is harmless: the great circle cut out by the
vanishing of the first two coordinates is coarsely equivalent to the unknot. -/
theorem coarseEquivalent_sphereUnknot_dual :
    CoarseEquivalent sphereUnknot
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 1 = 0} := by
  let A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.addRight (2 : Fin 4))
  let f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    A.toHomeomorph.subtype (fun x => by simp)
  refine ⟨f, ?_⟩
  rw [Homeomorph.image_eq_preimage_symm]
  ext x
  have h2 : ((f.symm x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 2
      = (x : EuclideanSpace ℝ (Fin 4)) 0 := by
    simp [f, A]
  have h3 : ((f.symm x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 3
      = (x : EuclideanSpace ℝ (Fin 4)) 1 := by
    simp [f, A]
  change _ ∧ _ ↔ _ ∧ _
  rw [h2, h3]

/-- Property. The choice of the round circle is harmless: every round circle of the 3-sphere, the
circle with centre `c`, `‖c‖ < 1`, and radius `√(1 - ‖c‖²)` in the plane through `c` spanned by an
orthonormal pair `u`, `v` orthogonal to `c`, is the image of the unknot under a homeomorphism of
the sphere, hence coarsely equivalent to it. -/
theorem coarseEquivalent_sphereUnknot_roundCircle {c u v : EuclideanSpace ℝ (Fin 4)}
    (hc : ‖c‖ < 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0)
    (hcu : inner ℝ c u = 0) (hcv : inner ℝ c v = 0) :
    CoarseEquivalent sphereUnknot
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ t : ℝ, (x : EuclideanSpace ℝ (Fin 4)) =
        c + Real.sqrt (1 - ‖c‖ ^ 2) • (Real.cos t • u + Real.sin t • v)} :=
  Sphere3.exists_homeomorph_image_eq_roundCircle hc hu hv huv hcu hcv

/-- Property. In particular every great circle of the 3-sphere, the set of the points
`cos t • u + sin t • v` for an orthonormal pair `u`, `v` of `ℝ⁴`, is coarsely equivalent to the
unknot. -/
theorem coarseEquivalent_sphereUnknot_greatCircle {u v : EuclideanSpace ℝ (Fin 4)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    CoarseEquivalent sphereUnknot
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ t : ℝ, (x : EuclideanSpace ℝ (Fin 4)) = Real.cos t • u + Real.sin t • v} := by
  have h := coarseEquivalent_sphereUnknot_roundCircle (c := 0) (by simp) hu hv huv
    (by simp) (by simp)
  simpa using h

end Knot
