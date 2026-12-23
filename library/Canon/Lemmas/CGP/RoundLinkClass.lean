/-
A cohomology class on the manifold obtained by surgery on the round circle of the cube, with a
given value on the meridians of the circle.
-/
import Canon.Lemmas.CGP.RoundLinkPresentation
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.Manifold3.SurgeryLinkingHomology
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.RibbonGraph.MeridianDisc
import Canon.Lemmas.RibbonGraph.RoundSphere
import Canon.Lemmas.SingularCohomology.EvalLoop

/-!
# A class on the surgery on the round circle

Let `M` be obtained from the 3-sphere by the surgery on the round circle of the cube framed by
its vertical push-offs (`CGP.roundLinkTube`), through a surgery map `φ`.  The winding number
around the round circle is a homomorphism from the group of the knot to the integers; it
vanishes on the parallel of the tube, which is the slope of the surgery, so that it extends to
the fundamental group of `M`.  Hence, for every element `a` of an abelian group `G`, there is a
class of `H¹(M; G)` that takes the value `a` on the image of the boundary of every meridian disc
of the round annulus.

## Main results

* `CGP.exists_homeomorph_sphereChart_eq_roundChart`: a homeomorphism of the 3-sphere carries
  the reading of space through the inverse stereographic projection to the chart
  `RibbonGraphB.roundChart`, hence the round link onto the great circle.
* `CGP.roundWinding`: the winding homomorphism of the round link; it is trivial on the parallel
  of the vertical tube (`CGP.roundWinding_parallel`) and takes the value `1` on the boundary of
  every meridian disc of the round annulus (`CGP.roundWinding_circleLoop_of_isMeridianDisc`).
* `CGP.exists_class_of_isSurgeryMap_roundLinkTube`: the class of `H¹(M; G)` with the value `a`
  on the meridians.
* `CGP.exists_isSurgeryPresentation_roundLinkTube_evalLoop`: a surgery presentation of the
  empty graph by the round annulus, with a class of the complement of the graph that takes the
  value `a` on the meridians of the annulus.
* `CGP.sphereLinkingNumber_corePair_roundLinkTube`: the round circle has linking number `0`
  with its vertical push-off, so that the vertical framing is the zero framing.
* `CGP.nonempty_abelianization_mulEquiv_int_of_isSurgeryMap_roundLinkTube`,
  `CGP.not_simplyConnectedSpace_of_isSurgeryMap_roundLinkTube`: the manifold obtained by the
  surgery has infinite cyclic first homology; it is not the 3-sphere.
* `CGP.half_ne_intCast`: the class of `1/2` in `ℂ/2ℤ` is not the class of an integer.

This file contains lemmas and the auxiliary objects they are about.
-/

universe u

open CategoryTheory Set Metric RibbonGraphB
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace Sphere3

/-- A loop in the complement of the great circle along which the last two coordinates are
constant does not wind around the great circle. -/
theorem groupEquivOfEq_of_forall_coord_eq {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hA : A = greatCircle) {x : ↥(Aᶜ)} (γ : Path x x)
    (h2 : ∀ s, (γ s).1.1 2 = x.1.1 2) (h3 : ∀ s, (γ s).1.1 3 = x.1.1 3) :
    groupEquivOfEq hA x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  set z : ℂ := ⟨x.1.1 2, x.1.1 3⟩ with hz
  have hz0 : z ≠ 0 := by
    intro h
    have hx : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ greatCircle := hA ▸ x.2
    exact hx ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  refine (groupEquivOfEq_eq_iff hA γ (ContinuousMap.const _ (Complex.arg z)) (fun _ => ‖z‖)
    (fun _ => norm_pos_iff.2 hz0) (fun s => ?_) (fun s => ?_) 0).2 (by simp)
  · rw [h2]
    exact (Complex.norm_mul_cos_arg z).symm
  · rw [h3]
    exact (Complex.norm_mul_sin_arg z).symm

end Sphere3

namespace CGP

/-- There is a homeomorphism of the 3-sphere that carries the reading of space through the
inverse stereographic projection to the chart `RibbonGraphB.roundChart`: the extension
`RibbonGraphB.roundHomeomorph` of the similarity `RibbonGraphB.roundScale`. -/
theorem exists_homeomorph_sphereChart_eq_roundChart :
    ∃ ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∀ p : ℝ × ℝ × ℝ, ψ (sphereChart p) = roundChart p :=
  ⟨roundHomeomorph, roundHomeomorph_stereoInv⟩

/-- The round link is the round circle of the cube, read in the 3-sphere, with period `2π`. -/
theorem roundLink_apply (t : ℝ) :
    roundLink 0 t = sphereChart (roundStrand (t / (2 * Real.pi))) := by
  rw [← roundLinkTube.core 0 t]
  have h := roundLinkTube_ofReal 0 t 0
  simpa using h

/-- The points of the round link are the images of the points of the round circle. -/
theorem range_roundLink : range (roundLink 0) = sphereChart '' range roundStrand := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t / (2 * Real.pi), rfl⟩, (roundLink_apply t).symm⟩
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    refine ⟨2 * Real.pi * s, ?_⟩
    rw [roundLink_apply, mul_div_cancel_left₀ _ (by positivity)]

/-- The last two coordinates of the points of the vertical push-off of the round circle, read in
the 3-sphere through the chart `RibbonGraphB.roundChart`, are constant. -/
theorem roundChart_roundStrand_add (t : ℝ) :
    (roundChart (roundStrand t + (1 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) :
        EuclideanSpace ℝ (Fin 4)) 2 = 4 / 9 ∧
      (roundChart (roundStrand t + (1 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) :
        EuclideanSpace ℝ (Fin 4)) 3 = 8 / 9 := by
  have hn : ‖roundScale (roundStrand t + (1 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))‖ ^ 2 = 17 := by
    rw [Knot.norm_sq_eq_sum_three, roundScale, Skein.ofCoords3_apply]
    simp [roundStrand]
    nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * t)]
  have h2 : roundScale (roundStrand t + (1 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) 2 = 4 := by
    rw [roundScale, Skein.ofCoords3_apply]
    simp [roundStrand]
  rw [roundChart, Knot.stereoInv_apply, hn]
  simp only [Matrix.cons_val]
  constructor
  · show 2 * roundScale (roundStrand t + (1 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) 2 / (17 + 1) = 4 / 9
    rw [h2]
    norm_num
  · show ((17 : ℝ) - 1) / (17 + 1) = 8 / 9
    norm_num

/-- The base point `roundLinkTube 0 (0, 1)` of the boundary torus of the vertical tube, as a
point of the complement of the round link. -/
def roundBase : roundLink.complement :=
  ⟨roundLinkTube 0 (0, 1), roundLinkTube.mem_complement 0 0 one_ne_zero⟩

/-- The parallel of the vertical tube of the round link, as a loop of the complement of the
link: `t ↦ roundLinkTube 0 (2πt, 1)`, the vertical push-off of the round circle. -/
def roundParallel : Path roundBase roundBase where
  toFun t := ⟨roundLinkTube 0 (2 * Real.pi * t, 1), roundLinkTube.mem_complement 0 _ one_ne_zero⟩
  continuous_toFun :=
    Continuous.subtype_mk ((roundLinkTube.contMDiff 0).continuous.comp (by fun_prop)) _
  source' := by
    apply Subtype.ext
    simp [roundBase]
  target' := by
    apply Subtype.ext
    have h := roundLinkTube.periodic 0 0 1
    simpa [roundBase] using h

/-- The points of the parallel of the vertical tube. -/
theorem coe_roundParallel (t : I) :
    ((roundParallel t : roundLink.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      roundLinkTube 0 (2 * Real.pi * t, 1) :=
  rfl

section Winding

variable (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  (hψ : ∀ p : ℝ × ℝ × ℝ, ψ (sphereChart p) = roundChart p)

include hψ in
/-- A homeomorphism of the 3-sphere that carries the reading of space through the inverse
stereographic projection to the chart `RibbonGraphB.roundChart` carries the round link onto the
great circle. -/
theorem image_range_roundLink : ψ '' range (roundLink 0) = Sphere3.greatCircle := by
  rw [range_roundLink, image_image, ← roundChart_image_range_roundStrand]
  exact image_congr fun p _ => hψ p

include hψ in
/-- Such a homeomorphism carries the complement of the round link into the complement of the
great circle. -/
theorem apply_notMem_greatCircle (y : roundLink.complement) :
    ψ y ∉ Sphere3.greatCircle := by
  rw [← image_range_roundLink ψ hψ]
  rintro ⟨x, hx, hxy⟩
  have hy : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ (roundLink.complement : Set _) := y.2
  rw [Knot.Tube.coe_complement_eq_compl_range] at hy
  exact hy (ψ.injective hxy ▸ hx)

/-- The map from the complement of the round link to the complement of the great circle induced
by a homeomorphism of the 3-sphere that carries the first onto the second. -/
def roundComplMap : C(roundLink.complement, ↥(Sphere3.greatCircleᶜ)) :=
  ⟨fun y => ⟨ψ y, apply_notMem_greatCircle ψ hψ y⟩,
    Continuous.subtype_mk (ψ.continuous.comp continuous_subtype_val) _⟩

/-- The winding homomorphism of the round link: the integer of a loop of its complement, carried
to the complement of the great circle. -/
def roundWinding (y : roundLink.complement) :
    FundamentalGroup roundLink.complement y →* Multiplicative ℤ :=
  (Sphere3.groupEquivOfEq rfl (roundComplMap ψ hψ y)).toMonoidHom.comp
    (FundamentalGroup.map (roundComplMap ψ hψ) y)

/-- The winding homomorphism on the class of a loop. -/
theorem roundWinding_mk {y : roundLink.complement} (γ : Path y y) :
    roundWinding ψ hψ y (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Sphere3.groupEquivOfEq rfl (roundComplMap ψ hψ y) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γ.map (roundComplMap ψ hψ).continuous))) :=
  rfl

/-- The winding homomorphism does not depend on the base point. -/
theorem roundWinding_transport {y y' : roundLink.complement} (δ : Path y y')
    (g : FundamentalGroup roundLink.complement y) :
    roundWinding ψ hψ y' (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g) =
      roundWinding ψ hψ y g := by
  show Sphere3.groupEquivOfEq rfl _ (FundamentalGroup.map (roundComplMap ψ hψ) y'
    (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g)) = _
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, Sphere3.groupEquivOfEq_transport]
  rfl

/-- The parallel of the vertical tube of the round link does not wind around the link. -/
theorem roundWinding_parallel {y : roundLink.complement} (l : Path y y)
    (hl : ∀ t : I, (l t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      roundLinkTube 0 (2 * Real.pi * t, 1)) :
    roundWinding ψ hψ y (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = 1 := by
  have hpt : ∀ t : I, ((roundComplMap ψ hψ (l t) : ↥(Sphere3.greatCircleᶜ)) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      roundChart (roundStrand t + (1 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) := by
    intro t
    show ψ (l t) = _
    rw [hl, ← Complex.ofReal_one, roundLinkTube_ofReal, hψ, mul_div_cancel_left₀ _ (by positivity)]
  have hy : ∀ i : Fin 4, ((roundComplMap ψ hψ y : ↥(Sphere3.greatCircleᶜ)) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 i =
      (roundChart (roundStrand (0 : I) + (1 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) :
        EuclideanSpace ℝ (Fin 4)) i := by
    intro i
    rw [← hpt 0, l.source]
  rw [roundWinding_mk]
  refine Sphere3.groupEquivOfEq_of_forall_coord_eq rfl _ (fun s => ?_) (fun s => ?_)
  · show ((roundComplMap ψ hψ (l s) : ↥(Sphere3.greatCircleᶜ)) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 2 = _
    rw [hy, hpt, (roundChart_roundStrand_add _).1, (roundChart_roundStrand_add _).1]
  · show ((roundComplMap ψ hψ (l s) : ↥(Sphere3.greatCircleᶜ)) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 3 = _
    rw [hy, hpt, (roundChart_roundStrand_add _).2, (roundChart_roundStrand_add _).2]

/-- The homeomorphism from the complement of the round link onto the complement of the great
circle induced by a homeomorphism of the 3-sphere that carries the first onto the second. -/
def roundComplHomeomorph : roundLink.complement ≃ₜ ↥(Sphere3.greatCircleᶜ) where
  toFun y := roundComplMap ψ hψ y
  invFun z := ⟨ψ.symm z, by
    show ψ.symm z ∈ (roundLink.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    rw [Knot.Tube.coe_complement_eq_compl_range]
    intro hmem
    have h : (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ ψ '' range (roundLink 0) :=
      ⟨_, hmem, ψ.apply_symm_apply _⟩
    rw [image_range_roundLink ψ hψ] at h
    exact z.2 h⟩
  left_inv y := Subtype.ext (ψ.symm_apply_apply _)
  right_inv z := Subtype.ext (ψ.apply_symm_apply _)
  continuous_toFun := (roundComplMap ψ hψ).continuous
  continuous_invFun := Continuous.subtype_mk (ψ.symm.continuous.comp continuous_subtype_val) _

/-- The winding homomorphism of the round link is injective: the group of the round link is
infinite cyclic. -/
theorem roundWinding_injective (y : roundLink.complement) :
    Function.Injective (roundWinding ψ hψ y) :=
  (Sphere3.groupEquivOfEq rfl _).injective.comp
    (FundamentalGroup.map_homeomorph_bijective (roundComplHomeomorph ψ hψ) y).1

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- The boundary of a meridian disc of the round annulus, directed as its parametrization, winds
once around the round link. -/
theorem roundWinding_circleLoop_of_isMeridianDisc (X : C)
    {ρ : Fin (Diagram.roundAnnulus X true).graph.ribbons} {p a b : ℝ × ℝ × ℝ}
    (hd : (Diagram.roundAnnulus X true).IsMeridianDisc ρ p a b)
    (ν : C(Circle, roundLink.complement))
    (hν : ∀ z : Circle, (ν z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      sphereChart (p + (z : ℂ).re • a + (z : ℂ).im • b)) :
    roundWinding ψ hψ (ν 1) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop ν))) = Multiplicative.ofAdd 1 := by
  obtain ⟨μ, hμ, hμ'⟩ : ∃ μ : C(Circle, ↥((roundGraph X true).support)ᶜ),
      (roundGraph X true).IsMeridian ((roundDrawing X true).edge ρ) μ ∧ ∀ z : Circle,
        ((μ z : ↥((roundGraph X true).support)ᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          roundChart (p + (z : ℂ).re • a + (z : ℂ).im • b) :=
    (roundDrawing X true).exists_isMeridian_of_isMeridianDisc (ρ := ρ) hd
      (fun _ _ _ => mem_univ _)
  have h1 := groupEquivOfEq_circleLoop_of_isMeridian X true _ μ hμ
  rw [roundWinding_mk]
  rw [Sphere3.groupEquivOfEq_congr rfl (roundGraph_support X true)
    ((FundamentalGroup.circleLoop ν).map (roundComplMap ψ hψ).continuous)
    (FundamentalGroup.circleLoop μ) (fun s => ?_), h1]
  · rfl
  · show ψ (ν (Circle.exp (2 * Real.pi * s))) = μ (Circle.exp (2 * Real.pi * s))
    rw [hν, hψ, hμ']

end Winding

/-- A point of space off the round circle goes to the complement of the round link. -/
theorem sphereChart_mem_complement_roundLink {q : ℝ × ℝ × ℝ} (hq : q ∉ range roundStrand) :
    sphereChart q ∈ roundLink.complement := by
  rw [Knot.Link.mem_complement]
  intro i t h
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [roundLink_apply] at h
  exact hq ⟨_, sphereChart_injective h⟩

/-- The inverse stereographic projection on `ℝ × ℝ × ℝ` is continuous. -/
theorem continuous_sphereChart : Continuous sphereChart := by
  rw [sphereChart_eq]
  exact Knot.continuous_stereoInv.comp Skein.ofCoords3.continuous

open AlgebraicTopology

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A class with a given value on the meridians of the surgery link.**  Let the manifold `M`
be obtained from the 3-sphere by the surgery on the round circle of the cube framed by its
vertical push-offs, through the surgery map `φ`.  For every element `a` of an abelian group `G`
there is a class of `H¹(M; G)` that takes the value `a` on the image under `φ` of the boundary
of every meridian disc of the round annulus directed as its parametrization.

The winding number around the round circle is a homomorphism from the group of the knot to the
integers which vanishes on the parallel of the tube, the slope of the surgery, so that it
extends to the fundamental group of `M`. -/
theorem exists_class_of_isSurgeryMap_roundLinkTube {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) roundLinkTube 0 1 o φ)
    (X : C) {G : Type*} [AddCommGroup G] (a : G) :
    ∃ w : singularCohomologyB ℤ M G 1,
      ∀ (ρ : Fin (Diagram.roundAnnulus X true).graph.ribbons) (p u v : ℝ × ℝ × ℝ),
        (Diagram.roundAnnulus X true).IsMeridianDisc ρ p u v →
        ∀ μ : C(Circle, M),
          (∀ z : Circle, μ z = φ (sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v))) →
          singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w = a := by
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_sphereChart_eq_roundChart
  have hpcM : PathConnectedSpace M :=
    ((Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).2
      ⟨φ, hφ⟩).pathConnectedSpace_of_sphere
  obtain ⟨hM, -, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue, -, -⟩ := hφ
  have := hM
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hKpc : IsPathConnected
      (roundLink.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [Knot.Tube.coe_complement_eq_compl_range roundLink]
    exact roundLinkTube.isPathConnected_compl_range 0
  have : PathConnectedSpace roundLink.complement := isPathConnected_iff_pathConnectedSpace.1 hKpc
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  -- the parallel of the tube is the slope of the surgery
  have hc : ∀ t : I, ((roundParallel t : roundLink.complement) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      roundLinkTube 0 (((1 : Fin 1 → ℤ) 0 : ℝ) * (2 * Real.pi * t),
        Complex.exp (((0 : Fin 1 → ℤ) 0 : ℂ) * (2 * Real.pi * t) * Complex.I)) := by
    intro t
    rw [coe_roundParallel]
    congr 2
    · simp
    · simp
  -- the homomorphism of the knot group: `a` times the winding number
  let ρ₀ : FundamentalGroup roundLink.complement roundBase →* Multiplicative G :=
    (AddMonoidHom.toMultiplicative (zmultiplesHom G a)).comp (roundWinding ψ hψ roundBase)
  have hρ₀ : ρ₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk roundParallel)) = 1 := by
    show AddMonoidHom.toMultiplicative (zmultiplesHom G a) (roundWinding ψ hψ roundBase _) = 1
    rw [roundWinding_parallel ψ hψ roundParallel coe_roundParallel, map_one]
  obtain ⟨Ψ, hΨ⟩ := Manifold3.SurgeryData.exists_monoidHom_comp_map_eq he.isEmbedding hhs hbh
    hcov hdet hglue roundParallel hc ρ₀ hρ₀
  set f : C(roundLink.complement, M) := ⟨fun y => φ y, he.continuous⟩ with hf
  refine ⟨(singularCohomologyOneEquivHom ℤ M G (f roundBase)).symm
    (MonoidHom.toAdditiveLeft Ψ), ?_⟩
  intro ρ p u v hd μ hμ
  -- the boundary of the disc, in the complement of the round link
  have hdisc : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 →
      p + x • u + y • v ∈ (Diagram.roundAnnulus X true).support → x = 0 ∧ y = 0 := by
    obtain ⟨s, -, -, hd', -⟩ := hd
    exact hd'
  have hmem : ∀ z : Circle, sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v) ∈
      roundLink.complement := by
    intro z
    refine sphereChart_mem_complement_roundLink fun hq => ?_
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have h1 := Circle.normSq_coe z
      rw [Complex.normSq_apply] at h1
      rw [sq, sq]
      exact h1
    have h0 := hdisc _ _ hz.le (by rw [Diagram.roundAnnulus_support]; exact hq)
    rw [h0.1, h0.2] at hz
    norm_num at hz
  let ν : C(Circle, roundLink.complement) :=
    ⟨fun z => ⟨sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v), hmem z⟩,
      Continuous.subtype_mk (continuous_sphereChart.comp (by fun_prop)) _⟩
  obtain rfl : μ = f.comp ν := by
    ext z
    exact hμ z
  let δ : Path (ν 1) roundBase := PathConnectedSpace.somePath _ _
  rw [singularCohomologyB.evalLoop_equivHom_symm (f roundBase) _
    (FundamentalGroup.circleLoop (f.comp ν)) (δ.map f.continuous)]
  show Multiplicative.toAdd (Ψ (FundamentalGroup.fundamentalGroupMulEquivOfPath (δ.map f.continuous)
    (FundamentalGroup.map f (ν 1) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (FundamentalGroup.circleLoop ν)))))) = a
  rw [← FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
  have h1 := DFunLike.congr_fun hΨ (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop ν))))
  rw [MonoidHom.comp_apply] at h1
  rw [h1]
  show Multiplicative.toAdd (AddMonoidHom.toMultiplicative (zmultiplesHom G a)
    (roundWinding ψ hψ roundBase _)) = a
  rw [roundWinding_transport, roundWinding_circleLoop_of_isMeridianDisc ψ hψ X hd ν (fun z => rfl)]
  show (1 : ℤ) • a = a
  rw [one_smul]


/-- **The vertical framing of the round circle is the zero framing.**  The round circle of the
cube, read in the 3-sphere, has linking number `0` with its vertical push-off, the parallel of
the vertical tube: the parallel does not wind around the circle. -/
theorem sphereLinkingNumber_corePair_roundLinkTube :
    (roundLinkTube.corePair 0).sphereLinkingNumber 0 1 = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_sphereChart_eq_roundChart
  have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk roundParallel) = 1 :=
    roundWinding_injective ψ hψ roundBase (by
      rw [roundWinding_parallel ψ hψ roundParallel coe_roundParallel, map_one])
  let Φ : roundLink.complement ≃ₜ ↥(Set.range (roundLink 0))ᶜ :=
    Homeomorph.setCongr (Knot.Tube.coe_complement_eq_compl_range roundLink)
  refine (roundLinkTube.abelianization_parallel_eq_one_iff 0 (roundParallel.map Φ.continuous)
    (fun s => coe_roundParallel s)).1 ?_
  have h2 : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (roundParallel.map Φ.continuous)) =
      FundamentalGroup.map (Φ : C(roundLink.complement, ↥(Set.range (roundLink 0))ᶜ)) roundBase
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk roundParallel)) := rfl
  rw [h2, h1, map_one, map_one]

/-- **The surgery on the round circle with its vertical framing has infinite cyclic first
homology.**  If the map `φ` exhibits `M` as the result of the surgery on the 3-sphere along the
vertical tube of the round circle of the cube with coefficient `0 / 1`, then the abelianised
fundamental group of `M`, at any base point, is infinite cyclic. -/
theorem nonempty_abelianization_mulEquiv_int_of_isSurgeryMap_roundLinkTube {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) roundLinkTube 0 1 o φ) (x : M) :
    Nonempty (Abelianization (FundamentalGroup M x) ≃* Multiplicative ℤ) := by
  have h := hφ.nonempty_abelianization_mulEquiv_zmod x
  rw [sphereLinkingNumber_corePair_roundLinkTube] at h
  exact h

/-- The manifold obtained by the surgery on the round circle with its vertical framing is not
simply connected: it is not the 3-sphere. -/
theorem not_simplyConnectedSpace_of_isSurgeryMap_roundLinkTube {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) roundLinkTube 0 1 o φ) :
    ¬ SimplyConnectedSpace M := by
  intro h
  have h1 := hφ.eq_one_or_eq_neg_one_of_simplyConnectedSpace
  rw [sphereLinkingNumber_corePair_roundLinkTube] at h1
  omega

/-- **A surgery presentation with a link and a class with a given value on its meridians.**
The round annulus of the cube, taken as the surgery link with its vertical framing, is a surgery
presentation of a ribbon graph without ribbons and without points in an oriented 3-manifold
`M`, the result of the surgery on the round circle of the 3-sphere framed by its vertical
push-offs; and for every element `a` of an abelian group `G` there is a class of the first
cohomology of the complement of the graph, with coefficients in `G`, that takes the value `a`
on the image in `M` of the boundary of every meridian disc of the annulus. -/
theorem exists_isSurgeryPresentation_roundLinkTube_evalLoop (X : C) {G : Type*} [AddCommGroup G]
    (a : G) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (T : InManifold C o)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1),
      T.support = ∅ ∧ T.strands = ∅ ∧
        IsSurgeryPresentation roundLinkTube φ (Diagram.roundAnnulus X true)
          (fun _ => (0 : Fin 1)) T ∧
        ∀ (ρ : Fin (Diagram.roundAnnulus X true).graph.ribbons) (p u v : ℝ × ℝ × ℝ),
          (Diagram.roundAnnulus X true).IsMeridianDisc ρ p u v →
          ∀ μ : C(Circle, ↥(T.support)ᶜ),
            (∀ z : Circle, (μ z : M) =
              φ (sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v))) →
            singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w = a := by
  obtain ⟨M, _, _, _, o, φ, T, hT, hP⟩ := exists_isSurgeryPresentation_roundLinkTube X
  obtain ⟨w₀, hw₀⟩ := exists_class_of_isSurgeryMap_roundLinkTube hP.1 X a
  let ι : C(↥(T.support)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨M, inferInstance, inferInstance, inferInstance, o, φ, T,
    singularCohomologyB.map ℤ G 1 ι w₀, hT, T.strands_eq_empty_of_support_eq_empty hT, hP,
    fun ρ p u v hd μ hμ => ?_⟩
  rw [singularCohomologyB.evalLoop_map]
  exact hw₀ ρ p u v hd (ι.comp μ) hμ

/-- The class of `1/2` in `ℂ/2ℤ` is not the class of an integer. -/
theorem half_ne_intCast (k : ℤ) :
    (((1 / 2 : ℂ)) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠
      ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  intro hk
  rw [QuotientAddGroup.eq] at hk
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hk
  have h1 : ((2 * m - k : ℤ) : ℂ) = -(1 / 2 : ℂ) := by
    push_cast
    rw [zsmul_eq_mul] at hm
    linear_combination hm
  have h2 := congrArg Complex.re h1
  rw [Complex.intCast_re] at h2
  have h3 : ((2 * (2 * m - k) : ℤ) : ℝ) = (-1 : ℤ) := by
    push_cast
    rw [show ((2 : ℝ) * m - k) = ((2 * m - k : ℤ) : ℝ) by push_cast; ring, h2]
    norm_num
  have h4 : 2 * (2 * m - k) = -1 := by exact_mod_cast h3
  omega

end CGP
