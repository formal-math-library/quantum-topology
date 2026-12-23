import Canon.Bridge.Proofs.Slope.RaySurface
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.StateSlope

/-!
# State surfaces are boundary π₁-injective

The surface of the all-`A` state of an `A`-adequate knot diagram with crossings is, in the exterior
of a preferred tube in whose discs it is a ray, an essential surface of slope `-2 c₋` that is
boundary π₁-injective.

## Main results

* `Canon.StateSurface.Crossings.exists_rayTube`.
-/

noncomputable section

open Set Filter Topology
open scoped Real

namespace Canon.StateSurface.Crossings

variable {D : LinkDiagram} {K : Knot} (X : Crossings D K.1)

include X in
/-- About the knot of an `A`-adequate diagram with crossings there is a preferred tube `τ` in whose
discs the all-`A` state surface is a ray, and what it leaves in the exterior has boundary slope
`-2 c₋` and is boundary π₁-injective. -/
theorem exists_rayTube [Nonempty (Fin D.numCrossings)]
    (hP : D.toUnorientedDiagram.IsPlanar) (hA : D.toUnorientedDiagram.IsAAdequate)
    (hconn : D.toUnorientedDiagram.IsConnected) :
    ∃ (τ : SolidTorus → SphereThree) (F : Circle × ℂ → SphereThree) (hτ : IsTube τ),
      IsOrientationPreservingTube τ ∧ IsSeifertFramed τ ∧ tubeCore τ = K.1.sphereImage ∧
      IsOpenEmbedding F ∧ (∀ p : SolidTorus, τ p = F (p.1, p.2)) ∧
      (∀ (z : Circle) (w : ℂ), ‖w‖ < 2 →
        (F (z, w) ∈ planeHeightToSphere '' X.stateSurface ↔
          w = ‖w‖ * ((z ^ (D.writhe + -(D.numCrossings : ℤ)) : Circle) : ℂ))) ∧
      HasBoundarySlope hτ (Subtype.val ⁻¹' (planeHeightToSphere '' X.stateSurface))
          (Slope.ofRat (((-2 * (D.numNegative : ℤ) : ℤ) : ℚ) : OnePoint ℚ)) ∧
      IsBoundaryPi1Injective
        (Subtype.val ⁻¹' (planeHeightToSphere '' X.stateSurface) : Set (knotExterior τ)) := by
  have : Subsingleton (Fin K.1.numComponents) := by
    rw [show K.1.numComponents = 1 from K.2]; infer_instance
  have hfree : ∀ i, ∃ x, X.comp x = i :=
    fun i => ⟨(Classical.arbitrary _, true), Subsingleton.elim _ _⟩
  have hpc := X.isPathConnected_openStateSurface hfree hA hconn
  obtain ⟨δ, ⟨⟨e, he, hsweep, hdeg⟩, heven⟩, hδ⟩ := (((X.eventually_exists_sweep hfree).and
    (X.eventually_map_loop_eq_one hfree (X.stateCircle_cornerSlot_ne hfree hA) hpc)).and
      self_mem_nhdsWithin).exists
  have hδ : (0 : ℝ) < δ := hδ
  -- the directions turn once back for each crossing
  set d : ℤ := -(D.numCrossings : ℤ)
  obtain ⟨η, hη⟩ := hdeg 1 one_pos
  let u₀ : C(Circle, Circle) := ⟨fun z => Circle.exp (η z) * z ^ d, by fun_prop⟩
  have hd : (⟨fun z => z ^ d, by fun_prop⟩ : C(Circle, Circle)).Homotopic u₀ :=
    ⟨{  toFun := fun p => Circle.exp ((p.1 : ℝ) * η p.2) * p.2 ^ d
        continuous_toFun := by fun_prop
        map_zero_left := fun z => by simp
        map_one_left := fun z => by simp [u₀] }⟩
  -- the tube in whose discs the surface is a ray
  obtain ⟨ε, hε, hN⟩ := Metric.continuousAt_iff.1
    (slopeGauge.continuous.continuousAt (x := (0 : ℂ))) (min δ (1 / 2)) (lt_min hδ one_half_pos)
  obtain ⟨f, -, hsmall, hf0, ⟨δ', hδ', rfl⟩, hdir, hf, τ, hτf, hτ, ho, hsf, hK⟩ :=
    X.exists_seifertTube_straight slopeGauge he one_pos (u₀ := u₀) (fun z => (hη z).symm) hd
      (lt_min hε hδ)
  set f := slopeGauge.straightening e δ' (-D.writhe - d) with hfdef
  have hgauge : ∀ p, slopeGauge (f p).2 ≤ min δ (1 / 2) := fun p => by
    have h := hN (x := (f p).2) (by simpa using (hsmall p).2.trans_le (min_le_left _ _))
    rw [Real.dist_eq, slopeGauge.map_zero, sub_zero] at h
    exact (le_abs_self _).trans h.le
  let u : C(Circle, Circle) := ⟨fun z => z ^ (D.writhe + d), by fun_prop⟩
  have hray : ∀ (z : Circle) (w : ℂ), ‖w‖ < 2 →
      (toSphereThree (X.ribbonMap (f (z, w))) ∈ planeHeightToSphere '' X.stateSurface ↔
        w = ‖w‖ * (u z : ℂ)) := by
    intro z w _
    have hT : toSphereThree (X.ribbonMap (f (z, w))) ∈ planeHeightToSphere '' X.stateSurface ↔
        f (z, w) ∈ X.sweptSet :=
      ⟨fun ⟨q, hq, e⟩ => by
        show planeHeightHomeomorph.symm _ ∈ X.stateSurface
        rw [← toSphereThree_injective e, planeHeightHomeomorph.symm_apply_apply]
        exact hq,
      fun h => ⟨_, h, congrArg toSphereThree (planeHeightHomeomorph.apply_symm_apply _)⟩⟩
    rw [hT]
    rcases eq_or_ne w 0 with rfl | hw
    · simp [hf0, X.zero_mem_sweptSet hfree]
    obtain ⟨hne, hiff⟩ := hdir z w hw
    have hfw : f (z, w) = (z, (f (z, w)).2) := Prod.ext (hsmall (z, w)).1 rfl
    conv_lhs => rw [hfw]
    rw [hsweep z _ hne ((hgauge (z, w)).trans (min_le_left _ _)), hiff, ← Circle.coe_inj,
        Gauge.coe_direction hw,
      div_eq_iff (by simpa using hw), mul_comm]
    exact Iff.rfl
  refine ⟨τ, fun p => toSphereThree (X.ribbonMap (f p)), hτ, ho, hsf, hK, hf, hτf, ?_⟩
  refine ⟨hray, ?_⟩
  have hslope := hasBoundarySlope_and_isBoundaryPi1Injective_of_ray (K := K)
    (X.isCompact_stateSurface hfree) hτ hK hf hτf (m := D.writhe + d) (u := u) (.refl _) hray
    (fun q hq => X.exists_flatChart hfree hq) hpc
    (X.injective_map_openSurfaceMap hfree hP hA hconn) ?hmer ?heven
  case hmer =>
    exact X.eq_zero_of_straightened_meridian hfree hP hA hconn (min_le_right δ (1 / 2))
      (fun z x hx h => hsweep z x hx (h.trans (min_le_left _ _))) hδ' _ hgauge hf hτf hK
      (u := u) (fun z => by simp [u, add_comm]) hray
  case heven =>
    refine fun z ℓ hℓ φ => heven z ℓ (fun t => ?_) φ
    refine ⟨(f (Circle.exp (2 * π * t), u (Circle.exp (2 * π * t)))).2,
      (hsmall _).2.trans_le (min_le_right _ _), ?_⟩
    refine toSphereThree_injective ((hℓ t).trans ?_)
    rw [hτf]
    exact congrArg (fun p => toSphereThree (X.ribbonMap p)) (Prod.ext (hsmall _).1 rfl)
  have hm : D.writhe + d = -2 * (D.numNegative : ℤ) := by
    have h : (D.numPositive : ℤ) + D.numNegative = D.numCrossings := by
      exact_mod_cast D.numPositive_add_numNegative
    simp only [d, LinkDiagram.writhe_eq_sub]
    linarith
  rw [← hm]
  exact hslope

end Canon.StateSurface.Crossings

end
