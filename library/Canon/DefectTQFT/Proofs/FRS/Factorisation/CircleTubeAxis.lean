/-
The classes off the core of a surgery along the tube over a circle that is cut.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube
import Canon.DefectTQFT.Proofs.FRS.Filling.Fitted
import Canon.DefectTQFT.Proofs.RT.Surgery.TradeShift
import Canon.DefectTQFT.Proofs.RT.Surgery.TubeSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Loop.CycleClass
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.SiteClass

/-!
# The axis of the surgery along the tube over a circle

Let a connecting manifold be surgered along the tube over a circle that is cut.  Off the new core
it maps to the region below the double, the longitude of the new tube to a small loop about the
circle, which is null, and the meridian is homologous to the circle pushed up to the double.  So
the values of the classes from the Lagrangian of the double form an axis.

## Main results

* `DefectTQFT.FRS.relationPreimage_circleTube_eq_axis`: the values form an axis.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Function DGGPR Manifold BordismB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- Loops with the same points have the same cycle class. -/
private theorem loopCycleClass_congr {X : Type} [TopologicalSpace X] {x y : X} (p : Path x x)
    (q : Path y y) (h : ∀ t, p t = q t) : Canon.loopCycleClass p = Canon.loopCycleClass q := by
  obtain rfl : x = y := p.source.symm.trans ((h 0).trans q.source)
  rw [Path.ext (funext h)]

/-- Maps that agree along a straight loop of the torus agree on its class. -/
private theorem map_straightClass_congr {X : Type} [TopologicalSpace X]
    (g g' : C(Canon.FlatTorus.Space 2, X)) (v : Fin 2 → ℤ)
    (h : ∀ t, g (Canon.FlatTorus.straightLoop v t) = g' (Canon.FlatTorus.straightLoop v t)) :
    Canon.singularHomologyMap 1 g (Canon.FlatTorus.straightClass v) =
      Canon.singularHomologyMap 1 g' (Canon.FlatTorus.straightClass v) :=
  ((Canon.singularHomologyMap_loopCycleClass g _).trans (loopCycleClass_congr
    ((Canon.FlatTorus.straightLoop v).map g.continuous)
    ((Canon.FlatTorus.straightLoop v).map g'.continuous) h)).trans
    (Canon.singularHomologyMap_loopCycleClass g' _).symm

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ}
  {D : Double X}

/-- The point `1` of the plane is shrunk to a point off the core. -/
private theorem discPoint_one_ne_zero : (discPoint 1 0).1 ≠ 0 := by
  simp [discPoint]

/-- The collar of a circle is continuous near the annulus. -/
private theorem continuousAt_collar (hf : IsCircleCollar X f r) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ equatorialAnnulus r) : ContinuousAt f p := by
  obtain ⟨O, hO, hsub, hs⟩ := hf.contMDiffOn
  exact hs.continuousOn.continuousAt (hO.mem_nhds (hsub hp))

/-- The band over the circle depends continuously on its two coordinates. -/
private theorem continuous_band {Z : Type} [TopologicalSpace Z] (hf : IsCircleCollar X f r)
    {φ : Z → Circle} {a : Z → ℝ} (hφ : Continuous φ) (ha : Continuous a)
    (hlt : ∀ z, |a z| < 2) : Continuous fun z => f (bandPoint r (φ z) (a z)) := by
  refine continuous_iff_continuousAt.2 fun z => ContinuousAt.comp
    (continuousAt_collar hf (bandPoint_mem hf.width (Circle.norm_coe _) (hlt z))) ?_
  exact (Continuous.continuousAt (by unfold bandPoint; fun_prop))

/-- The point of the region of a point of the solid torus depends continuously on it. -/
private theorem continuous_circlePoint {Z : Type} [TopologicalSpace Z]
    (hf : IsCircleCollar X f r) {φ : Z → Circle} {w : Z → ℂ} (hφ : Continuous φ)
    (hw : Continuous w) : Continuous fun z => circlePoint f r D.height (φ z, w z) := by
  have hd : Continuous fun z => discPoint (w z).re (w z).im :=
    contDiff_discPoint.continuous.comp ((Complex.continuous_re.comp hw).prodMk
      (Complex.continuous_im.comp hw))
  have hb := continuous_band hf hφ (continuous_fst.comp hd)
    fun z => ((abs_discPoint_lt (w z).re (w z).im).1).trans (by norm_num)
  exact hb.prodMk ((continuous_snd.comp hd).mul
    (Real.continuous_sqrt.comp (D.isBoundaryDefining.contMDiff.continuous.comp hb)))

/-- **The values of the classes from the Lagrangian form an axis.** -/
theorem relationPreimage_circleTube_eq_axis (hf : IsCircleCollar X f r)
    {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
    {e : W.carrier → X.carrier × ℝ} (he : D.IsConnectingManifold W e)
    {τ : Circle × ℂ → W.carrier} (hτ : ∀ p, e (τ p) = circlePoint f r D.height p)
    (S : RT.TubeSurgery W τ) :
    Canon.relationPreimage (S.manifold.toOther.exteriorRelation
          S.isSurgery.gluing.link.isEmbeddedTubeFamily S.isSurgery.range_subset)
        D.surface.toExtendedSurface.toOther.lagrangian =
        LinearMap.ker (LinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) ∨
      Canon.relationPreimage (S.manifold.toOther.exteriorRelation
          S.isSurgery.gluing.link.isEmbeddedTubeFamily S.isSurgery.range_subset)
        D.surface.toExtendedSurface.toOther.lagrangian =
        LinearMap.ker (LinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) := by
  classical
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.toOther.carrier := this
  let V := S.manifold
  set σ : Fin 1 → Circle × ℂ → V.toOther.carrier :=
    fun _ q => V.toOtherPoint (S.newTube (Canon.discConj q)) with hσ
  -- the two maps and their continuity
  have hemb : Topology.IsEmbedding e :=
    (he.contMDiff.continuous.isClosedEmbedding he.injective).isEmbedding
  have hiemb : Topology.IsEmbedding D.incl :=
    (D.incl.continuous.isClosedEmbedding D.injective_incl).isEmbedding
  have hτc : Continuous τ := by
    rw [hemb.continuous_iff, show e ∘ τ = circlePoint f r D.height from funext hτ]
    exact continuous_circlePoint hf continuous_fst continuous_snd
  have hcore : IsClosed (Canon.coreCircle τ) :=
    (isCompact_range (hτc.comp (by fun_prop))).isClosed
  have hcarry : ∀ x ∉ Canon.coreCircle τ, S.carry x ∉ Canon.coreCircle S.newTube := fun x hx =>
    show S.carry x ∈ (Canon.coreCircle S.newTube)ᶜ from
      S.image_carry ▸ mem_image_of_mem S.carry hx
  have hback : ∀ y ∉ Canon.coreCircle S.newTube, ∃ x ∉ Canon.coreCircle τ, S.carry x = y :=
    fun y hy => S.image_carry.symm.subset hy
  have hbackc : ∀ y ∉ Canon.coreCircle S.newTube, ContinuousAt S.back y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hback y hy
    have hloc := S.isLocalDiffeomorphAt_carry x hx
    have hsrc := hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source
    have hc : ContinuousAt hloc.localInverse (S.carry x) :=
      (hloc.localInverse.contMDiffOn_toFun.continuousOn).continuousAt hsrc
    refine hc.congr ?_
    have hinv : hloc.localInverse (S.carry x) = x :=
      hloc.localInverse_left_inv hloc.localInverse_mem_target
    filter_upwards [hsrc, hc.preimage_mem_nhds (hinv.symm ▸ hcore.isOpen_compl.mem_nhds hx)]
      with z hz hz'
    conv_rhs => rw [← hloc.localInverse_right_inv hz]
    exact (S.back_carry _ hz').symm
  have hext : ∀ y : Canon.coresExterior σ,
      V.toOtherPoint.symm (y : V.toOther.carrier) ∉ Canon.coreCircle S.newTube := fun y hy => by
    obtain ⟨z, hz⟩ := hy
    refine y.2 (mem_iUnion.2 ⟨0, z, ?_⟩)
    show V.toOtherPoint (S.newTube (Canon.discConj (z, 0))) = _
    rw [show Canon.discConj (z, 0) = (z, 0) from Prod.ext rfl (map_zero Complex.conjCLE)]
    exact (congrArg V.toOtherPoint hz).trans (V.toOtherPoint.apply_symm_apply _)
  have hmemE : ∀ x ∉ Canon.coreCircle τ,
      V.toOtherPoint (S.carry x) ∈ Canon.coresExterior σ := fun x hx hm => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
    refine hcarry x hx ⟨z, ?_⟩
    have h0 : Canon.discConj (z, 0) = (z, 0) := Prod.ext rfl (map_zero Complex.conjCLE)
    simpa only [hσ, h0] using V.toOtherPoint.injective hz
  have htoc : Continuous V.toOtherPoint :=
    V.toOtherDiffeomorph.toHomeomorph.continuous
  have htoc' : Continuous V.toOtherPoint.symm :=
    V.toOtherDiffeomorph.toHomeomorph.symm.continuous
  -- the region and the map of the exterior to it
  let P : C(Canon.coresExterior σ, {q : X.carrier × ℝ // q.2 ^ 2 ≤ D.height q.1}) :=
    ⟨fun y => ⟨e (S.back (V.toOtherPoint.symm (y : V.toOther.carrier))),
        he.range_eq.subset (mem_range_self _)⟩, by
      refine Continuous.subtype_mk (he.contMDiff.continuous.comp
        (continuous_iff_continuousAt.2 fun y => ?_)) _
      exact ContinuousAt.comp (hbackc _ (hext y))
        (htoc'.comp continuous_subtype_val).continuousAt⟩
  set j : C(D.surface.surface.carrier, {q : X.carrier × ℝ // q.2 ^ 2 ≤ D.height q.1}) :=
    ⟨fun s => ⟨D.incl s, (show D.incl s ∈ {p : X.carrier × ℝ | p.2 ^ 2 = D.height p.1} from
        D.range_incl ▸ mem_range_self s).le⟩, D.incl.continuous.subtype_mk _⟩ with hj
  have hend : ∀ s, W.outEnd s ∉ Canon.coreCircle τ := fun s ⟨z, hz⟩ =>
    Double.IsConnectingManifold.not_isInteriorPoint_outEnd (W := W) s
      (hz ▸ he.isInteriorPoint_of_sq_lt (by rw [hτ]; exact circlePoint_mem hf _))
  have hout : ∀ s, V.toOther.outCollar (s, 0) = V.toOtherPoint (S.carry (W.outEnd s)) := by
    intro s
    show V.toOtherPoint (V.outCollar ((0 : EuclideanHalfSpace 1), s)) = _
    rw [S.outCollar_eq, Canon.Manifold.shrinkCoord_zero S.shrink_pos,
      ← BordismB.halfLineMk_zero]
    rfl
  -- the circle pushed up to the double
  set c₀ : Canon.FlatTorus.Space 2 → Circle := fun p => (AddCircle.toCircle (p 0))⁻¹ with hc₀
  have hc₀c : Continuous c₀ := continuous_inv.comp
    (AddCircle.continuous_toCircle.comp (continuous_apply 0))
  set a₁ : ℝ := (discPoint 1 0).1
  have ha₁ : |a₁| < 2 := (abs_discPoint_lt 1 0).1.trans (by norm_num)
  set x₁ : Canon.FlatTorus.Space 2 → X.carrier := fun p => f (bandPoint r (c₀ p) a₁) with hx₁
  have hx₁c : Continuous x₁ := continuous_band hf hc₀c continuous_const fun _ => ha₁
  have hx₁h : ∀ p, 0 ≤ D.height (x₁ p) := fun p => D.isBoundaryDefining.nonneg _
  choose ĝ hĝ using fun p => show ∃ s, D.incl s = (x₁ p, √(D.height (x₁ p))) from
    D.range_incl.symm.subset (Real.sq_sqrt (hx₁h p))
  have hĝc : Continuous ĝ := hiemb.continuous_iff.2 ((funext hĝ : ⇑D.incl ∘ ĝ = _) ▸
    hx₁c.prodMk (Real.continuous_sqrt.comp (D.isBoundaryDefining.contMDiff.continuous.comp hx₁c)))
  choose q hq using fun (s : unitInterval) (p : Canon.FlatTorus.Space 2) =>
    show ∃ z, e z = (x₁ p, (s : ℝ) * √(D.height (x₁ p))) from he.range_eq.symm.subset (by
      show ((s : ℝ) * √(D.height (x₁ p))) ^ 2 ≤ _
      rw [mul_pow, Real.sq_sqrt (hx₁h p)]
      exact mul_le_of_le_one_left (hx₁h p) (pow_le_one₀ s.2.1 s.2.2))
  have hqc : Continuous fun z : unitInterval × Canon.FlatTorus.Space 2 => q z.1 z.2 := by
    refine hemb.continuous_iff.2 ((funext fun z => hq z.1 z.2 :
      e ∘ (fun z : unitInterval × Canon.FlatTorus.Space 2 => q z.1 z.2) = _) ▸ ?_)
    exact (hx₁c.comp continuous_snd).prodMk ((continuous_subtype_val.comp continuous_fst).mul
      (Real.continuous_sqrt.comp (D.isBoundaryDefining.contMDiff.continuous.comp
        (hx₁c.comp continuous_snd))))
  have hq_mem : ∀ s p, q s p ∉ Canon.coreCircle τ := fun s p ⟨z, hz⟩ => by
    have h1 := (congrArg Prod.fst ((congrArg e hz).trans (hq s p))).symm
    rw [hτ] at h1
    simp only [hx₁, circlePoint] at h1
    have h2 := hf.injOn (bandPoint_mem hf.width (Circle.norm_coe _) ha₁)
      (bandPoint_mem hf.width (Circle.norm_coe _)
        ((abs_discPoint_lt _ _).1.trans (by norm_num))) h1
    have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h2
    simp only [bandPoint, Complex.zero_re, Complex.zero_im] at h3
    have h0 : (discPoint 0 0).1 = 0 := by simp [discPoint]
    rw [h0] at h3
    exact discPoint_one_ne_zero (mul_left_cancel₀ (by linarith [hf.width.1]) h3)
  have hcarryc : ∀ x ∉ Canon.coreCircle τ, ContinuousAt S.carry x := fun x hx =>
    (S.isLocalDiffeomorphAt_carry x hx).contMDiffAt.continuousAt
  let push : C(unitInterval × Canon.FlatTorus.Space 2, Canon.coresExterior σ) :=
    ⟨fun z => ⟨V.toOtherPoint (S.carry (q z.1 z.2)), hmemE _ (hq_mem z.1 z.2)⟩, by
      refine Continuous.subtype_mk (htoc.comp (continuous_iff_continuousAt.2 fun z => ?_)) _
      exact ContinuousAt.comp (g := S.carry) (f := fun z : unitInterval × _ => q z.1 z.2)
        (hcarryc _ (hq_mem z.1 z.2)) hqc.continuousAt⟩
  -- a point of the new tube, seen in the old one
  have htube : ∀ u v : Circle,
      S.newTube (u, (v : ℂ)) = S.carry (τ (v, (u : ℂ))) := fun u v => by
    rw [S.carry_tube v u (Circle.coe_ne_zero _)]
    refine congrArg S.newTube (Prod.ext (Circle.exp_arg u).symm ?_)
    show (v : ℂ) = (‖(u : ℂ)‖ : ℂ) * v
    rw [Circle.norm_coe, Complex.ofReal_one, _root_.one_mul]
  have htubeE : ∀ u v : Circle, τ (v, (u : ℂ)) ∉ Canon.coreCircle τ := fun u v ⟨z, hz⟩ =>
    Circle.coe_ne_zero u (congrArg Prod.snd (circlePoint_injective hf
      ((hτ _).symm.trans ((congrArg e hz).trans (hτ _))))).symm
  have hdc : ∀ v : Circle, Complex.conjCLE (v : ℂ) = ((v⁻¹ : Circle) : ℂ) := fun v =>
    (Circle.coe_inv_eq_conj v).symm
  refine RT.relationPreimage_eq_axis V.toOther S.isSurgery.gluing.link.isEmbeddedTubeFamily
    S.isSurgery.range_subset j ?_ ?_ P ?_
    (c := Canon.singularHomologyMap 1 ⟨ĝ, hĝc⟩ (Canon.FlatTorus.straightClass (Pi.single 0 1)))
    ?_ ?_
  · show Submodule.map _ D.surface.lagrangian = _
    rw [D.lagrangian_eq, ← LinearMap.range_comp]
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      exact ⟨AlgebraicTopology.otherRealCohomologyEquiv _ c,
        (AlgebraicTopology.otherRealCohomologyEquiv_map j c).symm⟩
    · rintro _ ⟨c, rfl⟩
      refine ⟨(AlgebraicTopology.otherRealCohomologyEquiv _).symm c, ?_⟩
      exact (AlgebraicTopology.otherRealCohomologyEquiv_map j _).trans
        (congrArg _ (LinearEquiv.apply_symm_apply _ c))
  · have := D.surface.surface.toOther.finiteDimensional_realFirstCohomology
    exact Canon.IsLagrangian.relationPreimage Canon.tubesForm_isAlt
      D.surface.surface.toOther.cupForm_isAlt Canon.tubesForm_nondegenerate
      D.surface.surface.toOther.cupForm_nondegenerate
      (V.toOther.isLagrangian_exteriorRelation S.isSurgery.gluing.link S.isSurgery.range_subset)
      D.surface.toExtendedSurface.toOther.isLagrangian
  · refine ContinuousMap.ext fun s => Subtype.ext ?_
    show e (S.back (V.toOtherPoint.symm (V.toOther.outCollar (s, 0)))) = D.incl s
    rw [hout, Equiv.symm_apply_apply, S.back_carry _ (hend s), he.outEnd]
  · -- the meridian is the circle above it
    refine ((Canon.singularHomologyMap_comp (V.toOther.outExteriorInclusion
      S.isSurgery.range_subset) ⟨ĝ, hĝc⟩ _).symm.trans ?_)
    have h1 : Canon.singularHomologyMap 1
        (push.comp ((⟨fun p => ((0 : unitInterval), p), by fun_prop⟩ :
          C(Canon.FlatTorus.Space 2, unitInterval × Canon.FlatTorus.Space 2))))
        (Canon.FlatTorus.straightClass (Pi.single 0 1)) =
      Canon.singularHomologyMap 1
        (push.comp (⟨fun p => ((1 : unitInterval), p), by fun_prop⟩ :
          C(Canon.FlatTorus.Space 2, unitInterval × Canon.FlatTorus.Space 2)))
        (Canon.FlatTorus.straightClass (Pi.single 0 1)) :=
      Canon.Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic
        ⟨⟨push, fun p => rfl, fun p => rfl⟩⟩ _
    refine ((map_straightClass_congr _ _ _ fun t => Subtype.ext ?_).trans (h1.trans
      (map_straightClass_congr _ _ _ fun t => Subtype.ext ?_))).symm
    · set p := Canon.FlatTorus.straightLoop (Pi.single 0 1) t
      have hp1 : p 1 = 0 := by
        show (((t : ℝ) * ((Pi.single 0 1 : Fin 2 → ℤ) 1 : ℝ) : ℝ) : UnitAddCircle) = 0
        simp
      show V.toOtherPoint (S.newTube (AddCircle.toCircle (p 1),
        Complex.conjCLE (AddCircle.toCircle (p 0) : ℂ))) = V.toOtherPoint (S.carry (q 0 p))
      rw [hdc, htube, hp1, AddCircle.toCircle_zero]
      refine congrArg V.toOtherPoint (congrArg S.carry (he.injective ?_))
      rw [hτ, hq]
      have h0 : (discPoint 1 0).2 = 0 := by simp [discPoint]
      simp [circlePoint, hx₁, hc₀, a₁, h0]
    · set p := Canon.FlatTorus.straightLoop (Pi.single 0 1) t
      show V.toOtherPoint (S.carry (q 1 p)) = V.toOther.outCollar (ĝ p, 0)
      rw [hout]
      refine congrArg V.toOtherPoint (congrArg S.carry (he.injective ?_))
      rw [hq, he.outEnd, hĝ]
      simp
  · -- the longitude bounds a small disc about the circle
    refine (Canon.singularHomologyMap_comp P
      (S.isSurgery.gluing.link.isEmbeddedTubeFamily.torus 0) _).symm.trans ?_
    let w : C(Canon.FlatTorus.Space 2, {q : X.carrier × ℝ // q.2 ^ 2 ≤ D.height q.1}) :=
      ⟨fun p => ⟨circlePoint f r D.height (1, (AddCircle.toCircle (p 1) : ℂ)),
          (circlePoint_mem hf _).le⟩,
        Continuous.subtype_mk (p := fun q : X.carrier × ℝ => q.2 ^ 2 ≤ D.height q.1)
          (continuous_circlePoint (D := D) hf (φ := fun _ => (1 : Circle)) continuous_const
            (w := fun p : Canon.FlatTorus.Space 2 => (AddCircle.toCircle (p 1) : ℂ))
            (continuous_subtype_val.comp
              (AddCircle.continuous_toCircle.comp (continuous_apply 1))))
          fun p => (circlePoint_mem hf _).le⟩
    refine (map_straightClass_congr _ w _ fun t => Subtype.ext ?_).trans
      (Canon.singularHomologyMap_one_eq_zero_of_homotopic_const
        (c := ⟨circlePoint f r D.height (1, 1), (circlePoint_mem hf _).le⟩) ⟨⟨⟨fun z =>
          ⟨circlePoint f r D.height (1, ((z.1 : ℝ) : ℂ) + (1 - ((z.1 : ℝ) : ℂ)) *
            (AddCircle.toCircle (z.2 1) : ℂ)), (circlePoint_mem hf _).le⟩,
          Continuous.subtype_mk (p := fun q : X.carrier × ℝ => q.2 ^ 2 ≤ D.height q.1)
            (continuous_circlePoint (D := D) hf (φ := fun _ => (1 : Circle)) continuous_const (by
              have := AddCircle.continuous_toCircle (T := (1 : ℝ))
              fun_prop)) fun p => (circlePoint_mem hf _).le⟩, fun p => ?_, fun p => ?_⟩⟩ _)
    · set p := Canon.FlatTorus.straightLoop (Pi.single 1 1) t
      have hp0 : p 0 = 0 := by
        show (((t : ℝ) * ((Pi.single 1 1 : Fin 2 → ℤ) 0 : ℝ) : ℝ) : UnitAddCircle) = 0
        simp
      show e (S.back (V.toOtherPoint.symm (V.toOtherPoint (S.newTube (AddCircle.toCircle (p 1),
        Complex.conjCLE (AddCircle.toCircle (p 0) : ℂ)))))) = _
      rw [Equiv.symm_apply_apply, hdc, htube, S.back_carry _ (htubeE _ _), hτ, hp0,
        AddCircle.toCircle_zero, inv_one]
      rfl
    · exact Subtype.ext (by simp [w])
    · exact Subtype.ext (by simp)

end DefectTQFT.FRS

end
