/-
Surgery presentations of Euler structures with the charge of their fields.
-/
import Canon.Bridge.Proofs.CGP.PresentationTriple
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.Main
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.CoreLink
import Canon.Bridge.Proofs.Export.CGP.MeridianHomology
import Canon.Other.Proofs.Manifold.Surgery.SpincPhase

/-!
# A presentation by the charge of the field

The construction of a presentation of a structure, keeping the charge of its field on the link of
space and the meridians: the structure of a field with charge `k` is presented by `k`.
-/

open scoped Manifold ContDiff Real Topology
open Set Function Metric

noncomputable section

namespace ConjectureProofs.GPPV

open Manifold3.IsChargeStructure Knot.Tube

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The field of a relative vector field, as a nonsingular field. -/
abbrev fieldOf {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) :
    Canon.NonsingularVectorField 3 M :=
  SmoothEulerStructure.pullField (Diffeomorph.refl (𝓡 3) M ∞) u hu

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- The field of a relative vector field is that field. -/
theorem fieldOf_apply {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) (x : M) : fieldOf hu x = u x := by
  have h := SmoothEulerStructure.mfderiv_pullField (Diffeomorph.refl (𝓡 3) M ∞) u hu x
  rw [Diffeomorph.coe_refl, mfderiv_id] at h
  exact h

/-- **Presentation by the charge of the field.**  The structure of a field is presented by a
charge `k` which the field has on a framed link of space; lifts of the values of a class on the
meridians of the tube lift its values on the meridians of this link. -/
theorem exists_chargeStructure_hasCharge (o : Manifold.Orientation (𝓡 3) M)
    {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) :
    ∃ (F : Canon.SpatialFramedLink)
      (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : Canon.SphereThree → M) (s : Fin F.numComponents → ℝ × ℂ → M)
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) F.numComponents)
      (T : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (k : Fin F.numComponents → ℤ),
      F.toLink.HasTubeFramings τ F.framingNumber ∧
      F.toLink.HasCharge o.toOther τ ψ s (fieldOf hu) k ∧
      Manifold3.IsChargeStructure o T φ k (SmoothEulerStructure.mk u hu) ∧
      ∀ (c : Canon.singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (a : Fin F.numComponents → ℂ),
        (∀ (j : Fin F.numComponents) (μ : C(Circle, M)),
          (∀ z, μ z = φ (T j (0, (z : ℂ)))) →
            c (Canon.loopHomologyClass μ) = QuotientAddGroup.mk (a j)) →
        F.IsMeridianLift ψ c a := by
  classical
  let X : Canon.ClosedOrientedManifold 3 := { carrier := M, orientation := o.toOther }
  obtain ⟨F₀, τ, ψ, s, g₀, hpos⟩ :=
    Canon.ClosedOrientedManifold.exists_positive_gluing (X := X)
  -- the framing of the tubes
  let F : Canon.SpatialFramedLink :=
    ⟨F₀.toLink, Canon.Link.normalField τ 1, g₀.tubes.isFraming_normalField⟩
  have g : F.toLink.IsSurgeryGluing o.toOther τ ψ s := g₀
  have hfr : F.toLink.HasTubeFramings τ F.framingNumber :=
    Canon.Link.hasTubeFramings_of_hasPushOffLinking g.tubes fun i =>
      F.hasPushOffLinking_framingNumber i
  set e := Diffeomorph.refl (𝓡 3) M ∞ with he
  obtain ⟨k, hk⟩ := g.exists_hasCharge (fieldOf hu)
  obtain ⟨-, v, w, C, h, hhom, hcf, hkC⟩ := id hk
  set L := (Knot.Link.ofPeriodOne F.toLink (Equiv.refl _)).toSphere
  obtain ⟨uE, huE, hu', hu''⟩ := CGP.exists_exteriorField g v w C h hpos hcf
  set T := (ofPeriodOne g.tubes (Equiv.refl _)).toSphere.scale (1 / 2) (by norm_num) with hT
  have hmap : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o ψ :=
    (Canon.SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing g hpos).scale (by norm_num)
  obtain ⟨K, T₀, hT₀, hT₀'⟩ := g.isTubeSystem_solid.exists_directedTube
  have hed : ∀ y : M, MDifferentiableAt (𝓡 3) (𝓡 3) e y := fun y => e.mdifferentiable (by simp) y
  have hcompl : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, y ∈ L.complement ↔
      y ∉ F.toLink.sphereImage := fun y => by
    rw [Knot.sphereImage_eq_carrier_ofPeriodOne F.toLink (Equiv.refl _)]
    rfl
  have hψd : ∀ y ∈ L.complement, MDifferentiableAt (𝓡 3) (𝓡 3) ψ y := fun y hy =>
    (g.exterior_localDiffeomorph y ((hcompl y).1 hy)).mdifferentiableAt (by simp)
  have hdir : IsDirectedTube T ψ (T₀.mapDiffeo e) := by
    refine ⟨fun _ => 0, fun j t a θ => ?_⟩
    show T₀ j _ = _
    have hexp : ∀ b : ℝ, ((1 / 2 : ℝ) : ℂ) * Complex.exp ((a : ℂ) + (b : ℂ) * Complex.I) =
        ((Real.exp a / 2 : ℝ) : ℂ) * Canon.unitPoint ((2 * π)⁻¹ * b) := fun b => by
      rw [Complex.exp_add, Canon.unitPoint, Circle.coe_exp, mul_inv_cancel_left₀ (by positivity),
        ← Complex.ofReal_exp]
      push_cast
      ring
    have hconj : starRingEnd ℂ (Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
        Complex.exp ((a : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_I]
      push_cast
      ring_nf
    rw [hT₀, Canon.directedChange_apply]
    dsimp only
    rw [hconj, hexp, g.gluing j _ _ _ (by positivity), Knot.toSphereThree_eq_stereoInv]
    simp only [Int.cast_zero, zero_mul, sub_zero, hT, Knot.Tube.scale_apply, hexp]
    rfl
  set A : Fin F.numComponents → ℝ := fun _ => 2 * π
  set B : Fin F.numComponents → ℝ := fun _ => 0
  have hvr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) (pushField e v.toFun) :=
    SmoothEulerStructure.isRelativeVectorField_pushField e v
  have hvT : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → pushField e v.toFun (T₀.mapDiffeo e i p) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T₀.mapDiffeo e i) p
        (-A i, (B i : ℂ) * Complex.I * p.2) := by
    intro i p hp
    show (pushField e v.toFun (e (T₀ i p)) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (e ∘ T₀ i) p (-A i, (B i : ℂ) * Complex.I * p.2)
    rw [pushField_apply, mfderiv_comp p (hed _) ((T₀.contMDiff i).mdifferentiableAt (by simp))]
    refine congrArg (mfderiv (𝓡 3) (𝓡 3) e (T₀ i p)) ?_
    refine Eq.trans ?_ (hT₀' i p _).symm
    rw [hT₀]
    refine (hcf.2.1 i (Canon.directedChange p)
      (by rw [Canon.norm_directedChange_snd]; linarith)).trans ?_
    rw [g.tubes.tubeSign_eq_one hpos i]
    have e1 : Canon.directedChange (-A i, (B i : ℂ) * Complex.I * p.2) = -((1 : ℝ), (0 : ℂ)) := by
      have hπ : (2 * π) ≠ 0 := by positivity
      simp [Canon.directedChange_apply, A, B]
      field_simp
    rw [e1]
    exact (neg_one_smul ℝ _).trans (map_neg _ _).symm
  obtain ⟨u₁, G, hG, hdist, hglue, hmk⟩ :=
    (T₀.mapDiffeo e).exists_isGluedField hvr (fun _ => by positivity) hvT
  have hpush : ∀ x : M, (pushField e v.toFun x : EuclideanSpace ℝ (Fin 3)) = v.toFun x :=
    fun x => by
      refine (pushField_apply e v.toFun x).trans ?_
      rw [he, Diffeomorph.coe_refl, mfderiv_id]
      rfl
  have hcore : ∀ i t, T₀.mapDiffeo e i (t, 0) ∉
      ψ '' (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rintro i t ⟨y, hy, he''⟩
    refine g.core_notMem i ((2 * π)⁻¹ * t) ⟨y, (hcompl y).1 hy, ?_⟩
    rw [← Canon.directedChange_axis, ← hT₀]
    exact he''
  have hext : ∀ y ∈ T.exterior, (T₀.mapDiffeo e).outerField A B (pushField e v.toFun) (ψ y) =
      mfderiv (𝓡 3) (𝓡 3) ψ y (uE y) := fun y hy => by
    refine outerField_eq_mfderiv hdir hmap.injOn
      (fun y hy => hψd y hy) hcore hvT
      (fun y hy hne => (hu' y hy hne).trans (hpush (ψ y)).symm)
      (fun i p hp hp2 => (hu'' i p hp hp2).trans (congrArg₂ (· + ·)
        (congrArg (turnCut ‖p.2‖ • ·) (hpush (ψ (T i p))).symm) rfl)) hy
  have hsum : ∀ j, ∑ i, L.sphereLinkingNumber j i =
      ∑ i ∈ Finset.univ.erase j, F.linkingMatrix j i := fun j => by
    rw [← Finset.sum_erase Finset.univ (f := fun i => L.sphereLinkingNumber j i) (a := j)
      (by simp [Knot.Link.sphereLinkingNumber, Knot.Link.linkingNumber])]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Canon.SpatialFramedLink.linkingMatrix, dif_neg (Finset.ne_of_mem_erase hi).symm]
    exact Knot.Link.sphereLinkingNumber_toSphere_ofPeriodOne F.toLink (Equiv.refl _)
      (Finset.ne_of_mem_erase hi).symm
  have hcharge : IsCharge L k := fun j => by
    obtain ⟨a, ha⟩ := Canon.SpatialFramedLink.two_dvd_of_hasCharge hk j
    exact ⟨k j - a, by rw [hsum]; linarith⟩
  refine ⟨F, τ, ψ, s, L, T, ψ, k, hfr, hk, ⟨hmap, hcharge, uE, K.mapDiffeo e, T₀.mapDiffeo e, _,
    u₁, G, hG, ?_, hdir, hext, hdist, hglue,
    hmk.trans (SmoothEulerStructure.mk_pushField_eq e hu hhom)⟩, fun c a ha => ?_⟩
  · rw [show k = fun j => Canon.Link.locusCharge F.toLink C h j from funext hkC]
    exact huE
  -- meridians of the tube of half the radius
  intro i γ₁ γ₁' hγ₁ hγ₁'
  obtain ⟨γ, hγ, hγe⟩ := g.tubes.exists_isMeridianLoop_tubeSign i
  let J : C(↥(F.toLink.image)ᶜ, M) :=
    ⟨fun x => ψ (Canon.toSphereThree (x : EuclideanSpace ℝ (Fin 3))),
      continuous_iff_continuousAt.2 fun x => ContinuousAt.comp
        (g.exterior_localDiffeomorph _ fun h => x.2
          (Canon.toSphereThree_injective.mem_set_image.1 h)).contMDiffAt.continuousAt
        (Canon.continuous_toSphereThree.comp continuous_subtype_val).continuousAt⟩
  have hpt : ∀ (r : ℝ) (z : Circle), r ≠ 0 →
      τ i (0, (r : ℂ) * (z : ℂ)) ∈ (F.toLink.image)ᶜ := fun r z hr =>
    g.tubes.apply_notMem_image 0
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hr) (Circle.coe_ne_zero z))
  have hrad : ∀ s : unitInterval, (1 - (s : ℝ) / 2) ≠ 0 := fun s => by
    have := s.2.2
    linarith
  let μ : C(Circle, M) := J.comp ⟨fun z => ⟨τ i (0, ((1 / 2 : ℝ) : ℂ) * (z : ℂ)),
      hpt _ z (by norm_num)⟩,
    Continuous.subtype_mk ((g.tubes.smooth i).continuous.comp (continuous_const.prodMk
      (continuous_const.mul continuous_subtype_val))) _⟩
  have hμ : ∀ z : Circle, μ z = ψ (T i (0, (z : ℂ))) := fun z => by
    show ψ (Canon.toSphereThree (τ i (0, ((1 / 2 : ℝ) : ℂ) * (z : ℂ)))) =
      ψ (Knot.stereoInv (τ i ((2 * π)⁻¹ * 0, ((1 / 2 : ℝ) : ℂ) * (z : ℂ))))
    rw [mul_zero, Knot.toSphereThree_eq_stereoInv]
  have hhomot : (J.comp γ).Homotopic μ := ⟨{
    toFun := fun p => J ⟨τ i (0, ((1 - (p.1 : ℝ) / 2 : ℝ) : ℂ) * (p.2 : ℂ)),
      hpt _ p.2 (hrad p.1)⟩
    continuous_toFun := J.continuous.comp (Continuous.subtype_mk
      ((g.tubes.smooth i).continuous.comp (continuous_const.prodMk
        (show Continuous fun p : unitInterval × Circle =>
          ((1 - (p.1 : ℝ) / 2 : ℝ) : ℂ) * (p.2 : ℂ) by fun_prop))) _)
    map_zero_left := fun z => congrArg J (Subtype.ext (by
      simp [hγe, g.tubes.tubeSign_eq_one hpos i, Complex.eta]))
    map_one_left := fun z => congrArg J (Subtype.ext (by
      show τ i _ = τ i _
      norm_num)) }⟩
  rw [show γ₁' = J.comp γ₁ from ContinuousMap.ext hγ₁',
    ← Canon.singularHomologyMap_loopHomologyClass,
    Export.loopHomologyClass_meridian_eq g.tubes i hγ₁ hγ,
    Canon.singularHomologyMap_loopHomologyClass, Canon.loopHomologyClass_eq_of_homotopic hhomot]
  exact (ha i μ hμ).symm

end ConjectureProofs.GPPV
