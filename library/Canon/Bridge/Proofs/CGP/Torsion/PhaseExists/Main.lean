/-
Every smooth Euler structure has a surgery presentation by a charge, from the exterior fields.
-/
import Canon.Bridge.Proofs.CGP.PresentationTriple
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.DirectedTube
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorFields
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.FieldCopy
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.PushForward
import Canon.Bridge.Proofs.CGP.Torsion.PositiveGluing
import Canon.Bridge.Proofs.CGP.Torsion.ValueGluing
import Canon.CGP.QuadraticLinking
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.Manifold3.SurgeryMapScale
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeParity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CurveAvoidance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PositiveGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.GluingCores
import Canon.Bridge.Proofs.CGP.PresentationTriple.SmallModel

/-!
# Existence of presentations by charges

A closed connected oriented 3-manifold is surgery on a link with positive tubes, and each of its
smooth Euler structures has a charge there.  When a field of the exterior with this charge turns
from the inward normal of the tubes to the field of the structure, the structure is presented by
the charge, and the values of a class on the meridians have lifts.

## Main results

* `CGP.IsQuadraticLinkingValue.exists_isPresentation_of_manifold`
-/

open scoped Manifold ContDiff Real Topology
open Set Function Metric

noncomputable section

universe u

namespace CGP

open Manifold3.IsChargeStructure Knot.Tube

namespace IsQuadraticLinkingValue

open AlgebraicTopology

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **Every structure and every class have a presentation.** -/
theorem exists_isPresentation_of_manifold
    (o : Manifold.Orientation (𝓡 3) M) (σ : SmoothEulerStructure (𝓡 3) M)
    (u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (β : Fin n → ℂ)
      (c : Fin n → ℤ), IsPresentation o σ u Tb φ β c := by
  classical
  obtain ⟨⟨u₀, hu₀⟩, rfl⟩ := Quotient.exists_rep σ
  obtain ⟨X, e, he⟩ := exists_smallModel o
  have : ConnectedSpace X.carrier :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  obtain ⟨F, τ, ψ, s, g, hpos⟩ := X.exists_positive_gluing
  set oX := Manifold.Orientation.ofOther X.orientation with hoX
  have g' : F.toLink.IsSurgeryGluing oX.toOther τ ψ s := by
    rwa [Manifold.Orientation.toOther_ofOther]
  have he' : oX.Preserves o e := (Manifold.Orientation.preserves_toOther_iff oX o e).1
    (by rwa [Manifold.Orientation.toOther_ofOther])
  -- the charge
  obtain ⟨k, hk⟩ := g.exists_hasCharge (SmoothEulerStructure.pullField e u₀ hu₀)
  obtain ⟨-, v, w, C, h, hhom, hcf, hkC⟩ := id hk
  set L := (Knot.Link.ofPeriodOne F.toLink (Equiv.refl _)).toSphere
  obtain ⟨uE, huE, hu, hu'⟩ := exists_exteriorField g v w C h hpos hcf
  set T := (ofPeriodOne g.tubes (Equiv.refl _)).toSphere.scale (1 / 2) (by norm_num) with hT
  set φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M := fun y => e (ψ y) with hφdef
  have hmap : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ :=
    ((Canon.SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing g' hpos).comp_diffeomorph e
      he').scale (by norm_num)
  -- the new solid tori
  obtain ⟨K, T₀, hT₀, hT₀'⟩ := g.isTubeSystem_solid.exists_directedTube
  have hed : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) e y := fun y =>
    e.mdifferentiable (by simp) y
  have hcompl : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, y ∈ L.complement ↔
      y ∉ F.toLink.sphereImage := fun y => by
    rw [Knot.sphereImage_eq_carrier_ofPeriodOne F.toLink (Equiv.refl _)]
    rfl
  have hψd : ∀ y ∈ L.complement, MDifferentiableAt (𝓡 3) (𝓡 3) ψ y := fun y hy =>
    (g.exterior_localDiffeomorph y ((hcompl y).1 hy)).mdifferentiableAt (by simp)
  have hdir : IsDirectedTube T φ (T₀.mapDiffeo e) := by
    refine ⟨fun _ => 0, fun j t a θ => congrArg e ?_⟩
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
  -- the exterior part
  have hcomp : ∀ y ∈ L.complement, ∀ z : TangentSpace (𝓡 3) y,
      (mfderiv (𝓡 3) (𝓡 3) φ y z : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 3) (𝓡 3) e (ψ y) (mfderiv (𝓡 3) (𝓡 3) ψ y z) := fun y hy z =>
    congrArg (fun D => D z) (mfderiv_comp y (hed _) (hψd y hy))
  have hcore : ∀ i t, T₀.mapDiffeo e i (t, 0) ∉
      φ '' (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rintro i t ⟨y, hy, he''⟩
    refine g.core_notMem i ((2 * π)⁻¹ * t) ⟨y, (hcompl y).1 hy, ?_⟩
    rw [← Canon.directedChange_axis, ← hT₀]
    exact e.injective he''
  have hext : ∀ y ∈ T.exterior, (T₀.mapDiffeo e).outerField A B (pushField e v.toFun) (φ y) =
      mfderiv (𝓡 3) (𝓡 3) φ y (uE y) := fun y hy => by
    refine outerField_eq_mfderiv hdir hmap.injOn
      (fun y hy => (hed _).comp y (hψd y hy)) hcore hvT
      (fun y hy hne => ?_) (fun i p hp hp2 => ?_) hy
    · rw [hcomp y (T.exterior_subset_coe_complement hy), pushField_apply]
      exact congrArg (mfderiv (𝓡 3) (𝓡 3) e (ψ y)) (hu y hy hne)
    · have hp0 : p.2 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos hp)
      have hy : T i p ∈ L.complement := T.mem_complement i p.1 hp0
      rw [hcomp _ hy, hcomp _ hy, pushField_apply]
      exact (congrArg (mfderiv (𝓡 3) (𝓡 3) e (ψ (T i p))) (hu' i p hp hp2)).trans
        (((mfderiv (𝓡 3) (𝓡 3) e (ψ (T i p)) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).map_add _ _).trans
          (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _)))
  -- the numbers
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
  set Bm := framedLinkingMatrix T
  set c : Fin F.numComponents → ℤ := fun j => 1 - k j + ∑ i, Bm j i with hc
  have hkc : (fun j => 1 - c j + ∑ i, Bm j i) = k := funext fun j => by
    simp only [hc]
    ring
  let β : Fin F.numComponents → ℂ := fun j =>
    if h : ∃ μ : C(Circle, M), ∀ z : Circle, μ z = φ (T j (0, (z : ℂ))) then
      (QuotientAddGroup.mk_surjective (singularCohomologyB.evalLoop ℤ
        (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) (FundamentalGroup.circleLoop h.choose) u)).choose
    else 0
  refine ⟨_, L, T, φ, β, c, ?_, fun j => ?_, fun j μ hμ => ?_⟩
  · rw [show (fun j => 1 - c j + ∑ i, Bm j i) = k from hkc]
    refine ⟨hmap, hcharge, uE, K.mapDiffeo e, T₀.mapDiffeo e, _, u₁, G, hG, ?_, hdir, hext,
      hdist, hglue, hmk.trans (SmoothEulerStructure.mk_pushField_eq e hu₀ hhom)⟩
    rw [show k = fun j => Canon.Link.locusCharge F.toLink C h j from funext hkC]
    exact huE
  · obtain ⟨a, ha⟩ := hcharge j
    have hB : ∀ i, Bm j i = if j = i then Bm j j else L.sphereLinkingNumber j i := fun i => by
      show L.linkingMatrix _ j i = _
      simp only [Knot.Link.linkingMatrix, Matrix.of_apply]
      split_ifs with hji
      · subst hji
        simp [Bm, Knot.Link.linkingMatrix]
      · rfl
    refine even_iff_two_dvd.2 ⟨-a, ?_⟩
    have hs : ∑ i, Bm j i = Bm j j + ∑ i, L.sphereLinkingNumber j i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.sum_erase Finset.univ
        (f := fun i => L.sphereLinkingNumber j i) (a := j)
        (by simp [Knot.Link.sphereLinkingNumber, Knot.Link.linkingNumber])]
      refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
      rw [hB i, if_neg (Finset.ne_of_mem_erase hi).symm]
    show 1 - k j + ∑ i, Bm j i - Bm j j = 2 * -a
    linarith [hs, ha]
  · have hex : ∃ μ : C(Circle, M), ∀ z : Circle, μ z = φ (T j (0, (z : ℂ))) := ⟨μ, hμ⟩
    simp only [β, dif_pos hex]
    rw [(QuotientAddGroup.mk_surjective _).choose_spec,
      show hex.choose = μ from ContinuousMap.ext fun z => (hex.choose_spec z).trans (hμ z).symm]

end IsQuadraticLinkingValue

end CGP

end
