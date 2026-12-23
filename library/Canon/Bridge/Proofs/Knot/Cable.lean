import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Knot.Cable
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeCurve
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Other.Proofs.Knot.Sphere.IteratedTorusKnot

/-!
# Cables in the two parts of the library

A cable of a knot of the 3-sphere, in the sense of `Knot.IsCable`, gives a cable in the sense of
`Canon.Knot.IsCable` of knots of space that represent the two knots.  A chain of non-trivial
cablings thus carries over, step by step, and iterated torus knots are iterated torus knots.

## Main results

* `Knot.IsCable.toOther`
* `Knot.IsIteratedCable.otherInduction`
* `Knot.IsIteratedTorusKnot.toOther`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Knot

variable {K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {k c : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {p q : ℤ}

/-- The solid torus of a tube takes the pattern of type `(p, q)` to the torus curve of type
`(p, q)` at radius one half. -/
theorem Tube.image_cablePattern_solidTorus (T : Tube K) (h : IsCoprime p q) :
    T.solidTorus '' Canon.cablePattern p q =
      (T.torusKnot 0 p q (1 / 2) (by norm_num) h).carrier := by
  have key : ∀ t : ℝ, T.solidTorus (Canon.halfwayMap (Canon.torusCurve p q (Circle.exp t))) =
      T.torusKnot 0 p q (1 / 2) (by norm_num) h 0 t := fun t => by
    rw [Tube.torusKnot_apply, ← T.circleTube_exp 0]
    refine congrArg (T.circleTube 0) (Prod.ext ?_ ?_)
    · exact (Circle.exp_intCast_mul ..).symm
    · change midpoint ℝ (0 : ℂ) ((Circle.exp t ^ p : Circle) : ℂ) = _
      rw [← Circle.exp_intCast_mul, midpoint_eq_smul_add]
      simp [-Circle.exp_intCast_mul, Circle.coe_exp, Complex.real_smul]
  ext x
  simp only [Canon.cablePattern, image_image, mem_image, mem_range, Link.carrier, mem_iUnion]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    exact ⟨0, t, (key t).symm⟩
  · rintro ⟨i, t, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨_, ⟨Circle.exp t, rfl⟩, key t⟩

/-- The solid torus of a tube is smooth. -/
theorem Tube.isSmoothTube_solidTorus (T : Tube K) : Canon.IsSmoothTube T.solidTorus :=
  ⟨T.circleTube 0, T.isOpenEmbedding_circleTube 0, (T.isLocalDiffeomorph_circleTube 0).contMDiff,
    fun x => ((T.isLocalDiffeomorph_circleTube 0 x).mfderivToContinuousLinearEquiv
      (by simp)).injective, fun _ => rfl⟩

/-- A copy of a zero-framed tube is zero-framed. -/
theorem Tube.isZeroFramed_copy {T : Tube K} (h : T.IsZeroFramed)
    (K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ∀ i t, K' i t = K i t) : (T.copy K' hK).IsZeroFramed := by
  obtain rfl : K' = K := Link.ext hK
  exact h

/-- A cable of a knot of the 3-sphere gives a cable of a knot of space that represents it: the
tube is taken inside the complement of the pole, which the companion misses. -/
theorem IsCable.toOther (h : IsCable p q K C) (hK : K.IsotopicB k.toSphere)
    (hC : C.IsotopicB c.toSphere) :
    Canon.Knot.IsCable p q k.toPeriodOneKnot c.toPeriodOneKnot := by
  obtain ⟨T, hz, ho, C₀, hC₀, hiso⟩ := h
  have hpq : IsCoprime p q := by
    by_contra hc
    exact T.not_torus_of_not_isCoprime 0 1 hc C₀ fun t => by rw [hC₀ t, one_mul]
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.exists_diffeomorph_family_sphere
  have hk : K.mapDiffeo (ψ 1) = k.toSphere := Link.ext hψ1
  let B : Tube k.toSphere :=
    (T.mapDiffeo (ψ 1)).copy k.toSphere fun i t => by rw [hk]
  have hzB : B.parallelHomology 0 = 1 :=
    Tube.isZeroFramed_copy ((T.isZeroFramed_mapDiffeo_iff (ψ 1)).2 hz) _ _ 0
  have hoB : B.PreservesOrientation (Manifold.sphereOrientation 3) :=
    ho.mapDiffeo ((Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1)
  have hpole : k.toSphere.carrier ⊆ {Canon.SphereThree.northPole}ᶜ := by
    rw [← Link.sphereImage_toPeriodOne]
    rintro _ ⟨x, -, rfl⟩ hx
    exact Canon.toSphereThree_ne_northPole x hx
  obtain ⟨A, hzA, hoA, hAU⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere k.toSphere
      isOpen_compl_singleton hpole
  let C₁ := A.torusKnot 0 p q 1 one_ne_zero hpq
  let C₂ := A.torusKnot 0 p q (1 / 2) (by norm_num) hpq
  have hmove : C₀.IsotopicB (C₀.mapDiffeo (ψ 1)) :=
    Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩
  have hc : ContDiff ℝ ∞ fun t : ℝ =>
      (((q : ℝ) * t, Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) : ℝ × ℂ) :=
    (contDiff_const.mul contDiff_id).prodMk
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const).cexp
  have htube : C₁.IsotopicB (C₀.mapDiffeo (ψ 1)) :=
    B.isotopic_of_parallelHomology_eq_one_of_preservesOrientation A 0 hzB (hzA 0) hoB hoA hc
      (fun t => by rw [Tube.torusKnot_apply, one_mul])
      (fun t => by rw [Link.mapDiffeo_apply, hC₀ t]; rfl)
  have hCC₂ : C.IsotopicB C₂ := hiso.trans (hmove.trans (htube.symm.trans
    (A.torusKnot_isotopic 0 p q one_ne_zero (by norm_num) hpq)))
  have hmiss : Canon.SphereThree.northPole ∉ C₂.carrier := fun hx => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx |>.imp fun i hi => mem_range.1 hi
    refine hAU ?_ rfl
    rw [← ht, Tube.torusKnot_apply]
    refine mem_iUnion.2 ⟨0, (_, _), ⟨mem_univ _, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I]
    norm_num
  obtain ⟨l, hl, hl'⟩ := C₂.exists_toSphere_eq_sphereImage_eq hmiss
  refine ⟨hpq, A.solidTorus, l.toPeriodOneKnot, A.isOrientationPreservingTube_solidTorus hoA,
    A.isSeifertFramed_solidTorus hzA hoA, A.isSmoothTube_solidTorus,
    A.tubeCore_solidTorus.trans (Link.sphereImage_toPeriodOne k).symm,
    hl'.trans (A.image_cablePattern_solidTorus hpq).symm, ?_⟩
  exact (Link.unorientedEquivalent_iff_isIsotopicUnoriented_toPeriodOne hC
    (hl.symm ▸ hCC₂)).1 (Link.UnorientedEquivalent.refl C)

/-- A non-trivial cable gives a non-trivial cable of knots of space that represent the two. -/
theorem IsCable.toOther_isNontrivialCable (h : IsCable p q K C) (hq : 1 < |q|)
    (hK : K.IsotopicB k.toSphere) (hC : C.IsotopicB c.toSphere) :
    Canon.Knot.IsNontrivialCable p q k.toPeriodOneKnot c.toPeriodOneKnot :=
  ⟨hq, h.toOther hK hC⟩

/-- A property of knots of space that passes to non-trivial cables and that holds of all
representatives of a knot holds of all representatives of its iterated cables. -/
theorem IsIteratedCable.otherInduction {P : Canon.Knot → Prop} {l : List (ℤ × ℤ)}
    (h : IsIteratedCable l K C)
    (hP : ∀ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB k.toSphere → P k.toPeriodOneKnot)
    (step : ∀ {p q : ℤ} {J J' : Canon.Knot},
      P J → Canon.Knot.IsNontrivialCable p q J J' → P J')
    (hC : C.IsotopicB c.toSphere) : P c.toPeriodOneKnot := by
  obtain ⟨-, hl, hchain⟩ := h
  induction l generalizing K with
  | nil => exact hP c (by cases hchain; exact hC)
  | cons a l ih =>
    obtain ⟨J, hJ, hrest⟩ := hchain
    refine ih (fun j hj => ?_) (fun b hb => hl b (List.mem_cons_of_mem a hb)) hrest
    obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere K
    exact step (hP k hk) (hJ.toOther_isNontrivialCable (hl a (List.mem_cons_self ..)) hk hj)

/-- An iterated torus knot is an iterated torus knot in every knot of space that represents it. -/
theorem IsIteratedTorusKnot.toOther (h : IsIteratedTorusKnot K) (hK : K.IsotopicB k.toSphere) :
    Canon.Knot.IsIteratedTorusKnot k.toPeriodOneKnot := by
  obtain ⟨l, U, hU, hl⟩ := h
  refine hl.otherInduction (fun u hu => .unknot ?_) (fun hJ hc => .cable hJ hc) hK
  exact Link.isUnknot_toPeriodOne_iff.2 (Link.isotopic_toSphere_iff.1 (hu.symm.trans hU))

end Knot
