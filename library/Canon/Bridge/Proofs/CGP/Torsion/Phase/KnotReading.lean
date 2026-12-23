/-
A knot of the exterior of a tube, read in space.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Reading
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.EulerStructure.Charge
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeFlip
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeSeifert

/-!
# Knots of the exterior read in space

A reading of a tube in space can be chosen so that a given knot of the sphere stays in space.
Run backwards, a knot of the exterior then becomes a knot of space with a thin tube, and on the
boundary cycles of the tubes of the reading the cocycle of this knot is minus the linking number
of the knot with the component.

## Main results

* `Knot.Tube.exists_avoiding_spaceReading`
* `Knot.Tube.SpaceReading.exists_readKnot`
* `Knot.Tube.SpaceReading.neg_sum_linkingCocycle_eq`
-/

noncomputable section

open scoped Manifold ContDiff Real
open Set Function Metric Canon.FieldDegree
open Canon (singularChains pushChain subtypeInclusion evalChain)

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  {l : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A reading of a tube can keep a knot with a tube off the pole. -/
theorem exists_avoiding_spaceReading (T : Tube L) (V : Tube l) :
    ∃ S : T.SpaceReading, ∀ t, l 0 t ≠ S.toDiffeo.symm spherePole := by
  let T₂ := T.scale 2 two_ne_zero
  have hU : IsOpen T₂.closedTubeᶜ := T₂.isClosed_closedTube.isOpen_compl
  obtain ⟨x, hx⟩ : T₂.closedTubeᶜ.Nonempty := by
    rcases n.eq_zero_or_pos with rfl | hn
    · refine ⟨spherePole, fun h => ?_⟩
      obtain ⟨i, -⟩ := mem_iUnion.1 h
      exact i.elim0
    · exact ⟨T₂ ⟨0, hn⟩ (0, 2), fun h => by
        rw [T₂.apply_mem_closedTube_iff] at h
        norm_num at h⟩
  obtain ⟨p, hpU, hp⟩ : ∃ p ∈ T₂.closedTubeᶜ, ∀ t, l 0 t ≠ p := by
    by_cases hl : ∃ t, l 0 t = x
    · obtain ⟨t, rfl⟩ := hl
      have hcont : Continuous fun s : ℝ => V 0 (t, (s : ℂ)) :=
        (V.continuous 0).comp (continuous_const.prodMk Complex.continuous_ofReal)
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 (hU.preimage hcont) 0 (by
        simpa [V.core] using hx)
      refine ⟨V 0 (t, ((ε / 2 : ℝ) : ℂ)), hεU (by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith),
        fun u e => ?_⟩
      rw [← V.core] at e
      exact (Complex.ofReal_ne_zero.2 (by positivity)) (V.disc_eq_of_apply_eq e).symm
    · exact ⟨x, hx, fun t e => hl ⟨t, e⟩⟩
  obtain ⟨S, hS⟩ := T.exists_spaceReading_pole p fun i q hq e => hpU <| by
    refine mem_iUnion.2 ⟨i, (q.1, (1 / 2 : ℂ) * q.2), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul]
      norm_num
      linarith
    · show T i (q.1, ((2 : ℝ) : ℂ) * ((1 / 2 : ℂ) * q.2)) = p
      rw [← e]
      congr 2
      push_cast
      ring
  refine ⟨S, fun t e => hp t ?_⟩
  rw [e, ← hS, Diffeomorph.symm_apply_apply]

namespace SpaceReading

variable (S : T.SpaceReading)

/-- A knot off the pole of a reading, run backwards, is a knot of space of period one with a thin
tube read off a tube of the knot. -/
theorem exists_readKnot (V : Tube l) (hp : ∀ t, l 0 t ≠ S.toDiffeo.symm spherePole) :
    ∃ (C : Canon.Link) (τ : Fin C.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ε K : ℝ), 0 < ε ∧ 0 < K ∧ C.IsOpenTubeFamily τ ∧ C.numComponents = 1 ∧
      (∀ z, ‖(ε : ℂ) * radialShrink K z‖ < 1) ∧
      ∀ (j : Fin C.numComponents) (t : ℝ) (z : ℂ),
        Canon.toSphereThree (τ j (t, z)) = S.toDiffeo
          (V 0 (-(2 * π * t), (ε : ℂ) * radialShrink K (starRingEnd ℂ z))) := by
  obtain ⟨δ, hδ, hmiss⟩ := Canon.exists_radius_notMem (f := fun q => V 0 (2 * π * q.1, q.2))
    ((V.continuous 0).comp (by fun_prop))
    (fun t z => by simp only [mul_add, mul_one]; exact V.periodic 0 _ z)
    (isClosed_singleton (x := S.toDiffeo.symm spherePole))
    fun t e => hp (2 * π * t) (by simpa [V.core] using e)
  let K : ℝ := (δ ^ 2)⁻¹ + 1
  have hK : 1 ≤ K ∧ (δ ^ 2)⁻¹ ≤ K := ⟨le_add_of_nonneg_left (by positivity), by simp [K]⟩
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK.1
  have hsub : ∀ t z, V 0 (t, radialShrink K z) ≠ S.toDiffeo.symm spherePole := fun t z e => by
    have h := mul_normSq_radialShrink_lt hK0.le z
    have hlt : (δ ^ 2)⁻¹ * ‖radialShrink K z‖ ^ 2 < 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK.2 (Complex.normSq_nonneg _)) h
    rw [inv_mul_lt_iff₀ (pow_pos hδ 2), mul_one,
      pow_lt_pow_iff_left₀ (norm_nonneg _) hδ.le two_ne_zero] at hlt
    refine hmiss ((2 * π)⁻¹ * t) _ hlt ?_
    simp only [mem_singleton_iff]
    rwa [mul_inv_cancel_left₀ (by positivity)]
  let W := (V.squeeze (fun _ => K) fun _ => hK0.le).rev.mapDiffeo S.toDiffeo
  have hW : ∀ i p, W i p ≠ spherePole := by
    rintro i ⟨t, z⟩ e
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine hsub (-t) (starRingEnd ℂ z) ?_
    rw [← e]
    simp [W]
  obtain ⟨k, hk, -⟩ := Link.exists_toSphere_eq (l.reverse.mapDiffeo S.toDiffeo) fun i t e =>
    hW i (t, 0) ((W.core i t).trans e)
  obtain ⟨R, hR⟩ := exists_toSphere_eq (W.copy k.toSphere fun i t => by rw [hk]) hW
  refine ⟨k.toPeriodOne, R.toPeriodOne, 1, K, one_pos, hK0, R.isOpenTubeFamily_toPeriodOne, rfl,
    fun z => ?_, fun j t z => ?_⟩
  · have h := mul_normSq_radialShrink_lt hK0.le z
    rw [Complex.ofReal_one, one_mul, ← sq_lt_one_iff₀ (norm_nonneg _),
      ← Complex.normSq_eq_norm_sq]
    exact lt_of_le_of_lt (le_mul_of_one_le_left (Complex.normSq_nonneg _)
      hK.1) h
  · rw [Knot.toSphereThree_eq_stereoInv]
    show R.toSphere j (2 * π * t, z) = _
    rw [hR]
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    simp [W]

/-- The cocycle of the read knot on the boundary cycle of a tube of the reading is minus the
linking number of the knot with that component. -/
theorem neg_sum_linkingCocycle_eq {k : Fin n → ℤ} (hk : Manifold3.IsChargeStructure.HasLinkingVector L l k)
    (hl : ∀ t, l 0 t ∈ interior T.exterior)
    (hp : ∀ t, l 0 t ≠ S.toDiffeo.symm spherePole) {C : Canon.Link} (hC : C.numComponents = 1)
    (hcurve : ∀ (j : Fin C.numComponents) (t : ℝ),
      Canon.toSphereThree (C.curve j t) = S.toDiffeo (l 0 (-(2 * π * t))))
    (i : Fin n) (c : Fin S.link.numComponents → ℤ) {y : singularChains C.complement 1}
    (hy : pushChain (subtypeInclusion C.complement) 1 y =
      tubeBoundary S.hasTubeFramings.1 (S.index i) c (1 / 8)) :
    -(∑ j, evalChain (C.linkingCocycle j) (pushChain C.complementMap 1 y)) = k i := by
  obtain ⟨P, hP0, hP1, hPk⟩ := hk i
  have hcore : ∀ t, Canon.toSphereThree (S.link.curve (S.index i) t) =
      S.toDiffeo (L i (2 * π * t)) := fun t => by
    rw [Knot.toSphereThree_eq_stereoInv, ← S.hasTubeFramings.1.core, S.stereoInv_tube,
      compressDisc_zero, T.core]
  obtain ⟨Q, hQ, -⟩ := Link.exists_toSphere_eq (P.mapDiffeo S.toDiffeo) fun a t e => by
    fin_cases a
    · exact hp t (by rw [← hP0 t, ← e]; exact (S.toDiffeo.symm_apply_apply _).symm)
    · refine stereoInv_ne_spherePole (S.link.curve (S.index i) ((2 * π)⁻¹ * t)) ?_
      rw [← Knot.toSphereThree_eq_stereoInv, hcore, mul_inv_cancel_left₀ (by positivity), ← hP1]
      exact e
  have hQa : ∀ a t, Canon.toSphereThree (Q.toPeriodOne.curve a t) =
      S.toDiffeo (P a (2 * π * t)) := fun a t => by
    rw [Knot.toSphereThree_eq_stereoInv]
    show Q.toSphere a (2 * π * t) = _
    rw [hQ]
    rfl
  have h1 : S.link.curve (S.index i) = Q.toPeriodOne.curve (1 : Fin 2) := funext fun t =>
    Canon.toSphereThree_injective
      ((hcore t).trans ((congrArg S.toDiffeo (hP1 _).symm).trans (hQa (1 : Fin 2) t).symm))
  have h0 : ∀ j, C.curve j = fun t => Q.toPeriodOne.curve (0 : Fin 2) (-t) := fun j => funext
    fun t => Canon.toSphereThree_injective ((hcurve j t).trans
      (((congrArg S.toDiffeo (hP0 _).symm).trans (by rw [mul_neg])).trans (hQa (0 : Fin 2) (-t)).symm))
  -- the tubes of radius one eighth miss the knot
  have hoff : ∀ (a : Fin S.link.numComponents) (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 / 8 →
      S.tube a (t, z) ∈ C.complement := fun a t z hz hm => by
    obtain ⟨j, u, e⟩ : ∃ j u, C.curve j u = S.tube a (t, z) := by simpa [Canon.Link.image] using hm
    obtain ⟨b, rfl⟩ := S.index.surjective a
    have e' : S.toDiffeo (l 0 (-(2 * π * u))) = S.toDiffeo (T b (2 * π * t, compressDisc z)) := by
      rw [← hcurve, e, Knot.toSphereThree_eq_stereoInv, S.stereoInv_tube]
    have hmem := hl (-(2 * π * u))
    rw [S.toDiffeo.injective e', T.interior_exterior, mem_compl_iff,
      T.apply_mem_closedTube_iff, norm_compressDisc, ← compressRadius_eighth] at hmem
    exact hmem (compressRadius_strictMono.monotoneOn (norm_nonneg z)
      (show (0 : ℝ) ≤ 1 / 8 by norm_num) hz)
  let hτ := S.hasTubeFramings.1
  have hnr : ∀ t : ℝ, ‖((1 / 8 : ℝ) : ℂ) * Canon.unitPoint t‖ = 1 / 8 := fun t => by
    rw [norm_mul, Canon.unitPoint, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have hr : ‖((1 / 8 : ℝ) : ℂ)‖ = 1 / 8 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  let e : C(unitInterval, ↥C.complement) :=
    ⟨fun t => ⟨S.tube (S.index i) (t, (1 / 8 : ℝ)), hoff _ t _ hr.le⟩,
      ((hτ.smooth _).continuous.comp
        (continuous_subtype_val.prodMk continuous_const)).subtype_mk _⟩
  have : ContractibleSpace (closedBall (0 : ℂ) (1 / 8)) :=
    (convex_closedBall 0 _).contractibleSpace ⟨0, mem_closedBall_self (by norm_num)⟩
  let disc : ∀ _ : Fin S.link.numComponents, C(closedBall (0 : ℂ) (1 / 8), ↥C.complement) :=
    fun j => ⟨fun z => ⟨S.tube j (0, z), hoff j 0 z (mem_closedBall_zero_iff.1 z.2)⟩,
      ((hτ.smooth j).continuous.comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  let rim : C(unitInterval, closedBall (0 : ℂ) (1 / 8)) :=
    ⟨fun t => ⟨((1 / 8 : ℝ) : ℂ) * Canon.unitPoint t, mem_closedBall_zero_iff.2 (hnr t).le⟩, by
      unfold Canon.unitPoint; fun_prop⟩
  obtain rfl : y = (Canon.pathSimplex e).toChain +
      ∑ j, c j • (Canon.pathSimplex ((disc j).comp rim)).toChain := by
    rw [← Canon.chainRestriction_pushChain C.complement y, hy]
    conv_rhs => rw [← Canon.chainRestriction_pushChain C.complement
      ((Canon.pathSimplex e).toChain + ∑ j, c j • (Canon.pathSimplex ((disc j).comp rim)).toChain)]
    simp only [tubeBoundary, tubeLongitudeChain, tubeMeridianChain, map_add, map_sum, map_zsmul,
      Canon.pushChain_toChain]
    rfl
  have hmer : ∀ k j, evalChain (C.linkingCocycle k) (pushChain C.complementMap 1
      (Canon.pathSimplex ((disc j).comp rim)).toChain) = 0 := fun k j => by
    let γ : Path (rim 0) (rim 0) := ⟨rim, rfl, Subtype.ext (by simp [rim, Canon.unitPoint])⟩
    rw [Canon.pushChain_toChain, Canon.evalChain_toChain]
    exact Canon.Link.linkingCocycle_map_loop_eq_zero γ
      (C.complementMap.continuous.comp (disc j).continuous) k
  have hdis : ∀ j, Canon.AreDisjointLoops (C.curve j) fun t => S.tube (S.index i) (t, (1 / 8 : ℝ)) :=
    fun j => ⟨(C.smooth j).of_le (by simp),
      ((hτ.smooth _).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp),
      C.periodic j, fun t => hτ.periodic _ t _,
      fun s t he => hoff _ t _ hr.le (mem_iUnion.2 ⟨j, s, he⟩)⟩
  have hd : Canon.AreDisjointLoops (Q.toPeriodOne.curve (1 : Fin 2))
      (Q.toPeriodOne.curve (0 : Fin 2)) :=
    Q.toPeriodOne.areDisjointLoops (by decide : (1 : Fin 2) ≠ 0)
  have hQk : Canon.linkingNumber hd = k i := by
    rw [← hPk, ← Link.sphereLinkingNumber_mapDiffeo P S.toDiffeo S.preserves, ← hQ,
      Link.sphereLinkingNumber_toSphere, ← Link.linkingNumber_toPeriodOne Q (by decide),
      ← Canon.linkingNumber_comm hd]
    rfl
  have hj : ∀ j, evalChain (C.linkingCocycle j) (pushChain C.complementMap 1
      (Canon.pathSimplex e).toChain) = -k i := fun j => by
    have h : Canon.AreDisjointLoops (C.curve j) (S.link.curve (S.index i)) := by
      rw [h1, h0]
      exact hd.comp_neg_right.symm
    rw [Canon.pushChain_toChain, Canon.evalChain_toChain,
      ← hQk, ← Canon.linkingNumber_comp_neg_right hd, ← Canon.linkingNumber_comm hd.comp_neg_right]
    refine (C.linkingCocycle_eq_linkingNumber j (C.complementMap.comp e) (hdis j).symm
      fun t => rfl).trans ?_
    rw [Canon.linkingNumber_comm (hdis j), Canon.Link.linkingNumber_longitude_eq_of_thin hτ
      (fun t s hs => hoff _ t _ (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, hr]; nlinarith [hs.2])) h (hdis j)]
    congr 1
    exact h0 j
  simp only [map_add, map_sum, map_zsmul, hmer, smul_zero, Finset.sum_const_zero, add_zero, hj]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hC, one_smul, neg_neg]

end SpaceReading

end Knot.Tube
