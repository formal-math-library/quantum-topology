/-
The degree of the turn of the axis over on a meridian disc.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CollarFields
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PositiveGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.CoreLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TurnedFieldCrossing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnknotSurgery

/-!
# The degree of the turn

On a disc the axis turned over through the radial vectors crosses zero once, with the degree `-1`,
as the turn on a normal disc of a circle of space counts the linking with it.  Hence for a linear
frame the degree of the turn is minus the sign of its determinant.

## Main definitions

* `Canon.FieldDegree.turnOver`: the axis turned over on the disc.

## Main results

* `Canon.FieldDegree.chainDegree_turnOver`
* `Canon.FieldDegree.hasTurnDegree_of_linear`
-/

noncomputable section

open Set Filter Topology Function
open scoped Real Manifold ContDiff

namespace Canon.FieldDegree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The inclusion of the circle in the plane. -/
def circleInclusion : C(Circle, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The axis turned over through the radial vectors, on the cylinder over the plane. -/
def turnOver : C(ℂ × ℝ, E3) :=
  ⟨fun q => vec (Real.cos (π * q.2)) (Real.sin (π * q.2) • q.1),
    UnknotTube.splitEquiv.symm.continuous.comp (by fun_prop)⟩

/-- The derivative of the turn at the crossing, read as coordinates. -/
private def crossingMap : ℂ × ℝ →L[ℝ] ℝ × ℂ :=
  (-(π • ContinuousLinearMap.snd ℝ ℂ ℝ)).prod (ContinuousLinearMap.fst ℝ ℂ ℝ)

private theorem hasFDerivAt_coordinates :
    HasFDerivAt (fun q : ℂ × ℝ => ((Real.cos (π * q.2), Real.sin (π * q.2) • q.1) : ℝ × ℂ))
      crossingMap crossingPoint := by
  have hπ : HasFDerivAt (fun q : ℂ × ℝ => π * q.2) (π • ContinuousLinearMap.snd ℝ ℂ ℝ)
      crossingPoint := hasFDerivAt_snd.const_mul π
  refine (hπ.cos.prodMk (hπ.sin.smul hasFDerivAt_fst)).congr_fderiv ?_
  ext q <;> simp [crossingMap, crossingPoint, ← div_eq_mul_inv]

private theorem coordinates_eq_zero {q : ℂ × ℝ} (hq : q ∈ crossingRegion) :
    ((Real.cos (π * q.2), Real.sin (π * q.2) • q.1) : ℝ × ℂ) = 0 ↔ q = crossingPoint := by
  constructor
  · intro h
    obtain ⟨hc, hs⟩ := Prod.ext_iff.1 h
    simp only [Prod.fst_zero, Prod.snd_zero] at hc hs
    have hz : q.1 = 0 := (smul_eq_zero.1 hs).resolve_left fun h0 => by
      have := Real.sin_sq_add_cos_sq (π * q.2)
      rw [h0, hc] at this
      norm_num at this
    refine Prod.ext hz ?_
    obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 hc
    have hn' : q.2 = (2 * n + 1) / 2 :=
      mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hn)
    have h1 := hq.2.1
    have h2 := hq.2.2
    rw [hn'] at h1 h2
    have h3 : (-1 : ℝ) < n := by linarith
    have h4 : (n : ℝ) < 1 := by linarith
    norm_cast at h3 h4
    obtain rfl : n = 0 := by omega
    rw [hn']
    norm_num [crossingPoint]
  · rintro rfl
    simp [crossingPoint, ← div_eq_mul_inv]

private theorem turnOver_eq_zero {q : ℂ × ℝ} (hq : q ∈ crossingRegion) :
    turnOver q = 0 ↔ q = crossingPoint :=
  UnknotTube.splitEquiv.symm.map_eq_zero_iff.trans (coordinates_eq_zero hq)

/-- A linear map carries the turn to a map with the same single zero. -/
private theorem tripleProduct_linear (D : E3 →L[ℝ] E3) (a b c : E3) :
    tripleProduct (D a) (D b) (D c) = D.det * tripleProduct a b c :=
  CircleSurgery.tripleProduct_map D.toLinearMap a b c

variable {c : singularChains ℂ 2}
  (hc : singularBoundary ℂ 1 c = pushChain circleInclusion 1 circleCycle)
include hc

/-- The prism over a disc is a cycle away from the crossing, among the times read. -/
private theorem prism_cycle :
    prismChain ℂ 1 2 c ∈ chainsWithin crossingRegion 3 ∧
      IsCycleAway {crossingPoint} (prismChain ℂ 1 2 c) := by
  have hu : c ∈ chainsWithin (univ : Set ℂ) 2 := by
    rw [chainsWithin_univ]; exact AddSubgroup.mem_top _
  refine ⟨chainsWithin_mono ?_ (prismChain_one_mem_chainsWithin hu), isCycleAway_succ.2 ?_⟩
  · exact fun q hq => ⟨trivial, lt_of_lt_of_le (by norm_num) hq.2.1,
      lt_of_le_of_lt hq.2.2 (by norm_num)⟩
  rw [singularBoundary_prismChain, hc]
  refine sub_mem (sub_mem ?_ ?_) (chainsWithin_mono ?_ (prismChain_mem_chainsWithin 1
    (pushChain_mem (B := {z : ℂ | z ≠ 0}) circleInclusion (fun a => Circle.coe_ne_zero a)
      circleCycle)))
  · refine pushChain_mem _ (B := ({crossingPoint}ᶜ : Set (ℂ × ℝ)))
      (fun z (h : _ = crossingPoint) => ?_) c
    have := (congrArg Prod.snd h : (1 : ℝ) = crossingPoint.2)
    norm_num [crossingPoint] at this
  · refine pushChain_mem _ (B := ({crossingPoint}ᶜ : Set (ℂ × ℝ)))
      (fun z (h : _ = crossingPoint) => ?_) c
    have := (congrArg Prod.snd h : (0 : ℝ) = crossingPoint.2)
    norm_num [crossingPoint] at this
  · exact fun q hq h => hq.1 (congrArg Prod.fst (show q = crossingPoint from h))

/-- **The turn over on a disc has degree minus one.** -/
theorem chainDegree_turnOver :
    chainDegree 0 (pushChain turnOver 3 (prismChain ℂ 1 2 c)) = -1 := by
  -- the turn about a circle of space
  let C := Link.unlink 1
  obtain ⟨τ, hτ⟩ : ∃ τ, C.IsOpenTubeFamily τ :=
    ⟨_, CircleSurgery.isOpenTubeFamily_circleTube 0⟩
  let i : Fin C.numComponents := ⟨0, Nat.zero_lt_one⟩
  have huniq : ∀ j : Fin C.numComponents, j = i := fun j => Subsingleton.elim (α := Fin 1) j i
  set E : Set E3 := range (τ i)
  have hE : IsOpen E := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨p, rfl⟩ := hx
    rw [← hτ.map_nhds_eq i p]
    exact range_mem_map
  have hCE : C.image ⊆ E := fun x hx => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    rw [huniq j]
    exact ⟨(t, 0), hτ.core i t⟩
  set v := Link.tubeExtend τ (fun i p => fderiv ℝ (τ i) p (1, 0)) (0 : E3)
  set w := Link.tubeExtend τ (fun i p => fderiv ℝ (τ i) p (0, p.2)) (0 : E3)
  have hper : ∀ u : ℝ × ℂ → ℝ × ℂ, (∀ t z, u (t + 1, z) = u (t, z)) → ∀ j t z,
      fderiv ℝ (τ j) (t + 1, z) (u (t + 1, z)) = fderiv ℝ (τ j) (t, z) (u (t, z)) :=
    fun u hu j t z => by rw [hτ.fderiv_add_one, hu]
  have hv : ∀ p, v (τ i p) = fderiv ℝ (τ i) p (1, 0) := fun p =>
    hτ.tubeExtend_apply (fun j t z => hper (fun _ => (1, 0)) (fun _ _ => rfl) j t z) i p
  have hw : ∀ p, w (τ i p) = fderiv ℝ (τ i) p (0, p.2) := fun p =>
    hτ.tubeExtend_apply (fun j t z => hper (fun q => (0, q.2)) (fun _ _ => rfl) j t z) i p
  have hd := (hτ.smooth i).continuous_fderiv (by simp)
  have hbij := hτ.deriv_bijective i
  have h0C : ∀ p, τ i p ∉ C.image → p.2 ≠ 0 := fun p hp h => hp <| mem_iUnion.2
    ⟨i, p.1, by rw [← hτ.core]; exact congrArg (τ i) (Prod.ext rfl h.symm)⟩
  have h : IsTurn E C.image v w fun _ => 1 :=
    { continuousOn_left := by
        rintro _ ⟨p, rfl⟩
        exact (hτ.continuousAt_tubeExtend
          (fun j t z => hper (fun _ => (1, 0)) (fun _ _ => rfl) j t z)
          (hd.clm_apply continuous_const).continuousAt).continuousWithinAt
      continuousOn_right := by
        rintro _ ⟨p, rfl⟩
        exact (hτ.continuousAt_tubeExtend
          (fun j t z => hper (fun q => (0, q.2)) (fun _ _ => rfl) j t z)
          (hd.clm_apply (by fun_prop)).continuousAt).continuousWithinAt
      continuousOn_weight := continuousOn_const
      ne_zero := by
        rintro _ ⟨p, rfl⟩ h0
        rw [hv] at h0
        simpa using (hbij p).1 (h0.trans (map_zero _).symm)
      independent := by
        rintro _ ⟨p, rfl⟩ hp
        rw [hv, hw, LinearIndependent.pair_iff]
        intro a b hab
        rw [← map_smul, ← map_smul, ← map_add] at hab
        have h0 := (hbij p).1 (hab.trans (map_zero _).symm)
        simp [Prod.ext_iff] at h0
        exact ⟨h0.1, h0.2.resolve_right (h0C p hp)⟩
      weight_eq_one := fun x _ => EventuallyEq.rfl }
  -- the derivative of the transverse field at the circle
  have htr : ∀ j t, ∃ D : E3 →L[ℝ] E3, HasFDerivAt w D (C.curve j t) ∧
      ∀ a b, 0 < tripleProduct (deriv (C.curve j) t) a b →
        0 < tripleProduct (v (C.curve j t)) (D a) (D b) := by
    intro j t
    obtain rfl := huniq j
    let T := (LinearEquiv.ofBijective (fderiv ℝ (τ i) (t, 0)).toLinearMap
      (hbij (t, 0))).toContinuousLinearEquiv
    have hT : HasStrictFDerivAt (τ i) (T : ℝ × ℂ →L[ℝ] E3) (t, 0) :=
      ((hτ.smooth i).contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    let P : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
      (0 : ℝ × ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
    have hwT : HasFDerivAt (fun p => fderiv ℝ (τ i) p (0, p.2))
        ((T : ℝ × ℂ →L[ℝ] E3).comp P) (t, 0) := by
      have h1 : HasFDerivAt (fderiv ℝ (τ i)) (fderiv ℝ (fderiv ℝ (τ i)) (t, 0)) (t, 0) :=
        (((hτ.smooth i).fderiv_right (m := 1) (show ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ∞ by
          exact_mod_cast (le_top : ((1 : ℕ∞) + 1) ≤ ⊤))).differentiable
          (by simp) _).hasFDerivAt
      refine (h1.clm_apply ((hasFDerivAt_const (0 : ℝ) (t, (0 : ℂ))).prodMk
        hasFDerivAt_snd)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun q => ?_
      simp [P, T, LinearEquiv.toContinuousLinearEquiv, LinearEquiv.ofBijective_apply, Prod.mk_zero_zero]
    refine ⟨((T : ℝ × ℂ →L[ℝ] E3).comp P).comp (T.symm : E3 →L[ℝ] ℝ × ℂ), ?_, fun a b hab => ?_⟩
    · rw [← hτ.core i t]
      refine HasFDerivAt.congr_of_eventuallyEq
        (HasFDerivAt.comp (g := fun p => fderiv ℝ (τ i) p (0, p.2)) (τ i (t, 0))
          (by rw [hT.localInverse_apply_image]; exact hwT) hT.to_localInverse.hasFDerivAt) ?_
      filter_upwards [hT.eventually_right_inverse] with y hy
      rw [comp_apply, ← hw, hy]
    · have hcore : deriv (C.curve i) t = T (1, 0) := by
        have := hT.hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
        refine Eq.trans ?_ this.deriv
        exact congrArg (fun f => deriv f t) (funext fun t => (hτ.core i t).symm)
      obtain ⟨a', rfl⟩ := T.surjective a
      obtain ⟨b', rfl⟩ := T.surjective b
      rw [hcore] at hab
      rw [show C.curve i t = τ i (t, 0) from (hτ.core i t).symm, hv]
      show 0 < tripleProduct (T (1, 0)) (T (P (T.symm (T a')))) (T (P (T.symm (T b'))))
      rw [T.symm_apply_apply, T.symm_apply_apply]
      let D : E3 →L[ℝ] E3 := (T : ℝ × ℂ →L[ℝ] E3).comp (UnknotTube.splitEquiv : E3 →L[ℝ] ℝ × ℂ)
      have e : ∀ q, T q = D (UnknotTube.splitEquiv.symm q) := fun q => by simp [D]
      rw [e, e, e, tripleProduct_linear] at hab ⊢
      have e2 : ∀ x y : ℝ × ℂ, tripleProduct (UnknotTube.splitEquiv.symm (1, 0))
          (UnknotTube.splitEquiv.symm (P x)) (UnknotTube.splitEquiv.symm (P y)) =
          tripleProduct (UnknotTube.splitEquiv.symm (1, 0)) (UnknotTube.splitEquiv.symm x)
            (UnknotTube.splitEquiv.symm y) := fun x y => by
        simp [tripleProduct, Matrix.det_fin_three, UnknotTube.splitEquiv, P]
      rwa [e2]
  -- the normal disc at time zero
  let g : C(ℂ, E) := ⟨fun z => ⟨τ i (0, z), mem_range_self _⟩,
    ((hτ.smooth i).continuous.comp (by fun_prop)).subtype_mk _⟩
  have hoff : ∀ a : Circle, τ i (0, (a : ℂ)) ∈ C.complement := fun a hm => by
    obtain ⟨j, s, e⟩ := mem_iUnion.1 hm
    exact Circle.coe_ne_zero a ((hτ.eq_imp j i _ _ ((hτ.core j s).trans e)).2.1).symm
  let gC : C(Circle, ↥C.complement) := ⟨fun a => ⟨τ i (0, (a : ℂ)), hoff a⟩,
    ((hτ.smooth i).continuous.comp (by fun_prop)).subtype_mk _⟩
  have hdeg := h.degree_eq_neg_sum_linkingCocycle hE hCE (fun j t => by
      obtain rfl := huniq j
      rw [← hτ.core i t, hw]
      exact map_zero _) htr (pushChain g 2 c) (y := pushChain gC 1 circleCycle) (by
      rw [← pushChain_singularBoundary, hc, ← pushChain_comp, ← pushChain_comp, ← pushChain_comp]
      rfl)
  -- its two readings
  set D : E3 →L[ℝ] E3 :=
    (fderiv ℝ (τ i) (0, 0)).comp (UnknotTube.splitEquiv : E3 →L[ℝ] ℝ × ℂ)
  obtain ⟨-, hpos⟩ := hτ.tubeSign_mul_tripleProduct_pos i (0, 0)
  have hdet : D.det = tripleProduct (fderiv ℝ (τ i) (0, 0) (1, 0))
      (fderiv ℝ (τ i) (0, 0) (0, 1)) (fderiv ℝ (τ i) (0, 0) (0, Complex.I)) := by
    have e := tripleProduct_linear D (UnknotTube.splitEquiv.symm (1, 0))
      (UnknotTube.splitEquiv.symm (0, 1)) (UnknotTube.splitEquiv.symm (0, Complex.I))
    rw [show tripleProduct (UnknotTube.splitEquiv.symm ((1 : ℝ), (0 : ℂ)))
      (UnknotTube.splitEquiv.symm ((0 : ℝ), (1 : ℂ)))
      (UnknotTube.splitEquiv.symm ((0 : ℝ), Complex.I)) = 1 by
        simp [tripleProduct, Matrix.det_fin_three, UnknotTube.splitEquiv], mul_one] at e
    rw [← e]
    simp [D]
  rw [← hdet] at hpos
  have hD0 : D.det ≠ 0 := right_ne_zero_of_mul hpos.ne'
  let F₁ : C(ℂ × ℝ, E3) := h.map.comp (g.prodMap (ContinuousMap.id ℝ))
  have hF₁ : ∀ q : ℂ × ℝ, F₁ q = fderiv ℝ (τ i) (0, q.1)
      (Real.cos (π * q.2), Real.sin (π * q.2) • q.1) := fun q => by
    show Real.cos (π * (q.2 * 1)) • v (τ i (0, q.1)) + Real.sin (π * (q.2 * 1)) • w (τ i (0, q.1))
      = _
    rw [hv, hw, mul_one, ← map_smul, ← map_smul, ← map_add]
    simp
  let F₂ : C(ℂ × ℝ, E3) := (⟨D, D.continuous⟩ : C(E3, E3)).comp turnOver
  have hd₁ : HasFDerivAt F₁ ((fderiv ℝ (τ i) (0, 0)).comp crossingMap) crossingPoint := by
    have h1 : HasFDerivAt (fun q : ℂ × ℝ => fderiv ℝ (τ i) ((0 : ℝ), q.1))
        ((fderiv ℝ (fderiv ℝ (τ i)) (0, 0)).comp
          ((0 : ℂ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℂ ℝ))) crossingPoint :=
      HasFDerivAt.comp (g := fderiv ℝ (τ i)) crossingPoint
        (((hτ.smooth i).fderiv_right (m := 1) (show ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ∞ by
          exact_mod_cast (le_top : ((1 : ℕ∞) + 1) ≤ ⊤))).differentiable
          (by simp) _).hasFDerivAt
        ((hasFDerivAt_const (0 : ℝ) crossingPoint).prodMk hasFDerivAt_fst)
    refine ((h1.clm_apply hasFDerivAt_coordinates).congr_of_eventuallyEq
      (Eventually.of_forall hF₁)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q => ?_
    simp [crossingPoint, ← div_eq_mul_inv, Prod.mk_zero_zero]
  have hd₂ : HasFDerivAt F₂ ((fderiv ℝ (τ i) (0, 0)).comp crossingMap) crossingPoint := by
    refine ((fderiv ℝ (τ i) (0, 0)).hasFDerivAt.comp crossingPoint
      hasFDerivAt_coordinates).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    show D (turnOver q) = _
    simp [D, turnOver, vec]
  obtain ⟨hcr, hcyc⟩ := prism_cycle hc
  have heq := chainDegree_pushChain_eq_of_crossing hd₁ hd₂
    (fun q hq => by
      rw [hF₁, ← map_zero (fderiv ℝ (τ i) (0, q.1)), (hbij _).1.eq_iff]
      exact coordinates_eq_zero hq)
    (fun q hq => by
      show D (turnOver q) = 0 ↔ _
      exact (map_eq_zero_iff D (D.toContinuousLinearEquivOfDetNeZero hD0).injective).trans
        (turnOver_eq_zero hq))
    (mul_self_pos.2 ?_) hcr hcyc
  rotate_left
  · have e : ∀ q, fderiv ℝ (τ i) (0, 0) q = D (UnknotTube.splitEquiv.symm q) := fun q => by
      simp [D]
    simp only [ContinuousLinearMap.comp_apply, e, tripleProduct_linear]
    refine mul_ne_zero hD0 ?_
    simp [crossingMap, tripleProduct, Matrix.det_fin_three, UnknotTube.splitEquiv, Real.pi_ne_zero]
  have hF : chainDegree 0 (pushChain F₂ 3 (prismChain ℂ 1 2 c)) =
      (SignType.sign D.det : ℤ) * chainDegree 0 (pushChain turnOver 3 (prismChain ℂ 1 2 c)) := by
    have hcross : IsCycleAway {0} (pushChain turnOver 3 (prismChain ℂ 1 2 c)) := by
      rw [isCycleAway_succ, ← pushChain_singularBoundary]
      refine pushChain_mem_chainsWithin turnOver (B := ({0}ᶜ : Set E3))
        (A := crossingRegion ∩ {crossingPoint}ᶜ)
        (fun q hq h0 => hq.2 ((turnOver_eq_zero hq.1).1 h0)) ?_
      exact mem_chainsWithin_inter (singularBoundary_mem_chainsWithin hcr)
        (isCycleAway_succ.1 hcyc)
    rw [pushChain_comp, chainDegree_pushChain
      (fun x hx h => hx ((D.toContinuousLinearEquivOfDetNeZero hD0).injective
        (h.trans (map_zero D).symm))) hcross, chainDegree_pushChain_linear hD0, mul_comm]
  have hS : h.degree (pushChain g 2 c) = chainDegree 0 (pushChain F₁ 3 (prismChain ℂ 1 2 c)) := by
    rw [IsTurn.degree, ← pushChain_prismChain, ← pushChain_comp]
  rw [hS, heq, hF] at hdeg
  -- the linking of the circle with the core
  have hdl := hτ.areDisjointLoops_tubeMeridian i i
  obtain ⟨ε, hε, hsgn, hlk⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (SignType.sign D.det : ℤ) = ε ∧
      Canon.linkingNumber hdl = ε := by
    rcases hτ.preservesOrientationAt_of_tubeSign i with ⟨hs, hp⟩ | ⟨hs, hp⟩ <;> rw [hs] at hpos
    · exact ⟨1, .inl rfl, by rw [sign_pos (by linarith)]; rfl,
        (hτ.linkingNumber_tubeMeridian_of_positive (hp 0) hdl).trans (if_pos rfl)⟩
    · exact ⟨-1, .inr rfl, by rw [sign_neg (by linarith)]; rfl,
        (hτ.linkingNumber_tubeMeridian_of_negative (hp 0) hdl).trans (if_pos rfl)⟩
  have hsum : ∑ j, evalChain (C.linkingCocycle j)
      (pushChain C.complementMap 1 (pushChain gC 1 circleCycle)) = ε := by
    rw [show (Finset.univ : Finset (Fin C.numComponents)) = {i} from
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun j _ => huniq j⟩,
      Finset.sum_singleton, ← hlk, circleCycle, pushChain_toChain, pushChain_toChain,
      evalChain_toChain]
    exact C.linkingCocycle_eq_linkingNumber i (C.complementMap.comp (gC.comp circlePath.toContinuousMap))
      hdl fun t => rfl
  rw [hsum, hsgn] at hdeg
  rcases hε with rfl | rfl <;> linarith

omit hc

variable {A : C(Circle × E3, E3)}

/-- **For a linear frame the degree of the turn is minus the sign of its determinant.** -/
theorem hasTurnDegree_of_linear (L : Circle → E3 →L[ℝ] E3) (hL : ∀ a v, A (a, v) = L a v)
    (hdet : ∀ a, (L a).det ≠ 0) : HasTurnDegree A (-(SignType.sign (L 1).det : ℤ)) := by
  have hA : IsFrame A :=
    { ne_zero := fun a v hv h => hv (((L a).toContinuousLinearEquivOfDetNeZero (hdet a)).injective
        ((hL a v).symm.trans (h.trans (map_zero _).symm)))
      map_neg := fun a v => by rw [hL, hL, map_neg] }
  have hz := singularBoundary_circleCycle
  -- a path from the axis over through a radial vector
  let γ : C(ℝ, E3) := ⟨fun t => turnOver (1, t), by fun_prop⟩
  have hγ : ∀ t, γ t ≠ 0 := fun t h => by
    obtain ⟨h1, h2⟩ := vec_eq_zero.1 h
    have := Real.sin_sq_add_cos_sq (π * t)
    rw [h1, (smul_eq_zero.1 h2).resolve_right one_ne_zero] at this
    norm_num at this
  have hγ0 : γ 0 = axis := by simp [γ, turnOver, axis]
  have hγ1 : γ 1 = -axis := by simp [γ, turnOver, axis, neg_vec]
  have hT := isFrame_twisted hA
  -- on the torus the frame and the turn separate
  let B : C((Circle × Circle) × E3, E3) := ⟨fun q => A (q.1.1, rot (q.1.2, q.2)), by fun_prop⟩
  let B' : C((Circle × Circle) × E3, E3) := ⟨fun q => A (q.1.1, q.2), by fun_prop⟩
  have hB : ∀ x v, v ≠ 0 → B (x, v) ≠ 0 := fun x v hv =>
    hA.ne_zero _ _ (isFrame_rot.ne_zero _ _ hv)
  have hB' : ∀ x v, v ≠ 0 → B' (x, v) ≠ 0 := fun x v hv => hA.ne_zero _ _ hv
  let f : C(unitInterval × ℝ, Circle × Circle) :=
    ⟨fun r => (Circle.exp (2 * π * (r.2 * r.1)), Circle.exp (2 * π * r.1)), by fun_prop⟩
  let zI : singularChains unitInterval 1 := (pathSimplex (ContinuousMap.id unitInterval)).toChain
  set S := pushChain f 2 (prismChain unitInterval 1 1 zI)
  have hn : ∀ (G : C((Circle × Circle) × ℝ, E3)) (hG : ∀ p, G p ≠ 0),
      cylinderClass G (singularBoundary _ 1 S) =
        degreeClass (pushChain (timeSlice G 1) 2 S) -
          degreeClass (pushChain (timeSlice G 0) 2 S) := fun G hG =>
    (degreeClass_sub_eq_cylinderClass hG S).symm
  have hΔ : cylinderClass (frameFamily B γ) (singularBoundary _ 1 S) =
      cylinderClass (frameFamily B' γ) (singularBoundary _ 1 S) := by
    rw [hn _ fun p => hB _ _ (hγ _), hn _ fun p => hB' _ _ (hγ _)]
    rw [show timeSlice (frameFamily B γ) 1 = timeSlice (frameFamily B' γ) 1 from
        ContinuousMap.ext fun x => by simp [timeSlice, frameFamily, B, B', hγ1, rot_neg_axis],
      show timeSlice (frameFamily B γ) 0 = timeSlice (frameFamily B' γ) 0 from
        ContinuousMap.ext fun x => by simp [timeSlice, frameFamily, B, B', hγ0, rot_axis]]
  let diag : C(Circle, Circle × Circle) := ⟨fun a => (a, a), by fun_prop⟩
  let right : C(Circle, Circle × Circle) := ⟨fun a => (1, a), by fun_prop⟩
  have hS : singularBoundary _ 1 S = pushChain diag 1 circleCycle - pushChain right 1 circleCycle -
      pushChain f 1 (prismChain unitInterval 1 0 (singularBoundary _ 0 zI)) := by
    rw [← pushChain_singularBoundary, singularBoundary_prismChain, map_sub, map_sub,
      ← pushChain_comp, ← pushChain_comp]
    simp only [zI, circleCycle, pushChain_toChain]
    congr 3
    · refine ContinuousMap.ext fun t => Prod.ext ?_ ?_ <;>
        simp [f, diag, pathSimplex, circlePath]
    · refine ContinuousMap.ext fun t => Prod.ext ?_ ?_ <;>
        simp [f, right, pathSimplex, circlePath]
  have hend : cylinderClass (frameFamily B γ)
        (pushChain f 1 (prismChain unitInterval 1 0 (singularBoundary _ 0 zI))) =
      cylinderClass (frameFamily B' γ)
        (pushChain f 1 (prismChain unitInterval 1 0 (singularBoundary _ 0 zI))) := by
    refine cylinderClass_congr (A := {x | x.2 = 1}) ?_ fun x hx t _ => ?_
    · refine pushChain_mem_chainsWithin f (A := ({0, 1} : Set unitInterval) ×ˢ univ) ?_
        (prismChain_mem_chainsWithin 1 ?_)
      · rintro ⟨s, r⟩ ⟨hs, -⟩
        rcases hs with h | h <;> simp at h <;> simp [f, h]
      · simp only [zI, singularBoundary_pathSimplex]
        exact sub_mem (toChain_mem_chainsOf (by rintro _ ⟨t, rfl⟩; simp))
          (toChain_mem_chainsOf (by rintro _ ⟨t, rfl⟩; simp))
    · have h1 : ∀ v : E3, rot ((1 : Circle), v) = v := fun v => by simp [rot]
      simp only [frameFamily, B, B', ContinuousMap.coe_mk]
      rw [show x.2 = 1 from hx, h1]
  rw [hS, map_sub, map_sub, map_sub, map_sub, hend, sub_left_inj, cylinderClass_pushChain,
    cylinderClass_pushChain, cylinderClass_pushChain, cylinderClass_pushChain] at hΔ
  rw [show (frameFamily B γ).comp (diag.prodMap (ContinuousMap.id ℝ)) = frameFamily (twisted A) γ
      from ContinuousMap.ext fun p => rfl,
    show (frameFamily B' γ).comp (diag.prodMap (ContinuousMap.id ℝ)) = frameFamily A γ
      from ContinuousMap.ext fun p => rfl] at hΔ
  -- the constant frame
  set L₁ : C(E3, E3) := ⟨L 1, (L 1).continuous⟩
  obtain ⟨c, hc⟩ := exists_boundary_eq_of_cycle (z := pushChain circleInclusion 1 circleCycle)
    (by rw [← pushChain_singularBoundary, hz, map_zero])
  let flat : C(ℂ × ℝ, E3) := ⟨fun q => γ q.2, by fun_prop⟩
  set P := prismChain ℂ 1 2 c
  obtain ⟨hcr, hcyc⟩ := prism_cycle hc
  have hflat : pushChain flat 3 P ∈ chainsWithin ({0}ᶜ : Set E3) 3 :=
    pushChain_mem _ (fun q => hγ _) P
  have hturn : singularBoundary E3 2 (pushChain turnOver 3 P) ∈
      chainsWithin ({0}ᶜ : Set E3) 2 := by
    rw [← pushChain_singularBoundary]
    exact pushChain_mem_chainsWithin turnOver (B := ({0}ᶜ : Set E3))
        (A := crossingRegion ∩ {crossingPoint}ᶜ)
      (fun q hq h0 => hq.2 ((turnOver_eq_zero hq.1).1 h0))
      (mem_chainsWithin_inter (singularBoundary_mem_chainsWithin hcr) (isCycleAway_succ.1 hcyc))
  set Z := singularBoundary E3 2 (pushChain turnOver 3 P) -
    singularBoundary E3 2 (pushChain flat 3 P)
  have hZm : Z ∈ chainsWithin ({0}ᶜ : Set E3) 2 :=
    sub_mem hturn (singularBoundary_mem_chainsWithin hflat)
  have hZ0 : singularBoundary E3 1 Z = 0 := by
    rw [map_sub, singularBoundary_boundary, singularBoundary_boundary, sub_zero]
  have hZd : sphereDegree Z = -1 := by
    rw [sphereDegree_sub hturn (singularBoundary_boundary _)
      (singularBoundary_mem_chainsWithin hflat) (singularBoundary_boundary _),
      sphereDegree_boundary hflat, sphereDegree_eq hturn rfl, chainDegree_turnOver hc, sub_zero]
  have hcyl : pushChain L₁ 2 Z =
      pushChain ((frameFamily B' γ).comp (right.prodMap (ContinuousMap.id ℝ))) 2
          (prismChain Circle 1 1 circleCycle) -
        pushChain ((frameFamily B γ).comp (right.prodMap (ContinuousMap.id ℝ))) 2
          (prismChain Circle 1 1 circleCycle) := by
    simp only [Z, P]
    rw [← pushChain_singularBoundary, ← pushChain_singularBoundary,
      singularBoundary_prismChain, hc, ← pushChain_prismChain, map_sub, map_sub, map_sub, map_sub]
    simp only [← pushChain_comp, map_sub]
    have hend' : ∀ t : ℝ, (t = 0 ∨ t = 1) →
        turnOver.comp ((ContinuousMap.id ℂ).prodMk (ContinuousMap.const ℂ t)) =
          flat.comp ((ContinuousMap.id ℂ).prodMk (ContinuousMap.const ℂ t)) := fun t ht =>
      ContinuousMap.ext fun z => by rcases ht with rfl | rfl <;> simp [turnOver, flat, γ]
    rw [hend' 1 (Or.inr rfl), hend' 0 (Or.inl rfl), sub_sub_sub_cancel_left]
    refine congrArg₂ (· - ·) (congrArg (fun G => pushChain G 2 _) ?_)
      (congrArg (fun G => pushChain G 2 _) ?_)
    · exact ContinuousMap.ext fun p => by
        simp [L₁, flat, frameFamily, B', right, hL]
    · exact ContinuousMap.ext fun p => by
        simp only [L₁, frameFamily, B, right, hL, turnOver, γ, circleInclusion,
          ContinuousMap.comp_apply, ContinuousMap.prodMap, ContinuousMap.id_apply,
          ContinuousMap.coe_mk, Prod.map, rot_vec, Complex.real_smul, mul_one]
        exact congrArg (fun w => L 1 (vec _ w)) (mul_comm _ (p.1 : ℂ))
  have hd : HasDegree (degreeClass (pushChain L₁ 2 Z)) (-(SignType.sign (L 1).det : ℤ)) :=
    ⟨_, pushChain_mem_chainsWithin L₁
        (B := ({0}ᶜ : Set E3)) (fun v (hv : v ≠ 0) (h : L 1 v = 0) => hv
          (((L 1).toContinuousLinearEquivOfDetNeZero (hdet 1)).injective
            (h.trans (map_zero _).symm))) hZm,
      by rw [← pushChain_singularBoundary, hZ0, map_zero],
      by rw [sphereDegree_pushChain_linear (hdet 1) hZm hZ0, hZd, mul_neg_one], rfl⟩
  rw [hcyl, degreeClass, QuotientAddGroup.mk_sub] at hd
  unfold HasTurnDegree
  rw [← cylinderClass_eq_arcClass hA (G := frameFamily A γ) γ (fun _ _ _ => rfl) (fun t _ => hγ t)
      hγ0 hγ1 hz,
    ← cylinderClass_eq_arcClass hT (G := frameFamily (twisted A) γ) γ (fun _ _ _ => rfl)
      (fun t _ => hγ t) hγ0 hγ1 hz]
  convert hd using 1
  change _ = cylinderClass ((frameFamily B' γ).comp (right.prodMap (ContinuousMap.id ℝ)))
    circleCycle - cylinderClass ((frameFamily B γ).comp (right.prodMap (ContinuousMap.id ℝ)))
    circleCycle
  linear_combination (norm := abel) -hΔ

end Canon.FieldDegree
