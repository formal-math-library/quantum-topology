/-
The moved ball with the diameter as the reflection of the ball with the orthogonal arc.
-/
import Canon.Bridge.Proofs.CGP.State.Reflect.Cobordism
import Canon.Bridge.Proofs.CGP.State.UnitBallMotion
import Canon.Bridge.Proofs.CGP.State.UnitBallRecognition
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.EmptyParts

/-!
# The moved ball with the diameter

A cobordism from the empty surface to the reflection of the sphere of degree `0`, recoloured,
that lies in space on the closed ball, with its arc on the diameter of the first axis run
backwards, its band on the negative side of the second coordinate up to the velocity and its
boundary parametrised through the motion `CGP.UnitBall.toArcBall`, is diffeomorphic to the
recoloured reflection of the ball with the orthogonal arc.

## Main results

* `CGP.UnitBall.isTransverselyHomotopic_image`: the moved band is homotopic to the turned one.
* `CGP.UnitBall.isDiffeomorphic_reflect_ball`.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff Topology Real

namespace CGP.UnitBall

open Canon (differential collarModel IsTransverselyHomotopic)
open Canon.BallArc (point normal tangent)
open Canon.DecoratedSurface (gradingSphere)

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### The band in space -/

/-- A vector in the vertical plane with a part along the band is independent of the arc. -/
theorem linearIndependent_tangent_combination {t a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    LinearIndependent ℝ ![-tangent t, a • normal t + b • EuclideanSpace.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun x y e => ?_
  have e1 : y * b = 0 := by
    have := congrArg (fun w : E3 => w 1) e
    simpa [tangent, normal] using this
  have e' : (-x) • tangent t + (y * a) • normal t = 0 := by
    refine Eq.trans ?_ e
    rw [smul_add, smul_smul, smul_smul, e1, zero_smul, add_zero, neg_smul, smul_neg]
  obtain ⟨hx, hy⟩ :=
    LinearIndependent.pair_iff.1 (Canon.BallArc.linearIndependent_tangent_normal t) _ _ e'
  refine ⟨neg_eq_zero.1 hx, ?_⟩
  rcases h with h | h
  · exact (mul_eq_zero.1 hy).resolve_right h
  · exact (mul_eq_zero.1 e1).resolve_right h

/-- A vector across the diameter is independent of the diameter. -/
theorem linearIndependent_axis_pair {k : ℝ} (hk : k ≠ 0) {w : E3} (h : w 1 ≠ 0 ∨ w 2 ≠ 0) :
    LinearIndependent ℝ ![k • EuclideanSpace.single 0 1, w] := by
  refine LinearIndependent.pair_iff.2 fun x y e => ?_
  have e0 : x * k + y * w 0 = 0 := by
    have := congrArg (fun w : E3 => w 0) e
    simpa using this
  have e1 : y * w 1 = 0 := by
    have := congrArg (fun w : E3 => w 1) e
    simpa using this
  have e2 : y * w 2 = 0 := by
    have := congrArg (fun w : E3 => w 2) e
    simpa using this
  have hy : y = 0 :=
    h.elim (fun h => (mul_eq_zero.1 e1).resolve_right h) fun h => (mul_eq_zero.1 e2).resolve_right h
  subst hy
  exact ⟨(mul_eq_zero.1 (by simpa using e0)).resolve_right hk, rfl⟩

/-- At an end of the arc the place on the diameter is an end of the diameter. -/
theorem sq_eq_one_of_toArcBall {x t : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (ht : t = 0 ∨ t = 1)
    (h : toArcBall (axisVec x) = point t) : x ^ 2 = 1 := by
  have h0 := congrArg (fun w : E3 => w 0) h
  rw [toArcBall_axisVec] at h0
  have hne : (9 : ℝ) + x ^ 2 ≠ 0 := by positivity
  rcases ht with rfl | rfl
  · rw [Canon.BallArc.point_zero] at h0
    simp at h0
    field_simp at h0
    have : (x + 1) * (x + 9) = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e
    · rw [eq_neg_of_add_eq_zero_left e]; ring
    · exact absurd hx.1 (by linarith)
  · rw [Canon.BallArc.point_one] at h0
    simp at h0
    field_simp at h0
    have : (x - 1) * (x - 9) = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e
    · rw [sub_eq_zero.1 e]; ring
    · exact absurd hx.2 (by linarith)

/-- The moved band of the diameter, on the negative side of the second coordinate up to the
velocity, is transversely homotopic to the band of the arc turned around. -/
theorem isTransverselyHomotopic_image {p v : ℝ → E3} (hp : ContDiffOn ℝ ∞ p (Icc 0 1))
    (hv : ContDiffOn ℝ ∞ v (Icc 0 1))
    (hax : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (-1 : ℝ) 1, p t = axisVec x)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, toArcBall (p t) = point (1 - t))
    (hband : ∀ t ∈ Ioo (0 : ℝ) 1, v t 2 < 0 ∨ v t 2 = 0 ∧ v t 1 < 0)
    (hend : ∀ t ∈ ({0, 1} : Set ℝ), ∃ a : ℝ, 0 < a ∧
      fderiv ℝ toArcBall (p t) (v t) = a • -normal (1 - t)) :
    IsTransverselyHomotopic (fun t => point (1 - t)) (fun t => -normal (1 - t))
      fun t => fderiv ℝ toArcBall (p t) (v t) := by
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, normSq3 (p t) ≤ 1 := fun t ht => by
    obtain ⟨x, hx, e⟩ := hax t ht
    exact e ▸ normSq3_axisVec_le hx
  have hd : ∀ t, deriv (fun t => point (1 - t)) t = -tangent (1 - t) := fun t =>
    (((Canon.BallArc.hasDerivAt_point (1 - t)).scomp t
      ((hasDerivAt_id' t).const_sub 1)).congr_deriv (by simp)).deriv
  -- the velocity comes from the diameter
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℝ, k ≠ 0 ∧
      -tangent (1 - t) = fderiv ℝ toArcBall (p t) (k • EuclideanSpace.single 0 1) := by
    intro t ht
    have hdp := ((hp.differentiableOn (by simp)) t ht).hasDerivWithinAt
    have hcoord : ∀ i : Fin 3, i ≠ 0 → derivWithin p (Icc 0 1) t i = 0 := fun i hi => by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hdp
      have h2 : HasDerivWithinAt (fun s => EuclideanSpace.proj (𝕜 := ℝ) i (p s)) 0
          (Icc 0 1) t := by
        refine (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ)).congr_of_mem (fun s hs => ?_) ht
        obtain ⟨x, -, e⟩ := hax s hs
        fin_cases i <;> simp_all [axisVec]
      exact (hI t ht).eq_deriv _ h1 h2
    have he : derivWithin p (Icc 0 1) t =
        derivWithin p (Icc 0 1) t 0 • EuclideanSpace.single 0 1 := by
      ext i
      fin_cases i <;> simp [hcoord 1 (by decide), hcoord 2 (by decide)]
    have h3 : HasDerivWithinAt (toArcBall ∘ p)
        (fderiv ℝ toArcBall (p t) (derivWithin p (Icc 0 1) t)) (Icc 0 1) t :=
      ((contDiffAt_toArcBall (hle t ht)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivWithinAt t hdp
    have h4 : HasDerivWithinAt (toArcBall ∘ p) (-tangent (1 - t)) (Icc 0 1) t := by
      refine ((((Canon.BallArc.hasDerivAt_point (1 - t)).scomp t
        ((hasDerivAt_id' t).const_sub 1)).congr_deriv (by simp)).hasDerivWithinAt).congr_of_mem
        (fun s hs => hc s hs) ht
    have e := (hI t ht).eq_deriv _ h4 h3
    rw [he] at e
    refine ⟨_, fun h0 => ?_, e⟩
    rw [h0, zero_smul, map_zero] at e
    exact (Canon.BallArc.linearIndependent_tangent_normal (1 - t)).ne_zero 0 (neg_eq_zero.1 e)
  -- the image of the second vector
  have hmid : ∀ t ∈ Icc (0 : ℝ) 1, ∃ A B : ℝ, 0 ≤ A ∧ (A ≠ 0 ∨ B ≠ 0) ∧
      (t ∈ ({0, 1} : Set ℝ) → B = 0 ∧ 0 < A) ∧
      fderiv ℝ toArcBall (p t) (-EuclideanSpace.single 1 1) =
        (-A) • normal (1 - t) + B • EuclideanSpace.single 1 1 := by
    intro t ht
    obtain ⟨x, hx, e⟩ := hax t ht
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hsin : 0 ≤ Real.sin (π / 2 * x ^ 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, sq_nonneg x])
    refine ⟨12 * Real.sin (π / 2 * x ^ 2) / (9 + x ^ 2),
      16 * Real.cos (π / 2 * x ^ 2) / (9 + x ^ 2), by positivity, ?_, fun hte => ?_, ?_⟩
    · by_contra h
      push Not at h
      have h0 : (9 : ℝ) + x ^ 2 ≠ 0 := by positivity
      have hs : Real.sin (π / 2 * x ^ 2) = 0 := by simpa [h0] using h.1
      have hco : Real.cos (π / 2 * x ^ 2) = 0 := by simpa [h0] using h.2
      have := Real.sin_sq_add_cos_sq (π / 2 * x ^ 2)
      rw [hs, hco] at this
      norm_num at this
    · have h1 : x ^ 2 = 1 := sq_eq_one_of_toArcBall (t := 1 - t) hx
        (by rcases hte with rfl | rfl <;> simp) (e ▸ hc t ht)
      rw [h1, mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
    · rw [map_neg, e, fderiv_toArcBall_axis hx, ← e, hc t ht, arcNormalAt_point, neg_sub,
        neg_smul]
      abel
  have hDp : ContDiffOn ℝ ∞ (fun t => fderiv ℝ toArcBall (p t)) (Icc 0 1) := fun t ht =>
    ((contDiffAt_toArcBall (hle t ht)).fderiv_right (m := ∞) (by simp)).comp_contDiffWithinAt t
      (hp t ht)
  have hm : ContDiffOn ℝ ∞
      (fun t => fderiv ℝ toArcBall (p t) (-EuclideanSpace.single 1 1)) (Icc 0 1) :=
    hDp.clm_apply contDiffOn_const
  have hn : ContDiffOn ℝ ∞ (fun t => -normal (1 - t)) (Icc (0 : ℝ) 1) :=
    (Canon.BallArc.contDiff_normal.comp (contDiff_const.sub contDiff_id)).neg.contDiffOn
  refine (IsTransverselyHomotopic.of_linear (n' := fun t => fderiv ℝ toArcBall (p t)
    (-EuclideanSpace.single 1 1)) hn hm (fun u hu t ht => ?_) fun t hte => ?_).trans
      (IsTransverselyHomotopic.of_linear hm (hDp.clm_apply hv) (fun u hu t ht => ?_)
        fun t hte => ?_)
  · obtain ⟨A, B, hA, hAB, hends, e⟩ := hmid t ht
    rw [hd, show (1 - u) • -normal (1 - t) + u • fderiv ℝ toArcBall (p t)
        (-EuclideanSpace.single 1 1) = (-((1 - u) + u * A)) • normal (1 - t) +
          (u * B) • EuclideanSpace.single 1 1 by rw [e]; module]
    refine linearIndependent_tangent_combination ?_
    rcases hu.1.eq_or_lt with rfl | hu0
    · simp
    rcases hA.eq_or_lt with rfl | hA0
    · exact Or.inr (mul_ne_zero hu0.ne' (hAB.resolve_left fun h => h rfl))
    · refine Or.inl (neg_ne_zero.2 ?_)
      have := mul_pos hu0 hA0
      linarith [hu.2]
  · have htI : t ∈ Icc (0 : ℝ) 1 := by rcases hte with rfl | rfl <;> simp
    obtain ⟨A, B, hA, hAB, hends, e⟩ := hmid t htI
    obtain ⟨rfl, hA0⟩ := hends hte
    exact ⟨A, hA0, by rw [e]; module⟩
  · rw [hd]
    by_cases hte : t ∈ ({0, 1} : Set ℝ)
    · obtain ⟨A, B, hA, hAB, hends, e⟩ := hmid t ht
      obtain ⟨rfl, hA0⟩ := hends hte
      obtain ⟨a, ha, e'⟩ := hend t hte
      rw [e, e', show (1 - u) • ((-A) • normal (1 - t) + (0 : ℝ) • EuclideanSpace.single 1 1) +
        u • a • -normal (1 - t) = (-((1 - u) * A + u * a)) • normal (1 - t) +
          (0 : ℝ) • EuclideanSpace.single 1 1 by module]
      refine linearIndependent_tangent_combination (Or.inl (neg_ne_zero.2 ?_))
      rcases hu.1.eq_or_lt with rfl | hu0
      · simpa using hA0.ne'
      · have := mul_pos hu0 ha
        nlinarith [mul_nonneg (sub_nonneg.2 hu.2) hA0.le]
    · have htI : t ∈ Ioo (0 : ℝ) 1 := by
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hte
        exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hte.1), lt_of_le_of_ne ht.2 hte.2⟩
      obtain ⟨k, hk, e⟩ := hvel t ht
      rw [e, ← map_smul, ← map_smul (fderiv ℝ toArcBall (p t)) u (v t), ← map_add]
      have hl : LinearIndependent ℝ ![k • EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
          (1 - u) • -EuclideanSpace.single 1 1 + u • v t] := by
        refine linearIndependent_axis_pair hk ?_
        rcases hu.1.eq_or_lt with rfl | hu0
        · exact Or.inl (by simp)
        rcases hband t htI with h | ⟨h, h'⟩
        · exact Or.inr (by simp [hu0.ne', h.ne])
        · refine Or.inl (ne_of_lt ?_)
          have := mul_neg_of_pos_of_neg hu0 h'
          simp
          linarith [hu.2]
      have hi : Injective (fderiv ℝ toArcBall (p t)) :=
        (bijective_fderiv_toArcBall (hle t ht)).1
      refine LinearIndependent.pair_iff.2 fun x y exy =>
        LinearIndependent.pair_iff.1 hl x y (hi ?_)
      rw [map_add, map_smul (fderiv ℝ toArcBall (p t)) x, map_smul (fderiv ℝ toArcBall (p t)) y,
        map_zero]
      exact exy
  · have htI : t ∈ Icc (0 : ℝ) 1 := by rcases hte with rfl | rfl <;> simp
    obtain ⟨A, B, hA, hAB, hends, e⟩ := hmid t htI
    obtain ⟨rfl, hA0⟩ := hends hte
    obtain ⟨a, ha, e'⟩ := hend t hte
    refine ⟨a / A, div_pos ha hA0, ?_⟩
    rw [e', e, zero_smul, add_zero, smul_smul]
    match_scalars
    field_simp

/-! ### The cobordism -/

variable {r : ℕ} [r.AtLeastTwo]

/-- The reflection of the empty surface is empty. -/
instance isEmpty_carrier_reflect_empty :
    IsEmpty (Canon.DecoratedSurface.empty r).reflect.surface.carrier :=
  inferInstanceAs (IsEmpty (Canon.ClosedOrientedManifold.empty 2).carrier)

/-- The band of an edge is smooth in space. -/
private theorem contDiffOn_field {S T : Canon.DecoratedSurface r}
    {W : Canon.DecoratedCobordism S T} {κ : W.Carrier → E3}
    (hκ : ContMDiff (collarModel 2) (𝓡 3) ∞ κ) (j : Fin W.graph.numEdges) :
    ContDiffOn ℝ ∞ (fun t => differential (collarModel 2) (𝓡 3) κ (W.graph.curve (.inr j) t)
      (W.graph.band (.inr j) t).2) (Icc 0 1) :=
  ((contMDiff_snd_tangentBundle_modelSpace E3 𝓘(ℝ, E3)).comp_contMDiffOn
    ((hκ.contMDiff_tangentMap (m := ∞) le_rfl).comp_contMDiffOn
      (W.graph.smooth_edge j))).contDiffOn

/-- The signed vectors of the reflected sphere are the normals of the turned arc at its ends. -/
theorem end_vector_eq (b b' : Fin 2)
    (h : point (1 - (b : ℕ)) = (Canon.DecoratedSurface.gradingPoint (![0, 2] b')).proj.1) :
    (if (!decide (b' = 0)) = true then (1 : ℝ) else -1) • Canon.sphereIncl
        (Canon.DecoratedSurface.gradingPoint (![0, 2] b')).proj
        (Canon.DecoratedSurface.gradingPoint (![0, 2] b')).2 =
      (6 / 5 : ℝ) • -normal (1 - (b : ℕ)) := by
  rw [Canon.BallArc.sphereIncl_gradingPoint]
  rw [Canon.DecoratedSurface.coe_gradingPoint] at h
  have hp0 := congrArg (fun w : E3 => w 0) h
  fin_cases b <;> fin_cases b' <;>
    norm_num [Canon.BallArc.point_zero, Canon.BallArc.point_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail] at hp0 <;>
    ext k <;> fin_cases k <;>
    norm_num [normal, Canon.BallArc.angle, Canon.BallArc.sin_halfAngle,
      Canon.BallArc.cos_halfAngle, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- An end of the arc of a cobordism into the reflected sphere has, in space, the band of the
turned arc up to a positive factor. -/
theorem exists_end_band
    {θ : Canon.UnrolledWeightModule.Recolouring r}
    {W : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
      ((gradingSphere r 0).reflect.recolour θ)}
    (hC : W.graph.numCoupons = 0) (i : Fin W.graph.numEdges) {κ : W.Carrier → E3}
    (hκ : ContMDiff (collarModel 2) (𝓡 3) ∞ κ) (hout : ∀ y, κ (W.bordism.outFace y) = y.1)
    (b : Fin 2) {t : ℝ} (ht : ((b : ℕ) : ℝ) = t)
    (hb : κ (W.graph.curve (.inr i) t) = point (1 - t)) :
    ∃ a : ℝ, 0 < a ∧ differential (collarModel 2) (𝓡 3) κ (W.graph.curve (.inr i) t)
      (W.graph.band (.inr i) t).2 = a • -normal (1 - t) := by
  subst ht
  have : IsEmpty (Fin W.graph.numCoupons) := by rw [hC]; infer_instance
  obtain ⟨e, he⟩ : ∃ e, W.graph.endpoint (i, b) = Sum.inr e := by
    rcases he : W.graph.endpoint (i, b) with x | e
    · exact isEmptyElim x.1
    · exact ⟨e, rfl⟩
  have h := W.isMarkedEnd i b e he
  revert h
  rcases W.endEquiv e with q | q
  · exact q.elim0
  rintro ⟨⟨-, hproj, -, a, ha, hband⟩, -⟩
  obtain ⟨b', rfl⟩ := (Canon.BallArc.pointIndex r).surjective q
  obtain ⟨h1, h2, -⟩ := Canon.BallArc.gradingSphere_pointIndex r b'
  have hcur : W.graph.curve (.inr i) (b : ℕ) = W.bordism.outFace
      ((gradingSphere r 0).point (Canon.BallArc.pointIndex r b')).proj := hproj
  have hincl : ∀ y w, differential (collarModel 2) (𝓡 3) κ (W.bordism.outFace y)
      (differential (𝓡 2) (collarModel 2) W.bordism.outFace y w) = Canon.sphereIncl y w :=
    fun y w => by
    have hd := mfderiv_comp y ((hκ _).mdifferentiableAt (by simp))
      ((W.bordism.contMDiff_outFace y).mdifferentiableAt (by simp))
    rw [show κ ∘ W.bordism.outFace =
      (Subtype.val : Canon.UnitSphere 2 → _) from funext hout] at hd
    exact (DFunLike.congr_fun hd w).symm
  have hpt : point (1 - (b : ℕ)) =
      ((gradingSphere r 0).point (Canon.BallArc.pointIndex r b')).proj.1 := by
    rw [← hb, hcur, hout]
  refine ⟨6 / 5 * a, by positivity, ?_⟩
  have hlin : ∀ (y : Canon.UnitSphere 2) (w : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
      differential (collarModel 2) (𝓡 3) κ (W.bordism.outFace y)
        (a • differential (𝓡 2) (collarModel 2) W.bordism.outFace y (s • w)) =
          a • s • Canon.sphereIncl y w := fun y w s => by
    refine (map_smul (differential (collarModel 2) (𝓡 3) κ (W.bordism.outFace y)) a _).trans ?_
    exact congrArg (a • ·) ((hincl y (s • w)).trans (map_smul (Canon.sphereIncl y) s w))
  rw [show (W.graph.band (.inr i) (b : ℕ)).2 = a • _ from hband, hcur]
  refine (hlin _ _ _).trans ?_
  rw [h1] at hpt
  show a • (if (!(gradingSphere r 0).sign (Canon.BallArc.pointIndex r b')) = true then (1 : ℝ)
    else -1) • Canon.sphereIncl ((gradingSphere r 0).point (Canon.BallArc.pointIndex r b')).proj
      ((gradingSphere r 0).point (Canon.BallArc.pointIndex r b')).2 = _
  rw [h2, h1, end_vector_eq b b' hpt, smul_smul, mul_comm a]

/-- **The moved ball with the diameter is the recoloured reflection of the ball with the
orthogonal arc.** -/
theorem isDiffeomorphic_reflect_ball {θ : Canon.UnrolledWeightModule.Recolouring r}
    {W : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
      ((gradingSphere r 0).reflect.recolour θ)}
    (hw : W.weight = 0) (hL : W.graph.numLoops = 0) (hE : W.graph.numEdges = 1)
    (hC : W.graph.numCoupons = 0) (i : Fin W.graph.numEdges)
    (hcol : W.graph.edgeColour i = θ.colour (Canon.BallArc.colour r))
    {ι : W.Carrier → E3} (hs : ContMDiff (collarModel 2) (𝓡 3) ∞ ι) (hinj : Injective ι)
    (hbij : ∀ x, Bijective (differential (collarModel 2) (𝓡 3) ι x))
    (hor : Canon.IsOrientationPreserving W.bordism.orientation (Canon.standardOrientation 3) ι)
    (hrange : range ι = closedBall 0 1)
    (hout : ∀ y, toArcBall (ι (W.bordism.outFace y)) = y.1)
    (hdecr : StrictAntiOn (fun t => ι (W.graph.curve (.inr i) t) 0) (Icc 0 1))
    (himg : (fun t => ι (W.graph.curve (.inr i) t)) '' Icc (0 : ℝ) 1 =
      axisVec '' Icc (-1 : ℝ) 1)
    (hband : ∀ t ∈ Ioo (0 : ℝ) 1,
      (differential (collarModel 2) (𝓡 3) ι (W.graph.curve (.inr i) t)
          (W.graph.band (.inr i) t).2) 2 < 0 ∨
        (differential (collarModel 2) (𝓡 3) ι (W.graph.curve (.inr i) t)
            (W.graph.band (.inr i) t).2) 2 = 0 ∧
          (differential (collarModel 2) (𝓡 3) ι (W.graph.curve (.inr i) t)
            (W.graph.band (.inr i) t).2) 1 < 0) :
    (((Canon.BallArc.cobordism r).reflect.recolour θ).changeEmptyIn
      (B := Canon.DecoratedSurface.empty r)).IsDiffeomorphic W := by
  let B := ((Canon.BallArc.cobordism r).reflect.recolour θ).changeEmptyIn
    (B := Canon.DecoratedSurface.empty r)
  let j : Fin B.graph.numEdges := (0 : Fin 1)
  set ι' : W.Carrier → E3 := fun x => toArcBall (ι x) with hι'
  have hle : ∀ x, normSq3 (ι x) ≤ 1 := fun x =>
    normSq3_le_one_iff.2 (mem_closedBall_zero_iff.1 (hrange.subset (mem_range_self x)))
  have hs' : ContMDiff (collarModel 2) (𝓡 3) ∞ ι' := fun x =>
    ((contDiffAt_toArcBall (hle x)).contMDiffAt).comp x (hs x)
  have hd' : ∀ x w, differential (collarModel 2) (𝓡 3) ι' x w =
      fderiv ℝ toArcBall (ι x) (differential (collarModel 2) (𝓡 3) ι x w) := fun x w => by
    have h := mfderiv_comp x ((contDiffAt_toArcBall (hle x)).contMDiffAt.mdifferentiableAt
      (by simp)) ((hs x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h w
  have hinj' : Injective ι' := fun x y e => hinj (injOn_toArcBall
    (hrange.subset (mem_range_self x)) (hrange.subset (mem_range_self y)) e)
  have hbij' : ∀ x, Bijective (differential (collarModel 2) (𝓡 3) ι' x) := fun x => by
    rw [show ⇑(differential (collarModel 2) (𝓡 3) ι' x) =
      fderiv ℝ toArcBall (ι x) ∘ differential (collarModel 2) (𝓡 3) ι x from funext (hd' x)]
    exact (bijective_fderiv_toArcBall (hle x)).comp (hbij x)
  have hmax : ι (W.graph.curve (.inr i) 0) = axisVec 1 := by
    obtain ⟨x, hx, e⟩ := himg.subset (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
    obtain ⟨t, ht, et⟩ := himg.superset (mem_image_of_mem axisVec
      (right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)))
    rcases ht.1.eq_or_lt with rfl | h0
    · exact et
    have hlt := hdecr (left_mem_Icc.2 zero_le_one) ht h0
    dsimp only at et hlt e
    rw [et, ← e] at hlt
    simp [axisVec] at hlt
    exact absurd hx.2 (not_le.2 hlt)
  refine Canon.DecoratedCobordism.isDiffeomorphic_of_oneArc (B := B) (ι := Canon.BallArc.domain.val)
    (ι' := ι') (o := -Canon.standardOrientation 3) (c := fun t => point (1 - t))
    (n := fun t => -normal (1 - t)) (hw.trans ?_).symm rfl rfl rfl hL hE hC j i hcol
    Canon.BallArc.domain.contMDiff_val Canon.BallArc.domain.val_injective
    Canon.BallArc.domain.bijective_differential_val hs' hinj' hbij'
    (Canon.isOrientationPreserving_neg_neg_iff.2 Canon.BallArc.domain.isOrientationPreserving_val)
    ?_ ?_ (fun y => (Canon.BallArc.val_outFace y).trans (hout y).symm)
    (Canon.BallArc.contDiff_point.comp (contDiff_const.sub contDiff_id)) (fun t ht => ?_) ?_
    (fun t ht => ?_) (fun t ht => ?_) ?_ ?_ ?_ fun a b h => ?_
  · exact (neg_zero (G := ℤ)).symm
  · intro x
    exact Canon.PreservesOrientationAt.comp (g := toArcBall) (f := ι)
      (preservesOrientationAt_toArcBall (hle x)) (hor x)
      ((contDiffAt_toArcBall (hle x)).contMDiffAt.mdifferentiableAt (by simp))
      ((hs x).mdifferentiableAt (by simp))
  · rw [show range ι' = toArcBall '' range ι from range_comp toArcBall ι, hrange,
      image_toArcBall_closedBall]
    exact Canon.BallArc.domain.range_val
  · have h : HasDerivAt (fun t => point (1 - t)) (-tangent (1 - t)) t :=
      ((Canon.BallArc.hasDerivAt_point (1 - t)).scomp t
        ((hasDerivAt_id' t).const_sub 1)).congr_deriv (by simp)
    rw [h.deriv]
    exact neg_ne_zero.2 ((Canon.BallArc.linearIndependent_tangent_normal (1 - t)).ne_zero 0)
  · intro s hs t ht e
    have := Canon.BallArc.injOn_point (show 1 - s ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [hs.2], by linarith [hs.1]⟩) ⟨by linarith [ht.2], by linarith [ht.1]⟩ e
    linarith
  · exact Canon.BallArc.val_band ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · show differential (collarModel 2) (𝓡 3) Canon.BallArc.domain.val
      (Canon.BallArc.band (1 - t)).proj (-(Canon.BallArc.band (1 - t)).2) = _
    exact (map_neg _ _).trans (congrArg Neg.neg
      (Canon.BallArc.differential_val_band ⟨by linarith [ht.2], by linarith [ht.1]⟩))
  · rw [show (fun t => ι' (W.graph.curve (.inr i) t)) '' Icc (0 : ℝ) 1 =
      toArcBall '' ((fun t => ι (W.graph.curve (.inr i) t)) '' Icc (0 : ℝ) 1) from
      (image_image toArcBall _ _).symm, himg, image_image, image_toArcBall_axis,
      show (fun t => point (1 - t)) '' Icc (0 : ℝ) 1 =
        point '' ((fun t => 1 - t) '' Icc (0 : ℝ) 1) from (image_image _ _ _).symm]
    simp
  · show toArcBall (ι (W.graph.curve (.inr i) 0)) = point (1 - 0)
    rw [hmax, toArcBall_axisVec, sub_zero, Canon.BallArc.point_one]
    ext k
    fin_cases k <;> simp <;> norm_num
  · intro g hg
    have hmono : StrictMono g.toFun := strictMono_of_deriv_pos g.deriv_pos
    have hgI : ∀ t ∈ Icc (0 : ℝ) 1, g.toFun t ∈ Icc (0 : ℝ) 1 := fun t ht => g.mem_Icc ht
    have hcurve : ContDiffOn ℝ ∞ (fun t => ι (W.graph.curve (.inr i) t)) (Icc 0 1) :=
      (hs.comp_contMDiffOn ((Bundle.contMDiff_proj (IB := collarModel 2)
        (TangentSpace (collarModel 2) : W.Carrier → Type _)).comp_contMDiffOn
        (W.graph.smooth_edge i))).contDiffOn
    have hfun : ∀ t, differential (collarModel 2) (𝓡 3) ι'
        (W.graph.curve (.inr i) (g.toFun t)) (W.graph.band (.inr i) (g.toFun t)).2 =
        fderiv ℝ toArcBall (ι (W.graph.curve (.inr i) (g.toFun t)))
          (differential (collarModel 2) (𝓡 3) ι (W.graph.curve (.inr i) (g.toFun t))
            (W.graph.band (.inr i) (g.toFun t)).2) := fun t => hd' _ _
    simp only [hfun]
    refine isTransverselyHomotopic_image (hcurve.comp g.smooth.contDiffOn hgI)
      ((contDiffOn_field hs i).comp g.smooth.contDiffOn hgI) (fun t ht => ?_) hg
      (fun t ht => hband _ ⟨?_, ?_⟩) fun t ht => ?_
    · obtain ⟨x, hx, e⟩ := himg.subset (mem_image_of_mem _ (hgI t ht))
      exact ⟨x, hx, e.symm⟩
    · simpa [g.map_zero] using hmono ht.1
    · simpa [g.map_one] using hmono ht.2
    · rcases ht with rfl | rfl
      · have h0 := hg 0 (left_mem_Icc.2 zero_le_one)
        rw [g.map_zero] at h0 ⊢
        obtain ⟨a, ha, e⟩ := exists_end_band hC i hs' hout 0 (t := 0) (by simp) h0
        exact ⟨a, ha, (hd' _ _).symm.trans e⟩
      · have h1 := hg 1 (right_mem_Icc.2 zero_le_one)
        rw [g.map_one] at h1 ⊢
        obtain ⟨a, ha, e⟩ := exists_end_band hC i hs' hout 1 (t := 1) (by simp) h1
        exact ⟨a, ha, (hd' _ _).symm.trans e⟩
  · refine Canon.BallArc.eq_of_restriction_eq (B := B) Canon.BallArc.domain.continuous_val
      Canon.BallArc.domain.val_injective Canon.BallArc.domain.range_val Canon.BallArc.val_outFace
      ?_ h
    show Canon.BallArc.domain.val '' (Canon.BallArc.graph r).turnAround.image = _
    rw [Canon.EmbeddedRibbonGraph.image_turnAround]
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, ht, e⟩ := (Canon.BallArc.mem_image r).1 hz
      exact ⟨t, ht, e⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(Canon.BallArc.band t).proj, (Canon.BallArc.mem_image r).2
        ⟨t, ht, (Canon.BallArc.val_band ht).symm⟩, Canon.BallArc.val_band ht⟩

end CGP.UnitBall

end
