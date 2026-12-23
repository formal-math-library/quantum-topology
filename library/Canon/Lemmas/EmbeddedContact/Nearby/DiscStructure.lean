/-
Fibred tubes from holomorphic discs across a closed orbit, with uniform bounds.
-/
import Canon.Lemmas.EmbeddedContact.Ends.TubeExistence
import Canon.Lemmas.EmbeddedContact.Flat.FlatDiscs
import Canon.Lemmas.EmbeddedContact.SheetedEnd.FibredTubes

/-!
# The structure in the coordinates of holomorphic discs

Holomorphic discs across the axis of a tube whose second derivatives are bounded give coordinates in
a tube of a radius that depends only on this bound. The planes across the axis are complex lines in
these coordinates.

## Main definitions

* `EmbeddedContact.Flat.IsLocalTube K T r C`: an almost complex structure near a closed orbit.
* `EmbeddedContact.Flat.discStructure T ε m K G`: the structure in the coordinates of the discs.

## Main results

* `EmbeddedContact.Flat.HasNormalDiscs.exists_snd_eq`: the discs cover a tube.
* `EmbeddedContact.Flat.normalTerm_discStructure`: the term of order zero.
* `EmbeddedContact.Flat.isFibredTube_discStructure`: the structure is that of a fibred tube.
* `EmbeddedContact.Flat.exists_norm_fderiv_discStructure_le`: its derivative is bounded.
-/

open Complex EmbeddedContact.Ends Filter Function Metric Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {T r c s : ℝ} {G : ℝ × ℂ → ℝ × ℝ × ℂ}
  {p q : ℝ × ℂ}

namespace HasNormalDiscs

/-- The discs are nearly planes near the axis. -/
theorem norm_fderiv_sub_le (hG : HasNormalDiscs K T r c G) (hp : ‖p.2‖ < r) :
    ‖fderiv ℝ G p - .inr ℝ ℝ (ℝ × ℂ)‖ ≤ c * ‖p.2‖ := by
  have hd (q : ℝ × ℂ) : fderiv ℝ (fun p => G p - (0, p)) q = fderiv ℝ G q - .inr ℝ ℝ (ℝ × ℂ) :=
    ((hG.contDiff.differentiable (by simp) q).hasFDerivAt.fun_sub
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)).hasFDerivAt).fderiv
  have h0 := hG.sub.2.2.2 p.1
  rw [hd, sub_eq_zero] at h0
  rw [← h0]
  have h1 : Convex ℝ {q : ℝ × ℂ | ‖q.2‖ < r} := fun x hx y hy a b ha hb hab => by
    have := convex_ball (0 : ℂ) r (mem_ball_zero_iff.2 hx) (mem_ball_zero_iff.2 hy) ha hb hab
    exact mem_ball_zero_iff.1 this
  have h2 : p - (p.1, 0) = (0, p.2) := Prod.ext (sub_self _) (sub_zero _)
  refine (h1.norm_image_sub_le_of_norm_fderiv_le (fun q _ =>
    (hG.contDiff.fderiv_right (m := ∞) le_rfl).differentiable (by simp) q)
    (fun q hq => hG.norm_le q hq) (x := (p.1, 0)) (y := p) ?_ hp).trans_eq ?_
  · exact norm_zero.trans_lt ((norm_nonneg p.2).trans_lt hp)
  · rw [h2, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]

variable (hG : HasNormalDiscs K T r c G) (hsr : s < r) (hc : c * s ≤ 1 / 4)
include hG hsr hc

omit hc in
theorem nonneg (hp : ‖p.2‖ ≤ s) : 0 ≤ c :=
  (ContinuousLinearMap.opNorm_nonneg _).trans (hG.norm_le p (hp.trans_lt hsr))

/-- Near the axis the discs do not differ much from planes. -/
theorem norm_sub_sub_le (hp : ‖p.2‖ ≤ s) (hq : ‖q.2‖ ≤ s) :
    ‖G p - G q - (0, p - q)‖ ≤ ‖p - q‖ / 4 := by
  have h1 : Convex ℝ {q : ℝ × ℂ | ‖q.2‖ ≤ s} := fun x hx y hy a b ha hb hab => by
    have := convex_closedBall (0 : ℂ) s (mem_closedBall_zero_iff.2 hx)
      (mem_closedBall_zero_iff.2 hy) ha hb hab
    exact mem_closedBall_zero_iff.1 this
  refine (h1.norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ) (f := G) (f' := fderiv ℝ G)
    (φ := .inr ℝ ℝ (ℝ × ℂ)) (fun x _ =>
      (hG.contDiff.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) (C := 1 / 4)
    (fun x hx => (hG.norm_fderiv_sub_le (lt_of_le_of_lt hx hsr)).trans
      ((mul_le_mul_of_nonneg_left hx (hG.nonneg hsr hx)).trans hc)) hq hp).trans_eq (by ring)

theorem norm_snd_sub_le (hp : ‖p.2‖ ≤ s) (hq : ‖q.2‖ ≤ s) :
    ‖(G p).2 - (G q).2 - (p - q)‖ ≤ ‖p - q‖ / 4 :=
  (norm_snd_le _).trans (hG.norm_sub_sub_le hsr hc hp hq)

theorem eq_of_snd_eq (hp : ‖p.2‖ ≤ s) (hq : ‖q.2‖ ≤ s) (h : (G p).2 = (G q).2) : p = q := by
  have h1 := hG.norm_snd_sub_le hsr hc hp hq
  rw [h, sub_self, zero_sub, norm_neg] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (p - q)]))

theorem norm_apply_sub_le (hp : ‖p.2‖ ≤ s) : ‖G p - (0, p)‖ ≤ ‖p.2‖ / 4 := by
  have h2 : p - (p.1, 0) = (0, p.2) := Prod.ext (sub_self _) (sub_zero _)
  have h := hG.norm_sub_sub_le hsr hc hp (q := (p.1, 0))
    (norm_zero.trans_le ((norm_nonneg _).trans hp))
  rw [hG.apply_zero, h2, Prod.norm_mk (0 : ℝ) p.2, norm_zero, max_eq_right (norm_nonneg _)] at h
  refine le_of_eq_of_le (congrArg norm ?_) h
  rw [sub_sub]
  simp

theorem norm_snd_snd_le (hp : ‖p.2‖ ≤ s) : ‖(G p).2.2‖ ≤ 2 * ‖p.2‖ := by
  have h1 : ‖(G p).2.2 - p.2‖ ≤ ‖p.2‖ / 4 :=
    (norm_snd_le ((G p).2 - p)).trans ((norm_snd_le (G p - (0, p))).trans
      (hG.norm_apply_sub_le hsr hc hp))
  have h2 := norm_le_norm_add_norm_sub' (G p).2.2 p.2
  linarith [norm_nonneg p.2]

/-- The coordinates cover a tube. -/
theorem exists_snd_eq {x : ℝ × ℂ} (hx : 2 * ‖x.2‖ ≤ s) :
    ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 2 * ‖x.2‖ ∧ (G p).2 = x := by
  have h1 : ApproximatesLinearOn (fun p => (G p).2)
      (ContinuousLinearEquiv.refl ℝ (ℝ × ℂ) : ℝ × ℂ →L[ℝ] ℝ × ℂ) {p | ‖p.2‖ ≤ s} (1 / 4) :=
    fun p hp q hq => (hG.norm_snd_sub_le hsr hc hp hq).trans_eq (by simp; ring)
  have h2 : closedBall ((x.1, 0) : ℝ × ℂ) (2 * ‖x.2‖) ⊆ {p | ‖p.2‖ ≤ 2 * ‖x.2‖} := fun p hp => by
    have h3 := (norm_snd_le _).trans (mem_closedBall_iff_norm.1 hp)
    simpa using h3
  have h3 : ‖x - (x.1, 0)‖ = ‖x.2‖ := by
    rw [show x - (x.1, 0) = (0, x.2) from Prod.ext (sub_self _) (sub_zero _), Prod.norm_mk,
      norm_zero, max_eq_right (norm_nonneg _)]
  obtain ⟨p, hp, hpx⟩ := h1.surjOn_closedBall_of_nonlinearRightInverse
    (ContinuousLinearEquiv.refl ℝ (ℝ × ℂ)).toNonlinearRightInverse (by positivity)
    (h2.trans fun p hp => le_trans hp hx) (a := x) (by
      rw [mem_closedBall_iff_norm, hG.apply_zero, h3]
      have h4 : (ContinuousLinearEquiv.refl ℝ (ℝ × ℂ)).toNonlinearRightInverse.nnnorm = 1 :=
        NNReal.eq ContinuousLinearMap.norm_id
      rw [h4]
      norm_num
      linarith [norm_nonneg x.2])
  exact ⟨p, h2 hp, hpx⟩

/-- The differential of the coordinates is near the identity. -/
theorem norm_discsDeriv_sub_le (hp : ‖p.2‖ ≤ s) :
    ‖discsDeriv G p - .id ℝ (ℝ × ℝ × ℂ)‖ ≤ 1 / 4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have h1 : (discsDeriv G p - .id ℝ (ℝ × ℝ × ℂ)) v = (fderiv ℝ G p - .inr ℝ ℝ (ℝ × ℂ)) v.2 := by
    rw [sub_apply, discsDeriv_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.inr_apply]
    ext <;> simp [sub_eq_add_neg, add_comm]
  rw [h1]
  exact (ContinuousLinearMap.le_of_opNorm_le _ ((hG.norm_fderiv_sub_le (hp.trans_lt hsr)).trans
    ((mul_le_mul_of_nonneg_left hp (hG.nonneg hsr hp)).trans hc)) v.2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le v) (by norm_num))

end HasNormalDiscs

/-- Endomorphisms near the identity are invertible. -/
theorem isInvertible_of_norm_sub_id_le {D : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    (h : ‖D - .id ℝ (ℝ × ℝ × ℂ)‖ ≤ 1 / 4) : D.IsInvertible := by
  have h1 : Injective (D : ℝ × ℝ × ℂ →ₗ[ℝ] ℝ × ℝ × ℂ) :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
      have h2 := ContinuousLinearMap.le_of_opNorm_le _ h v
      rw [sub_apply, ContinuousLinearMap.id_apply, show D v = 0 from hv, zero_sub, norm_neg] at h2
      exact norm_le_zero_iff.1 (by linarith [norm_nonneg v])
  exact ⟨(LinearEquiv.ofBijective _
    ⟨h1, LinearMap.injective_iff_surjective.1 h1⟩).toContinuousLinearEquiv, rfl⟩

/-- The linear map `(a, θ, w) ↦ (T a, T θ, ε w)`. -/
def scale (T ε : ℝ) : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  (T • ContinuousLinearMap.id ℝ ℝ).prodMap
    ((T • ContinuousLinearMap.id ℝ ℝ).prodMap (ε • ContinuousLinearMap.id ℝ ℂ))

theorem scale_apply (T ε : ℝ) (v : ℝ × ℝ × ℂ) : scale T ε v = (T * v.1, T * v.2.1, ε • v.2.2) := rfl

theorem scale_scale_inv {T ε : ℝ} (hT : T ≠ 0) (hε : ε ≠ 0) (v : ℝ × ℝ × ℂ) :
    scale T ε (scale T⁻¹ ε⁻¹ v) = v := by
  simp [scale_apply, hT, hε]

theorem scale_inv_scale {T ε : ℝ} (hT : T ≠ 0) (hε : ε ≠ 0) (v : ℝ × ℝ × ℂ) :
    scale T⁻¹ ε⁻¹ (scale T ε v) = v := by
  simp [scale_apply, hT, hε]

theorem norm_scale_le (T ε : ℝ) (v : ℝ × ℝ × ℂ) : ‖scale T ε v‖ ≤ max |T| |ε| * ‖v‖ := by
  have h0 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · exact (norm_smul_le T v.1).trans (mul_le_mul (le_max_left _ _) (norm_fst_le v) (norm_nonneg _)
      (by positivity))
  · exact (norm_smul_le T v.2.1).trans (mul_le_mul (le_max_left _ _) ((norm_fst_le v.2).trans h0)
      (norm_nonneg _) (by positivity))
  · exact (norm_smul_le ε v.2.2).trans (mul_le_mul (le_max_right _ _) ((norm_snd_le v.2).trans h0)
      (norm_nonneg _) (by positivity))

/-- The endomorphism `x.2` in coordinates with the differential `x.1` that are rescaled. -/
def rescaledConj (T ε : ℝ) (x : (ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) × (ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ)) :
    ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  (scale T⁻¹ ε⁻¹).comp (x.1.inverse.comp (x.2.comp (x.1.comp (scale T ε))))

/-- The structure `K` in the coordinates that are given by the discs `G`. -/
def discStructure (T ε : ℝ) (m : ℂ → ℂ) (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ)
    (G : ℝ × ℂ → ℝ × ℝ × ℂ) (p : ℝ × ℂ) : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  rescaledConj T ε (discsDeriv G (T * p.1, m p.2), K (G (T * p.1, m p.2)).2)

/-- The almost complex structure `K` on the tube of radius `r` has the period `T`. It is standard on
the axis, and its derivative is bounded by `C`. -/
structure IsLocalTube (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (T r C : ℝ) : Prop where
  contDiffAt (p : ℝ × ℂ) : ‖p.2‖ ≤ r → ContDiffAt ℝ ∞ K p
  periodic (t : ℝ) (z : ℂ) : ‖z‖ ≤ r → K (t + T, z) = K (t, z)
  apply_apply (p : ℝ × ℂ) (v : ℝ × ℝ × ℂ) : ‖p.2‖ ≤ r → K p (K p v) = -v
  apply_zero (t : ℝ) (v : ℝ × ℝ × ℂ) : K (t, 0) v = (-v.2.1, v.1, I * v.2.2)
  norm_fderiv_le (p : ℝ × ℂ) : ‖p.2‖ ≤ r → ‖fderiv ℝ K p‖ ≤ C

theorem IsLocalTube.norm_le {C : ℝ} (hK : IsLocalTube K T r C) (hp : ‖p.2‖ ≤ r) :
    ‖K p‖ ≤ 1 + C * r := by
  have h0 : ‖((p.1, 0) : ℝ × ℂ).2‖ ≤ r := norm_zero.trans_le ((norm_nonneg _).trans hp)
  have hC : 0 ≤ C := (ContinuousLinearMap.opNorm_nonneg _).trans (hK.norm_fderiv_le p hp)
  have h1 : Convex ℝ {q : ℝ × ℂ | ‖q.2‖ ≤ r} := fun x hx y hy a b ha hb hab => by
    have := convex_closedBall (0 : ℂ) r (mem_closedBall_zero_iff.2 hx)
      (mem_closedBall_zero_iff.2 hy) ha hb hab
    exact mem_closedBall_zero_iff.1 this
  have h2 : ‖K p - K (p.1, 0)‖ ≤ C * ‖p - (p.1, 0)‖ :=
    h1.norm_image_sub_le_of_norm_fderiv_le (fun q hq => (hK.contDiffAt q hq).differentiableAt
      (by simp)) hK.norm_fderiv_le h0 hp
  have h3 : ‖K (p.1, 0)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [hK.apply_zero, one_mul]
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨norm_fst_le v, ?_⟩⟩
    · exact (norm_neg _).trans_le ((norm_fst_le v.2).trans (norm_snd_le v))
    · refine (norm_mul_le _ _).trans ?_
      rw [norm_I, one_mul]
      exact (norm_snd_le v.2).trans (norm_snd_le v)
  have h4 : p - (p.1, 0) = (0, p.2) := Prod.ext (sub_self _) (sub_zero _)
  rw [h4, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at h2
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add h3
    (h2.trans (mul_le_mul_of_nonneg_left hp hC)))

theorem HasNormalDiscs.exists_hasFDerivAt_discsDeriv (hG : HasNormalDiscs K T r c G)
    (hp : ‖p.2‖ < r) : ∃ A : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ,
      HasFDerivAt (discsDeriv G) A p ∧ ‖A‖ ≤ c := by
  let L := (ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℂ) (ℝ × ℂ) (ℝ × ℝ × ℂ)).flip (.snd ℝ ℝ (ℝ × ℂ))
  have h1 := ((hG.contDiff.fderiv_right (m := ∞) le_rfl).differentiable (by simp) p).hasFDerivAt
  refine ⟨L.comp (fderiv ℝ (fderiv ℝ G) p), (L.hasFDerivAt.comp p h1).const_add
    ((ContinuousLinearMap.inl ℝ ℝ (ℝ × ℂ)).comp (.fst ℝ ℝ (ℝ × ℂ))), ?_⟩
  have h2 : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun D => by
    rw [one_mul]
    exact (ContinuousLinearMap.opNorm_comp_le D (.snd ℝ ℝ (ℝ × ℂ))).trans
      (mul_le_of_le_one_right (norm_nonneg D) (ContinuousLinearMap.norm_snd_le ..))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_left
    (ContinuousLinearMap.opNorm_nonneg _) h2).trans (hG.norm_le p hp))

section Structure

variable {r₀ C ε : ℝ} {m : ℂ → ℂ} (hK : IsLocalTube K T r₀ C) (hG : HasNormalDiscs K T r c G)
  (hsr : s < r) (hc : c * s ≤ 1 / 4) (hs : 2 * s ≤ r₀) (hT : T ≠ 0) (hε : ε ≠ 0)
  (hms : ∀ z, ‖m z‖ ≤ s)

include hG hsr hc hT hε hms in
theorem discsDeriv_scale_discStructure (p : ℝ × ℂ) (v : ℝ × ℝ × ℂ) :
    discsDeriv G (T * p.1, m p.2) (scale T ε (discStructure T ε m K G p v)) =
      K (G (T * p.1, m p.2)).2 (discsDeriv G (T * p.1, m p.2) (scale T ε v)) := by
  have h1 := isInvertible_of_norm_sub_id_le (hG.norm_discsDeriv_sub_le hsr hc
    (p := (T * p.1, m p.2)) (hms p.2))
  exact (congrArg _ (scale_scale_inv hT hε _)).trans (h1.self_apply_inverse _)

include hG hsr hc hT hε hms in
theorem injective_discsDeriv_scale (p : ℝ × ℂ) :
    Injective fun v => discsDeriv G (T * p.1, m p.2) (scale T ε v) :=
  (isInvertible_of_norm_sub_id_le (hG.norm_discsDeriv_sub_le hsr hc
    (p := (T * p.1, m p.2)) (hms p.2))).injective.comp
      (LeftInverse.injective (scale_inv_scale hT hε))

include hG in
theorem discsDeriv_add (p : ℝ × ℂ) : discsDeriv G (p.1 + T, p.2) = discsDeriv G p := by
  have h1 : fderiv ℝ G (p.1 + T, p.2) = fderiv ℝ (fun p => G (p + (T, 0))) p := by
    rw [fderiv_comp_add_right]
    exact congrArg _ (Prod.ext rfl (add_zero _).symm)
  have h2 : (fun p : ℝ × ℂ => G (p + (T, 0))) = fun p => G p + (0, T, 0) := funext fun p => by
    rw [show p + (T, (0 : ℂ)) = (p.1 + T, p.2) from Prod.ext rfl (add_zero _), hG.periodic]
  rw [discsDeriv, h1, h2, fderiv_add_const, discsDeriv]

include hG in
theorem discsDeriv_zero (t : ℝ) (v : ℝ × ℝ × ℂ) : discsDeriv G (t, 0) v = v := by
  have h1 := hG.sub.2.2.2 t
  have hd : fderiv ℝ (fun p => G p - (0, p)) (t, 0) = fderiv ℝ G (t, 0) - .inr ℝ ℝ (ℝ × ℂ) :=
    ((hG.contDiff.differentiable (by simp) (t, 0)).hasFDerivAt.fun_sub
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)).hasFDerivAt).fderiv
  rw [hd, sub_eq_zero] at h1
  rw [discsDeriv_apply, h1]
  ext <;> simp

include hK hG hsr hc hs hms in
theorem contDiff_discStructure (hm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (discStructure T ε m K G) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have h0 : ‖((T * p.1, m p.2) : ℝ × ℂ).2‖ ≤ s := hms p.2
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (T * p.1, m p.2) :=
    (contDiff_const.mul contDiff_fst).prodMk (hm.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => discsDeriv G (T * p.1, m p.2) :=
    contDiff_const.add (((hG.contDiff.fderiv_right le_rfl).comp h1).clm_comp contDiff_const)
  have h3 := (hK.contDiffAt (G (T * p.1, m p.2)).2 ((hG.norm_snd_snd_le hsr hc h0).trans
    ((mul_le_mul_of_nonneg_left h0 two_pos.le).trans hs))).comp p
      (hG.contDiff.comp h1).snd.contDiffAt
  have h4 := (isInvertible_of_norm_sub_id_le (hG.norm_discsDeriv_sub_le hsr hc
    h0)).contDiffAt_map_inverse.comp p h2.contDiffAt
  exact contDiffAt_const.clm_comp (h4.clm_comp (h3.clm_comp
    (h2.contDiffAt.clm_comp contDiffAt_const)))

include hK hG hsr hc hs hms in
theorem discStructure_add_one (θ : ℝ) (z : ℂ) :
    discStructure T ε m K G (θ + 1, z) = discStructure T ε m K G (θ, z) := by
  have h0 : ‖((T * θ, m z) : ℝ × ℂ).2‖ ≤ s := hms z
  have h1 : (G (T * θ + T, m z)).2 = ((G (T * θ, m z)).2.1 + T, (G (T * θ, m z)).2.2) := by
    rw [hG.periodic]
    exact Prod.ext rfl (add_zero _)
  simp only [discStructure, mul_add, mul_one, h1]
  rw [discsDeriv_add hG (T * θ, m z), hK.periodic _ _ ((hG.norm_snd_snd_le hsr hc h0).trans
    ((mul_le_mul_of_nonneg_left h0 two_pos.le).trans hs))]

include hK hG hsr hc hs hT hε hms in
theorem discStructure_apply_apply (p : ℝ × ℂ) (v : ℝ × ℝ × ℂ) :
    discStructure T ε m K G p (discStructure T ε m K G p v) = -v := by
  have h0 : ‖((T * p.1, m p.2) : ℝ × ℂ).2‖ ≤ s := hms p.2
  refine injective_discsDeriv_scale hG hsr hc hT hε hms p ?_
  dsimp only
  rw [discsDeriv_scale_discStructure hG hsr hc hT hε hms,
    discsDeriv_scale_discStructure hG hsr hc hT hε hms, hK.apply_apply _ _
      ((hG.norm_snd_snd_le hsr hc h0).trans ((mul_le_mul_of_nonneg_left h0 two_pos.le).trans hs)),
    map_neg, map_neg]

include hK hG hsr hc hT hε hms in
theorem discStructure_zero (hm0 : m 0 = 0) (θ : ℝ) (v : ℝ × ℝ × ℂ) :
    discStructure T ε m K G (θ, 0) v = (-v.2.1, v.1, I * v.2.2) := by
  refine injective_discsDeriv_scale hG hsr hc hT hε hms (θ, 0)
    ((discsDeriv_scale_discStructure hG hsr hc hT hε hms (θ, 0) v).trans ?_)
  dsimp only
  rw [hm0, discsDeriv_zero hG, discsDeriv_zero hG, hG.apply_zero, hK.apply_zero]
  simp [scale_apply, mul_left_comm]

include hG hsr hc hT hε hms in
theorem discStructure_fibre (p : ℝ × ℂ) (h : ℂ) :
    discStructure T ε m K G p (0, 0, h) = (0, 0, I * h) := by
  refine injective_discsDeriv_scale hG hsr hc hT hε hms p ?_
  have h1 (h : ℂ) : discsDeriv G (T * p.1, m p.2) (scale T ε (0, 0, h)) =
      fderiv ℝ G (T * p.1, m p.2) (0, ε • h) := by
    rw [discsDeriv_apply, scale_apply]
    simp
  dsimp only
  rw [discsDeriv_scale_discStructure hG hsr hc hT hε hms, h1, h1,
    hG.apply_fderiv _ _ ((hms p.2).trans_lt hsr), mul_smul_comm]

include hG in
theorem fderiv_discsDeriv_zero (t : ℝ) (h : ℂ) (a b : ℝ) :
    fderiv ℝ (discsDeriv G) (t, 0) (0, h) (a, b, 0) = 0 := by
  set k : ℝ × ℂ → ℝ × ℝ × ℂ := fun p => G p - (0, p)
  have hk : ContDiff ℝ ∞ k := hG.sub.1
  have d1 := ((hk.fderiv_right (m := ∞) le_rfl).differentiable (by simp) (t, 0)).hasFDerivAt
  have h1 : discsDeriv G = fun p => (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℂ)).comp
      (.fst ℝ ℝ (ℝ × ℂ)) + (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ) + fderiv ℝ k p).comp
        (.snd ℝ ℝ (ℝ × ℂ)) := funext fun p => by
    have h2 : fderiv ℝ k p = fderiv ℝ G p - .inr ℝ ℝ (ℝ × ℂ) :=
      ((hG.contDiff.differentiable (by simp) p).hasFDerivAt.fun_sub
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)).hasFDerivAt).fderiv
    rw [h2, add_sub_cancel, discsDeriv]
  have h2 := (((d1.const_add (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ))).clm_comp
    (hasFDerivAt_const (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)) (t, (0 : ℂ)))).const_add
      ((ContinuousLinearMap.inl ℝ ℝ (ℝ × ℂ)).comp (.fst ℝ ℝ (ℝ × ℂ)))).fderiv
  have h3 : IsSymmSndFDerivAt ℝ k (t, 0) := (hk.contDiffAt.of_le
    (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt (by simp)
  have h4 : HasFDerivAt (fun t : ℝ => fderiv ℝ k (t, 0)) _ t :=
    HasFDerivAt.comp (f := fun t : ℝ => (t, (0 : ℂ))) t d1
      (ContinuousLinearMap.inl ℝ ℝ ℂ).hasFDerivAt
  simp only [k, hG.sub.2.2.2] at h4
  have h5 := DFunLike.congr_fun (h4.unique (hasFDerivAt_const _ _)) b
  rw [h1, h2]
  have h6 : fderiv ℝ (fderiv ℝ k) (t, 0) (0, h) (b, 0) = 0 := by
    rw [h3]
    exact DFunLike.congr_fun h5 (0, h)
  simpa using h6

include hK hG hsr hc hs hT hε hms in
/-- The term of order zero in the coordinates of the discs. -/
theorem normalTerm_discStructure (hm : ContDiff ℝ ∞ m) (hm0 : m =ᶠ[𝓝 0] fun z => ε • z) (θ : ℝ) :
    normalTerm (discStructure T ε m K G) θ = T • normalTerm K (T * θ) := by
  have hm1 : m 0 = 0 := hm0.self_of_nhds.trans (smul_zero ε)
  refine ContinuousLinearMap.ext fun h => ?_
  have d1 : HasFDerivAt (fun p : ℝ × ℂ => (T * p.1, m p.2))
      ((T • ContinuousLinearMap.id ℝ ℝ).prodMap (ε • ContinuousLinearMap.id ℝ ℂ)) (θ, 0) :=
    ((T • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := θ)).prodMap (p := (θ, (0 : ℂ)))
      ((ε • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.congr_of_eventuallyEq hm0)
  have hg0 : (T * θ, m 0) = (T * θ, 0) := by rw [hm1]
  have hD : ContDiff ℝ ∞ (discsDeriv G) :=
    contDiff_const.add ((hG.contDiff.fderiv_right le_rfl).clm_comp contDiff_const)
  have d2 : HasFDerivAt (discsDeriv G) (fderiv ℝ (discsDeriv G) (T * θ, 0)) (T * θ, m 0) := by
    rw [hg0]
    exact (hD.differentiable (by simp) _).hasFDerivAt
  have d3 : HasFDerivAt G (fderiv ℝ G (T * θ, 0)) (T * θ, m 0) := by
    rw [hg0]
    exact (hG.contDiff.differentiable (by simp) _).hasFDerivAt
  have d4 : HasFDerivAt K (fderiv ℝ K (T * θ, 0)) (G (T * θ, m 0)).2 := by
    rw [hg0, hG.apply_zero]
    exact ((hK.contDiffAt (T * θ, 0) (norm_zero.trans_le ((mul_nonneg two_pos.le
      ((norm_nonneg _).trans (hms 0))).trans hs))).differentiableAt (by simp)).hasFDerivAt
  have d5 := ((contDiff_discStructure hK hG hsr hc hs hms hm (T := T) (ε := ε)).differentiable
    (by simp) (θ, 0)).hasFDerivAt
  have e1 := (d2.comp (θ, (0 : ℂ)) d1).clm_apply
    ((hasFDerivAt_const (scale T ε) (θ, (0 : ℂ))).clm_apply
      (d5.clm_apply (hasFDerivAt_const ((0, 1, 0) : ℝ × ℝ × ℂ) (θ, 0))))
  have e2 := (d4.comp (θ, (0 : ℂ)) (d3.comp (θ, (0 : ℂ)) d1).snd).clm_apply
    ((d2.comp (θ, (0 : ℂ)) d1).clm_apply
      (hasFDerivAt_const (scale T ε (0, 1, 0)) (θ, (0 : ℂ))))
  have e3 := DFunLike.congr_fun (e1.unique (e2.congr_of_eventuallyEq (.of_forall fun p =>
    discsDeriv_scale_discStructure hG hsr hc hT hε hms p (0, 1, 0)))) (0, h)
  have h1 := discStructure_zero hK hG hsr hc hT hε hms hm1 θ (0, 1, 0)
  have h2 := fderiv_discsDeriv_zero hG (T * θ)
  have h3 : ((0, ε * h) : ℝ × ℂ) = ε • (0, h) := Prod.ext (by simp) (real_smul ..).symm
  have h4 : ((0, T, 0) : ℝ × ℝ × ℂ) = T • (0, 1, 0) := by simp
  have e4 : (ε : ℂ) * normalTerm (discStructure T ε m K G) θ h =
      T * (ε * normalTerm K (T * θ) h) := by
    simpa [normalTerm, h1, hm1, scale_apply, h2, discsDeriv_zero hG, hG.apply_zero,
      hG.fderiv_zero, h3, h4, -Prod.smul_mk] using congrArg (fun v => v.2.2) e3
  rw [mul_left_comm] at e4
  exact (mul_left_cancel₀ (ofReal_ne_zero.2 hε) e4).trans (real_smul ..).symm

include hK hG hsr hc hs hT hε hms in
/-- **The structure in the coordinates of the discs** is that of a fibred tube. -/
theorem isFibredTube_discStructure (hm : ContDiff ℝ ∞ m) (hm0 : m =ᶠ[𝓝 0] fun z => ε • z)
    (h : ∀ t v w, ⟪normalTerm K t v, w⟫ = ⟪v, normalTerm K t w⟫) :
    IsFibredTube (discStructure T ε m K G) := by
  have hm1 : m 0 = 0 := hm0.self_of_nhds.trans (smul_zero ε)
  have h0 := discStructure_zero hK hG hsr hc hT hε hms hm1
  have h1 := contDiff_discStructure hK hG hsr hc hs hms hm (T := T) (ε := ε)
  have h2 := discStructure_add_one hK hG hsr hc hs hms (ε := ε)
  refine ⟨⟨h1, h2, discStructure_apply_apply hK hG hsr hc hs hT hε hms, fun θ => ?_, fun θ w => ?_,
    contDiff_normalTerm h1, periodic_normalTerm h2, fun t v w => ?_⟩,
    discStructure_fibre hG hsr hc hT hε hms⟩
  · rw [h0]
    simp
  · rw [h0]
    simp
  · rw [normalTerm_discStructure hK hG hsr hc hs hT hε hms hm hm0, smul_apply, smul_apply,
      real_inner_smul_left, real_inner_smul_right, h]

end Structure

/-- The structures in rescaled coordinates and their derivatives are bounded. -/
theorem exists_norm_fderiv_rescaledConj_le (T ε b : ℝ) : ∃ B : ℝ,
    ∀ D L : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ, ‖D - .id ℝ (ℝ × ℝ × ℂ)‖ ≤ 1 / 4 → ‖L‖ ≤ b →
      DifferentiableAt ℝ (rescaledConj T ε) (D, L) ∧ ‖fderiv ℝ (rescaledConj T ε) (D, L)‖ ≤ B := by
  have hO : IsOpen ({D : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ | D.IsInvertible} ×ˢ
      (univ : Set (ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ))) :=
    IsOpen.prod (ContinuousLinearEquiv.isOpen (𝕜 := ℝ)) isOpen_univ
  have hF : ContDiffOn ℝ ∞ (rescaledConj T ε)
      ({D : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ | D.IsInvertible} ×ˢ univ) := fun x hx =>
    (contDiffAt_const.clm_comp ((hx.1.contDiffAt_map_inverse.comp x contDiffAt_fst).clm_comp
      (contDiffAt_snd.clm_comp (contDiffAt_fst.clm_comp contDiffAt_const)))).contDiffWithinAt
  have h1 := (hF.continuousOn_fderiv_of_isOpen hO (by simp)).mono
    (prod_mono (s₁ := closedBall (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℂ)) (1 / 4))
      (fun D hD => isInvertible_of_norm_sub_id_le (mem_closedBall_iff_norm.1 hD))
      (subset_univ (closedBall (0 : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) b)))
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℂ)) (1 / 4)).prod
    (isCompact_closedBall (0 : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) b)).exists_bound_of_continuousOn
      (f := fderiv ℝ (rescaledConj T ε)) h1
  exact ⟨B, fun D L hD hL => ⟨(hF.contDiffAt (hO.mem_nhds (mk_mem_prod
    (isInvertible_of_norm_sub_id_le hD) (mem_univ L)))).differentiableAt (by simp),
    hB (D, L) (mk_mem_prod (mem_closedBall_iff_norm.2 hD) (mem_closedBall_zero_iff.2 hL))⟩⟩

/-- **Bounds** for the structure in the coordinates of the discs. -/
theorem exists_norm_fderiv_discStructure_le (T C ε : ℝ) {r₀ : ℝ} (hsr : s < r)
    (hc : c * s ≤ 1 / 4) (hs : 2 * s ≤ r₀) : ∃ B : ℝ, ∀ K G, IsLocalTube K T r₀ C →
      HasNormalDiscs K T r c G → ∀ m : ℂ → ℂ, (∀ z, ‖m z‖ ≤ s) → ∀ p : ℝ × ℂ,
        (m =ᶠ[𝓝 p.2] fun z => ε • z) → ‖fderiv ℝ (discStructure T ε m K G) p‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_norm_fderiv_rescaledConj_le T ε (1 + C * r₀)
  refine ⟨B * (max c (C * 2) * max |T| |ε|), fun K G hK hG m hms p hm => ?_⟩
  have h0 : ‖((T * p.1, m p.2) : ℝ × ℂ).2‖ ≤ s := hms p.2
  set q : ℝ × ℂ := (T * p.1, m p.2) with hq
  have hr₀ : ‖(G q).2.2‖ ≤ r₀ := (hG.norm_snd_snd_le hsr hc h0).trans
    ((mul_le_mul_of_nonneg_left h0 two_pos.le).trans hs)
  have d1 : HasFDerivAt (fun p : ℝ × ℂ => (T * p.1, m p.2))
      ((T • ContinuousLinearMap.id ℝ ℝ).prodMap (ε • ContinuousLinearMap.id ℝ ℂ)) p :=
    ((T • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := p.1)).prodMap (p := p)
      ((ε • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.congr_of_eventuallyEq hm)
  obtain ⟨A, d2, hA⟩ := hG.exists_hasFDerivAt_discsDeriv (h0.trans_lt hsr)
  have hC : 0 ≤ C := (ContinuousLinearMap.opNorm_nonneg _).trans (hK.norm_fderiv_le _ hr₀)
  have hG' : ‖fderiv ℝ G q‖ ≤ 2 := by
    have h1 := (hG.norm_fderiv_sub_le (h0.trans_lt hsr)).trans
      ((mul_le_mul_of_nonneg_left h0 (hG.nonneg hsr h0)).trans hc)
    have h2 := norm_le_norm_add_norm_sub' (fderiv ℝ G q) (.inr ℝ ℝ (ℝ × ℂ))
    have h3 : ‖ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    linarith
  have d3 := ((hK.contDiffAt _ hr₀).differentiableAt (by simp)).hasFDerivAt.comp q
    (hG.contDiff.differentiable (by simp) q).hasFDerivAt.snd
  obtain ⟨h1, h2⟩ := hB (discsDeriv G q) (K (G q).2) (hG.norm_discsDeriv_sub_le hsr hc h0)
    (hK.norm_le hr₀)
  have d4 : HasFDerivAt (discStructure T ε m K G) _ p :=
    h1.hasFDerivAt.comp p ((d2.prodMk d3).comp p d1)
  have h3 : ‖(T • ContinuousLinearMap.id ℝ ℝ).prodMap (ε • ContinuousLinearMap.id ℝ ℂ)‖ ≤
      max |T| |ε| := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    refine norm_prod_le_iff.2 ⟨(norm_smul_le T v.1).trans ?_, (norm_smul_le ε v.2).trans ?_⟩
    · exact mul_le_mul (le_max_left _ _) (norm_fst_le v) (norm_nonneg _) (by positivity)
    · exact mul_le_mul (le_max_right _ _) (norm_snd_le v) (norm_nonneg _) (by positivity)
  have h4 : ‖A.prod ((fderiv ℝ K (G q).2).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp
      (fderiv ℝ G q)))‖ ≤ max c (C * 2) := by
    rw [ContinuousLinearMap.opNorm_prod]
    refine max_le_max hA ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (hK.norm_fderiv_le _ hr₀) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans hG'))
          (norm_nonneg _) hC))
  rw [d4.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h2
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h4 h3
      (ContinuousLinearMap.opNorm_nonneg _) ((ContinuousLinearMap.opNorm_nonneg _).trans h4)))
        (ContinuousLinearMap.opNorm_nonneg _) ((ContinuousLinearMap.opNorm_nonneg _).trans h2))

end EmbeddedContact.Flat
