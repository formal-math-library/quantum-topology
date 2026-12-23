/-
Every embedded square of the torus is isotopic to the standard square or to its mirror.
-/
import Canon.Lemmas.Jordan.Straighten
import Canon.Lemmas.Port.Topology.Plane.BandStraightening
import Canon.Lemmas.Topology.TorusWinding

/-!
# Embedded squares of the torus

Every embedding of the unit square in the torus `(ℝ/ℤ)²` is isotopic, through embeddings, to the
standard square `(s, t) ↦ (s / 2, t / 2)` or to its mirror. A small square about the centre is
straightened by a homeomorphism of the plane with small support, by the Schoenflies theorem; by
Alexander's trick this is an isotopy. It leaves an affine square, and the linear group of the plane
has two components.

## Main definitions

* `ComplementaryLemmas.SameClass φ ψ`: the squares `φ` and `ψ` lie in the same isotopy-closed sets.

## Main results

* `ComplementaryLemmas.sameClass_halfSquare`: the classification.
-/

open TorusWinding unitInterval Set Metric Topology

noncomputable section

attribute [local instance] contractibleSpace_I locallyPathConnectedSpace_I

namespace ComplementaryLemmas

section Class

variable {X : Type*} [TopologicalSpace X]

/-- Two squares of a space lie in the same sets of squares that are closed under isotopies through
embeddings. -/
def SameClass (φ ψ : C(I × I, X)) : Prop :=
  ∀ D : Set C(I × I, X), (∀ H : C(I × (I × I), X), (∀ t, IsEmbedding (H.curry t)) →
    H.curry 0 ∈ D → H.curry 1 ∈ D) → (φ ∈ D ↔ ψ ∈ D)

/-- Being in one class is symmetric. -/
theorem SameClass.symm {φ ψ : C(I × I, X)} (h : SameClass φ ψ) : SameClass ψ φ :=
  fun D hD => (h D hD).symm

/-- Being in one class is transitive. -/
theorem SameClass.trans {φ ψ χ : C(I × I, X)} (h : SameClass φ ψ) (h' : SameClass ψ χ) :
    SameClass φ χ :=
  fun D hD => (h D hD).trans (h' D hD)

/-- The ends of an isotopy lie in the same isotopy-closed sets. -/
theorem SameClass.of_isotopy {φ ψ : C(I × I, X)} (H : C(I × (I × I), X))
    (hH : ∀ t, IsEmbedding (H.curry t)) (h0 : ∀ x, H (0, x) = φ x) (h1 : ∀ x, H (1, x) = ψ x) :
    SameClass φ ψ := fun D hD => by
  have e0 : H.curry 0 = φ := ContinuousMap.ext h0
  have e1 : H.curry 1 = ψ := ContinuousMap.ext h1
  refine ⟨fun h => e1 ▸ hD H hH (e0.symm ▸ h), fun h => ?_⟩
  have key := hD (H.comp ⟨fun p : I × (I × I) => (σ p.1, p.2), by fun_prop⟩) fun t => hH (σ t)
  rw [← e0]
  refine (congrArg (· ∈ D) (ContinuousMap.ext fun x => congrArg (fun t => H (t, x)) symm_one)).mp
    (key ((congrArg (· ∈ D) (ContinuousMap.ext fun x => congrArg (fun t => H (t, x))
      symm_zero)).mpr (e1.symm ▸ h)))

/-- The mirror `(s, t) ↦ (t, s)` of the square. -/
def mirror : C(I × I, I × I) := ⟨Prod.swap, continuous_swap⟩

/-- The mirrors of squares in the same isotopy-closed sets lie in the same isotopy-closed sets. -/
theorem SameClass.mirror {φ ψ : C(I × I, X)} (h : SameClass φ ψ) :
    SameClass (φ.comp mirror) (ψ.comp mirror) := fun D hD =>
  h {χ | χ.comp ComplementaryLemmas.mirror ∈ D} fun H hH h0 =>
    hD (H.comp ⟨fun p : I × (I × I) => (p.1, p.2.swap), by fun_prop⟩)
      (fun t => (hH t).comp (Homeomorph.prodComm I I).isEmbedding) h0

end Class

/-- The class in the torus of a point of the plane. -/
def proj : C(ℂ, T2) := ⟨fun z => ((z.re : UnitAddCircle), (z.im : UnitAddCircle)), by
  exact ((AddCircle.continuous_mk' 1).comp Complex.continuous_re).prodMk
    ((AddCircle.continuous_mk' 1).comp Complex.continuous_im)⟩

/-- Two points of the plane at a distance less than `1` with the same class are equal. -/
theorem eq_of_proj_eq {z w : ℂ} (h : proj z = proj w) (hd : ‖z - w‖ < 1) : z = w := by
  have key : ∀ a b : ℝ, (a : UnitAddCircle) = b → |a - b| < 1 → a = b := fun a b hab hlt => by
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
      ((AddCircle.coe_sub _ a b).trans (sub_eq_zero.2 hab))
    rw [zsmul_eq_mul, mul_one] at hm
    rw [← hm] at hlt
    have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rw [this, Int.cast_zero] at hm
    linarith
  exact Complex.ext (key _ _ (congrArg Prod.fst h) ((Complex.abs_re_le_norm _).trans_lt hd))
    (key _ _ (congrArg Prod.snd h) ((Complex.abs_im_le_norm _).trans_lt hd))

/-- A family of injective squares of the plane of small diameter gives an isotopy in the torus. -/
theorem sameClass_of_family {φ ψ : C(I × I, T2)} (K : C(I × (I × I), ℂ))
    (hK : ∀ t, Function.Injective fun x => K (t, x)) (hd : ∀ t x y, ‖K (t, x) - K (t, y)‖ < 1)
    (h0 : ∀ x, proj (K (0, x)) = φ x) (h1 : ∀ x, proj (K (1, x)) = ψ x) : SameClass φ ψ :=
  .of_isotopy (proj.comp K)
    (fun t => isEmbedding_of_injective _ fun x y h => hK t (eq_of_proj_eq h (hd t x y))) h0 h1

/-- The square scaled by `s` about its centre. -/
def zoom : C(I × (I × I), I × I) :=
  ⟨fun p => (⟨1 / 2 + p.1 * ((p.2.1 : ℝ) - 1 / 2), by
      constructor <;> nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.1, p.2.1.2.2]⟩,
    ⟨1 / 2 + p.1 * ((p.2.2 : ℝ) - 1 / 2), by
      constructor <;> nlinarith [p.1.2.1, p.1.2.2, p.2.2.2.1, p.2.2.2.2]⟩), by fun_prop⟩

/-- Scaling by a positive factor is injective. -/
theorem zoom_injective {s : I} (hs : (0 : ℝ) < s) : Function.Injective fun x => zoom (s, x) :=
  fun x y h => by
    have h1 : 1 / 2 + s * ((x.1 : ℝ) - 1 / 2) = 1 / 2 + s * ((y.1 : ℝ) - 1 / 2) :=
      congrArg (fun z : I × I => (z.1 : ℝ)) h
    have h2 : 1 / 2 + s * ((x.2 : ℝ) - 1 / 2) = 1 / 2 + s * ((y.2 : ℝ) - 1 / 2) :=
      congrArg (fun z : I × I => (z.2 : ℝ)) h
    exact Prod.ext (Subtype.ext (by linarith [mul_left_cancel₀ hs.ne' (add_left_cancel h1)]))
      (Subtype.ext (by linarith [mul_left_cancel₀ hs.ne' (add_left_cancel h2)]))

/-- An embedded square is isotopic to the squares about its centre that it contains. -/
theorem sameClass_zoom {φ : C(I × I, T2)} (hφ : Function.Injective φ) {s : I} (hs : (0 : ℝ) < s) :
    SameClass φ (φ.comp (zoom.curry s)) := by
  refine .of_isotopy (φ.comp (zoom.comp ⟨fun p : I × (I × I) => (σ (p.1 * σ s), p.2), by fun_prop⟩))
    (fun t => isEmbedding_of_injective _ fun x y h => zoom_injective ?_ (hφ h)) (fun x => ?_)
    fun x => ?_
  · have h1 : (t : ℝ) * (1 - s) ≤ 1 * (1 - s) :=
      mul_le_mul_of_nonneg_right t.2.2 (sub_nonneg.2 s.2.2)
    show (0 : ℝ) < 1 - t * (1 - s)
    linarith
  · have : zoom (1, x) = x := Prod.ext (Subtype.ext (by simp [zoom])) (Subtype.ext (by simp [zoom]))
    simp [this]
  · simp

/-- The point of the plane with the coordinates of `x`, seen from the centre of the square. -/
def toPlane : C(I × I, ℂ) :=
  ⟨fun x => ⟨(x.1 : ℝ) - 1 / 2, (x.2 : ℝ) - 1 / 2⟩, Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun x : I × I => ((x.1 : ℝ) - 1 / 2, (x.2 : ℝ) - 1 / 2))⟩

/-- The coordinates of the square are injective. -/
theorem toPlane_injective : Function.Injective toPlane := fun _ _ h =>
  Prod.ext (Subtype.ext (sub_left_injective (congrArg Complex.re h)))
    (Subtype.ext (sub_left_injective (congrArg Complex.im h)))

/-- Every point of the square is at a distance less than `3 / 4` from its centre. -/
theorem norm_toPlane_lt (x : I × I) : ‖toPlane x‖ < 3 / 4 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  show ((x.1 : ℝ) - 1 / 2) * ((x.1 : ℝ) - 1 / 2) + ((x.2 : ℝ) - 1 / 2) * ((x.2 : ℝ) - 1 / 2) < _
  nlinarith [x.1.2.1, x.1.2.2, x.2.2.1, x.2.2.2]

/-- The affine square of the torus with centre `c` and linear part `M`. -/
def affineSquare (c : ℂ) (M : ℂ →L[ℝ] ℂ) : C(I × I, T2) :=
  proj.comp ⟨fun x => c + M (toPlane x), by fun_prop⟩

/-- **Straightening.** An embedded square of the torus is isotopic to small affine squares with one
linear part. -/
theorem exists_sameClass_affineSquare {φ : C(I × I, T2)} (hφ : Function.Injective φ) :
    ∃ (c : ℂ) (L : ℂ ≃L[ℝ] ℂ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      SameClass φ (affineSquare c (ε • (L : ℂ →L[ℝ] ℂ))) := by
  -- a lift of the square to the plane
  let ψ : C(I × I, ℂ) := ⟨fun x => ⟨liftP φ x, liftQ φ x⟩,
    Complex.equivRealProdCLM.symm.continuous.comp
      (by fun_prop : Continuous fun x => (liftP φ x, liftQ φ x))⟩
  have hψ : ∀ x, proj (ψ x) = φ x := fun x => Prod.ext (coe_liftR _ x) (coe_liftR _ x)
  have hψi : Function.Injective ψ := fun x y h => hφ (by rw [← hψ, h, hψ])
  obtain ⟨η, hη, hηψ⟩ := Metric.continuousAt_iff.1 (ψ.continuous.continuousAt (x := ctr)) (1 / 4)
    (by norm_num)
  -- the part of the lift near the centre, as an embedded disc
  obtain ⟨δ, hδ, hδ4, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ 2 * δ < η :=
    ⟨min (1 / 4) (η / 4), by positivity, min_le_left _ _,
      by linarith [min_le_right (1 / 4) (η / 4)]⟩
  let q : ℂ → I × I := fun z => (projIcc 0 1 zero_le_one (1 / 2 + δ * z.re),
    projIcc 0 1 zero_le_one (1 / 2 + δ * z.im))
  have hq : ∀ z ∈ closedBall (0 : ℂ) 2, ((q z).1 : ℝ) = 1 / 2 + δ * z.re ∧
      ((q z).2 : ℝ) = 1 / 2 + δ * z.im := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
    constructor
    · exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by nlinarith, by nlinarith⟩)
    · exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by nlinarith, by nlinarith⟩)
  have hqc : Continuous q := (continuous_projIcc.comp (by fun_prop)).prodMk
    (continuous_projIcc.comp (by fun_prop))
  have hGi : InjOn (fun z => ψ (q z)) (closedBall 0 2) := fun z hz w hw h => by
    have e := hψi h
    have h1 := (hq z hz).1.symm.trans ((congrArg (fun x : I × I => (x.1 : ℝ)) e).trans (hq w hw).1)
    have h2 := (hq z hz).2.symm.trans ((congrArg (fun x : I × I => (x.2 : ℝ)) e).trans (hq w hw).2)
    exact Complex.ext (mul_left_cancel₀ hδ.ne' (add_left_cancel h1))
      (mul_left_cancel₀ hδ.ne' (add_left_cancel h2))
  have hGb : ∀ z ∈ closedBall (0 : ℂ) 2, ψ (q z) ∈ ball (ψ ctr) (1 / 4) := fun z hz => by
    have hz' := mem_closedBall_zero_iff.1 hz
    refine hηψ ((max_lt ?_ ?_).trans_le le_rfl)
    · show |((q z).1 : ℝ) - 1 / 2| < η
      rw [(hq z hz).1, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
      nlinarith [(Complex.abs_re_le_norm z).trans hz']
    · show |((q z).2 : ℝ) - 1 / 2| < η
      rw [(hq z hz).2, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
      nlinarith [(Complex.abs_im_le_norm z).trans hz']
  obtain ⟨P, L, hP, hPL⟩ := Port.exists_homeomorph_straighten_disc
    (ψ.continuous.comp hqc).continuousOn hGi
  obtain ⟨Ψ, hΨc, hΨ0, hΨ1, hΨB⟩ := Jordan.exists_family_of_convex (convex_ball (ψ ctr) (1 / 4))
    isBounded_ball P fun z hz => hP z fun ⟨w, hw, hwz⟩ => hz (by
      rw [isOpen_ball.interior_eq, ← hwz]
      exact hGb w (ball_subset_closedBall hw))
  refine ⟨ψ (q 0), L, fun ε hε hε1 => (sameClass_zoom hφ (s := ⟨δ * ε, by positivity,
    by nlinarith⟩) (by positivity)).trans ?_⟩
  have hball : ∀ x, ‖ε • toPlane x‖ < 3 / 4 := fun x => by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hε1).trans_lt (norm_toPlane_lt x)
  have hmem : ∀ x, ε • toPlane x ∈ closedBall (0 : ℂ) 2 := fun x =>
    mem_closedBall_zero_iff.2 ((hball x).le.trans (by norm_num))
  have hstay : ∀ t, ∀ z ∈ ball (ψ ctr) (1 / 4), Ψ t z ∈ ball (ψ ctr) (1 / 4) := fun t z hz => by
    by_contra h
    have h1 := hΨB t (Ψ t z) (by rwa [isOpen_ball.interior_eq])
    rw [(Ψ t).injective h1] at h
    exact h hz
  refine sameClass_of_family ⟨fun p => Ψ p.1 (ψ (q (ε • toPlane p.2))), hΨc.comp
    (continuous_fst.prodMk (ψ.continuous.comp (hqc.comp (by fun_prop))))⟩
    (fun t x y h => toPlane_injective (smul_right_injective ℂ hε.ne'
      (hGi (hmem x) (hmem y) ((Ψ t).injective h)))) (fun t x y => ?_) (fun x => ?_) fun x => ?_
  · have h1 := mem_ball_iff_norm.1 (hstay t _ (hGb _ (hmem x)))
    have h2 := mem_ball_iff_norm.1 (hstay t _ (hGb _ (hmem y)))
    calc ‖Ψ t (ψ (q (ε • toPlane x))) - Ψ t (ψ (q (ε • toPlane y)))‖
        = ‖(Ψ t (ψ (q (ε • toPlane x))) - ψ ctr) - (Ψ t (ψ (q (ε • toPlane y))) - ψ ctr)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
      _ < 1 := by linarith
  · have h1 : q (ε • toPlane x) = zoom (⟨δ * ε, by positivity, by nlinarith⟩, x) :=
      Prod.ext (Subtype.ext ((hq _ (hmem x)).1.trans (by simp [zoom, toPlane, mul_assoc])))
        (Subtype.ext ((hq _ (hmem x)).2.trans (by simp [zoom, toPlane, mul_assoc])))
    show proj (Ψ 0 (ψ (q (ε • toPlane x)))) = φ (zoom _)
    rw [hΨ0, ← h1]
    exact hψ _
  · show proj (Ψ 1 (ψ (q (ε • toPlane x)))) = proj (ψ (q 0) + ε • L (toPlane x))
    rw [hΨ1, ← L.map_smul]
    exact congrArg proj (hPL _ (mem_closedBall_zero_iff.2 ((hball x).le.trans (by norm_num))))

/-- A real linear map `z ↦ a z + b z̄` with `|b| < |a|` is injective. -/
theorem eq_zero_of_mul_add_mul_conj {a b w : ℂ} (h : ‖b‖ < ‖a‖)
    (hw : a * w + b * (starRingEnd ℂ) w = 0) : w = 0 := by
  have h1 : ‖a * w‖ = ‖b * (starRingEnd ℂ) w‖ := by
    rw [← norm_neg, neg_eq_of_add_eq_zero_right hw]
  rw [norm_mul, norm_mul, RCLike.norm_conj] at h1
  by_contra hw0
  exact h.ne' (mul_right_cancel₀ (norm_ne_zero_iff.2 hw0) h1)

/-- A small affine square whose linear part keeps the orientation is isotopic to the standard
square. -/
theorem sameClass_affineSquare_halfSquare {c α β : ℂ} (h : ‖β‖ < ‖α‖) (h1 : ‖α‖ + ‖β‖ ≤ 1 / 2)
    {M : ℂ →L[ℝ] ℂ} (hM : ∀ z, M z = α * z + β * (starRingEnd ℂ) z) :
    SameClass (affineSquare c M) halfSquare := by
  let r : I → ℝ := fun t => (1 - t) * ‖α‖ + t / 2
  let a : I → ℂ := fun t => r t * Complex.exp (((1 - t) * α.arg : ℝ) * Complex.I)
  let b : I → ℂ := fun t => ((1 - t : ℝ) : ℂ) * β
  have ha : ∀ t, ‖a t‖ = r t := fun t => by
    have h0 : 0 ≤ r t := add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) (norm_nonneg _))
      (div_nonneg t.2.1 zero_le_two)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
  have hb : ∀ t, ‖b t‖ = (1 - t) * ‖β‖ := fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
  have hab : ∀ t, ‖b t‖ < ‖a t‖ := fun t => by
    rw [ha, hb]
    rcases t.2.1.eq_or_lt with h0 | h0
    · simp only [r, ← h0]
      linarith
    · have := mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 t.2.2)
      simp only [r]
      linarith
  have hab1 : ∀ t, ‖a t‖ + ‖b t‖ ≤ 1 / 2 := fun t => by
    rw [ha, hb]
    have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 t.2.2)
    simp only [r]
    linarith
  refine sameClass_of_family ⟨fun p => ((1 - p.1 : ℝ) : ℂ) * c + ((p.1 : ℝ) : ℂ) * ⟨1 / 4, 1 / 4⟩ +
    (a p.1 * toPlane p.2 + b p.1 * (starRingEnd ℂ) (toPlane p.2)), by fun_prop⟩
    (fun t x y hxy => toPlane_injective (sub_eq_zero.1 (eq_zero_of_mul_add_mul_conj (hab t) ?_)))
    (fun t x y => ?_) (fun x => ?_) fun x => ?_
  · rw [map_sub]
    linear_combination add_left_cancel hxy
  · have hw : ‖toPlane x - toPlane y‖ ≤ 3 / 2 := (norm_sub_le _ _).trans
      (by linarith [norm_toPlane_lt x, norm_toPlane_lt y])
    simp only [ContinuousMap.coe_mk, add_sub_add_left_eq_sub]
    calc ‖a t * toPlane x + b t * (starRingEnd ℂ) (toPlane x) -
          (a t * toPlane y + b t * (starRingEnd ℂ) (toPlane y))‖
        = ‖a t * (toPlane x - toPlane y) + b t * (starRingEnd ℂ) (toPlane x - toPlane y)‖ := by
          rw [map_sub]
          ring_nf
      _ ≤ (‖a t‖ + ‖b t‖) * ‖toPlane x - toPlane y‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_mul (a t), norm_mul (b t), RCLike.norm_conj, add_mul]
      _ ≤ 1 / 2 * (3 / 2) := mul_le_mul (hab1 t) hw (norm_nonneg _) (by norm_num)
      _ < 1 := by norm_num
  · have h0 : a 0 = α := by simp [a, r]
    have h0' : b 0 = β := by simp [b]
    simp [affineSquare, hM, h0, h0']
  · have h2 : a 1 = 1 / 2 := by simp [a, r]
    have h2' : b 1 = 0 := by simp [b]
    have h3 : (⟨1 / 4, 1 / 4⟩ + 1 / 2 * toPlane x : ℂ) = ⟨(x.1 : ℝ) / 2, (x.2 : ℝ) / 2⟩ := by
      apply Complex.ext <;> simp [toPlane] <;> ring
    simp only [ContinuousMap.coe_mk, h2, h2', zero_mul, add_zero, Icc.coe_one, sub_self,
      Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add, h3]
    rfl

/-- A real linear automorphism of the plane is `z ↦ a z + b z̄` with `a` and `b` of different
norms. -/
theorem exists_mul_add_mul_conj (L : ℂ ≃L[ℝ] ℂ) :
    ∃ a b : ℂ, ‖a‖ ≠ ‖b‖ ∧ ∀ z, L z = a * z + b * (starRingEnd ℂ) z := by
  have hL : ∀ z : ℂ, L z = z.re * L 1 + z.im * L Complex.I := fun z => by
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by simp
    conv_lhs => rw [hz]
    rw [map_add, L.map_smul, L.map_smul, Complex.real_smul, Complex.real_smul]
  have hf : ∀ z, L z = (L 1 - Complex.I * L Complex.I) / 2 * z +
      (L 1 + Complex.I * L Complex.I) / 2 * (starRingEnd ℂ) z := fun z => by
    have hz : (starRingEnd ℂ) z = z.re - z.im * Complex.I := by
      apply Complex.ext <;> simp
    rw [hL z, hz]
    conv_rhs => enter [1, 2]; rw [← Complex.re_add_im z]
    linear_combination ((z.im : ℂ) * L Complex.I) * Complex.I_sq
  refine ⟨_, _, fun h => ?_, hf⟩
  set a := (L 1 - Complex.I * L Complex.I) / 2
  set b := (L 1 + Complex.I * L Complex.I) / 2
  obtain ⟨w, hw, hw0⟩ : ∃ w : ℂ, w ≠ 0 ∧ a * w + b * (starRingEnd ℂ) w = 0 := by
    by_cases ha : a = 0
    · have hb : b = 0 := norm_eq_zero.1 (h.symm.trans (norm_eq_zero.2 ha))
      exact ⟨1, one_ne_zero, by rw [ha, hb]; simp⟩
    · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-b / a) two_pos
      have hn : ‖w‖ = 1 := by
        have h1 : ‖w‖ ^ 2 = 1 := by
          rw [← norm_pow, hw, norm_div, norm_neg, h, div_self (h ▸ norm_ne_zero_iff.2 ha)]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).1 h1
      have h1 : w * (starRingEnd ℂ) w = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
        simp
      have h2 : a * w ^ 2 = -b := by rw [hw, mul_div_cancel₀ _ ha]
      refine ⟨w, norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero), ?_⟩
      linear_combination (starRingEnd ℂ) w * h2 - a * w * h1
  exact hw (L.map_eq_zero_iff.1 ((hf w).trans hw0))

/-- **Embedded squares of the torus.** Every embedded square of the torus is isotopic to the
standard square or to its mirror. -/
theorem sameClass_halfSquare {φ : C(I × I, T2)} (hφ : Function.Injective φ) :
    SameClass φ halfSquare ∨ SameClass φ (halfSquare.comp mirror) := by
  obtain ⟨c, L, hL⟩ := exists_sameClass_affineSquare hφ
  obtain ⟨a, b, hab, hLab⟩ := exists_mul_add_mul_conj L
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * (‖a‖ + ‖b‖) ≤ 1 / 2 := by
    have h0 : 0 < ‖a‖ + ‖b‖ + 1 := by positivity
    refine ⟨1 / (2 * (‖a‖ + ‖b‖ + 1)), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith [norm_nonneg a, norm_nonneg b]
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
  have hn : ∀ z : ℂ, ‖(ε : ℂ) * z‖ = ε * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  rcases hab.lt_or_gt with h | h
  · refine .inr ?_
    let ρ : ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    have h1 : (affineSquare c (ε • (L : ℂ →L[ℝ] ℂ))).comp mirror =
        affineSquare c ((ε • (L : ℂ →L[ℝ] ℂ)).comp ρ) := by
      refine ContinuousMap.ext fun x => congrArg (fun z => proj (c + ε • L z)) ?_
      apply Complex.ext <;> simp [toPlane, mirror, ρ]
    have h2 : SameClass (affineSquare c ((ε • (L : ℂ →L[ℝ] ℂ)).comp ρ)) halfSquare := by
      refine sameClass_affineSquare_halfSquare (α := ε * (-(b * Complex.I)))
        (β := ε * (a * Complex.I)) ?_ ?_ fun z => ?_
      · rw [hn, hn, norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one]
        exact mul_lt_mul_of_pos_left h hε
      · rw [hn, hn, norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one, ← mul_add,
          add_comm]
        exact hε2
      · show ε • L (Complex.I * (starRingEnd ℂ) z) = _
        rw [hLab, Complex.real_smul, map_mul, Complex.conj_I, Complex.conj_conj]
        ring
    rw [← h1] at h2
    exact (hL ε hε hε1).trans h2.mirror
  · refine .inl ((hL ε hε hε1).trans (sameClass_affineSquare_halfSquare (α := ε * a) (β := ε * b)
      ?_ ?_ fun z => ?_))
    · rw [hn, hn]
      exact mul_lt_mul_of_pos_left h hε
    · rw [hn, hn, ← mul_add]
      exact hε2
    · show ε • L z = _
      rw [hLab, Complex.real_smul]
      ring

end ComplementaryLemmas

end
