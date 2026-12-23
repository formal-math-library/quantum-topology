/-
Configurations of round discs in one disc and discs on the surface without handles.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.HalfPlane
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Basic
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFrontDiscs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Configurations in a disc as discs on the surface without handles

The configurations inside the front disc of a gluing pattern without handles have the same
fundamental groupoids as all families of embedded discs: both are those of framed points of the
plane, a point of the half plane being pulled into the front disc along the ray from its centre.

* `FactorizationHomology.Bridge.frontOrbit`
* `FactorizationHomology.Bridge.isEquivalence_map_frontOrbit`
-/

open CategoryTheory Metric Set Topology Complex Canon
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

variable {r : ℕ}

/-- A radius for a disc about one of some distinct points of the unit disc. -/
def fitRadius (p : Fin r → ℂ) (i : Fin r) : ℝ :=
  (1 - ‖p i‖) * ∏ j ∈ Finset.univ.erase i, min 1 (‖p i - p j‖ / 2)

theorem fitRadius_pos {p : Fin r → ℂ} (h₁ : ∀ i, ‖p i‖ < 1) (h₂ : Function.Injective p)
    (i : Fin r) : 0 < fitRadius p i :=
  mul_pos (sub_pos.2 (h₁ i)) (Finset.prod_pos fun _ hj ↦ lt_min one_pos
    (div_pos (norm_pos_iff.2 (sub_ne_zero.2 (h₂.ne (Finset.ne_of_mem_erase hj).symm))) two_pos))

theorem norm_add_fitRadius_le {p : Fin r → ℂ} (h₁ : ∀ i, ‖p i‖ < 1) (i : Fin r) :
    ‖p i‖ + fitRadius p i ≤ 1 := by
  have hP : ∏ j ∈ Finset.univ.erase i, min 1 (‖p i - p j‖ / 2) ≤ 1 :=
    Finset.prod_le_one (fun _ _ ↦ le_min zero_le_one (by positivity))
      fun _ _ ↦ min_le_left _ _
  have := mul_le_of_le_one_right (sub_nonneg.2 (h₁ i).le) hP
  simp only [fitRadius]
  linarith

theorem fitRadius_le_half_dist (p : Fin r → ℂ) {i j : Fin r}
    (hij : i ≠ j) : fitRadius p i ≤ ‖p i - p j‖ / 2 := by
  have h0 : ∀ k ∈ (Finset.univ.erase i).erase j, 0 ≤ min 1 (‖p i - p k‖ / 2) :=
    fun _ _ ↦ le_min zero_le_one (by positivity)
  have hm : min 1 (‖p i - p j‖ / 2) ≤ ‖p i - p j‖ / 2 := min_le_right _ _
  rw [fitRadius, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
  refine (mul_le_of_le_one_left ?_ ?_).trans ((mul_le_of_le_one_right ?_ ?_).trans hm)
  · exact mul_nonneg (le_min zero_le_one (by positivity)) (Finset.prod_nonneg h0)
  · linarith [norm_nonneg (p i)]
  · exact le_min zero_le_one (by positivity)
  · exact Finset.prod_le_one h0 fun _ _ ↦ min_le_left _ _

theorem continuous_fitRadius (i : Fin r) : Continuous fun p : Fin r → ℂ ↦ fitRadius p i := by
  unfold fitRadius
  fun_prop

/-- Discs in one disc about given points, of given radii and in given directions. -/
def roundConfiguration (p : Fin r → ℂ) (d : Fin r → ℝ) (a : Fin r → ℂ)
    (h₁ : ∀ i, 0 < d i) (ha : ∀ i, a i ≠ 0) (h₂ : ∀ i, ‖p i‖ + d i ≤ 1)
    (h₃ : ∀ i j, i ≠ j → d i + d j ≤ ‖p i - p j‖) : DiscConfiguration r 1 where
  target _ := 0
  centre := p
  scale i := (d i / ‖a i‖ : ℝ) * a i
  scale_ne_zero i :=
    mul_ne_zero (ofReal_ne_zero.2 (div_pos (h₁ i) (norm_pos_iff.2 (ha i))).ne') (ha i)
  inside i := by
    rw [norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (h₁ i) (norm_pos_iff.2 (ha i))),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 (ha i))]
    exact h₂ i
  separated i j hij _ := by
    simp only [norm_mul, norm_real, Real.norm_eq_abs,
      fun i ↦ abs_of_pos (div_pos (h₁ i) (norm_pos_iff.2 (ha i))),
      fun i ↦ div_mul_cancel₀ (d i) (norm_ne_zero_iff.2 (ha i))]
    exact h₃ i j hij

theorem continuous_roundConfiguration {X : Type*} [TopologicalSpace X] {p : X → Fin r → ℂ}
    {d : X → Fin r → ℝ} {a : X → Fin r → ℂ} (hp : Continuous p) (hd : Continuous d)
    (hca : Continuous a) (h₁ : ∀ x i, 0 < d x i) (ha : ∀ x i, a x i ≠ 0)
    (h₂ : ∀ x i, ‖p x i‖ + d x i ≤ 1)
    (h₃ : ∀ x i j, i ≠ j → d x i + d x j ≤ ‖p x i - p x j‖) :
    Continuous fun x ↦ roundConfiguration (p x) (d x) (a x) (h₁ x) (ha x) (h₂ x) (h₃ x) :=
  continuous_induced_rng.2 <| continuous_const.prodMk <| hp.prodMk <| continuous_pi fun i ↦
    (continuous_ofReal.comp (((continuous_apply i).comp hd).div
      ((continuous_apply i).comp hca).norm fun x ↦ norm_ne_zero_iff.2 (ha x i))).mul
      ((continuous_apply i).comp hca)

/-- A vector pulled towards zero. -/
def pull (t : ℝ) (v : ℂ) : ℂ :=
  ((1 + t * ‖v‖)⁻¹ : ℝ) * v

theorem one_add_mul_norm_pos {t : ℝ} (ht : 0 ≤ t) (v : ℂ) : 0 < 1 + t * ‖v‖ :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht (norm_nonneg v))

theorem norm_pull {t : ℝ} (ht : 0 ≤ t) (v : ℂ) : ‖pull t v‖ = ‖v‖ / (1 + t * ‖v‖) := by
  rw [pull, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (one_add_mul_norm_pos ht v)), inv_mul_eq_div]

theorem norm_pull_le {t : ℝ} (ht : 0 ≤ t) (v : ℂ) : ‖pull t v‖ ≤ ‖v‖ := by
  rw [norm_pull ht]
  exact div_le_self (norm_nonneg v) (le_add_of_nonneg_right (mul_nonneg ht (norm_nonneg v)))

theorem norm_pull_one_lt (v : ℂ) : ‖pull 1 v‖ < 1 := by
  rw [norm_pull zero_le_one, div_lt_one (one_add_mul_norm_pos zero_le_one v), one_mul]
  linarith

theorem injective_pull {t : ℝ} (ht : 0 ≤ t) : Function.Injective (pull t) := by
  intro v w h
  have hn : ‖v‖ = ‖w‖ := by
    have := congrArg norm h
    rw [norm_pull ht, norm_pull ht,
      div_eq_div_iff (one_add_mul_norm_pos ht v).ne' (one_add_mul_norm_pos ht w).ne'] at this
    linarith
  simp only [pull, hn] at h
  exact mul_left_cancel₀ (ofReal_ne_zero.2 (inv_pos.2 (one_add_mul_norm_pos ht w)).ne') h

theorem pull_zero (v : ℂ) : pull 0 v = v := by
  simp [pull]

theorem continuous_pull {X : Type*} [TopologicalSpace X] {t : X → ℝ} {v : X → ℂ}
    (ht : Continuous t) (hv : Continuous v) (h₀ : ∀ x, 0 ≤ t x) :
    Continuous fun x ↦ pull (t x) (v x) :=
  (continuous_ofReal.comp ((continuous_const.add (ht.mul hv.norm)).inv₀
    fun x ↦ (one_add_mul_norm_pos (h₀ x) (v x)).ne')).mul hv

theorem im_add_pull_pos {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : 0 < w.im) :
    0 < (1 / 2 + Complex.I + pull t (w - (1 / 2 + Complex.I))).im := by
  have hs := inv_pos.2 (one_add_mul_norm_pos ht (w - (1 / 2 + Complex.I)))
  have hs' : (1 + t * ‖w - (1 / 2 + Complex.I)‖)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg ht (norm_nonneg _)))
  simp only [pull, add_im, im_ofReal_mul, sub_im, Complex.I_im, one_div, inv_im, im_ofNat]
  norm_num
  nlinarith [mul_pos hs hw]

section Plane

theorem im_develop_pos (x : HalfPlane.pattern.Surface) : 0 < (HalfPlane.pattern.develop x).im := by
  obtain ⟨z, rfl⟩ := HalfPlane.surjective_discMap x
  exact HalfPlane.im_pos_of_mem z

theorem injective_develop : Function.Injective HalfPlane.pattern.develop := by
  intro x y h
  obtain ⟨a, rfl⟩ := HalfPlane.surjective_discMap x
  obtain ⟨b, rfl⟩ := HalfPlane.surjective_discMap y
  exact congrArg _ (Subtype.ext h)

/-- The configurations in the front disc as discs on the surface. -/
def frontOrbit (r : ℕ) :
    C(DiscConfiguration r 1, DiscEmbeddings HalfPlane.pattern.orientation r) :=
  (DiscSystem.orbitMap (DiscSystem.disc HalfPlane.pattern.orientation)
    HalfPlane.pattern.frontDisc).toMap r

/-- The configurations in the front disc as framed points of the surface. -/
def frontShadow (r : ℕ) : C(DiscConfiguration r 1, HalfPlane.pattern.PointFamily r) :=
  (HalfPlane.pattern.shadow r).comp (frontOrbit r)

theorem develop_frontOrbit (c : DiscConfiguration r 1) (i : Fin r) (z : PlaneDisc) :
    HalfPlane.pattern.develop ((frontOrbit r c).1 (i, z)) =
      1 / 2 + Complex.I + (c.centre i + c.scale i * z) :=
  rfl

theorem develop_frontShadow_point (c : DiscConfiguration r 1) (i : Fin r) :
    HalfPlane.pattern.develop ((frontShadow r c).point i) = 1 / 2 + Complex.I + c.centre i :=
  (develop_frontOrbit c i planeDiscCentre).trans (by simp [planeDiscCentre])

theorem exists_frontShadow_framing (c : DiscConfiguration r 1) (i : Fin r) :
    ∃ k : ℝ, 0 < k ∧ (frontShadow r c).framing i = k * c.scale i :=
  HalfPlane.pattern.shadow_framing_of_affine fun z ↦ by
    rw [develop_frontOrbit, show HalfPlane.pattern.develop ((frontOrbit r c).centres i) =
      1 / 2 + Complex.I + c.centre i from develop_frontShadow_point c i]
    ring

/-- The points of a family, pulled into the unit disc. -/
def pulledPoints (c : HalfPlane.pattern.PointFamily r) (i : Fin r) : ℂ :=
  pull 1 (HalfPlane.pattern.develop (c.point i) - (1 / 2 + Complex.I))

theorem injective_pulledPoints (c : HalfPlane.pattern.PointFamily r) :
    Function.Injective (pulledPoints c) :=
  fun i j h ↦ c.2.1 (injective_develop (sub_left_injective (b := 1 / 2 + Complex.I)
    (injective_pull zero_le_one
      (h : pull 1 (HalfPlane.pattern.develop (c.point i) - (1 / 2 + Complex.I)) =
      pull 1 (HalfPlane.pattern.develop (c.point j) - (1 / 2 + Complex.I))))))

theorem norm_pulledPoints_lt (c : HalfPlane.pattern.PointFamily r) (i : Fin r) :
    ‖pulledPoints c i‖ < 1 :=
  norm_pull_one_lt _

theorem continuous_pulledPoints : Continuous (pulledPoints (r := r)) :=
  continuous_pi fun i ↦ continuous_pull (t := fun _ ↦ 1)
    (v := fun c : HalfPlane.pattern.PointFamily r ↦
      HalfPlane.pattern.develop (c.point i) - (1 / 2 + Complex.I)) continuous_const
    ((HalfPlane.pattern.develop.continuous.comp (GluingPattern.PointFamily.continuous_point i)).sub
      continuous_const) fun _ ↦ zero_le_one

/-- Framed points of the surface as configurations in one disc. -/
def fitConfiguration : C(HalfPlane.pattern.PointFamily r, DiscConfiguration r 1) where
  toFun c := roundConfiguration (pulledPoints c) (fitRadius (pulledPoints c))
    (fun i ↦ c.framing i)
    (fitRadius_pos (norm_pulledPoints_lt c) (injective_pulledPoints c)) c.2.2
    (norm_add_fitRadius_le (norm_pulledPoints_lt c)) fun i j hij ↦ by
      have h₁ := fitRadius_le_half_dist (pulledPoints c) hij
      have h₂ := fitRadius_le_half_dist (pulledPoints c)
        hij.symm
      rw [norm_sub_rev] at h₂
      linarith
  continuous_toFun := continuous_roundConfiguration (continuous_pulledPoints)
    (continuous_pi fun i ↦ (continuous_fitRadius i).comp (continuous_pulledPoints))
    (continuous_pi GluingPattern.PointFamily.continuous_framing) _ _ _ _

/-- A configuration with its discs shrunk or grown to the standard radii. -/
def resized (q : I × DiscConfiguration r 1) : DiscConfiguration r 1 :=
  roundConfiguration q.2.centre
    (fun i ↦ (1 - (q.1 : ℝ)) * ‖q.2.scale i‖ + (q.1 : ℝ) * fitRadius q.2.centre i) q.2.scale
    (fun i ↦ by
      have hf := fitRadius_pos (fun i ↦ (show ‖q.2.centre i‖ < 1 by
        linarith [q.2.inside i, norm_pos_iff.2 (q.2.scale_ne_zero i)]))
        (centre_injective q.2) i
      have ha := norm_pos_iff.2 (q.2.scale_ne_zero i)
      rcases q.1.2.1.eq_or_lt with h | h
      · simp [← h, ha]
      · nlinarith [q.1.2.2, mul_pos h hf])
    q.2.scale_ne_zero
    (fun i ↦ by
      have h := norm_add_fitRadius_le (p := q.2.centre) (fun i ↦ (show ‖q.2.centre i‖ < 1 by
        linarith [q.2.inside i, norm_pos_iff.2 (q.2.scale_ne_zero i)])) i
      nlinarith [q.2.inside i, q.1.2.1, q.1.2.2])
    fun i j hij ↦ by
      have h₁ := fitRadius_le_half_dist q.2.centre hij
      have h₂ := fitRadius_le_half_dist q.2.centre hij.symm
      rw [norm_sub_rev] at h₂
      have h₃ := q.2.separated i j hij (Subsingleton.elim _ _)
      nlinarith [q.1.2.1, q.1.2.2]
where
  centre_injective (c : DiscConfiguration r 1) : Function.Injective c.centre := fun i j h ↦ by
    by_contra hij
    have := c.separated i j hij (Subsingleton.elim _ _)
    rw [h, sub_self, norm_zero] at this
    linarith [norm_pos_iff.2 (c.scale_ne_zero i), norm_pos_iff.2 (c.scale_ne_zero j)]

theorem continuous_resized : Continuous (resized (r := r)) :=
  continuous_roundConfiguration (continuous_centre.comp continuous_snd)
    (continuous_pi fun i ↦ by
      have := continuous_fitRadius (r := r) i
      have hs := continuous_scale (s := r) (r := 1)
      have hc := continuous_centre (s := r) (r := 1)
      fun_prop)
    (continuous_scale.comp continuous_snd) _ _ _ _

/-- A configuration of standard radii with its centres pulled towards zero. -/
def pulled (q : I × DiscConfiguration r 1) : DiscConfiguration r 1 :=
  roundConfiguration (fun i ↦ pull q.1 (q.2.centre i))
    (fitRadius fun i ↦ pull q.1 (q.2.centre i)) q.2.scale
    (fitRadius_pos (hn q) fun _ _ h ↦
      resized.centre_injective q.2 (injective_pull q.1.2.1 h))
    q.2.scale_ne_zero (norm_add_fitRadius_le (hn q)) fun i j hij ↦ by
      have h₁ := fitRadius_le_half_dist (fun i ↦ pull q.1 (q.2.centre i)) hij
      have h₂ := fitRadius_le_half_dist (fun i ↦ pull q.1 (q.2.centre i)) hij.symm
      rw [norm_sub_rev] at h₂
      linarith
where
  hn (q : I × DiscConfiguration r 1) : ∀ i, ‖pull q.1 (q.2.centre i)‖ < 1 := fun i ↦
    (norm_pull_le q.1.2.1 _).trans_lt
      (by linarith [q.2.inside i, norm_pos_iff.2 (q.2.scale_ne_zero i)])

theorem continuous_pulled : Continuous (pulled (r := r)) := by
  have hp : Continuous fun q : I × DiscConfiguration r 1 ↦ fun i ↦ pull q.1 (q.2.centre i) :=
    continuous_pi fun i ↦ continuous_pull (continuous_subtype_val.comp continuous_fst)
      (((continuous_apply i).comp continuous_centre).comp continuous_snd)
      fun q ↦ q.1.2.1
  exact continuous_roundConfiguration hp
    (continuous_pi fun i ↦ (continuous_fitRadius i).comp hp)
    (continuous_scale.comp continuous_snd) _ _ _ _

theorem homotopic_fit_frontShadow :
    ((fitConfiguration).comp (frontShadow r)).Homotopic (.id _) := by
  refine Nonempty.intro (ContinuousMap.Homotopy.symm
    (ContinuousMap.Homotopy.trans (f₁ := ⟨fun c ↦ resized (1, c),
      continuous_resized.comp (continuous_const.prodMk continuous_id)⟩)
      { toFun := resized
        continuous_toFun := continuous_resized
        map_zero_left := fun c ↦ ?_
        map_one_left := fun _ ↦ rfl }
      { toFun := pulled
        continuous_toFun := continuous_pulled
        map_zero_left := fun c ↦ ?_
        map_one_left := fun c ↦ ?_ }))
  · refine DiscConfiguration.ext (funext fun _ ↦ Subsingleton.elim _ _) rfl (funext fun i ↦ ?_)
    simp [resized, roundConfiguration, norm_ne_zero_iff.2 (c.scale_ne_zero i)]
  · refine DiscConfiguration.ext rfl ?_ ?_ <;>
      simp [resized, pulled, roundConfiguration, pull_zero]
  · have hp : pulledPoints (frontShadow r c) = fun i ↦ pull 1 (c.centre i) := by
      funext i
      simp [pulledPoints, develop_frontShadow_point]
    refine DiscConfiguration.ext rfl ?_ (funext fun i ↦ ?_)
    · simp [pulled, fitConfiguration, roundConfiguration, hp]
    · obtain ⟨k, hk, e⟩ := exists_frontShadow_framing c i
      simp only [pulled, fitConfiguration, roundConfiguration, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, hp, e, Set.Icc.coe_one, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_pos hk]
      push_cast
      have hn : (‖c.scale i‖ : ℂ) ≠ 0 :=
        ofReal_ne_zero.2 (norm_ne_zero_iff.2 (c.scale_ne_zero i))
      have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
      field_simp

/-- The point between a point of the surface and the one pulled into the front disc. -/
def betweenPoint (q : I × HalfPlane.pattern.Surface) : HalfPlane.pattern.Surface :=
  HalfPlane.pattern.discMap
    ⟨1 / 2 + Complex.I + pull q.1 (HalfPlane.pattern.develop q.2 - (1 / 2 + Complex.I)),
    Or.inl (im_add_pull_pos q.1.2.1 (im_develop_pos q.2))⟩

theorem continuous_betweenPoint : Continuous (betweenPoint) :=
  HalfPlane.pattern.discMap.continuous.comp ((continuous_const.add (continuous_pull
    (continuous_subtype_val.comp continuous_fst)
    ((HalfPlane.pattern.develop.continuous.comp continuous_snd).sub continuous_const)
    fun q ↦ q.1.2.1)).subtype_mk _)

theorem injective_betweenPoint (t : I) : Function.Injective fun x ↦ betweenPoint (t, x) :=
  fun _ _ h ↦ injective_develop (sub_left_injective (b := 1 / 2 + Complex.I)
    (injective_pull t.2.1 (add_left_cancel (a := 1 / 2 + Complex.I)
      (congrArg HalfPlane.pattern.develop h :))))

theorem exists_framing_frontShadow_fit (c : HalfPlane.pattern.PointFamily r) (i : Fin r) :
    ∃ k : ℝ, 0 < k ∧ (frontShadow r (fitConfiguration c)).framing i = k * c.framing i := by
  obtain ⟨k, hk, e⟩ := exists_frontShadow_framing (fitConfiguration c) i
  refine ⟨k * (fitRadius (pulledPoints c) i / ‖c.framing i‖),
    mul_pos hk (div_pos (fitRadius_pos (norm_pulledPoints_lt c)
      (injective_pulledPoints c) i) (norm_pos_iff.2 (c.2.2 i))), e.trans ?_⟩
  show (k : ℂ) * (((fitRadius (pulledPoints c) i / ‖c.framing i‖ : ℝ) : ℂ) * c.framing i) = _
  push_cast
  ring

theorem homotopic_frontShadow_fit :
    ((frontShadow r).comp (fitConfiguration)).Homotopic (.id _) := by
  refine Nonempty.intro (ContinuousMap.Homotopy.symm
    { toFun := fun q ↦ ⟨fun i ↦ (betweenPoint (q.1, q.2.point i),
        ((1 - (q.1 : ℝ) : ℝ) : ℂ) * q.2.framing i +
          ((q.1 : ℝ) : ℂ) * (frontShadow r (fitConfiguration q.2)).framing i),
        fun i j h ↦ q.2.2.1 (injective_betweenPoint q.1 h), fun i ↦ ?_⟩
      continuous_toFun := ?_
      map_zero_left := fun c ↦ Subtype.ext (funext fun i ↦ Prod.ext ?_ (by simp))
      map_one_left := fun c ↦ Subtype.ext (funext fun i ↦ Prod.ext ?_ (by simp)) })
  · obtain ⟨k, hk, e⟩ := exists_framing_frontShadow_fit q.2 i
    dsimp only
    rw [e, ← mul_assoc, ← add_mul, ← ofReal_mul, ← ofReal_add]
    refine mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt ?_)) (q.2.2.2 i)
    rcases q.1.2.1.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [q.1.2.2, mul_pos h hk]
  · refine Continuous.subtype_mk (continuous_pi fun i ↦ .prodMk ?_ ?_) _
    · exact (continuous_betweenPoint).comp (continuous_fst.prodMk
        ((GluingPattern.PointFamily.continuous_point i).comp continuous_snd))
    · have h₁ : Continuous fun q : I × HalfPlane.pattern.PointFamily r ↦ q.2.framing i :=
        (GluingPattern.PointFamily.continuous_framing i).comp continuous_snd
      have h₂ : Continuous fun q : I × HalfPlane.pattern.PointFamily r ↦
          (frontShadow r (fitConfiguration q.2)).framing i :=
        (GluingPattern.PointFamily.continuous_framing i).comp
          (((frontShadow r).comp (fitConfiguration)).continuous.comp continuous_snd)
      fun_prop
  · refine injective_develop ?_
    show 1 / 2 + Complex.I + pull 0 (HalfPlane.pattern.develop (c.point i) - (1 / 2 + Complex.I)) =
      HalfPlane.pattern.develop (c.point i)
    rw [pull_zero]
    ring
  · refine injective_develop ((develop_frontShadow_point (fitConfiguration c) i).trans ?_).symm
    rfl

/-- The configurations in one disc and the discs on the surface without handles have equivalent
fundamental groupoids. -/
theorem isEquivalence_map_frontOrbit (r : ℕ) :
    (FundamentalGroupoid.map (frontOrbit r)).IsEquivalence := by
  have hs : (FundamentalGroupoid.map (frontShadow r)).IsEquivalence :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
      ⟨frontShadow r, fitConfiguration, homotopic_fit_frontShadow,
        homotopic_frontShadow_fit⟩).isEquivalence_functor
  have hs' : (FundamentalGroupoid.map (frontOrbit r) ⋙
      FundamentalGroupoid.map (HalfPlane.pattern.shadow r)).IsEquivalence := by
    rw [← FundamentalGroupoid.map_comp]
    exact hs
  exact Functor.isEquivalence_of_comp_right _ (FundamentalGroupoid.map (HalfPlane.pattern.shadow r))

end Plane

end FactorizationHomology.Bridge

end
