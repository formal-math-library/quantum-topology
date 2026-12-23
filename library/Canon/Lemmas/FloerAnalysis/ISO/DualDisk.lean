/-
Whitney disks with the two families of curves interchanged.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.HeegaardFloer.ClassMaslov

/-!
# Disks turned by a half turn

The half turn `z ↦ -z` of the unit disk exchanges the two boundary arcs and the two corners, so it
turns a Whitney disk from `x` to `y` for the pair `(a, b)` of families into one from `y` to `x` for
the pair `(b, a)`.  It preserves the Maslov index and the multiplicities, and a disk that is
holomorphic for the path `J_s` becomes one that is holomorphic for `J_{1 - s}`.

## Main results

* `FloerAnalysis.Duality.classEquiv`: the bijection of the classes.
* `FloerAnalysis.Duality.hasClassMaslovIndex_classEquiv_iff`: the index is kept, for crossing
  families of curves.
* `FloerAnalysis.Duality.hasClassMultiplicity_classEquiv_iff`: the multiplicities are kept.
* `FloerAnalysis.Duality.isHolomorphicDisk_halfTurn`: holomorphic disks correspond.
-/

noncomputable section

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Duality

variable {X : Type*} [TopologicalSpace X]

/-- The half turn of the closed unit disk. -/
def negDisk : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun z := ⟨-z, mem_closedBall_zero_iff.2 ((norm_neg _).trans_le (mem_closedBall_zero_iff.1 z.2))⟩
  continuous_toFun := by fun_prop

/-- The half turn of a map of the closed unit disk. -/
def halfTurn (u : C(closedBall (0 : ℂ) 1, X)) : C(closedBall (0 : ℂ) 1, X) :=
  u.comp negDisk

/-- A map turned twice is the map. -/
theorem halfTurn_halfTurn (u : C(closedBall (0 : ℂ) 1, X)) : halfTurn (halfTurn u) = u := by
  ext z
  exact congrArg u (Subtype.ext (neg_neg (z : ℂ)))

/-- The turned map extended to the plane. -/
theorem diskExtension_halfTurn (u : C(closedBall (0 : ℂ) 1, X)) (z : ℂ) :
    diskExtension (halfTurn u) z = diskExtension u (-z) := by
  unfold diskExtension
  by_cases h : z ∈ closedBall (0 : ℂ) 1
  · rw [dif_pos h, dif_pos (by simpa using h)]
    rfl
  · rw [dif_neg h, dif_neg (by simpa using h)]
    exact congrArg u (Subtype.ext neg_zero)

variable {Tα Tβ : Set X} {x y : X}

/-- A turned Whitney disk is a Whitney disk for the pair in the other order, backwards. -/
theorem isWhitneyDisk_halfTurn {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ x y u) : IsWhitneyDisk Tβ Tα y x (halfTurn u) :=
  ⟨fun z hz => hu.2.1 (negDisk z) (show -(z : ℂ) = Complex.I by rw [hz, neg_neg]),
    fun z hz => hu.1 (negDisk z) (show -(z : ℂ) = -Complex.I by rw [hz]),
    fun z hz h => hu.2.2.2 (negDisk z) (show ‖-(z : ℂ)‖ = 1 by rwa [norm_neg])
      (show (-(z : ℂ)).re ≤ 0 by simpa using h),
    fun z hz h => hu.2.2.1 (negDisk z) (show ‖-(z : ℂ)‖ = 1 by rwa [norm_neg])
      (show 0 ≤ (-(z : ℂ)).re by simpa using h)⟩

/-- Homotopic Whitney disks stay homotopic after the turn. -/
theorem homotopicWith_halfTurn {u v : C(closedBall (0 : ℂ) 1, X)}
    (h : ContinuousMap.HomotopicWith u v (IsWhitneyDisk Tα Tβ x y)) :
    ContinuousMap.HomotopicWith (halfTurn u) (halfTurn v) (IsWhitneyDisk Tβ Tα y x) := by
  obtain ⟨F⟩ := h
  exact ⟨{ toHomotopy := F.toHomotopy.comp (ContinuousMap.Homotopy.refl negDisk)
           prop' := fun t => isWhitneyDisk_halfTurn (F.prop t) }⟩

/-- The turn on classes of Whitney disks. -/
def classMap (φ : WhitneyClass Tα Tβ x y) : WhitneyClass Tβ Tα y x :=
  Quot.lift (r := fun u v : {u // IsWhitneyDisk Tα Tβ x y u} =>
      ContinuousMap.HomotopicWith u.1 v.1 (IsWhitneyDisk Tα Tβ x y))
    (fun u => Quot.mk _ ⟨halfTurn u.1, isWhitneyDisk_halfTurn u.2⟩)
    (fun _ _ h => Quot.sound (homotopicWith_halfTurn h)) φ

/-- The value of the turn at the class of a disk. -/
theorem classMap_mk (u : {u // IsWhitneyDisk Tα Tβ x y u}) :
    classMap (Quot.mk _ u : WhitneyClass Tα Tβ x y) =
      Quot.mk _ ⟨halfTurn u.1, isWhitneyDisk_halfTurn u.2⟩ :=
  rfl

/-- A class turned twice is the class. -/
theorem classMap_classMap (φ : WhitneyClass Tα Tβ x y) : classMap (classMap φ) = φ := by
  induction φ using Quot.ind with
  | mk u => exact congrArg (Quot.mk _) (Subtype.ext (halfTurn_halfTurn u.1))

/-- The classes from `x` to `y` for one order of the pair are those from `y` to `x` for the
other. -/
def classEquiv : WhitneyClass Tα Tβ x y ≃ WhitneyClass Tβ Tα y x where
  toFun := classMap
  invFun := classMap
  left_inv := classMap_classMap
  right_inv := classMap_classMap

section Translate

variable {u v : C(closedBall (0 : ℂ) 1, X)}

/-- Translates correspond under the turn. -/
theorem isTranslate_halfTurn (h : IsTranslate u v) : IsTranslate (halfTurn u) (halfTurn v) := by
  obtain ⟨c, hc, hv⟩ := h
  refine ⟨-c, by rwa [abs_neg], fun z z' hz => hv (negDisk z) (negDisk z') ?_⟩
  show -(z' : ℂ) * (1 + Complex.I * c * -(z : ℂ)) = -(z : ℂ) - Complex.I * c
  push_cast at hz
  linear_combination -hz

/-- The translates of a turned map are the turned translates. -/
theorem image_setOf_isTranslate (u : C(closedBall (0 : ℂ) 1, X)) :
    halfTurn '' {v | IsTranslate u v} = {v | IsTranslate (halfTurn u) v} := by
  ext v
  refine ⟨?_, fun hv => ⟨halfTurn v, ?_, halfTurn_halfTurn v⟩⟩
  · rintro ⟨v, hv, rfl⟩
    exact isTranslate_halfTurn hv
  · simpa [halfTurn_halfTurn] using isTranslate_halfTurn hv

end Translate

/-- On the open disk the strip coordinate of the opposite point is one minus that of the point. -/
theorem stripCoordinate_neg {z : ℂ} (hz : ‖z‖ < 1) :
    stripCoordinate (-z) = 1 - stripCoordinate z := by
  set w : ℂ := Complex.I * (1 + Complex.I * z) / (1 - Complex.I * z) with hw
  have hlt : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hne : (1 : ℂ) - Complex.I * z ≠ 0 := fun h => by
    have : ‖Complex.I * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, Complex.norm_I, one_mul] at this
    linarith
  have him : 0 < w.im := by
    have : w.im = (1 - Complex.normSq z) / Complex.normSq (1 - Complex.I * z) := by
      simp only [hw, Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      ring
    rw [this]
    exact div_pos (by linarith) (Complex.normSq_pos.2 hne)
  have hw' : Complex.I * (1 + Complex.I * -z) / (1 - Complex.I * -z) = -w⁻¹ := by
    rw [hw, inv_div, neg_div', mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    rcases eq_or_ne (1 + Complex.I * z) 0 with h | h
    · simp [h]
    · rw [div_eq_div_iff h (mul_ne_zero Complex.I_ne_zero h)]
      linear_combination ((1 - Complex.I * z) * (1 + Complex.I * z)) * Complex.I_sq
  have hinv : w⁻¹.im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 him) (Complex.normSq_pos.2 fun h => by simp [h] at him)
  have harg : Complex.arg w⁻¹ = -Complex.arg w := by
    rw [Complex.arg_inv, if_neg]
    exact fun h => him.ne' (Complex.arg_eq_pi_iff.1 h).2
  unfold stripCoordinate
  rw [hw', Complex.arg_neg_eq_arg_add_pi_of_im_neg hinv, harg, ← hw]
  field_simp
  ring

section Holomorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H X]
  {J J' : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}

/-- A disk that is holomorphic for `J_s` turns into one that is holomorphic for `J_{1 - s}`. -/
theorem isHolomorphicDisk_halfTurn (hJ : ∀ s ∈ Icc (0 : ℝ) 1, J' s = J (1 - s))
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsHolomorphicDisk I J u) :
    IsHolomorphicDisk I J' (halfTurn u) := by
  have hfun : diskExtension (halfTurn u) = diskExtension u ∘ Neg.neg :=
    funext (diskExtension_halfTurn u)
  have hneg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Neg.neg : ℂ → ℂ) := contDiff_neg.contMDiff
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, -z ∈ ball (0 : ℂ) 1 := fun z hz => by simpa using hz
  refine ⟨?_, fun z hz => ?_⟩
  · rw [hfun]
    exact hu.1.comp hneg.contMDiffOn hmem
  · have hd : MDifferentiableAt 𝓘(ℝ, ℂ) I (diskExtension u) (-z) :=
      (hu.1.contMDiffAt (isOpen_ball.mem_nhds (hmem z hz))).mdifferentiableAt (by simp)
    have hneg' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Neg.neg : ℂ → ℂ) z
        (-ContinuousLinearMap.id ℝ ℂ) :=
      (hasFDerivAt_id z).neg.hasMFDerivAt
    have hder : mfderiv 𝓘(ℝ, ℂ) I (diskExtension u ∘ Neg.neg) z =
        (mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) (-z)).comp (-ContinuousLinearMap.id ℝ ℂ) :=
      (hd.hasMFDerivAt.comp z hneg').mfderiv
    have hh := hu.2 (-z) (hmem z hz)
    have hs : stripCoordinate z ∈ Icc (0 : ℝ) 1 ∧
        1 - stripCoordinate z = stripCoordinate (-z) := by
      have hzn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      refine ⟨?_, (stripCoordinate_neg hzn).symm⟩
      have h0 : ∀ w : ℂ, ‖w‖ < 1 → 0 ≤ stripCoordinate w := fun w hw => by
        refine div_nonneg (Complex.arg_nonneg_iff.2 ?_) Real.pi_pos.le
        simp only [Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.one_re, Complex.one_im]
        rw [← sub_div]
        refine div_nonneg ?_ (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
        have : w.re * w.re + w.im * w.im ≤ 1 := by
          have := Complex.normSq_eq_norm_sq w
          rw [Complex.normSq_apply] at this
          nlinarith [norm_nonneg w]
        nlinarith
      exact ⟨h0 z hzn, by
        linarith [h0 (-z) (by rwa [norm_neg]), stripCoordinate_neg hzn]⟩
    rw [hfun, hder, hJ _ hs.1, hs.2]
    set L := mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) (-z) with hL
    exact (map_neg L Complex.I).trans ((congrArg Neg.neg hh).trans
      ((map_neg (J (stripCoordinate (-z)) (diskExtension u (-z))) _).symm.trans
        (congrArg _ (map_neg L (1 : ℂ)).symm)))

end Holomorphic

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X}

/-- A trivialisation along a disk turns into one along the turned disk. -/
theorem isTrivialization_halfTurn {u : C(closedBall (0 : ℂ) 1, X)}
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (h : IsTrivialization u Ψ) :
    IsTrivialization (halfTurn u) fun z => Ψ (-z) := by
  intro z₀ hz₀
  obtain ⟨h1, h2⟩ := h (-z₀) (by simpa using hz₀)
  refine ⟨h1, ?_⟩
  have hfun : diskExtension (halfTurn u) = fun z => diskExtension u (-z) :=
    funext (diskExtension_halfTurn u)
  generalize diskExtension (halfTurn u) = f at hfun ⊢
  subst hfun
  exact h2.comp continuousWithinAt_neg fun z hz =>
    mem_closedBall_zero_iff.2 ((norm_neg z).trans_le (mem_closedBall_zero_iff.1 hz))

/-- The rotation of a family along an arc is its rotation along the arc half a turn further of
the turned disk. -/
theorem isBoundaryAngle_halfTurn {c : Fin d → Set S} {u : C(closedBall (0 : ℂ) 1, X)}
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ} {e : ℝ}
    (he : Complex.exp (e * Complex.I) = -1) (h : IsBoundaryAngle q c u Ψ t₀ t₁ ϑ) :
    IsBoundaryAngle q c (halfTurn u) (fun z => Ψ (-z)) (t₀ + e) (t₁ + e)
      fun t => ϑ (t - e) := by
  obtain ⟨hc, P, τ, D, hD⟩ := h
  have hmaps : MapsTo (fun t => t - e) (Icc (t₀ + e) (t₁ + e)) (Icc t₀ t₁) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨hc.comp (by fun_prop) hmaps, fun t => P (t - e), fun t => τ (t - e),
    fun t => D (t - e), fun t ht => ?_⟩
  have hexp : -Complex.exp (t * Complex.I) = Complex.exp ((t - e : ℝ) * Complex.I) := by
    have : Complex.exp (t * Complex.I) =
        Complex.exp ((t - e : ℝ) * Complex.I) * Complex.exp (e * Complex.I) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    rw [this, he, mul_neg_one, neg_neg]
  simp only [diskExtension_halfTurn, hexp]
  exact hD _ (hmaps ht)

/-- The counterclockwise angle from the second of two independent lines to the first is the
supplement of that from the first to the second. -/
theorem lineAngle_swap {τ τ' : ℂ} (h : (τ' / τ).im ≠ 0) :
    lineAngle τ' τ = Real.pi - lineAngle τ τ' := by
  have key : ∀ w : ℂ, 0 < w.im →
      Complex.arg (-w⁻¹) = Real.pi - Complex.arg w ∧ w⁻¹.im < 0 := fun w hw => by
    have hi : w⁻¹.im < 0 := by
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_lt_zero.2 hw)
        (Complex.normSq_pos.2 fun e => by simp [e] at hw)
    refine ⟨?_, hi⟩
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hi, Complex.arg_inv,
      if_neg fun e => hw.ne' (Complex.arg_eq_pi_iff.1 e).2]
    ring
  unfold lineAngle
  rw [show τ / τ' = (τ' / τ)⁻¹ from (inv_div _ _).symm]
  rcases h.lt_or_gt with hlt | hgt
  · obtain ⟨h1, h2⟩ := key (-(τ' / τ)) (by simpa using hlt)
    rw [inv_neg, Complex.neg_im] at h2
    rw [inv_neg, neg_neg] at h1
    rw [if_pos (neg_lt_zero.1 h2), if_neg (not_lt.2 hlt.le)]
    exact h1
  · obtain ⟨h1, h2⟩ := key (τ' / τ) hgt
    rw [if_neg (not_lt.2 h2.le), if_pos hgt]
    exact h1

variable [RiemannSurface S]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- At a common point of the tori of two crossing families, a corner angle gives the one for the
families in the other order. -/
theorem exists_isCornerAngle_swap
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {x : X} (hx : x ∈ torus.model q fun k => range (b k)) {Θ : ℝ}
    (h : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θ) :
    IsCornerAngle q (fun k => range (b k)) (fun k => range (a k)) x (d * Real.pi - Θ) := by
  obtain ⟨p, ta, tb, hpx, hp, rfl⟩ := h
  obtain ⟨p', hp', hp'x⟩ := hx
  obtain ⟨σ, hσ⟩ := (hfib p p').1 (hpx.trans hp'x.symm)
  refine ⟨p', fun k => tb (σ k), fun k => ta (σ k), hp'x, fun k => ?_, ?_⟩
  · obtain ⟨-, hta, hta0, htb, htb0⟩ := hp (σ k)
    have hpk : p' k = p (σ k) := congrFun hσ k
    obtain ⟨s, hs⟩ := hp' k
    refine ⟨hp' k, ?_, htb0, ?_, hta0⟩
    · rw [← hs]
      rw [← hpk, ← hs] at htb
      exact (isTangentVector_range_iff (hb.contMDiff k) (hb.injective k)
        (hb.velocity_ne_zero k)).2 ((isTangentVector_iUnion_iff hb).1 htb)
    · rw [hpk]
      exact MaslovUnique.isTangentVector_of_subset
        (subset_iUnion (fun j => range (a j)) (σ k)) hta
  · have hsum : ∀ k, lineAngle (tb k) (ta k) = Real.pi - lineAngle (ta k) (tb k) := fun k => by
      obtain ⟨-, hta, hta0, htb, htb0⟩ := hp k
      exact lineAngle_swap ((ClassMaslov.tangentLines ha hb hab).2.2 k (p k) _ _ hta htb hta0 htb0)
    rw [Equiv.sum_comp σ fun k => lineAngle (tb k) (ta k)]
    simp [hsum, Finset.sum_sub_distrib]

/-- The turned disk has the same Maslov index for the families in the other order. -/
theorem hasMaslovIndex_halfTurn
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {x y : X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk (torus.model q fun k => range (a k)) (torus.model q fun k => range (b k))
      x y u)
    {μ : ℤ} (h : HasMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) x y u μ) :
    HasMaslovIndex q (fun k => range (b k)) (fun k => range (a k)) y x (halfTurn u) μ := by
  obtain ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, hα, hβ, hx, hy, hμ⟩ := h
  have hxb : x ∈ torus.model q fun k => range (b k) :=
    hu.1 ⟨-Complex.I, by simp⟩ rfl ▸ hu.2.2.2 ⟨-Complex.I, by simp⟩ (by simp) (by simp)
  have hyb : y ∈ torus.model q fun k => range (b k) :=
    hu.2.1 ⟨Complex.I, by simp⟩ rfl ▸ hu.2.2.2 ⟨Complex.I, by simp⟩ (by simp) (by simp)
  have hneg : Complex.exp ((-Real.pi : ℝ) * Complex.I) = -1 := by
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hβ' := isBoundaryAngle_halfTurn hneg hβ
  have hα' := isBoundaryAngle_halfTurn Complex.exp_pi_mul_I hα
  rw [show Real.pi / 2 + -Real.pi = -(Real.pi / 2) by ring,
    show 3 * Real.pi / 2 + -Real.pi = Real.pi / 2 by ring] at hβ'
  rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring,
    show Real.pi / 2 + Real.pi = 3 * Real.pi / 2 by ring] at hα'
  refine ⟨_, _, _, _, _, isTrivialization_halfTurn hΨ, hβ', hα',
    exists_isCornerAngle_swap hfib ha hb hab hyb hy,
    exists_isCornerAngle_swap hfib ha hb hab hxb hx, ?_⟩
  rw [hμ, show Real.pi / 2 - -Real.pi = 3 * Real.pi / 2 by ring,
    show -(Real.pi / 2) - -Real.pi = Real.pi / 2 by ring,
    show 3 * Real.pi / 2 - Real.pi = Real.pi / 2 by ring,
    show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring]
  ring

omit [RiemannSurface S] in
/-- Crossing is a symmetric condition on two families. -/
theorem crosses_symm {a b : Fin d → Circle → S} (h : Crosses a b) : Crosses b a :=
  fun i j s t e hne => h j i t s e.symm (by
    have : ((starRingEnd ℂ) (velocity (a j) t) * velocity (b i) s).im =
        -((starRingEnd ℂ) (velocity (b i) s) * velocity (a j) t).im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [this, hne, neg_zero])

/-- A class and the turned class have the same Maslov indices. -/
theorem hasClassMaslovIndex_classEquiv_iff
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {x y : X}
    (φ : WhitneyClass (torus.model q fun k => range (a k)) (torus.model q fun k => range (b k))
      x y) (μ : ℤ) :
    HasClassMaslovIndex q (fun k => range (b k)) (fun k => range (a k)) (classEquiv φ) μ ↔
      HasClassMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) φ μ := by
  constructor
  · rintro ⟨v, hv, he, hμ⟩
    refine ⟨halfTurn v, isWhitneyDisk_halfTurn hv, ?_,
      hasMaslovIndex_halfTurn hfib hb ha (crosses_symm hab) hv hμ⟩
    rw [← classMap_mk ⟨v, hv⟩, he]
    exact classMap_classMap φ
  · rintro ⟨u, hu, rfl, hμ⟩
    exact ⟨halfTurn u, isWhitneyDisk_halfTurn hu, rfl,
      hasMaslovIndex_halfTurn hfib ha hb hab hu hμ⟩

omit [RiemannSurface S] [ChartedSpace (Fin d → ℂ) X] in
/-- The turned disk has the same intersection number with every divisor. -/
theorem hasMultiplicity_halfTurn {p : S} {u : C(closedBall (0 : ℂ) 1, X)} {n : ℤ}
    (h : HasMultiplicity q p u n) : HasMultiplicity q p (halfTurn u) n := by
  obtain ⟨Z, ε, hZ, hcr, rfl⟩ := h
  refine ⟨Z.map (Equiv.neg ℂ).toEmbedding, fun z => ε (-z), fun z hz => ?_, ?_, ?_⟩
  · rw [Finset.mem_map_equiv, Equiv.neg_symm, Equiv.neg_apply, diskExtension_halfTurn]
    exact hZ (-z) (by simpa using hz)
  · intro z₀ hz₀
    rw [Finset.mem_map_equiv, Equiv.neg_symm, Equiv.neg_apply] at hz₀
    obtain ⟨hlt, huniq, r, L, hr0, hrc, hev, hd, hε, hdet⟩ := hcr _ hz₀
    refine ⟨by rwa [norm_neg] at hlt, ?_, fun z => r (-z),
      L.comp (-ContinuousLinearMap.id ℝ ℂ), hr0, hrc.comp continuousAt_neg, ?_, ?_, hε, ?_⟩
    · simpa only [diskExtension_halfTurn] using huniq
    · simp only [diskExtension_halfTurn]
      exact continuousAt_neg.eventually hev
    · exact hd.comp z₀ ((hasFDerivAt_id z₀).neg)
    · have hdet2 : (L.comp (-ContinuousLinearMap.id ℝ ℂ)).det = L.det := by
        have e : L.comp (-ContinuousLinearMap.id ℝ ℂ) = (-1 : ℝ) • L := by ext; simp
        rw [e]
        simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
          LinearMap.det_smul, Complex.finrank_real_complex]
        norm_num
      rwa [hdet2]
  · rw [Finset.sum_map]
    simp

omit [RiemannSurface S] [ChartedSpace (Fin d → ℂ) X] in
/-- A class and the turned class have the same multiplicities. -/
theorem hasClassMultiplicity_classEquiv_iff {a b : Fin d → Set S} {x y : X} {p : S}
    (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) (n : ℤ) :
    HasClassMultiplicity q b a p (classEquiv φ) n ↔ HasClassMultiplicity q a b p φ n := by
  constructor
  · rintro ⟨v, hv, he, hn⟩
    refine ⟨halfTurn v, isWhitneyDisk_halfTurn hv, ?_, hasMultiplicity_halfTurn hn⟩
    rw [← classMap_mk ⟨v, hv⟩, he]
    exact classMap_classMap φ
  · rintro ⟨u, hu, rfl, hn⟩
    exact ⟨halfTurn u, isWhitneyDisk_halfTurn hu, rfl, hasMultiplicity_halfTurn hn⟩

end Surface

end FloerAnalysis.Duality
