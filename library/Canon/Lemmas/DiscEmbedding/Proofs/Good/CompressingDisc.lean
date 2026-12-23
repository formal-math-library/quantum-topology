import Canon.Lemmas.DiscEmbedding.Good.CompressedKernel
import Canon.Lemmas.DiscEmbedding.Good.CompressedTorus
import Canon.Lemmas.DiscEmbedding.Good.DualSystem
import Canon.Lemmas.DiscEmbedding.Good.ImmersedGeneric
import Canon.Lemmas.DiscEmbedding.Grope.DualToriCircles
import Canon.Lemmas.DiscEmbedding.Proofs.Bounding.EmbeddedDisc
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Port.Manifold.Recharting

/-!
# The disc along which a dual torus is compressed

In the setting of the disjoint dual discs the first curve of every torus is null-homotopic, and
deep levels miss the homotopies, so a whole slab over a deep level may be removed. Off the slab
the curve at a height just above it bounds an embedded disc whose collar is that of the torus up
to one turn; the annulus of the torus between the top of the slab and that height prolongs it to
an immersed disc leaving the slab, which general position makes plumbed.

## Main results

* `DiscEmbedding.IsNullIn.exists_isCompact`: a null homotopy lives in a compact set.
* `DiscEmbedding.exists_planeChart_interior`: embedded discs with prescribed collars in the
  interior of a four-manifold with any model.
* `DiscEmbedding.exists_compressingDisc`: the disc.
-/

open Set Metric Function Complex Module Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

section Levels

variable {Y Y' : Set M} {R : ℂ × ℂ → M} {c d w w' : ℂ}

omit [ChartedSpace HM M] in
/-- A curve null-homotopic in a set is null-homotopic in any larger set. -/
theorem IsNullIn.mono_set (h : IsNullIn Y R c d w) (hY : Y ⊆ Y') : IsNullIn Y' R c d w := by
  obtain ⟨γ, hγ, hn⟩ := h
  exact ⟨(ContinuousMap.inclusion hY).comp γ, hγ, hn.comp_right _⟩

omit [ChartedSpace HM M] in
/-- A null homotopy lives in a compact set. -/
theorem IsNullIn.exists_isCompact (h : IsNullIn Y R c d w) :
    ∃ K ⊆ Y, IsCompact K ∧ IsNullIn K R c d w := by
  obtain ⟨γ, hγ, y, ⟨H⟩⟩ := h
  set K : Set M := Subtype.val '' range H
  have hmem : ∀ x, (H x : M) ∈ K := fun x => mem_image_of_mem _ (mem_range_self x)
  have hm0 : ∀ z, (γ z : M) ∈ K := fun z => by
    have := hmem (0, z)
    rwa [H.apply_zero] at this
  have hm1 : (y : M) ∈ K := by
    have := hmem (1, 1)
    rwa [H.apply_one] at this
  let γK : C(Circle, K) :=
    ⟨fun z => ⟨γ z, hm0 z⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk hm0⟩
  refine ⟨K, image_subset_iff.2 fun z _ => z.2,
    (isCompact_range H.continuous).image continuous_subtype_val, γK, hγ, ⟨y, hm1⟩, ⟨{
      toFun := fun x => ⟨H x, hmem x⟩
      continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk hmem
      map_zero_left := fun z => Subtype.ext (show (H (0, z) : M) = γ z by rw [H.apply_zero])
      map_one_left := fun z => Subtype.ext (show (H (1, z) : M) = y by
        rw [H.apply_one, ContinuousMap.const_apply]) }⟩⟩

/-- A curve of a family of tori slides along a segment of levels. -/
theorem IsNullIn.of_levels (hR : IsTube J gaussLattice R) (hd : d ∈ gaussLattice)
    (h : IsNullIn Y R c d w)
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, R (c + s * d, w + t * (w' - w)) ∈ Y) :
    IsNullIn Y R c d w' := by
  refine h.of_homotopy (fun p : ℝ × ℝ => R (c + p.2 * d, w + p.1 * (w' - w)))
    (hR.contMDiff.continuous.comp (by fun_prop)).continuousOn hY (fun t _ s => ?_)
    (fun s => by simp) (fun s => by simp)
  rw [← hR.apply_add hd (c + s * d) (w + t * (w' - w))]
  congr 2
  push_cast
  ring

variable {W : Set M} {ι : Type*}

/-- Levels up to `0` off the rectangle of a slab lie in `W` off the slab. -/
theorem DualSystem.mem_diff_slab (S : DualSystem J W ι) (i k : ι) {N ε η : ℝ} (hN : N + ε ≤ 0)
    (hk : S.torus k = S.torus i ∨ ∀ p q : ℂ × ℂ, p.2.re ≤ 0 → S.torus i p ≠ S.torus k q)
    {z x : ℂ} (hz : z ∉ gaussLattice) (hx : x.re ≤ 0)
    (hoff : ¬(|x.re - N| ≤ ε ∧ x.im ∈ Icc (-ε) η)) :
    S.torus k (z, x) ∈ W \ slab (S.torus i) N ε η := by
  refine ⟨(S.mem_iff k z x hx).2 hz, ?_⟩
  rintro ⟨p, hp, he⟩
  rcases hk with hk | hk
  · rw [hk] at he
    have h2 : p.2 = x := (((S.isTube i).eq_iff _ _).1 he).1
    exact hoff (h2 ▸ hp)
  · exact hk p (z, x) (by linarith [(abs_le.1 hp.1).2]) he

/-- A curve null-homotopic off the slab at the level `0` is so at every level up to `0` which
reaches height `1` off the rectangle of the slab. -/
theorem DualSystem.isNullIn_diff_slab (S : DualSystem J W ι) (i k : ι) {N ε η : ℝ}
    (hk : S.torus k = S.torus i ∨ ∀ p q : ℂ × ℂ, p.2.re ≤ 0 → S.torus i p ≠ S.torus k q)
    (hN : N + ε < 0) (hη : η < 1) {c d w : ℂ} (hd : d ∈ gaussLattice)
    (hline : ∀ s : ℝ, c + s * d ∉ gaussLattice)
    (h0 : IsNullIn (W \ slab (S.torus i) N ε η) (S.torus k) c d 0) (hw : w.re ≤ 0)
    (hoff : w.re < N - ε ∨ η < w.im) :
    IsNullIn (W \ slab (S.torus i) N ε η) (S.torus k) c d w := by
  have hmem : ∀ x : ℂ, x.re ≤ 0 → ¬(|x.re - N| ≤ ε ∧ x.im ∈ Icc (-ε) η) → ∀ s : ℝ,
      S.torus k (c + s * d, x) ∈ W \ slab (S.torus i) N ε η := fun x hx hx' s =>
    S.mem_diff_slab i k hN.le hk (hline s) hx hx'
  have h1 : IsNullIn (W \ slab (S.torus i) N ε η) (S.torus k) c d I := by
    refine h0.of_levels (S.isTube k) hd fun t _ s => hmem _ (by simp) (fun h => ?_) s
    simp only [zero_add, sub_zero, re_ofReal_mul, I_re, mul_zero, zero_sub, abs_neg] at h
    linarith [(neg_le_abs N).trans h.1]
  have h2 : IsNullIn (W \ slab (S.torus i) N ε η) (S.torus k) c d ⟨w.re, 1⟩ := by
    refine h1.of_levels (S.isTube k) hd fun t ht s => hmem _ ?_ (fun h => ?_) s
    · simp only [Complex.add_re, I_re, re_ofReal_mul, Complex.sub_re]
      nlinarith [ht.1]
    · have := h.2.2
      simp at this
      linarith
  refine h2.of_levels (S.isTube k) hd fun t ht s => hmem _ ?_ (fun h => ?_) s
  · simpa using hw
  · rcases hoff with h' | h'
    · have := h.1
      simp only [Complex.add_re, re_ofReal_mul, Complex.sub_re, sub_self, mul_zero,
        add_zero] at this
      linarith [(abs_le.1 this).1]
    · have := h.2.2
      simp only [Complex.add_im, im_ofReal_mul, Complex.sub_im] at this
      rcases ht.2.lt_or_eq with h1 | rfl
      · nlinarith [mul_nonneg ht.1 (sub_nonneg.2 h'.le), mul_pos (sub_pos.2 h1) (sub_pos.2 hη)]
      · linarith

end Levels

section Interior

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [T2Space M] [SecondCountableTopology M]

/-- **Embedded discs in the interior.** In a four-manifold with any model a germ of a tube about
an embedded circle which is null-homotopic in an open set of interior points extends, up to one
turn of the second plane, to an open embedding of `ℂ × ℂ` into that set. -/
theorem exists_planeChart_interior (hdim : finrank ℝ EM = 4) {T : ℂ × ℂ → M}
    (hT : ∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ T (unitLoop θ))
    (hTJ : ∀ q, T q ∈ J.interior M) (hTi : Injective fun θ => T (unitLoop θ))
    {U : Set M} (hU : IsOpen U) (hUJ : U ⊆ J.interior M) {γ : C(Circle, ↥U)}
    (hγ : ∀ θ, (γ θ : M) = T (unitLoop θ)) (hnull : γ.Nullhomotopic) :
    ∃ E : ℂ × ℂ → M, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) J ∞ E ∧ Injective E ∧ range E ⊆ U ∧
      ∃ k : ℤ, ∀ θ, ∀ᶠ q in 𝓝 (unitLoop θ), T q = E (turnPlane k q) := by
  obtain ⟨L⟩ : Nonempty (EM ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [hdim, finrank_euclideanSpace_fin])⟩
  let U₀ : TopologicalSpace.Opens M := ⟨J.interior M, J.isOpen_interior (n := ∞) (by simp)⟩
  let X : Type _ := ULift.{0} U₀
  have hint : ∀ x : U₀, J.IsInteriorPoint x := fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 x.2
  let e : X ≃ₜ U₀ := Homeomorph.ulift
  let : ChartedSpace (EuclideanSpace ℝ (Fin 4)) X := Port.rechartedSpace (I := J) e hint L
  have : IsManifold (𝓡 4) ∞ X := Port.isManifold_rechartedSpace (I := J) e hint L
  obtain ⟨he, he'⟩ := Port.contMDiff_rechartedSpace (I := J) e hint L
  let u : X ≃ₘ^∞⟮𝓡 4, J⟯ U₀ :=
    { toEquiv := e.toEquiv, contMDiff_toFun := he, contMDiff_invFun := he' }
  let incl : X → M := fun x => (e x).1
  have hincl : IsLocalDiffeomorph (𝓡 4) J ∞ incl := fun x =>
    IsLocalDiffeomorphAt.comp _ _ (u.isLocalDiffeomorph x)
      (Manifold.isLocalDiffeomorph_subtype_val U₀ _)
  have hinj : Injective incl := Subtype.val_injective.comp e.injective
  have : T2Space X := e.symm.t2Space
  have : SecondCountableTopology X := e.secondCountableTopology
  have : LocallyCompactSpace X :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) X
  let T' : ℂ × ℂ → X := fun q => e.symm ⟨T q, hTJ q⟩
  have hTT : ∀ q, incl (T' q) = T q := fun q => by
    show (e (e.symm _)).1 = T q
    rw [e.apply_symm_apply]
  have hT' : ∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ T' (unitLoop θ) := fun θ => by
    have hl := hincl (T' (unitLoop θ))
    have hc : ContinuousAt T' (unitLoop θ) := e.symm.continuous.continuousAt.comp
      (Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.2
        (hT θ).contMDiffAt.continuousAt)
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ (hT θ) (g := hl.localInverse) ?_) ?_
    · rw [← hTT]
      exact hl.localInverse_isLocalDiffeomorphAt
    · filter_upwards [hc.eventually hl.localInverse_eventuallyEq_left] with q hq
      show T' q = hl.localInverse (T q)
      rw [← hTT q]
      exact hq.symm
  obtain ⟨y, ⟨H⟩⟩ := hnull
  let U' : Set X := incl ⁻¹' U
  let c : C(Circle, X) :=
    ⟨fun θ => e.symm ⟨γ θ, hUJ (γ θ).2⟩, e.symm.continuous.comp
      ((continuous_subtype_val.comp γ.continuous).subtype_mk _)⟩
  let x₀ : X := e.symm ⟨y, hUJ y.2⟩
  let H' : c.Homotopy (ContinuousMap.const Circle x₀) :=
    { toFun := fun x => e.symm ⟨H x, hUJ (H x).2⟩
      continuous_toFun := e.symm.continuous.comp
        ((continuous_subtype_val.comp H.continuous).subtype_mk _)
      map_zero_left := fun θ => by simp [c]
      map_one_left := fun θ => by simp [x₀] }
  have hH : ∀ x, H' x ∈ U' := fun x => by
    show (e (e.symm _)).1 ∈ U
    rw [e.apply_symm_apply]
    exact (H x).2
  obtain ⟨E, hE, hEi, hEU, hgerm⟩ := exists_planeChart_of_nullHomotopic hT'
    (fun θ θ' h => hTi (by simpa only [hTT] using congrArg incl h))
    (hU.preimage hincl.contMDiff.continuous)
    (c := c) (fun θ => by
      show e.symm _ = e.symm _
      exact congrArg e.symm (Subtype.ext (hγ θ))) H' hH
  refine ⟨incl ∘ E, fun q => IsLocalDiffeomorphAt.comp _ _ (hE q) (hincl _), hinj.comp hEi,
    by rintro _ ⟨q, rfl⟩; exact hEU (mem_range_self q), ?_⟩
  rcases hgerm with h | ⟨k, -, h⟩
  · refine ⟨0, fun θ => ?_⟩
    filter_upwards [h θ] with q hq
    rw [← hTT q, hq]
    simp [turnPlane]
  · refine ⟨k, fun θ => ?_⟩
    filter_upwards [h θ] with q hq
    rw [← hTT q, hq]
    rfl

end Interior

section Collar

/-- The coordinates of the point `ζ`, `v` of the collar at the height `η` over the level `N`. -/
def collarLift (N η : ℝ) (j : ℤ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (⟨q.1.re, 1 / 2 + (exp (-(turnAngle j q.1.re : ℝ) * I) * q.2).re⟩,
    ⟨N + (exp (-(turnAngle j q.1.re : ℝ) * I) * q.2).im, η + q.1.im⟩)

/-- The logarithmic coordinate of the punctured plane. -/
def ringCoord (x : ℂ) : ℂ := log x / (2 * Real.pi * I)

/-- The collar read in the punctured plane. -/
def collarTorus (R : ℂ × ℂ → M) (N η : ℝ) (j : ℤ) (p : ℂ × ℂ) : M :=
  R (collarLift N η j (ringCoord p.1, p.2))

/-- The logarithmic coordinate inverts the exponential parametrisation. -/
theorem exp_ringCoord {x : ℂ} (hx : x ≠ 0) : exp (2 * Real.pi * I * ringCoord x) = x := by
  rw [ringCoord, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log hx]

/-- The height of the logarithmic coordinate. -/
theorem im_ringCoord (x : ℂ) : (ringCoord x).im = -(Real.log ‖x‖ / (2 * Real.pi)) := by
  simp [ringCoord, Complex.div_im, Complex.log_re, Complex.normSq]
  field_simp

/-- The height is positive on the punctured open disc. -/
theorem ringCoord_im_pos {x : ℂ} (h0 : x ≠ 0) (h : ‖x‖ < 1) : 0 < (ringCoord x).im := by
  rw [im_ringCoord, neg_pos]
  exact div_neg_of_neg_of_pos (Real.log_neg (norm_pos_iff.2 h0) h) Real.two_pi_pos

variable {R : ℂ × ℂ → M} (hR : IsTube J gaussLattice R) {N η : ℝ} {j : ℤ}

include hR in
/-- The collar coordinates have period one along the circle. -/
theorem apply_collarLift_add_int (n : ℤ) (ζ v : ℂ) :
    R (collarLift N η j (ζ + n, v)) = R (collarLift N η j (ζ, v)) := by
  have he : exp (-(turnAngle j (ζ + n).re : ℝ) * I) = exp (-(turnAngle j ζ.re : ℝ) * I) := by
    rw [show -((turnAngle j (ζ + n).re : ℝ) : ℂ) * I = -(turnAngle j ζ.re : ℝ) * I +
        ((-(j * n) : ℤ) : ℂ) * (2 * Real.pi * I) by simp [turnAngle]; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  simp only [collarLift, he]
  refine Eq.trans ?_ (hR.apply_add (l := (n : ℂ))
    (mem_gaussLattice.2 ⟨⟨n, by simp⟩, 0, by simp⟩) _ _)
  congr 1
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp

include hR in
/-- In the coordinates of the collar the collar is the torus. -/
theorem collarTorus_exp (ζ v : ℂ) :
    collarTorus R N η j (exp (2 * Real.pi * I * ζ), v) = R (collarLift N η j (ζ, v)) := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
    (exp_ringCoord (exp_ne_zero (2 * Real.pi * I * ζ)))
  have hz : ringCoord (exp (2 * Real.pi * I * ζ)) = ζ + n := by
    apply mul_left_cancel₀ two_pi_I_ne_zero
    rw [hn]
    ring
  rw [collarTorus, hz, apply_collarLift_add_int hR]

omit [TopologicalSpace M] [ChartedSpace HM M] in
/-- The turned collar is the straight one with the fibres turned. -/
theorem collarTorus_eq_straight (x v : ℂ) :
    collarTorus R N η j (x, v) = collarTorus R N η 0
      (x, ((circleDirection x ^ (-j) : Circle) : ℂ) * ((-1) ^ j * v)) := by
  have hd : ((circleDirection x ^ (-j) : Circle) : ℂ) * (-1) ^ j =
      exp (-(turnAngle j (ringCoord x).re : ℝ) * I) := by
    have hre : (ringCoord x).re = x.arg / (2 * Real.pi) := by
      simp [ringCoord, Complex.div_re, Complex.log_im, Complex.normSq]
      field_simp
    rw [Circle.coe_zpow, circleDirection, Circle.coe_exp, ← exp_pi_mul_I, ← exp_int_mul,
      ← exp_int_mul, ← exp_add, turnAngle, hre]
    congr 1
    push_cast
    field_simp
    ring
  simp only [collarTorus, collarLift]
  rw [← hd, mul_assoc]
  simp [turnAngle]

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M]

/-- The coordinates of a collar are a diffeomorphism of `ℂ × ℂ`. -/
def collarLiftDiffeomorph (N η : ℝ) (j : ℤ) :
    (ℂ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ (ℂ × ℂ) where
  toFun := collarLift N η j
  invFun q := (⟨q.1.re, q.2.im - η⟩,
    exp ((turnAngle j q.1.re : ℝ) * I) * ⟨q.1.im - 1 / 2, q.2.re - N⟩)
  left_inv q := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp only [collarLift]
    · ring
    · simp only [add_sub_cancel_left, Complex.eta, ← mul_assoc, ← exp_add, neg_mul, add_neg_cancel,
        exp_zero, one_mul]
  right_inv q := by
    simp only [collarLift, ← mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, one_mul]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
  contMDiff_toFun := by
    refine ContDiff.contMDiff (show ContDiff ℝ ∞ (collarLift N η j) from ?_)
    unfold collarLift turnAngle
    simp only [Complex.mk_eq_add_mul_I]
    have : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
    have : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
    have : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
    fun_prop
  contMDiff_invFun := by
    refine ContDiff.contMDiff (show ContDiff ℝ ∞ fun q : ℂ × ℂ => ((⟨q.1.re, q.2.im - η⟩ : ℂ),
      exp ((turnAngle j q.1.re : ℝ) * I) * (⟨q.1.im - 1 / 2, q.2.re - N⟩ : ℂ)) from ?_)
    unfold turnAngle
    simp only [Complex.mk_eq_add_mul_I]
    have : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
    have : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
    have : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
    fun_prop

include hR in
/-- The collar is a local diffeomorphism off the axis. -/
theorem isLocalDiffeomorphAt_collarTorus {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ (collarTorus R N η j) p := by
  set Φ : ℂ × ℂ → ℂ × ℂ := fun q => (exp (2 * Real.pi * I * q.1), q.2) with hΦ
  have hΦc : ContDiff ℝ ∞ Φ :=
    ((contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  set z : ℂ × ℂ := (ringCoord p.1, p.2)
  have hz : Φ z = p := Prod.ext (exp_ringCoord hp) rfl
  have hd1 : HasFDerivAt (fun ζ : ℂ => exp (2 * Real.pi * I * ζ))
      ((exp (2 * Real.pi * I * z.1) * (2 * Real.pi * I)) • (1 : ℂ →L[ℝ] ℂ)) z.1 := by
    have := (((hasDerivAt_id z.1).const_mul (2 * Real.pi * I : ℂ)).cexp).complexToReal_fderiv
    simpa using this
  have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Φ z := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun q => hΦc.contMDiff q) ?_
    rw [mfderiv_eq_fderiv, HasFDerivAt.fderiv (f := Φ) (f' := (((exp (2 * Real.pi * I * z.1) *
      (2 * Real.pi * I)) • (1 : ℂ →L[ℝ] ℂ)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
        (ContinuousLinearMap.snd ℝ ℂ ℂ)) ((hd1.comp z hasFDerivAt_fst).prodMk hasFDerivAt_snd)]
    have hne : exp (2 * Real.pi * I * z.1) * (2 * Real.pi * I) ≠ 0 :=
      mul_ne_zero (exp_ne_zero _) two_pi_I_ne_zero
    have key : Bijective fun a : ℂ × ℂ =>
        (exp (2 * Real.pi * I * z.1) * (2 * Real.pi * I) * a.1, a.2) :=
      (mulLeft_bijective₀ _ hne).prodMap bijective_id
    refine (congrArg Bijective (funext fun a => Prod.ext ?_ ?_)).mpr key <;> rfl
  have hev : ∀ᶠ q in 𝓝 p, collarTorus R N η j q =
      R (collarLift N η j (hl.localInverse q)) := by
    rw [← hz]
    filter_upwards [hl.localInverse_eventuallyEq_right] with q hq
    conv_lhs => rw [show q = Φ (hl.localInverse q) from hq.symm]
    exact collarTorus_exp hR _ _
  refine IsLocalDiffeomorphAt.congr_of_eventuallyEq ?_ hev
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ hl.localInverse p :=
    hz ▸ hl.localInverse_isLocalDiffeomorphAt
  exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ h1
    ((collarLiftDiffeomorph N η j).isLocalDiffeomorph _))
    (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall hR.contMDiff)
      (hR.bijective_mfderiv _))

end Collar

section Glue

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M]

/-- A disc prolonged by the annulus of the torus below it. -/
def extendedDisc (R E : ℂ × ℂ → M) (N η₀ τ : ℝ) (j : ℤ) (q : ℂ × ℂ) : M :=
  if ‖q.1‖ < Real.exp (-(2 * Real.pi * τ)) then
    E ((Real.exp (2 * Real.pi * τ) : ℂ) * q.1, (-1) ^ j * q.2)
  else collarTorus R N η₀ j q

variable {R E : ℂ × ℂ → M} {N η₀ τ : ℝ} {j : ℤ}

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] in
/-- At the seam the disc is the annulus. -/
theorem collarTorus_scale (hR : IsTube J gaussLattice R) {x : ℂ} (hx : x ≠ 0) (v : ℂ) :
    collarTorus R N (η₀ + τ) j ((Real.exp (2 * Real.pi * τ) : ℂ) * x, v) =
      collarTorus R N η₀ j (x, v) := by
  have h : (Real.exp (2 * Real.pi * τ) : ℂ) * x =
      exp (2 * Real.pi * I * (ringCoord x - τ * I)) := by
    rw [mul_sub, exp_sub, exp_ringCoord hx, ofReal_exp, div_eq_mul_inv, ← exp_neg]
    rw [mul_comm]
    congr 2
    push_cast
    ring_nf
    simp
  rw [h, collarTorus_exp hR, collarTorus]
  congr 1
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [collarLift]

omit [TopologicalSpace M] in
/-- An embedded disc with a turned collar of the torus gives a turned collar in its own
coordinates. -/
theorem exists_collar_of_germ {η : ℝ}
    (hgerm : ∀ θ, ∀ᶠ q in 𝓝 (unitLoop θ), collarTorus R N η 0 q = E (turnPlane j q)) :
    ∃ δ > 0, ∀ x v : ℂ, |‖x‖ - 1| < δ → ‖v‖ < δ →
      collarTorus R N η j (x, v) = E (x, (-1) ^ j * v) := by
  set P : Set (ℂ × ℂ) := {q | collarTorus R N η j q = E (q.1, (-1) ^ j * q.2)}
  have hK : IsCompact (range unitLoop) := isCompact_range continuous_unitLoop
  have hsub : range unitLoop ⊆ interior P := by
    rintro _ ⟨θ, rfl⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    set g : ℂ × ℂ → ℂ × ℂ := fun q =>
      (q.1, (circleDirection q.1 : ℂ) ^ (-j) * ((-1) ^ j * q.2))
    have hθ : (θ : ℂ) ≠ 0 := Circle.coe_ne_zero θ
    have hg : ContinuousAt g (unitLoop θ) := by
      refine continuousAt_fst.prodMk (ContinuousAt.mul ?_ (continuousAt_snd.const_mul _))
      refine ContinuousAt.zpow₀ ?_ _ (Or.inl (Circle.coe_ne_zero _))
      exact continuous_subtype_val.continuousAt.comp
        ((show ContinuousAt circleDirection (unitLoop θ).1 from
          (contMDiffAt_circleDirection hθ).continuousAt).comp continuousAt_fst)
    have hg0 : g (unitLoop θ) = unitLoop θ := by simp [g, unitLoop]
    filter_upwards [(hg0 ▸ hg.tendsto).eventually (hgerm θ)] with q hq
    show collarTorus R N η j (q.1, q.2) = _
    rw [collarTorus_eq_straight, Circle.coe_zpow]
    refine hq.trans (congrArg E (Prod.ext rfl ?_))
    simp only [g, turnPlane, Circle.coe_zpow, ← mul_assoc, zpow_neg]
    rw [mul_inv_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero _)), one_mul]
  obtain ⟨δ, hδ, hδP⟩ := hK.exists_thickening_subset_open isOpen_interior hsub
  refine ⟨min δ 1, lt_min hδ one_pos, fun x v hx hv => ?_⟩
  rw [lt_min_iff] at hx hv
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  show (x, v) ∈ P
  refine interior_subset (hδP (mem_thickening_iff.2 ⟨unitLoop (circleDirection x),
    mem_range_self _, ?_⟩)) 
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨?_, by simpa [unitLoop] using hv.1⟩
  rw [unitLoop, coe_circleDirection hx0, Complex.dist_eq]
  have : x - (‖x‖⁻¹ : ℝ) • x = (1 - ‖x‖⁻¹ : ℝ) • x := by rw [sub_smul, one_smul]
  rw [this, norm_smul, Real.norm_eq_abs]
  calc |1 - ‖x‖⁻¹| * ‖x‖ = |(1 - ‖x‖⁻¹) * ‖x‖| := by rw [abs_mul, abs_norm]
    _ = |‖x‖ - 1| := by rw [sub_mul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0), one_mul]
    _ < δ := hx.1

/-- The prolonged disc is a local diffeomorphism near its core. -/
theorem exists_isLocalDiffeomorphAt_extendedDisc (hR : IsTube J gaussLattice R)
    (hE : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) J ∞ E)
    (hgerm : ∀ θ, ∀ᶠ q in 𝓝 (unitLoop θ), collarTorus R N (η₀ + τ) 0 q = E (turnPlane j q)) :
    ∃ r > 0, ∀ q : ℂ × ℂ, ‖q.2‖ < r →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ (extendedDisc R E N η₀ τ j) q := by
  obtain ⟨δ, hδ, hcol⟩ := exists_collar_of_germ hgerm
  set lam : ℝ := Real.exp (2 * Real.pi * τ)
  have hl : Real.exp (-(2 * Real.pi * τ)) = lam⁻¹ := Real.exp_neg _
  have hlam : 0 < lam := Real.exp_pos _
  refine ⟨δ, hδ, fun q hq => ?_⟩
  have hcont : Continuous fun p : ℂ × ℂ => ‖p.1‖ := continuous_fst.norm
  rcases lt_trichotomy ‖q.1‖ lam⁻¹ with h | h | h
  · have hlinv : (lam : ℂ) ≠ 0 := ofReal_ne_zero.2 hlam.ne'
    have hσ : ((-1 : ℂ) ^ j) ≠ 0 := zpow_ne_zero _ (by simp)
    let A : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
      ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hlinv)).restrictScalars ℝ).prodCongr
        ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hσ)).restrictScalars ℝ)
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ (A.toDiffeomorph.isLocalDiffeomorph q) (hE _)) ?_
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds h] with p hp
    rw [extendedDisc, hl, if_pos hp, comp_apply]
    simp [A, lam, mul_comm]
  · have h0 : q.1 ≠ 0 := norm_pos_iff.1 (h ▸ inv_pos.2 hlam)
    refine (isLocalDiffeomorphAt_collarTorus
      (N := N) (η := η₀) (j := j) hR h0).congr_of_eventuallyEq ?_
    have hU : IsOpen {p : ℂ × ℂ | |lam * ‖p.1‖ - 1| < δ ∧ ‖p.2‖ < δ ∧ p.1 ≠ 0} :=
      (isOpen_lt ((continuous_const.mul hcont).sub continuous_const).abs continuous_const).inter
        ((isOpen_lt continuous_snd.norm continuous_const).inter
          (isOpen_ne.preimage continuous_fst))
    filter_upwards [hU.mem_nhds ⟨by rw [h, mul_inv_cancel₀ hlam.ne', sub_self, abs_zero]; exact hδ,
      hq, h0⟩] with p ⟨hp1, hp2, hp0⟩
    unfold extendedDisc
    split_ifs
    · rw [← collarTorus_scale hR hp0, hcol _ _ ?_ hp2]
      rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam]
    · rfl
  · have h0 : q.1 ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hlam).trans h)
    refine (isLocalDiffeomorphAt_collarTorus
      (N := N) (η := η₀) (j := j) hR h0).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds h] with p hp
    simp [extendedDisc, hl, hp.not_gt]

end Glue

section Disc

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [T2Space M] [SecondCountableTopology M]
  {W : Set M} {ι : Type*}

/-- **The compressing disc.** Over a deep level of one torus of a dual system a thickened disc with double points leaves the slab
along the collar of the line `Im z = 1/2`, turned `j` times, and is otherwise off the slab in `W`;
deep levels miss it and the slab, and their curves die off the slab. -/
theorem exists_compressingDisc (hdim : finrank ℝ EM = 4) (o : Manifold.Orientation J M)
    (hW : IsOpen W) (hWJ : W ⊆ J.interior M) [Finite ι] (S : DualSystem J W ι) (i : ι) :
    ∃ (N η₀ ε₀ : ℝ) (j : ℤ) (E : PlumbedDiscs J M Unit),
      N + ε₀ ≤ -1 ∧ 0 < η₀ ∧ η₀ ≤ ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      (∃ ε > (0 : ℝ), ∀ ζ v : ℂ, |ζ.im| < ε → ‖v‖ < ε →
        E.toFun () (exp (2 * Real.pi * I * ζ), v) =
          S.torus i (⟨ζ.re, 1 / 2 + (exp (-(turnAngle j ζ.re : ℝ) * I) * v).re⟩,
            ⟨N + (exp (-(turnAngle j ζ.re : ℝ) * I) * v).im, η₀ + ζ.im⟩)) ∧
      (∀ x ∈ closedBall (0 : ℂ) 1,
        E.toFun () (x, 0) ∈ W \ slab (S.torus i) N ε₀ η₀ ↔ ‖x‖ < 1) ∧
      ∃ N₁ < N - ε₀, ∀ k, ∀ w : ℂ, w.re ≤ N₁ →
        (∀ z, S.torus k (z, w) ∉ E.support ∪ slab (S.torus i) N ε₀ η₀) ∧
        IsNullIn (W \ slab (S.torus i) N ε₀ η₀) (S.torus k) (I / 2) 1 w ∧
        IsNullIn (W \ slab (S.torus i) N ε₀ η₀) (S.torus k) (1 / 2) I w := by
  have hone : (1 : ℂ) ∈ gaussLattice := mem_gaussLattice.2 ⟨⟨1, by simp⟩, 0, by simp⟩
  have hI : I ∈ gaussLattice := mem_gaussLattice.2 ⟨⟨0, by simp⟩, 1, by simp⟩
  have hline₁ : ∀ s : ℝ, I / 2 + s * 1 ∉ gaussLattice := fun s h => by
    obtain ⟨-, n, hn⟩ := mem_gaussLattice.1 h
    norm_num [Complex.div_im] at hn
    have : (1 : ℤ) = 2 * n := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * n)
    omega
  have hline₂ : ∀ s : ℝ, (1 / 2 : ℂ) + s * I ∉ gaussLattice := fun s h => by
    obtain ⟨⟨n, hn⟩, -⟩ := mem_gaussLattice.1 h
    norm_num [Complex.div_re] at hn
    have : (1 : ℤ) = 2 * n := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * n)
    omega
  -- the homotopies at the level zero, and a slab below them
  choose K₁ hK₁W hK₁ hnull₁ using fun k => (S.null_fst k 0 le_rfl).exists_isCompact
  choose K₂ hK₂W hK₂ hnull₂ using fun k => (S.null_snd k 0 le_rfl).exists_isCompact
  obtain ⟨N₀, hN₀⟩ := S.thin ((⋃ k, K₁ k) ∪ ⋃ k, K₂ k)
    (union_subset (iUnion_subset hK₁W) (iUnion_subset hK₂W))
    ((isCompact_iUnion hK₁).union (isCompact_iUnion hK₂))
  obtain ⟨N, hN2, hNN₀⟩ : ∃ N : ℝ, N ≤ -2 ∧ N + 1 / 2 < N₀ :=
    ⟨min (-2) (N₀ - 1), min_le_left _ _, by linarith [min_le_right (-2 : ℝ) (N₀ - 1)]⟩
  set U := W \ slab (S.torus i) N (1 / 2) (1 / 4)
  have hKU : (⋃ k, K₁ k) ∪ (⋃ k, K₂ k) ⊆ U := fun y hy =>
    ⟨union_subset (iUnion_subset hK₁W) (iUnion_subset hK₂W) hy, fun ⟨p, hp, he⟩ =>
      hN₀ i p.1 p.2 (by linarith [(abs_le.1 hp.1).2]) (he ▸ hy)⟩
  have h₁ : ∀ k, ∀ w : ℂ, w.re ≤ 0 → (w.re < N - 1 / 2 ∨ 1 / 4 < w.im) →
      IsNullIn U (S.torus k) (I / 2) 1 w := fun k w hw hoff =>
    S.isNullIn_diff_slab i k ((S.eq_or_ne i k).imp_left Eq.symm) (by linarith) (by norm_num) hone hline₁
      ((hnull₁ k).mono_set (((subset_iUnion K₁ k).trans subset_union_left).trans hKU)) hw hoff
  have h₂ : ∀ k, ∀ w : ℂ, w.re ≤ 0 → (w.re < N - 1 / 2 ∨ 1 / 4 < w.im) →
      IsNullIn U (S.torus k) (1 / 2) I w := fun k w hw hoff =>
    S.isNullIn_diff_slab i k ((S.eq_or_ne i k).imp_left Eq.symm) (by linarith) (by norm_num) hI hline₂
      ((hnull₂ k).mono_set (((subset_iUnion K₂ k).trans subset_union_right).trans hKU)) hw hoff
  set R := S.torus i
  have hR : IsTube J gaussLattice R := S.isTube i
  have hU : IsOpen U := hW.sdiff (isCompact_slab hR N (1 / 2) (1 / 4)).isClosed
  have hUJ : U ⊆ J.interior M := sdiff_subset.trans hWJ
  -- the embedded disc above the slab
  obtain ⟨γ, hγ, hγn⟩ := h₁ i ⟨N, 3 / 8⟩ (by simp only; linarith) (Or.inr (by norm_num))
  have hloop : ∀ s : ℝ, unitLoop (Circle.exp (2 * Real.pi * s)) =
      (exp (2 * Real.pi * I * (s : ℂ)), 0) := fun s => by
    simp [unitLoop, mul_comm, mul_left_comm]
  have hsurj : ∀ θ : Circle, ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = θ := fun θ =>
    ⟨(θ : ℂ).arg / (2 * Real.pi), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  set T := collarTorus R N (1 / 4 + 1 / 8) 0
  have hTs : ∀ s : ℝ, T (unitLoop (Circle.exp (2 * Real.pi * s))) =
      R (I / 2 + s * 1, ⟨N, 3 / 8⟩) := fun s => by
    rw [hloop]
    refine (collarTorus_exp hR _ _).trans ?_
    congr 1
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> norm_num [collarLift, turnAngle]
  obtain ⟨E₀, hE₀, hE₀i, hE₀U, j, hgerm⟩ := exists_planeChart_interior hdim (T := T)
    (fun θ => isLocalDiffeomorphAt_collarTorus hR (Circle.coe_ne_zero θ))
    (fun q => hR.mem_interior _) (fun θ θ' h => by
      obtain ⟨s, rfl⟩ := hsurj θ
      obtain ⟨s', rfl⟩ := hsurj θ'
      simp only [hTs, hR.eq_iff] at h
      obtain ⟨n, hn⟩ := (mem_gaussLattice.1 h.2).1
      simp at hn
      rw [Circle.exp_eq_exp]
      exact ⟨-n, by push_cast; linear_combination 2 * Real.pi * (-hn)⟩)
    hU hUJ (γ := γ) (fun θ => by obtain ⟨s, rfl⟩ := hsurj θ; rw [hγ, hTs]) hγn
  -- the prolonged disc
  obtain ⟨r, hr, hloc⟩ := exists_isLocalDiffeomorphAt_extendedDisc (η₀ := 1 / 4) hR hE₀ hgerm
  set h := extendedDisc R E₀ N (1 / 4) (1 / 8) j
  set a := Real.exp (-(2 * Real.pi * (1 / 8)))
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
  have hin : ∀ x : ℂ, ‖x‖ < a →
      h (x, 0) = E₀ ((Real.exp (2 * Real.pi * (1 / 8)) : ℂ) * x, 0) := fun x hx => by
    refine (if_pos hx).trans ?_
    simp only [mul_zero]
  have hout : ∀ x v : ℂ, a ≤ ‖x‖ → h (x, v) = collarTorus R N (1 / 4) j (x, v) :=
    fun x v hx => if_neg hx.not_gt
  have hcore : ∀ x : ℂ, a ≤ ‖x‖ → h (x, 0) =
      R (⟨(ringCoord x).re, 1 / 2⟩, ⟨N, 1 / 4 + (ringCoord x).im⟩) := fun x hx => by
    simp [hout x 0 hx, collarTorus, collarLift]
  have hlat : ∀ s : ℝ, (⟨s, 1 / 2⟩ : ℂ) ∉ gaussLattice := fun s hs => hline₁ s (by
    convert hs using 1
    apply Complex.ext <;> norm_num)
  have hopen : ∀ x : ℂ, ‖x‖ < 1 → h (x, 0) ∈ U := fun x hx => by
    rcases lt_or_ge ‖x‖ a with hxa | hxa
    · rw [hin x hxa]
      exact hE₀U (mem_range_self _)
    · rw [hcore x hxa]
      exact S.mem_diff_slab i i (by linarith) (Or.inl rfl) (hlat _) (by simp only; linarith)
        fun hh => by
          have := ringCoord_im_pos (norm_pos_iff.1 (ha0.trans_le hxa)) hx
          linarith [hh.2.2]
  have hrimS : ∀ x : ℂ, ‖x‖ = 1 → h (x, 0) ∈ slab R N (1 / 2) (1 / 4) := fun x hx => by
    rw [hcore x (hx ▸ ha1.le)]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> norm_num [im_ringCoord, hx]
  have hcoreW : ∀ x : ℂ, ‖x‖ ≤ 1 → h (x, 0) ∈ W := fun x hx => by
    rcases hx.lt_or_eq with h' | h'
    · exact (hopen x h').1
    · rw [hcore x (h' ▸ ha1.le)]
      exact (S.mem_iff i _ _ (by simp only; linarith)).2 (hlat _)
  have hcmd : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ h (ball 0 2 ×ˢ ball 0 r) := fun q hq =>
    (hloc q (mem_ball_zero_iff.1 hq.2)).contMDiffAt.contMDiffWithinAt
  have hbij : ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r,
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J h q) := fun q hq =>
    ((hloc q (mem_ball_zero_iff.1 hq.2)).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hint : ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r, h q ∈ J.interior M := fun q _ => by
    simp only [h, extendedDisc]
    split_ifs
    exacts [hUJ (hE₀U (mem_range_self _)), hR.mem_interior _]
  -- coincidences keep away from the rim
  obtain ⟨r₁, hr₁, hr₁a, hrim⟩ : ∃ r₁ < (1 : ℝ), a < r₁ ∧ ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      x ≠ y → h (x, 0) = h (y, 0) → ‖x‖ < r₁ := by
    set K := (fun x : ℂ => E₀ (x, 0)) '' closedBall 0 1
    have hKc : IsCompact K := (isCompact_closedBall _ _).image
      (hE₀.contMDiff.continuous.comp (by fun_prop))
    have hcont : ContinuousOn (fun x : ℂ => h (x, 0)) (closedBall 0 1) :=
      hcmd.continuousOn.comp (by fun_prop) fun x hx =>
        ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt one_lt_two),
          mem_ball_self hr⟩
    set Z := closedBall (0 : ℂ) 1 ∩ (fun x : ℂ => h (x, 0)) ⁻¹' K
    have hZ : IsCompact Z := (isCompact_closedBall _ _).of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_closedBall hKc.isClosed) inter_subset_left
    have hZ1 : ∀ x ∈ Z, ‖x‖ < 1 := fun x hx => by
      rcases (mem_closedBall_zero_iff.1 hx.1).lt_or_eq with h' | h'
      · exact h'
      · obtain ⟨y, -, hy⟩ := hx.2
        exact absurd (hrimS x h') ((show E₀ (y, 0) = h (x, 0) from hy) ▸
          (hE₀U (mem_range_self (y, 0))).2)
    obtain ⟨m, hm, hZm⟩ : ∃ m < (1 : ℝ), ∀ x ∈ Z, ‖x‖ ≤ m := by
      rcases Z.eq_empty_or_nonempty with he | hne
      · exact ⟨0, one_pos, by simp [he]⟩
      · obtain ⟨x, hx, hmax⟩ := hZ.exists_isMaxOn hne continuous_norm.continuousOn
        exact ⟨‖x‖, hZ1 x hx, hmax⟩
    refine ⟨(max m a + 1) / 2, by linarith [max_lt hm ha1], by
      linarith [le_max_right m a], fun x y hx hy hne heq => ?_⟩
    by_contra hlt
    rw [not_lt] at hlt
    have hxa : a ≤ ‖x‖ := by linarith [le_max_right m a]
    rcases lt_or_ge ‖y‖ a with hya | hya
    · have : ‖x‖ ≤ m := hZm x ⟨mem_closedBall_zero_iff.2 hx,
        (Real.exp (2 * Real.pi * (1 / 8)) : ℂ) * y, mem_closedBall_zero_iff.2 ?_,
        (hin y hya).symm.trans heq.symm⟩
      · linarith [le_max_left m a, max_lt hm ha1]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine (mul_le_mul_of_nonneg_left hya.le (Real.exp_pos _).le).trans (le_of_eq ?_)
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · rw [hcore x hxa, hcore y hya, hR.eq_iff] at heq
      obtain ⟨⟨n, hn⟩, -⟩ := mem_gaussLattice.1 heq.2
      have h2 : (ringCoord y).im = (ringCoord x).im := by
        simpa using (congrArg Complex.im heq.1).symm
      have hyx : ringCoord y = ringCoord x + n :=
        Complex.ext (by simp at hn ⊢; linarith) (by simpa using h2)
      refine hne ?_
      rw [← exp_ringCoord (norm_pos_iff.1 (ha0.trans_le hxa)),
        ← exp_ringCoord (norm_pos_iff.1 (ha0.trans_le hya)), hyx, mul_add, exp_add,
        mul_comm (2 * (Real.pi : ℂ) * I) (n : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
  -- orientations and general position
  set ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ))) :=
    (Module.finBasis ℝ (ℂ × ℂ)).orientation
  have hball : IsPreconnected (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r) :=
    ((convex_ball _ _).prod (convex_ball _ _)).isPreconnected
  have hzero : ((0 : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r :=
    ⟨mem_ball_self two_pos, mem_ball_self hr⟩
  obtain ⟨o', ho'⟩ : ∃ o' : Manifold.Orientation J M, ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o' h q := by
    rcases (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).preservesAt_or_neg o (hbij _ hzero) with
      hpos | hneg
    · exact ⟨o, fun q hq => hpos.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) hball
        (fun y hy => hloc y (mem_ball_zero_iff.1 hy.2)) hzero hq⟩
    · exact ⟨-o, fun q hq => hneg.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) hball
        (fun y hy => hloc y (mem_ball_zero_iff.1 hy.2)) hzero hq⟩
  obtain ⟨D, -, ⟨r', hr'1, hDeq⟩, hDU, -⟩ := exists_plumbedDiscs_near (ι := Unit)
    (h := fun _ => h) hdim hr (fun _ => hcmd) (fun _ => hbij) (fun _ => hint) (fun _ => ho') hr₁
    (fun z hz => hrim z.1.2 z.2.2 hz.2.1 hz.2.2.1
      (fun e => hz.1 (Prod.ext rfl e)) hz.2.2.2) hU (fun _ => hopen)
  -- deep levels miss the disc and the slab
  have hDW : D.support ⊆ W := by
    intro y hy
    obtain ⟨u, x, hx, rfl⟩ := mem_iUnion.1 hy
    rw [mem_closedBall_zero_iff] at hx
    rcases hx.lt_or_eq with h' | h'
    · exact (hDU u x h').1
    · show D.toFun u (x, 0) ∈ W
      rw [hDeq u x 0 (h' ▸ hr'1.le)]
      exact hcoreW x h'.le
  have hDc : IsCompact D.support := isCompact_iUnion fun u =>
    (isCompact_closedBall _ _).image_of_continuousOn ((D.contMDiffOn u).continuousOn.comp
      (by fun_prop) fun x hx => ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt
        one_lt_two), mem_ball_self D.radius_pos⟩)
  obtain ⟨N', hN'⟩ := S.thin D.support hDW hDc
  refine ⟨N, 1 / 4, 1 / 2, j, D, by linarith, by norm_num, by norm_num, le_rfl, ?_, ?_,
    min (N - 1) (N' - 1), by linarith [min_le_left (N - 1) (N' - 1)], fun k w hw => ?_⟩
  · have hev : ∀ᶠ t : ℝ in 𝓝 0, max r' a < Real.exp (-(2 * Real.pi * t)) :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simpa using ⟨hr'1, ha1⟩)
    obtain ⟨ε, hε, hball'⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε, hε, fun ζ v hζ _ => ?_⟩
    have hn : ‖exp (2 * Real.pi * I * ζ)‖ = Real.exp (-(2 * Real.pi * ζ.im)) := by
      rw [Complex.norm_exp]
      simp
    have hb := hball' (y := ζ.im) (by rwa [dist_zero_right, Real.norm_eq_abs])
    rw [max_lt_iff, ← hn] at hb
    rw [hDeq () _ v hb.1.le, hout _ v hb.2.le, collarTorus_exp hR]
    rfl
  · intro x hx
    refine ⟨fun hxU => ?_, hDU () x⟩
    refine (mem_closedBall_zero_iff.1 hx).lt_or_eq.resolve_right fun h' => hxU.2 ?_
    rw [hDeq () x 0 (h' ▸ hr'1.le)]
    exact hrimS x h'
  · have hw1 := hw.trans (min_le_left _ _)
    have hw2 := hw.trans (min_le_right _ _)
    refine ⟨fun z hz => ?_, h₁ k w (by linarith) (Or.inl (by linarith)),
      h₂ k w (by linarith) (Or.inl (by linarith))⟩
    rcases hz with hz | ⟨p, hp, hpe⟩
    · exact hN' k z w (by linarith) hz
    · have h2 : p.2.re = w.re := S.level_eq i k p (z, w) (by linarith [(abs_le.1 hp.1).2]) hpe
      linarith [(abs_le.1 hp.1).1]

end Disc

end DiscEmbedding
