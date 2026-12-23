/-
The boundary of a thin flat disc along a component of a tube.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.BandPairs
import Canon.Lasagna.SphereProduct.Proofs.LikePair.Profile

/-!
# The thin circle

Between two parallels in the horizontal band of a solid torus there is a thin disc, open at one
point of the core.  Its boundary runs along one parallel and back along the other one.  With the
other components it is a framed link, the unit circle in a chart of the disc, and about the open
point the level of a function whose levels join it to the two parallels.

## Main definitions and results

* `StatementNotions.LikePair.IsThinCircle`: the link.
* `StatementNotions.LikePair.exists_isThinCircle`: it exists.
* `StatementNotions.LikePair.IsThinCircle.isLevelMove`: the saddle to the two parallels.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Lasagna
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace StatementNotions.LikePair

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {s b c r : ℝ}

/-- The gap in the coordinate opposite to `b`. -/
theorem gap_opposite (hs : s ≠ 0) (x : ℝ) :
    gap s b (b + Real.pi + 2 * Real.arctan (s⁻¹ * x)) = (1 - x ^ 2) / (1 + (s⁻¹ * x) ^ 2) := by
  rw [gap, show b + Real.pi + 2 * Real.arctan (s⁻¹ * x) - b =
    2 * Real.arctan (s⁻¹ * x) + Real.pi by ring, Real.cos_add_pi, Real.cos_two_mul,
    Real.cos_sq_arctan]
  field_simp
  ring

/-- The gap in the coordinate about `b`. -/
theorem gap_about (x : ℝ) : gap s b (b + 2 * Real.arctan (s * x)) =
    s ^ 2 * (x ^ 2 - 1) / (1 + (s * x) ^ 2) := by
  rw [gap, add_sub_cancel_left, Real.cos_two_mul, Real.cos_sq_arctan]
  field_simp
  ring

/-- A triangular change of the plane. -/
theorem differentiableAt_triangular {a b : ℝ → ℝ} {w : ℂ} (ha : DifferentiableAt ℝ a w.re)
    (hb : DifferentiableAt ℝ b w.re) (ha' : 0 < deriv a w.re) (hb' : 0 < b w.re) :
    DifferentiableAt ℝ (fun w : ℂ => (⟨a w.re, b w.re * w.im⟩ : ℂ)) w ∧
      0 < (fderiv ℝ (fun w : ℂ => (⟨a w.re, b w.re * w.im⟩ : ℂ)) w).det := by
  have hre := Complex.reCLM.hasFDerivAt (x := w)
  have him := Complex.imCLM.hasFDerivAt (x := w)
  have h := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp w
    ((ha.hasDerivAt.comp_hasFDerivAt w hre).prodMk ((hb.hasDerivAt.comp_hasFDerivAt w hre).mul him))
  refine ⟨h.differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun w : ℂ => (⟨a w.re, b w.re * w.im⟩ : ℂ)) w = _ from h.fderiv,
    ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simpa [LinearMap.toMatrix_apply] using mul_pos ha' hb'

/-- The width of the disc in its round coordinates, inverted. -/
def discRoot (s b x : ℝ) : ℝ := √((1 + (s⁻¹ * x) ^ 2) /
  rate s (gap s b (b + Real.pi + 2 * Real.arctan (s⁻¹ * x))))

theorem discRoot_sq_pos (hs : 0 < s) (hs1 : s < 1) (x : ℝ) : 0 < (1 + (s⁻¹ * x) ^ 2) /
    rate s (gap s b (b + Real.pi + 2 * Real.arctan (s⁻¹ * x))) :=
  div_pos (by positivity) (rate_pos hs hs1 (neg_sq_le_gap s b _))

theorem discRoot_pos (hs : 0 < s) (hs1 : s < 1) (x : ℝ) : 0 < discRoot s b x :=
  Real.sqrt_pos.2 (discRoot_sq_pos hs hs1 x)

theorem contDiff_discRoot (hs : 0 < s) (hs1 : s < 1) : ContDiff ℝ ∞ (discRoot s b) := by
  have h : ContDiff ℝ ∞ fun x : ℝ => b + Real.pi + 2 * Real.arctan (s⁻¹ * x) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp
      (contDiff_const.mul contDiff_id)))
  have h' : ContDiff ℝ ∞ fun θ => rate s (gap s b θ) := contDiff_iff_contDiffAt.2 fun θ =>
    (contDiffAt_rate hs hs1 (neg_sq_le_gap s b θ)).comp θ (contDiff_gap s b).contDiffAt
  exact ((contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2)).div (h'.comp h)
    fun x => (rate_pos hs hs1 (neg_sq_le_gap s b _)).ne').sqrt
      fun x => (discRoot_sq_pos hs hs1 x).ne'

/-- The square of the width of the disc at a point. -/
theorem one_sub_bump_opposite (hs : 0 < s) (hs1 : s < 1) (x : ℝ) :
    1 - bump s b (b + Real.pi + 2 * Real.arctan (s⁻¹ * x)) = (1 - x ^ 2) / discRoot s b x ^ 2 := by
  have h := (rate_pos hs hs1 (neg_sq_le_gap s b (b + Real.pi + 2 * Real.arctan (s⁻¹ * x)))).ne'
  rw [discRoot, Real.sq_sqrt (discRoot_sq_pos hs hs1 x).le, one_sub_bump]
  nth_rw 1 [gap_opposite hs.ne']
  field_simp

/-- The plane stretched along the imaginary lines. -/
def stretch (f : ℝ → ℝ) (p : Slice) : Slice := (⟨p.1.re, f p.1.re * p.1.im⟩, p.2)

theorem contDiff_stretch {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (stretch f) := by
  have hre : ContDiff ℝ ∞ fun p : Slice => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun p : Slice => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  exact (Complex.equivRealProdCLM.symm.contDiff.comp (hre.prodMk ((hf.comp hre).mul him))).prodMk
    contDiff_snd

theorem stretch_stretch {f g : ℝ → ℝ} (h : ∀ x, g x * f x = 1) (p : Slice) :
    stretch g (stretch f p) = p := by
  refine Prod.ext (Complex.ext rfl ?_) rfl
  show g p.1.re * (f p.1.re * p.1.im) = p.1.im
  rw [← mul_assoc, h, one_mul]

variable {m : ℕ} {L : Knot.Link (𝓡 3) S3 m}

/-- The chart of the thin disc about the line `c` of the band of the `j`-th solid torus, open at the
angle `b`, in which the disc is the unit disc. -/
def discChart (T : Knot.Tube L) (j : Fin m) (s b c r : ℝ) (p : Slice) : S3 :=
  bandChart T j (b + Real.pi) s⁻¹ c (stretch (fun x => r / discRoot s b x) p)

variable (T : Knot.Tube L) (j : Fin m)

section

variable (hs : 0 < s) (hs1 : s < 1)

include hs hs1

theorem contDiff_discStretch : ContDiff ℝ ∞ (stretch fun x => r / discRoot s b x) :=
  contDiff_stretch
    (contDiff_const.div (contDiff_discRoot hs hs1) fun x => (discRoot_pos hs hs1 x).ne')

theorem discStretch_inverse (hr : r ≠ 0) :
    (∀ p, stretch (fun x => discRoot s b x / r) (stretch (fun x => r / discRoot s b x) p) = p) ∧
      ∀ p, stretch (fun x => r / discRoot s b x) (stretch (fun x => discRoot s b x / r) p) = p := by
  constructor <;> refine stretch_stretch fun x => ?_ <;>
    · have := (discRoot_pos (b := b) hs hs1 x).ne'
      field_simp

theorem contMDiff_discChart : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ (discChart T j s b c r) :=
  (contMDiff_bandChart T j).comp (contDiff_discStretch hs hs1).contMDiff

theorem discChart_injective (hr : r ≠ 0) : Injective (discChart T j s b c r) :=
  (bandChart_injective T j (inv_ne_zero hs.ne')).comp
    (LeftInverse.injective (discStretch_inverse hs hs1 hr).1)

theorem mfderiv_discChart_injective (hr : r ≠ 0) (p : Slice) :
    Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) (discChart T j s b c r) p) := by
  have hd : DifferentiableAt ℝ (stretch fun x => r / discRoot s b x) p :=
    (contDiff_discStretch hs hs1).differentiable (by simp) p
  rw [show discChart T j s b c r = bandChart T j (b + Real.pi) s⁻¹ c ∘
    stretch fun x => r / discRoot s b x from rfl, mfderiv_comp p
      ((contMDiff_bandChart T j).mdifferentiable (by simp) _) hd.mdifferentiableAt]
  refine (mfderiv_bandChart_injective T j (inv_ne_zero hs.ne') _).comp ?_
  rw [mfderiv_eq_fderiv]
  refine LeftInverse.injective (g := fderiv ℝ (stretch fun x => discRoot s b x / r)
    (stretch (fun x => r / discRoot s b x) p)) fun v => ?_
  have h := fderiv_comp p (g := stretch fun x => discRoot s b x / r)
    ((contDiff_stretch ((contDiff_discRoot hs hs1).div_const r)).differentiable (by simp) _) hd
  rw [show (stretch fun x => discRoot s b x / r) ∘ (stretch fun x => r / discRoot s b x) = id from
    funext (discStretch_inverse hs hs1 hr).1, fderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

end

/-- The link `Z` is the link `R` with the boundary of the thin disc of half width `r` about the line
`c` of the band of the `j`-th solid torus, open at the angle `b`. -/
structure IsThinCircle (T : Knot.Tube L) (j : Fin m) (s b c r : ℝ) (R Z : SphereLink) : Prop where
  /-- In the chart of the disc the link is the unit circle. -/
  isPlanarLevel : Z.IsPlanarLevel (discChart T j s b c r) univ fun w => ‖w‖ ^ 2 - 1
  /-- Off the chart it is `R`. -/
  mem_iff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ range (discChart T j s b c r) →
    (v ∈ Z.tangents ↔ v ∈ R.tangents) ∧ (v ∈ Z.framing ↔ v ∈ R.framing)

/-- **Thin circles exist.** -/
theorem exists_isThinCircle (hs : 0 < s) (hs1 : s < 1) (hr : 0 < r) {R : SphereLink}
    (hR : ∀ p, T j p ∉ R.carrier) : ∃ Z : SphereLink, IsThinCircle T j s b c r R Z := by
  obtain ⟨M, hM, hlev⟩ := SphereLink.exists_unitCircle
    (contMDiff_discChart T j (b := b) (c := c) (r := r) hs hs1)
    (discChart_injective T j hs hs1 hr.ne') (mfderiv_discChart_injective T j hs hs1 hr.ne')
  have hq : ∀ x ∈ range (discChart T j s b c r), x ∉ R.carrier := by
    rintro _ ⟨p, rfl⟩
    exact hR _
  obtain ⟨Z, ht, hf⟩ := OrientedFramedLink.exists_union M R
    (disjoint_left.2 fun x hx => hq x (hM hx))
  refine ⟨Z, hlev.of_mem_iff fun v hv => ?_, fun v hv => ?_⟩
  · exact SphereLink.mem_iff_of_union ht hf (hq _ (by simpa using hv))
  · obtain ⟨h₁, h₂⟩ := SphereLink.mem_iff_of_union (ht.trans (union_comm _ _))
      (hf.trans (union_comm _ _)) fun h => hv (hM h)
    exact ⟨h₁.symm, h₂.symm⟩

variable {T j} {R Z : SphereLink}

/-- In the band opposite to `b` a thin circle is the level of the pinched band. -/
theorem IsThinCircle.isPlanarLevel_band (h : IsThinCircle T j s b c r R Z) (hs : 0 < s)
    (hs1 : s < 1) (hr : 0 < r) : Z.IsPlanarLevel (bandChart T j (b + Real.pi) s⁻¹ c) univ
      fun w => w.im ^ 2 - r ^ 2 * (1 - bump s b (b + Real.pi + 2 * Real.arctan (s⁻¹ * w.re))) := by
  have htri := fun w : ℂ => differentiableAt_triangular (a := fun x => x)
    (b := fun x => discRoot s b x / r) (w := w) differentiableAt_id
    (((contDiff_discRoot hs hs1).div_const r).differentiable (by simp) _) (by simp)
    (div_pos (discRoot_pos hs hs1 _) hr)
  have hre : Differentiable ℝ fun w : ℂ => r / discRoot s b w.re :=
    ((contDiff_const.div (contDiff_discRoot hs hs1) fun x => (discRoot_pos hs hs1 x).ne').comp
      Complex.reCLM.contDiff).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  refine h.isPlanarLevel.comp isOpen_univ (contMDiff_discChart T j hs hs1).contMDiffOn
    (discChart_injective T j hs hs1 hr.ne').injOn
    (((contDiff_norm_sq ℝ).sub contDiff_const).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    isOpen_univ (P := fun w => (r / discRoot s b w.re) ^ 2) (fun w _ => (htri w).1)
    (fun w _ => (htri w).2) (fun _ _ => mem_univ _)
    (fun p _ => congrArg (bandChart T j _ _ _) ((discStretch_inverse hs hs1 hr.ne').2 p).symm)
    (fun w _ => ⟨(hre w).pow 2, by have := discRoot_pos (b := b) hs hs1 w.re; positivity⟩)
    fun w _ => ?_
  have h₁ := (discRoot_pos (b := b) hs hs1 w.re).ne'
  rw [Complex.sq_norm, Complex.normSq_apply, one_sub_bump_opposite hs hs1]
  field_simp
  ring

/-- The pinched band is smooth in the charts. -/
theorem contDiff_bump_angle (hs : 0 < s) (hs1 : s < 1) (θ κ : ℝ) :
    ContDiff ℝ ∞ fun w : ℂ => bump s b (θ + 2 * Real.arctan (κ * w.re)) :=
  (contDiff_bump hs hs1).comp (contDiff_const.add (contDiff_const.mul
    (Real.contDiff_arctan.comp (contDiff_const.mul Complex.reCLM.contDiff))))

/-- **About the open point** a thin circle is the level of the pinched band, too. -/
theorem IsThinCircle.isPlanarLevel_window (h : IsThinCircle T j s b c r R Z) (hs : 0 < s)
    (hs1 : s < 1) (hr : 0 < r) (hR : ∀ p, T j p ∉ R.carrier) :
    Z.IsPlanarLevel (bandChart T j b s c) univ
      fun w => w.im ^ 2 - r ^ 2 * (1 - bump s b (b + 2 * Real.arctan (s * w.re))) := by
  have hf : Differentiable ℝ fun w : ℂ => w.im ^ 2 -
      r ^ 2 * (1 - bump s b (b + Real.pi + 2 * Real.arctan (s⁻¹ * w.re))) :=
    ((Complex.imCLM.contDiff.pow 2).sub (contDiff_const.mul (contDiff_const.sub
      (contDiff_bump_angle hs hs1 _ _)))).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hV : IsOpen {p : Slice | p.1.re ≠ 0} :=
    isOpen_ne_fun (Complex.continuous_re.comp continuous_fst) continuous_const
  have htri : ∀ w : ℂ, w.re ≠ 0 → _ := fun w hw => differentiableAt_triangular
    (a := fun x => -x⁻¹) (b := fun _ => 1) (w := w) (differentiableAt_inv hw).neg
    (differentiableAt_const _) (by simp; positivity) one_pos
  simp only [one_mul] at htri
  refine ((h.isPlanarLevel_band hs hs1 hr).comp isOpen_univ (contMDiff_bandChart T j).contMDiffOn
    (bandChart_injective T j (inv_ne_zero hs.ne')).injOn hf hV (P := fun _ => 1)
    (fun w hw => (htri w hw).1) (fun w hw => (htri w hw).2) (fun _ _ => mem_univ _)
    (fun p hp => bandChart_opposite T j hs hp) (fun w _ => ⟨differentiableAt_const _, one_pos⟩)
    fun w hw => ?_).extend (subset_univ _) (bandChart_injective T j hs.ne').injOn ?_ ?_
  · rw [one_mul, periodic_opposite (periodic_bump s b) hs hw]
  · rintro p ⟨-, hp⟩ ⟨v, hv, hvp⟩
    obtain ⟨p', hp'⟩ : bandChart T j b s c p ∈ range (discChart T j s b c r) := by
      by_contra hp'
      exact hR (bandPoint b s c p) ⟨v, (h.mem_iff v (hvp.symm ▸ hp')).1.1 hv, hvp⟩
    obtain ⟨-, -, k, hk⟩ := T.injective hp'
    have h0 : p.1.re = 0 := not_not.1 hp
    rw [h0, mul_zero, Real.arctan_zero] at hk
    have h₁ := Real.neg_pi_div_two_lt_arctan
      (s⁻¹ * (stretch (fun x => r / discRoot s b x) p').1.re)
    have h₂ := Real.arctan_lt_pi_div_two (s⁻¹ * (stretch (fun x => r / discRoot s b x) p').1.re)
    have h₃ : (0 : ℝ) < k := by
      by_contra hk0
      nlinarith [Real.pi_pos]
    have h₄ : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h₅ : 0 < k := by exact_mod_cast h₃
    have h₆ : k < 1 := by exact_mod_cast h₄
    omega
  · intro w _ hw (h0 : w.re = 0)
    have h₁ : 1 < bump s b b := (one_lt_bump_iff hs hs1).2 (by rw [gap_self]; nlinarith)
    rw [h0, mul_zero, Real.arctan_zero, mul_zero, add_zero] at hw
    nlinarith [sq_nonneg w.im, mul_pos hr hr]

/-- Where the band is not pinched a thin circle consists of two parallel lines. -/
theorem IsThinCircle.isPlanarLevel_middle (h : IsThinCircle T j s b c r R Z) (hs : 0 < s)
    (hs1 : s < 1) (hr : 0 < r) : Z.IsPlanarLevel (bandChart T j (b + Real.pi) s⁻¹ c)
      {p | 2 * s < gap s b (b + Real.pi + 2 * Real.arctan (s⁻¹ * p.1.re))}
      fun w => w.im ^ 2 - r ^ 2 := by
  have him : ContDiff ℝ ∞ fun w : ℂ => w.im ^ 2 := Complex.imCLM.contDiff.pow 2
  refine ((h.isPlanarLevel_band hs hs1 hr).restrict
    (bandChart_injective T j (inv_ne_zero hs.ne')).injOn (subset_univ _)).congr
    (isOpen_lt continuous_const ((contDiff_gap s b).continuous.comp (continuous_const.add
      (continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul
        (Complex.continuous_re.comp continuous_fst)))))))
    (bandChart_injective T j (inv_ne_zero hs.ne')).injOn
    ((him.sub (contDiff_const.mul (contDiff_const.sub
      (contDiff_bump_angle hs hs1 _ _)))).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    ((him.sub contDiff_const).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) (fun w hw => ?_)
    fun w _ hw hd => ?_
  · rw [(bump_eq_zero_iff hs hs1).2 (le_of_lt hw), sub_zero, mul_one]
  · have h₁ := (fderiv_lines r w Complex.I).symm
    rw [hd] at h₁
    simp only [zero_apply, Complex.I_im, mul_one] at h₁
    rw [show w.im = 0 by linarith] at hw
    nlinarith [mul_pos hr hr]

/-- The levels from the pinched band to the band, in the chart about the open point. -/
def openingLevel (s b r : ℝ) (x : ℝ × ℂ) : ℝ :=
  x.2.im ^ 2 - r ^ 2 * (1 - (1 - x.1) * bump s b (b + 2 * Real.arctan (s * x.2.re)))

theorem contDiff_openingLevel (hs : 0 < s) (hs1 : s < 1) : ContDiff ℝ ∞ (openingLevel s b r) :=
  ((Complex.imCLM.contDiff.comp contDiff_snd).pow 2).sub (contDiff_const.mul (contDiff_const.sub
    ((contDiff_const.sub contDiff_fst).mul ((contDiff_bump_angle hs hs1 _ _).comp contDiff_snd))))

/-- The derivatives of the levels in time and across the band. -/
theorem fderiv_openingLevel (hs : 0 < s) (hs1 : s < 1) (x : ℝ × ℂ) :
    fderiv ℝ (openingLevel s b r) x (1, 0) =
        -(r ^ 2 * bump s b (b + 2 * Real.arctan (s * x.2.re))) ∧
      fderiv ℝ (openingLevel s b r) x (0, Complex.I) = 2 * x.2.im := by
  have hd := (contDiff_openingLevel hs hs1 (b := b) (r := r)).differentiable (by simp) x
    |>.hasFDerivAt
  set B := bump s b (b + 2 * Real.arctan (s * x.2.re)) with hB
  constructor
  · have h₁ := hd.comp_hasDerivAt_of_eq x.1
      ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)) rfl
    have h₂ := (((((hasDerivAt_id x.1).const_sub 1).mul_const B).const_sub 1).const_mul
      (r ^ 2)).const_sub (x.2.im ^ 2)
    exact h₁.unique (h₂.congr_deriv (by ring))
  · have h₁ := hd.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_const (0 : ℝ) x.1).prodMk
      (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add x.2)) (by simp)
    have h₂ := (((hasDerivAt_id (0 : ℝ)).const_add x.2.im).pow 2).sub_const
      (r ^ 2 * (1 - (1 - x.1) * B))
    rw [Complex.ofReal_one, one_mul] at h₁
    refine h₁.unique (HasDerivAt.congr_of_eventuallyEq (h₂.congr_deriv (by simp)) ?_)
    exact Eventually.of_forall fun u => by simp [openingLevel, hB]

/-- **The saddle** from a thin circle to the two parallels. -/
theorem IsThinCircle.isLevelMove (h : IsThinCircle T j s b c r R Z) (hs : 0 < s) (hs1 : s < 1 / 2)
    (hr : 0 < r) {K : SphereLink} (hK : IsBandPair T j c r R K) :
    SphereLink.IsLevelMove (bandChart T j b s c) univ (openingLevel s b r) Z K where
  isOpen := isOpen_univ
  contMDiffOn := (contMDiff_bandChart T j).contMDiffOn
  injOn := (bandChart_injective T j hs.ne').injOn
  mfderiv_injective p _ := mfderiv_bandChart_injective T j hs.ne' p
  contDiff := contDiff_openingLevel hs (by linarith)
  source := by simpa [openingLevel] using h.isPlanarLevel_window hs (by linarith) hr hK.notMem
  target := by simpa [openingLevel] using hK.isPlanarLevel b s hs
  regular t _ w _ h0 hd := by
    obtain ⟨h₁, h₂⟩ := fderiv_openingLevel (b := b) (r := r) hs (by linarith) (t, w)
    rw [hd, zero_apply, zero_eq_neg, mul_eq_zero, or_iff_right (by positivity)] at h₁
    rw [hd, zero_apply] at h₂
    have h₃ : w.im = 0 := by simpa using h₂.symm
    have h₄ : bump s b (b + 2 * Real.arctan (s * w.re)) = 0 := h₁
    rw [openingLevel, h₃, h₄] at h0
    nlinarith
  stationary := by
    have hs2 : 0 < s * (1 - 2 * s) := mul_pos hs (by linarith)
    set B := (2 + s) / (s * (1 - 2 * s)) with hB
    refine ⟨Icc (-√B) √B ×ℂ Icc (-r) r, isCompact_Icc.reProdIm isCompact_Icc,
      fun _ _ => mem_univ _, fun t ht w hw _ h0 => ?_⟩
    have hgap : 2 * s < gap s b (b + 2 * Real.arctan (s * w.re)) := by
      have him : w.im ^ 2 ≤ r ^ 2 := by
        have h₁ := mul_nonneg (sq_nonneg r) (mul_nonneg (sub_nonneg.2 ht.2)
          (bump_nonneg hs (by linarith) b (b + 2 * Real.arctan (s * w.re))))
        rw [openingLevel] at h0
        linarith
      have hre : B < w.re ^ 2 := lt_of_not_ge fun hre => hw ⟨abs_le.1 (Real.abs_le_sqrt hre),
        abs_le.1 (abs_le_of_sq_le_sq him hr.le)⟩
      rw [hB, div_lt_iff₀ hs2] at hre
      rw [gap_about, lt_div_iff₀ (by positivity)]
      nlinarith
    have hcont : Continuous fun x : ℝ × ℂ => gap s b (b + 2 * Real.arctan (s * x.2.re)) :=
      (contDiff_gap s b).continuous.comp (continuous_const.add (continuous_const.mul
        (Real.continuous_arctan.comp (continuous_const.mul
          (Complex.continuous_re.comp continuous_snd)))))
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hgap)] with x hx
    rw [(fderiv_openingLevel hs (by linarith) x).1, (bump_eq_zero_iff hs (by linarith)).2 hx.le,
      mul_zero, neg_zero]
  mem_iff v hv := by
    by_cases hv' : v.proj ∈ range (T j)
    · obtain ⟨⟨t, z⟩, hz⟩ := hv'
      rcases mem_range_bandChart_or T j (θ := b) (c := c) hs.ne' t z with h₁ | h₁
      · exact absurd (hz ▸ h₁) (by simpa using hv)
      have hmem : v.proj ∈ bandChart T j (b + Real.pi) s⁻¹ c ''
          {p | 2 * s < gap s b (b + Real.pi + 2 * Real.arctan (s⁻¹ * p.1.re))} := by
        refine ⟨(⟨0, z.re - c⟩, z.im), ?_, ?_⟩
        · rw [mem_ofPred_eq, gap_opposite hs.ne']
          norm_num
          linarith
        · rw [← hz, h₁, bandChart, bandPoint]
          simp
      have h₂ := h.isPlanarLevel_middle hs (by linarith) hr
      have h₃ := (hK.isPlanarLevel (b + Real.pi) s⁻¹ (inv_pos.2 hs)).restrict
        (bandChart_injective T j (inv_ne_zero hs.ne')).injOn (subset_univ
          {p | 2 * s < gap s b (b + Real.pi + 2 * Real.arctan (s⁻¹ * p.1.re))})
      exact ⟨(h₂.mem_tangents v hmem).trans (h₃.mem_tangents v hmem).symm,
        (h₂.mem_framing v hmem).trans (h₃.mem_framing v hmem).symm⟩
    · have h₁ := h.mem_iff v fun ⟨p, hp⟩ => hv' ⟨_, hp⟩
      have h₂ := hK.mem_iff v hv'
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩

end StatementNotions.LikePair

end
