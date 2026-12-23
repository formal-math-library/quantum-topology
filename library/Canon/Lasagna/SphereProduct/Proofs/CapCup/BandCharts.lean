/-
Charts about the horizontal bands of a tube.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.LevelCharts
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Flipped
import Canon.Lemmas.Knot.TubePreserves

/-!
# Horizontal bands of a tube

The real places of a solid torus of a tube form a band along its core.  The band less the segment
opposite to a point of the core has a chart that is defined on the whole plane, and the two charts
about opposite points differ by `x ↦ -1 / x`.  Two parallels of opposite directions in the band are
in such a chart a planar level, two parallel lines.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The coordinates in a solid torus of the point `(x + i y, z)`: beside the point
`θ + 2 arctan (κ x)` of the core the place `c + y + i z` of the disc. -/
def bandPoint (θ κ c : ℝ) (p : Slice) : ℝ × ℂ :=
  (θ + 2 * Real.arctan (κ * p.1.re), ⟨c + p.1.im, p.2⟩)

variable {m : ℕ} {L : Knot.Link (𝓡 3) S3 m}

/-- The chart of the `j`-th solid torus about its horizontal band, off the disc opposite to `θ`. -/
def bandChart (T : Knot.Tube L) (j : Fin m) (θ κ c : ℝ) (p : Slice) : S3 := T j (bandPoint θ κ c p)

variable {θ κ c : ℝ}

theorem contDiff_bandPoint : ContDiff ℝ ∞ (bandPoint θ κ c) := by
  have hre : ContDiff ℝ ∞ fun p : Slice => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun p : Slice => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  exact (contDiff_const.add (contDiff_const.mul
    (Real.contDiff_arctan.comp (contDiff_const.mul hre)))).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp ((contDiff_const.add him).prodMk contDiff_snd))

/-- The differential of the coordinates. -/
theorem fderiv_bandPoint (p v : Slice) : fderiv ℝ (bandPoint θ κ c) p v =
    (2 * (1 / (1 + (κ * p.1.re) ^ 2) * (κ * v.1.re)), ⟨v.1.im, v.2⟩) := by
  have hre := (Complex.reCLM.hasFDerivAt (x := p.1)).comp p hasFDerivAt_fst
  have him := (Complex.imCLM.hasFDerivAt (x := p.1)).comp p hasFDerivAt_fst
  have h₁ := (((Real.hasDerivAt_arctan (κ * p.1.re)).comp_hasFDerivAt p
    (hre.const_mul κ)).const_mul 2).const_add θ
  have h₂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp p
    ((him.const_add c).prodMk hasFDerivAt_snd)
  rw [show fderiv ℝ (bandPoint θ κ c) p = _ from (h₁.prodMk h₂).fderiv]
  rfl

variable (T : Knot.Tube L) (j : Fin m)

theorem contMDiff_bandChart : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ (bandChart T j θ κ c) :=
  (T.contMDiff_self j).comp contDiff_bandPoint.contMDiff

/-- The differential of the chart. -/
theorem mfderiv_bandChart (p v : Slice) : mfderiv 𝓘(ℝ, Slice) (𝓡 3) (bandChart T j θ κ c) p v =
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (bandPoint θ κ c p) (fderiv ℝ (bandPoint θ κ c) p v) := by
  rw [show bandChart T j θ κ c = T j ∘ bandPoint θ κ c from rfl,
    mfderiv_comp p ((T.contMDiff_self j).mdifferentiable (by simp) _)
      (contDiff_bandPoint.contMDiff.mdifferentiable (by simp) p), mfderiv_eq_fderiv]
  rfl

theorem mfderiv_bandChart_injective (hκ : κ ≠ 0) (p : Slice) :
    Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) (bandChart T j θ κ c) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h : _ = (0 : ℝ × ℂ) := (fderiv_bandPoint p v).symm.trans
    ((map_eq_zero_iff _ (T.mfderiv_self_injective j _)).1
      ((mfderiv_bandChart T j p v).symm.trans hv))
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have h₃ : 1 + (κ * p.1.re) ^ 2 ≠ 0 := by positivity
  simp only [Prod.fst_zero, mul_eq_zero, one_div, inv_eq_zero, h₃, hκ, OfNat.ofNat_ne_zero,
    false_or] at h₁
  exact Prod.ext (Complex.ext h₁ (congrArg Complex.re h₂)) (congrArg Complex.im h₂)

theorem bandChart_injective (hκ : κ ≠ 0) : Injective (bandChart T j θ κ c) := by
  intro p p' h
  obtain ⟨-, h₁, k, hk⟩ := T.injective h
  have hb : ∀ x, |Real.arctan x| < Real.pi / 2 := fun x =>
    abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
  have hk0 : k = 0 := by
    have h₁ := abs_lt.1 (hb (κ * p.1.re))
    have h₂ := abs_lt.1 (hb (κ * p'.1.re))
    have h₃ : |(k : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h₃)
  subst hk0
  have h₂ : κ * p.1.re = κ * p'.1.re := Real.arctan_injective (by
    simp only [Int.cast_zero, zero_mul] at hk
    linarith)
  exact Prod.ext (Complex.ext (mul_left_cancel₀ hκ h₂) (add_left_cancel (congrArg Complex.re h₁)))
    (congrArg Complex.im h₁)

/-- The angles of the charts about opposite points differ by `x ↦ -1 / x` and whole turns. -/
theorem periodic_opposite {α : Type*} {f : ℝ → α} (hf : Periodic f (2 * Real.pi)) (hκ : 0 < κ)
    {x : ℝ} (hx : x ≠ 0) :
    f (θ + 2 * Real.arctan (κ * x)) = f (θ + Real.pi + 2 * Real.arctan (κ⁻¹ * -x⁻¹)) := by
  rw [show κ⁻¹ * -x⁻¹ = -(κ * x)⁻¹ by rw [mul_neg, mul_inv], Real.arctan_neg]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Real.arctan_inv_of_neg (mul_neg_of_pos_of_neg hκ h), ← hf]
    congr 1
    ring
  · rw [Real.arctan_inv_of_pos (mul_pos hκ h)]
    congr 1
    ring

/-- The charts about opposite points differ by `x ↦ -1 / x`. -/
theorem bandChart_opposite (hκ : 0 < κ) {p : Slice} (hp : p.1.re ≠ 0) : bandChart T j θ κ c p =
    bandChart T j (θ + Real.pi) κ⁻¹ c (⟨-p.1.re⁻¹, p.1.im⟩, p.2) :=
  periodic_opposite (f := fun t => T j (t, ⟨c + p.1.im, p.2⟩)) (fun t => T.periodic j t _) hκ hp

/-- The chart has all points of the solid torus but those of the disc opposite to `θ`. -/
theorem mem_range_bandChart_or (hκ : κ ≠ 0) (t : ℝ) (z : ℂ) :
    T j (t, z) ∈ range (bandChart T j θ κ c) ∨ T j (t, z) = T j (θ + Real.pi, z) := by
  obtain ⟨u, hu, e⟩ := Periodic.exists_mem_Ioc (f := fun u => T j (u, z))
    (fun u => T.periodic j u z) Real.two_pi_pos t (θ - Real.pi)
  replace e : T j (t, z) = T j (u, z) := e
  rw [e]
  rcases hu.2.eq_or_lt with h | h
  · exact Or.inr (by rw [h]; congr 2; ring)
  · refine Or.inl ⟨(⟨Real.tan ((u - θ) / 2) / κ, z.re - c⟩, z.im), ?_⟩
    simp only [bandChart, bandPoint]
    rw [mul_div_cancel₀ _ hκ, Real.arctan_tan (by linarith [hu.1]) (by linarith)]
    congr 2
    · ring
    · exact Complex.ext (by simp) rfl

/-- The differentials of a tube for the two manifold structures of the plane bundle agree. -/
theorem mfderiv_tube (p : ℝ × ℂ) : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T j) p =
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) p := by
  have h : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T j) p
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) p) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((T.contMDiff_self j).mdifferentiable (by simp) p).hasMFDerivAt
  exact h.mfderiv

/-- The differential of the level of two lines. -/
theorem fderiv_lines (r : ℝ) (w u : ℂ) :
    fderiv ℝ (fun w : ℂ => w.im ^ 2 - r ^ 2) w u = 2 * w.im * u.im := by
  have h := ((Complex.imCLM.hasFDerivAt (x := w)).pow 2).sub_const (r ^ 2)
  rw [show fderiv ℝ (fun w : ℂ => w.im ^ 2 - r ^ 2) w = _ from h.fderiv]
  simp

variable {T j} in
/-- **Two parallels of opposite directions in a band** are two lines in its charts. -/
theorem Shape.IsPlaced.isPlanarLevel_band {σ : Type} {cmp : σ → Fin m} {place : σ → ℂ}
    {dir : σ → ℝ} {K : SphereLink} (h : Shape.IsPlaced T K cmp place dir) (hκ : 0 < κ) {r : ℝ}
    {a b : σ} (ha : cmp a = j) (hb : cmp b = j) (hpa : place a = (c - r : ℝ))
    (hpb : place b = (c + r : ℝ)) (hr : 0 < r) (hda : dir a = -1) (hdb : dir b = 1)
    (hrest : ∀ d, cmp d = j → d = a ∨ d = b) :
    K.IsPlanarLevel (bandChart T j θ κ c) univ fun w => w.im ^ 2 - r ^ 2 := by
  have hstrand : ∀ w : ℂ, w.im ^ 2 - r ^ 2 = 0 →
      ∃ d, cmp d = j ∧ place d = ⟨c + w.im, 0⟩ ∧ 0 < dir d * w.im := fun w hw => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 hw) with e | e <;> rw [e]
    · exact ⟨b, hb, by rw [hpb]; rfl, by rw [hdb]; linarith⟩
    · exact ⟨a, ha, by rw [hpa]; rfl, by rw [hda]; linarith⟩
  refine SphereLink.isPlanarLevel_of_mem (fun p _ => ?_) (fun w _ hw => ?_) fun w _ hw => ?_
  · rw [h.carrier_eq]
    constructor
    · rintro ⟨d, t, e⟩
      obtain ⟨hj, hp, -⟩ := T.injective e
      have hre : c + p.1.im = (place d).re := congrArg Complex.re hp
      have him : p.2 = (place d).im := congrArg Complex.im hp
      rcases hrest d hj.symm with rfl | rfl
      · rw [hpa, Complex.ofReal_re] at hre
        rw [hpa, Complex.ofReal_im] at him
        exact ⟨him, by rw [show p.1.im = -r by linarith]; ring⟩
      · rw [hpb, Complex.ofReal_re] at hre
        rw [hpb, Complex.ofReal_im] at him
        exact ⟨him, by rw [show p.1.im = r by linarith]; ring⟩
    · rintro ⟨h2, h0⟩
      obtain ⟨d, rfl, hp, -⟩ := hstrand p.1 h0
      exact ⟨d, θ + 2 * Real.arctan (κ * p.1.re), by rw [hp, ← h2]; rfl⟩
  · obtain ⟨d, rfl, hp, hs⟩ := hstrand w hw
    refine ⟨dir d, by simp [fderiv_lines], ?_, ?_⟩
    · rw [fderiv_lines]
      simp
      linarith
    · rw [h.tangents_eq]
      refine ⟨d, dir d * (θ + 2 * Real.arctan (κ * w.re)), 2 * (1 / (1 + (κ * w.re) ^ 2) * κ),
        by positivity, ?_⟩
      have hbp : ((dir d * (dir d * (θ + 2 * Real.arctan (κ * w.re))), place d) : ℝ × ℂ) =
          bandPoint θ κ c (w, 0) := by
        rw [← mul_assoc, h.dir_sq, one_mul, hp]
        rfl
      have e := T.mfderiv_parallel_apply (place d) (cmp d) (dir d)
        (dir d * (θ + 2 * Real.arctan (κ * w.re)))
      rw [hbp, mfderiv_tube] at e
      refine Bundle.TotalSpace.ext (congrArg (T (cmp d)) hbp.symm) (heq_of_eq ?_)
      refine ((mfderiv_bandChart T _ ((w, 0) : Slice) ((dir d : ℂ), (0 : ℝ))).trans ?_).trans
        (congrArg (fun v => (2 * (1 / (1 + (κ * w.re) ^ 2) * κ)) • v) e).symm
      rw [fderiv_bandPoint]
      refine Eq.trans (congrArg _ (Prod.ext ?_ ?_)) (map_smul _ _ _)
      · show _ = 2 * (1 / (1 + (κ * w.re) ^ 2) * κ) * dir d
        rw [Complex.ofReal_re]
        ring
      · exact (smul_zero (2 * (1 / (1 + (κ * w.re) ^ 2) * κ))).symm
  · obtain ⟨d, rfl, hp, -⟩ := hstrand w hw
    rw [h.framing_eq]
    refine ⟨d, θ + 2 * Real.arctan (κ * w.re), ?_⟩
    rw [hp]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    refine (mfderiv_bandChart T _ ((w, 0) : Slice) ((0 : ℂ), (1 : ℝ))).trans ?_
    rw [fderiv_bandPoint]
    show _ = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T (cmp d)) (bandPoint θ κ c (w, 0))
      ((0 : ℝ), Complex.I)
    rw [mfderiv_tube]
    refine congrArg _ (Prod.ext ?_ rfl)
    simp

end Lasagna

end
