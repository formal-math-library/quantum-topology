/-
The circles before a slide cross the thin family.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinDomains
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinZone
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings

/-!
# The crossings of a thin slide with its cores

Off the pants the thin circles are waves over the cores.  On the pants the thin kept circle and,
left of the band, the thin slid circle are round, and elsewhere the thin slid circle is strictly
above the two circles before the slide.  So the circles before a slide cross the thin family.

## Main results

* `FarFloer.Signs.thinCorners`: where they tend to, off the arc.
* `FarFloer.Signs.crosses_core_thinFamily`: the crossings are transverse.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FarFloer.Signs

/-- Two velocities are independent in either order. -/
theorem im_conj_mul_ne_zero_symm {u v : ℂ} (h : (conj u * v).im ≠ 0) : (conj v * u).im ≠ 0 := by
  intro h'
  apply h
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h' ⊢
  linarith

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] {d : ℕ} {K : Set S} {B : SlideFrame S d K}

variable (B) in
/-- The angles at which the cores meet the thin circles in the limit, off the arc: the top and the
bottom of the kept circle and the zeros of the sine on the circles off the pants. -/
def cornerAngles (l : Fin d) : Set ℝ :=
  if l = B.slid then ∅ else if l = B.kept then {π / 2, -(π / 2)} else {0, π}

variable (B) in
/-- **The limits of the crossings of the cores and the thin family**, off the arc. -/
def thinCorners : Set S :=
  ⋃ l, (fun θ => B.shell l (θ, 0)) '' cornerAngles B l

omit [CompactSpace S] in
/-- These are finitely many points. -/
theorem finite_thinCorners : (thinCorners B).Finite :=
  finite_iUnion fun l => by
    refine Set.Finite.image _ ?_
    unfold cornerAngles
    split_ifs <;> simp

variable {ν η : ℝ} (P : IsThinParam B ν η)
include P

/-- The thin slid curve is differentiable along the angle. -/
theorem differentiable_thinCurve :
    Differentiable ℝ fun u : ℝ => thinCurve B ν η (Circle.exp u) := fun u => by
  have h1 : DifferentiableAt ℝ (fun u : ℝ => roundCurve (B.shape.oldLeft + η)
      (B.shape.keptRight + η) (Circle.exp u)) u := by
    simp only [roundCurve, Circle.coe_exp]
    fun_prop
  exact DifferentiableAt.comp (g := profileMap (slidProfile B ν η))
    (f := fun u : ℝ => roundCurve (B.shape.oldLeft + η) (B.shape.keptRight + η) (Circle.exp u)) u
    (((contDiffOn_profileMap' P.contDiff_slidProfile).differentiableOn (by simp)
      _ (P.slidProfile_pos _)).differentiableAt
        ((isOpen_lt continuous_const
          (P.contDiff_slidProfile.continuous.comp Complex.continuous_re)).mem_nhds
            (P.slidProfile_pos _))) h1

/-- Over the old circle the thin slid circle is above it, except left of the band. -/
theorem lt_slid_of_ge {x : ℝ} (hx : x ∈ Icc B.shape.oldLeft B.shape.oldRight)
    (h : B.shape.oldRight + ν * η - 2 * thinSigma B ν ≤ x) :
    (x - B.shape.oldLeft) * (B.shape.oldRight - x) <
      (x - (B.shape.oldLeft + η)) * (B.shape.keptRight + η - x) * slidProfile B ν η x := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  have hη := P.η_pos; have := P.η_le; have hν := P.ν_pos
  have hνη : ν * η ≤ η := by nlinarith [P.ν_le]
  have hνη0 : 0 < ν * η := mul_pos hν hη
  have e : 2 * thinSigma B ν = oldWidth B * ν / 4 := by unfold thinSigma; ring
  have hW : oldWidth B * ν ≤ oldWidth B * (1 / 2) :=
    mul_le_mul_of_nonneg_left P.ν_le (by linarith)
  have H := P.isThinShape
  simp only [oldWidth, keptWidth] at b1 b2
  unfold oldWidth at e hW
  refine H.lt_mul_thinProfile ⟨by linarith, by linarith [hx.2, H.gap, H.right, H.pos]⟩
    (fun _ => ?_) (fun a => by linarith [hx.2, H.pos]) fun _ _ => ?_
  · -- the displaced circle is above the old one here
    have h2 : ν * ((B.shape.oldRight - B.shape.oldLeft) / 2) ≤ ν * (x - B.shape.oldLeft) :=
      mul_le_mul_of_nonneg_left (by linarith) hν.le
    have h3 : ν * (2 * (η * η)) < ν * ((B.shape.oldRight - B.shape.oldLeft) / 4 * η) := by
      refine mul_lt_mul_of_pos_left ?_ hν
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left
      (show -((B.shape.oldRight - B.shape.oldLeft) * ν / 4) + ν * η +
        ν * ((B.shape.oldRight - B.shape.oldLeft) / 2) ≤
          x - B.shape.oldRight + ν * (x - B.shape.oldLeft) by linarith) hη.le]
  · rw [mul_pow, Real.sq_sqrt hν.le]
    have h1 : B.shape.oldRight - x ≤ (B.shape.oldRight - B.shape.oldLeft) * ν / 4 := by linarith
    have ho : B.shape.oldRight - B.shape.oldLeft ≤ outWidth B := by unfold outWidth; linarith
    have hpos : 0 < outWidth B := by linarith
    calc (x - B.shape.oldLeft) * (B.shape.oldRight - x)
        ≤ outWidth B * ((B.shape.oldRight - B.shape.oldLeft) * ν / 4) :=
          mul_le_mul (by linarith [hx.2]) h1 (by linarith [hx.2]) hpos.le
      _ < ν * outWidth B ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left ho (mul_nonneg hν.le hpos.le),
            mul_pos hν (pow_pos hpos 2)]

/-- **The circles before a slide cross the thin family.** -/
theorem crosses_core_thinFamily : Crosses B.coreCurve (thinFamily B ν η) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hη := P.η_pos; have := P.η_le
  have hνη : ν * η ≤ η := by nlinarith [P.ν_le]
  have hνη0 : 0 < ν * η := mul_pos P.ν_pos hη
  have H := P.isThinShape
  have hcore := B.isSmoothEmbedding_coreCurve
  have hspec := thinFamilyAt_spec P (s := 1) ⟨zero_le_one, le_rfl⟩
  have hthin : IsCurveFamily (thinFamily B ν η) :=
    Diag.isCurveFamily_of_isSmoothEmbedding (fun l => (hspec.1 l).1) hspec.2
  intro i j s t hst
  by_cases hj : j = B.slid ∨ j = B.kept
  swap
  · rw [thinFamily_other B ν η (not_or.1 hj).1 (not_or.1 hj).2] at hst ⊢
    -- the middles of the bands are the cores, parametrised anew
    have hv : |((η, (0 : ℝ))).1| + |((η, (0 : ℝ))).2| < 1 := by simp [abs_of_pos hη, P.η_lt]
    have hb := B.isBandFamily_shell.isCircleSystem_waveGraph (v := 0) (by simp)
    have hwave := B.isBandFamily_shell.isCircleSystem_waveGraph hv
    refine im_conj_mul_ne_zero_symm (transverse_of_range_eq
      (hwave.isSmoothEmbedding_circleDescent j) (hb.isSmoothEmbedding_circleDescent i) (hcore i)
      (range_bandCurve_shell_zero i).symm (fun u v huv => ?_) hst.symm)
    exact (B.isBandFamily_shell.isTransverse_waveGraph hv (by simp) fun h =>
      hη.ne' (congrArg Prod.fst h)).velocity_circleDescent hwave hb j i u v huv
  -- a circle on the pants meets only the two cores there
  have hwin := ((range_subset_pants P).1 hj).2 (mem_range_self t)
  have hi : i = B.slid ∨ i = B.kept := by
    by_contra hi
    exact disjoint_left.1 ((range_subset_pants P (l := i)).2 hi).2
      (((range_subset_pants P (l := i)).2 hi).1.1 (mem_range_self s)) (hst ▸ hwin)
  -- transversality to a round circle with other ends
  have hround : ∀ {l r l' r' : ℝ}, l < r → l' < r' → range (roundCurve l r) ⊆ B.domain →
      range (roundCurve l' r') ⊆ B.domain → l ≠ l' → l ≠ r' → r ≠ l' → r ≠ r' →
      range (B.coreCurve i) = B.chart '' roundCircle l' r' → ∀ v,
      B.chart (roundCurve l r v) = B.coreCurve i s →
        (conj (velocity (B.coreCurve i) s) * velocity (B.chart ∘ roundCurve l r) v).im ≠ 0 :=
    fun {l r l' r'} hlr hlr' hsub hsub' n1 n2 n3 n4 hr v hv => im_conj_mul_ne_zero_symm
      (transverse_of_range_eq (isSmoothEmbedding_comp_roundCurve B.isDisc hlr hsub)
        (isSmoothEmbedding_comp_roundCurve B.isDisc hlr' hsub') (hcore i)
        (by rw [hr, range_comp, range_roundCurve hlr'])
        (fun u w huw => transverse_comp_roundCurve B.isDisc hlr hlr' hsub hsub' n1 n2 n3 n4 huw)
        hv)
  have hdom : ∀ {l r : ℝ}, l < r → l ∈ B.shape.axis (8 * B.δ) → r ∈ B.shape.axis (8 * B.δ) →
      range (roundCurve l r) ⊆ B.domain := fun hlr hl hr =>
    (B.range_roundCurve_subset_window hlr hl hr).trans B.window_subset
  have hold := hdom B.shape.old_lt (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
    (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
  have hkept := hdom B.shape.kept_lt (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
    (Or.inr ⟨by linarith, by linarith⟩)
  rcases hj with rfl | rfl
  swap
  · have hlt : B.shape.keptLeft + η / 2 < B.shape.keptRight + η / 2 := by linarith
    have hsub := hdom hlt (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
      (Or.inr ⟨by linarith, by linarith⟩)
    rw [thinFamily_kept] at hst ⊢
    rcases hi with rfl | rfl
    · exact hround hlt B.shape.old_lt hsub hold (by linarith) (by linarith) (by linarith)
        (by linarith) range_coreCurve_round.1 t hst.symm
    · exact hround hlt B.shape.kept_lt hsub hkept (by linarith) (by linarith) (by linarith)
        (by linarith) range_coreCurve_round.2 t hst.symm
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  have hne := hthin.velocity_ne_zero B.slid (Circle.exp θ)
  have hsmooth := hthin.contMDiff B.slid
  rw [thinFamily_slid] at hst hne hsmooth ⊢
  have hcurve : ∀ u, thinCurve B ν η u ∈ B.window := fun u =>
    P.range_thinCurve_subset (s := 1) ⟨zero_le_one, le_rfl⟩
      ⟨u, by simp [thinCurve, movingProfile, profileMap]⟩
  have hmem : ∀ u, (thinCurve B ν η u).im ^ 2 =
      ((thinCurve B ν η u).re - (B.shape.oldLeft + η)) *
        (B.shape.keptRight + η - (thinCurve B ν η u).re) *
          slidProfile B ν η (thinCurve B ν η u).re := fun u =>
    ((mem_range_profileCurve_iff (by linarith) (fun x _ => P.slidProfile_pos x) _).1 ⟨u, rfl⟩).2
  set z := thinCurve B ν η (Circle.exp θ)
  have hz : B.chart z ∈ range (B.coreCurve i) := ⟨s, hst⟩
  have heq : ∀ {p q : ℝ}, p < q → range (roundCurve p q) ⊆ B.domain →
      range (B.coreCurve i) = B.chart '' roundCircle p q →
      z.re ∈ Icc p q ∧ z.im ^ 2 = (z.re - p) * (q - z.re) := fun {p q} hpq hsub hr => by
    obtain ⟨w, hw, he⟩ := hr ▸ hz
    obtain rfl := B.isDisc.injOn (hsub (range_roundCurve hpq ▸ hw))
      (B.window_subset (hcurve _)) he
    have h0 := (roundForm_eq p q z).symm.trans hw
    exact ⟨mem_Icc_of_form_nonpos hpq.le h0.le, by linarith⟩
  rcases hi with rfl | rfl
  swap
  · obtain ⟨hI, him⟩ := heq B.shape.kept_lt hkept range_coreCurve_round.2
    have := P.lt_slid_of_kept (p := B.shape.keptLeft) (q := B.shape.keptRight) (by linarith)
      le_rfl (by linarith) hI
    linarith [hmem (Circle.exp θ)]
  obtain ⟨hI, him⟩ := heq B.shape.old_lt hold range_coreCurve_round.1
  have hleft : z.re < B.shape.oldRight + ν * η - 2 * thinSigma B ν := by
    by_contra! hle
    linarith [lt_slid_of_ge P hI hle, hmem (Circle.exp θ)]
  have hl1 : B.shape.oldLeft + η < B.shape.oldRight + ν * η := by linarith
  have hsub₁ := hdom hl1 (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
    (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
  have hd := differentiable_thinCurve P
  refine im_conj_velocity_ne_zero_of_form B.isDisc (B.window_subset (hcurve _)) hsmooth (hd θ)
    hl1 (((Complex.continuous_re.comp hd.continuous).continuousAt.eventually
      (eventually_lt_nhds hleft)).mono fun u hu => ?_) hne fun v hv _ => ?_
  · show roundForm _ _ _ = 0
    rw [roundForm_eq, hmem]
    have := H.mul_thinProfile_of_le (h := √ν * outWidth B) hu.le
    simp only [comp_apply] at this
    unfold slidProfile
    linarith
  · exact hround hl1 B.shape.old_lt hsub₁ hold (by linarith) (by linarith) (by linarith)
      (by linarith) range_coreCurve_round.1 v (hv.trans hst.symm)

end FarFloer.Signs

end
