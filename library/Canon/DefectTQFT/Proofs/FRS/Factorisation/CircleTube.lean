/-
The tube over a circle that is cut, in a connecting manifold.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Carried
import Canon.Lemmas.CGP.UnitBall.Ball
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleTube.Band
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation

/-!
# The tube over a circle that is cut

In a connecting manifold the circle of a collar, in the slice `t = 0`, has an oriented tube framed
by the sheet: the point `(φ, w)` lies over the height `r a / 2` of the collar at `t = η √h`, where
`(a, η)` is `w` shrunk into the disc of radius `1 / 2`.

## Main definitions

* `DefectTQFT.FRS.circlePoint`: the point of `X × ℝ`.

## Main results

* `DefectTQFT.FRS.exists_circleTube`: the tube.
-/

open CategoryTheory Set Filter DGGPR
open RibbonGraphB (spaceOrientation)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The point of `X × ℝ` of the point `p` of the solid torus over a collar `f` of width `r`. -/
def circlePoint (f : ℝ × ℝ × ℝ → X.carrier) (r : ℝ) (h : X.carrier → ℝ) (p : Circle × ℂ) :
    X.carrier × ℝ :=
  (f (bandPoint r p.1 (discPoint p.2.re p.2.im).1),
    (discPoint p.2.re p.2.im).2 * √(h (f (bandPoint r p.1 (discPoint p.2.re p.2.im).1))))

variable {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {D : Double X}

/-- The points of the tube lie over the open region. -/
theorem circlePoint_mem (hf : IsCircleCollar X f r) (p : Circle × ℂ) :
    (circlePoint f r D.height p).2 ^ 2 < D.height (circlePoint f r D.height p).1 := by
  set d := discPoint p.2.re p.2.im
  have hd := abs_discPoint_lt p.2.re p.2.im
  set x := f (bandPoint r p.1 d.1)
  have hx : x ∈ (𝓡∂ 2).interior X.carrier := hf.interior (mem_image_of_mem f
    (bandPoint_mem hf.width (Circle.norm_coe p.1) (by linarith [hd.1])))
  have hpos : 0 < D.height x := (D.isBoundaryDefining.nonneg x).lt_of_ne' fun h0 =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
      ((D.isBoundaryDefining.eq_zero_iff _).1 h0)
  show (d.2 * √(D.height x)) ^ 2 < D.height x
  rw [mul_pow, Real.sq_sqrt hpos.le]
  have : d.2 ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg d.2, hd.2]
  nlinarith

/-- Two points over one point of the region are one. -/
theorem circlePoint_injective (hf : IsCircleCollar X f r) :
    Function.Injective (circlePoint f r D.height) := by
  rintro ⟨φ, w⟩ ⟨φ', w'⟩ h
  set d := discPoint w.re w.im
  set d' := discPoint w'.re w'.im
  have hd := abs_discPoint_lt w.re w.im
  have hd' := abs_discPoint_lt w'.re w'.im
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [circlePoint] at h1 h2
  have hb := hf.injOn (bandPoint_mem hf.width (Circle.norm_coe φ) (by linarith [hd.1]))
    (bandPoint_mem hf.width (Circle.norm_coe φ') (by linarith [hd'.1])) h1
  simp only [bandPoint, Prod.mk.injEq] at hb
  obtain ⟨hre, him, hz⟩ := hb
  have hr := hf.width
  have ha : d.1 = d'.1 := mul_left_cancel₀ (by linarith [hr.1] : r / 2 ≠ 0) hz
  have hR : 0 < √(1 - (r / 2 * d'.1) ^ 2) := Real.sqrt_pos.2 (by
    have h' : |r / 2 * d'.1| < 1 := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < r / 2)]
      nlinarith [abs_nonneg d'.1, hd'.1]
    rw [← sq_abs]
    nlinarith [abs_nonneg (r / 2 * d'.1)])
  rw [ha] at hre him
  have hφ : φ = φ' := Subtype.ext (Complex.ext (mul_left_cancel₀ hR.ne' hre)
    (mul_left_cancel₀ hR.ne' him))
  subst hφ
  rw [ha] at h2
  have hh : 0 < √(D.height (f (bandPoint r φ d'.1))) := by
    refine Real.sqrt_pos.2 (lt_of_le_of_lt
      (sq_nonneg (circlePoint f r D.height (φ, w')).2) ?_)
    exact circlePoint_mem (D := D) hf (φ, w')
  have he : d.2 = d'.2 := mul_right_cancel₀ hh.ne' h2
  have := discPoint_injective (a₁ := (w.re, w.im)) (a₂ := (w'.re, w'.im)) (Prod.ext ha he)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 this
  exact Prod.ext rfl (Complex.ext e1 e2)

/-- In the angle and the coordinates across it the point is smooth, with invertible differential
which preserves orientation. -/
theorem circlePoint_space (hf : IsCircleCollar X f r) (q : ℝ × ℝ × ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ × ℝ => circlePoint f r D.height (Circle.exp p.1, ⟨p.2.1, p.2.2⟩)) q ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (X.orientation.prod realLine)
        (fun p : ℝ × ℝ × ℝ => circlePoint f r D.height (Circle.exp p.1, ⟨p.2.1, p.2.2⟩)) q := by
  set F : ℝ × ℝ → X.carrier :=
    fun p => f (bandPoint r (Complex.exp (p.1 * Complex.I)) p.2) with hF
  set S : ℝ × ℝ × ℝ → X.carrier × ℝ := fun p => (F (p.1, p.2.1), p.2.2) with hS
  set Λ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, (discPoint p.2.1 p.2.2).1,
    (discPoint p.2.1 p.2.2).2 * √(D.height (F (p.1, (discPoint p.2.1 p.2.2).1)))) with hΛ
  have he : (fun p : ℝ × ℝ × ℝ => circlePoint f r D.height (Circle.exp p.1, ⟨p.2.1, p.2.2⟩)) =
      S ∘ Λ := funext fun p => by
    simp [circlePoint, hS, hΛ, hF, Circle.coe_exp]
  rw [he]
  set x := q.2.1
  set y := q.2.2
  set d := discPoint x y
  have hd := abs_discPoint_lt x y
  have hband : |(q.1, d.1).2| < 2 := by linarith [hd.1]
  have hFs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ F (q.1, d.1) := contMDiffAt_band hf hband
  have hSs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ S (Λ q) :=
    (hFs.comp (Λ q) (contMDiffAt_iff_contDiffAt.2
      (contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd)))).prodMk
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_snd.comp _ contDiffAt_snd))
  have hx : F (q.1, d.1) ∈ (𝓡∂ 2).interior X.carrier := hf.interior (mem_image_of_mem f
    (bandPoint_mem hf.width (Complex.norm_exp_ofReal_mul_I _) hband))
  have hpos : 0 < D.height (F (q.1, d.1)) := (D.isBoundaryDefining.nonneg _).lt_of_ne' fun h0 =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hx
      ((D.isBoundaryDefining.eq_zero_iff _).1 h0)
  set H : ℝ × ℝ → ℝ := fun p => √(D.height (F p))
  have hH : ContDiffAt ℝ ∞ H (q.1, d.1) := by
    refine ContDiffAt.sqrt ?_ hpos.ne'
    exact contMDiffAt_iff_contDiffAt.1 ((D.isBoundaryDefining.contMDiff _).comp _ hFs)
  have hdisc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => discPoint p.2.1 p.2.2) q :=
    (contDiff_discPoint.comp (contDiff_fst.comp contDiff_snd |>.prodMk
      (contDiff_snd.comp contDiff_snd))).contDiffAt
  have hΛs : ContDiffAt ℝ ∞ Λ q :=
    contDiffAt_fst.prodMk ((contDiffAt_fst.comp q hdisc).prodMk ((contDiffAt_snd.comp q hdisc).mul
      (ContDiffAt.comp (g := H) q hH (contDiffAt_fst.prodMk (contDiffAt_fst.comp q hdisc)))))
  refine ⟨hSs.comp q (contMDiffAt_iff_contDiffAt.2 hΛs), ?_⟩
  -- the slab
  have hSd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) S (Λ q)
      (((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F (q.1, d.1)).comp
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) :=
    (HasMFDerivAt.comp (g := F) (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (Λ q)
      (hFs.mdifferentiableAt (by simp)).hasMFDerivAt
      (hasMFDerivAt_iff_hasFDerivAt.2
        (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ hasFDerivAt_snd)))).prodMk
      ((hasMFDerivAt_iff_hasFDerivAt (f := fun p : ℝ × ℝ × ℝ => p.2.2)).2
        (hasFDerivAt_snd.comp (Λ q) hasFDerivAt_snd))
  have hSp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (X.orientation.prod realLine) S (Λ q) := by
    refine preservesAt_slab (u := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F (q.1, d.1) (1, 0))
      (v := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F (q.1, d.1) (0, 1)) (a := 0) (b := 0)
      (hf.isPositivePair_band hband) one_pos ?_ ?_ ?_ <;> rw [hSd.mfderiv]
    · rfl
    · rfl
    · refine Prod.ext ?_ rfl
      show (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F (q.1, d.1) (0, 0) : EuclideanSpace ℝ (Fin 2)) = _
      exact (map_zero _).trans ((add_zero (0 : EuclideanSpace ℝ (Fin 2))).symm.trans
        (congrArg₂ (· + ·) (zero_smul ℝ _).symm (zero_smul ℝ _).symm))
  -- the shrinking
  have hΛd : DifferentiableAt ℝ Λ q := hΛs.differentiableAt (by simp)
  have hΛp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) Λ q := by
    refine RibbonGraphB.preservesAt_space_of_det3_pos ?_
    have hfst : ∀ v : ℝ × ℝ × ℝ, (fderiv ℝ Λ q v).1 = v.1 := fun v => by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1)
          ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (fderiv ℝ Λ q)) q :=
        HasFDerivAt.comp (g := Prod.fst) (f := Λ) q hasFDerivAt_fst hΛd.hasFDerivAt
      exact congrArg (fun L => L v) (h1.unique hasFDerivAt_fst)
    have hcurve : ∀ v : ℝ × ℝ × ℝ, v.1 = 0 →
        HasDerivAt (fun t : ℝ => Λ (q + t • v)) (fderiv ℝ Λ q v) 0 := fun v _ => by
      have h1 : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
      exact hΛd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    have hHd := (hH.differentiableAt (by simp)).hasFDerivAt
    set L := fderiv ℝ H (q.1, d.1)
    -- along a line across the circle
    have hline : ∀ a b : ℝ, ∀ d₁ d₂ : ℝ,
        HasDerivAt (fun t => (discPoint (x + t * a) (y + t * b)).1) d₁ 0 →
        HasDerivAt (fun t => (discPoint (x + t * a) (y + t * b)).2) d₂ 0 →
        fderiv ℝ Λ q (0, a, b) = (0, d₁, d₂ * H (q.1, d.1) + d.2 * L (0, d₁)) := by
      intro a b d₁ d₂ h1 h2
      refine (hcurve (0, a, b) rfl).unique ?_
      have e : (fun t : ℝ => Λ (q + t • ((0, a, b) : ℝ × ℝ × ℝ))) = fun t =>
          (q.1, (discPoint (x + t * a) (y + t * b)).1, (discPoint (x + t * a) (y + t * b)).2 *
            H (q.1, (discPoint (x + t * a) (y + t * b)).1)) := funext fun t => by
        simp [hΛ, H, x, y]
      rw [e]
      refine (hasDerivAt_const (0 : ℝ) q.1).prodMk (h1.prodMk ?_)
      have h3 : HasDerivAt (fun t => H (q.1, (discPoint (x + t * a) (y + t * b)).1))
          (L (0, d₁)) 0 := by
        refine HasFDerivAt.comp_hasDerivAt (l := H)
          (f := fun t : ℝ => (q.1, (discPoint (x + t * a) (y + t * b)).1)) (0 : ℝ) ?_
          ((hasDerivAt_const (0 : ℝ) q.1).prodMk h1)
        simpa [d] using hHd
      simpa [d, Pi.mul_def] using h2.mul h3
    have hg1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => (discPoint p.1 p.2).1) (x, y) :=
      (contDiff_fst.comp contDiff_discPoint).differentiable (by simp) _
    have hg2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => (discPoint p.1 p.2).2) (x, y) :=
      (contDiff_snd.comp contDiff_discPoint).differentiable (by simp) _
    have hdx : ∀ g : ℝ × ℝ → ℝ, DifferentiableAt ℝ g (x, y) →
        HasDerivAt (fun t => g (x + t * 1, y + t * 0)) (deriv (fun t => g (t, y)) x) 0 ∧
        HasDerivAt (fun t => g (x + t * 0, y + t * 1)) (deriv (fun t => g (x, t)) y) 0 :=
      fun g hg => by
        have a1 : DifferentiableAt ℝ (fun t => g (t, y)) x :=
          hg.comp x (differentiableAt_id.prodMk (differentiableAt_const y))
        have a2 : DifferentiableAt ℝ (fun t => g (x, t)) y :=
          hg.comp y ((differentiableAt_const x).prodMk differentiableAt_id)
        constructor
        · simpa [Function.comp_def] using a1.hasDerivAt.scomp_of_eq (0 : ℝ)
            (((hasDerivAt_id (0 : ℝ)).mul_const 1).const_add x) (by simp)
        · simpa [Function.comp_def] using a2.hasDerivAt.scomp_of_eq (0 : ℝ)
            (((hasDerivAt_id (0 : ℝ)).mul_const 1).const_add y) (by simp)
    rw [hline 1 0 _ _ (hdx _ hg1).1 (hdx _ hg2).1, hline 0 1 _ _ (hdx _ hg1).2 (hdx _ hg2).2]
    have h11 := hfst (1, 0, 0)
    generalize fderiv ℝ Λ q (1, 0, 0) = w at h11 ⊢
    obtain ⟨u₁, u₂, u₃⟩ := w
    obtain rfl : u₁ = 1 := h11
    set l := L (0, deriv (fun t => (discPoint t y).1) x)
    set l' := L (0, deriv (fun t => (discPoint x t).1) y)
    have hlin : deriv (fun t => (discPoint x t).1) y * l =
        deriv (fun t => (discPoint t y).1) x * l' := by
      simp only [l, l', ← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_zero]
      rw [smul_eq_mul, smul_eq_mul, mul_comm]
    have hdet := mul_pos (Real.sqrt_pos.2 hpos) (det_discPoint_pos x y)
    simp only [RibbonGraphB.det3]
    refine lt_of_lt_of_eq hdet ?_
    linear_combination d.2 * hlin
  exact hSp.comp hΛp hSd.mdifferentiableAt
    (contMDiffAt_iff_contDiffAt.2 hΛs |>.mdifferentiableAt (by simp))

/-- **The tube over the circle.** -/
theorem exists_circleTube [RightRigidCategory C] (hf : IsCircleCollar X f r)
    {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
    {e : W.carrier → X.carrier × ℝ} (he : D.IsConnectingManifold W e) :
    ∃ τ : Circle × ℂ → W.carrier,
      (∀ p, e (τ p) = circlePoint f r D.height p) ∧
      (∀ p, (𝓡∂ (2 + 1)).IsInteriorPoint (τ p)) ∧
      Canon.IsFramedLinkTubes W.toOther.orientation
        fun _ : Fin 1 => fun p => W.toOtherPoint (τ p) := by
  choose τ hτ using fun p => show ∃ z, e z = circlePoint f r D.height p from
    (he.range_eq.symm ▸ (circlePoint_mem hf p).le : circlePoint f r D.height p ∈ range e)
  have hint : ∀ p, (𝓡∂ (2 + 1)).IsInteriorPoint (τ p) := fun p =>
    he.isInteriorPoint_of_sq_lt (by rw [hτ]; exact circlePoint_mem hf p)
  set c : ℝ × ℝ × ℝ → Circle × ℂ := fun p => (Circle.exp p.1, ⟨p.2.1, p.2.2⟩)
  have hψ : ∀ q, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (τ ∘ c) q ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        W.orientation (τ ∘ c) q := by
    intro q
    obtain ⟨hG, hGp⟩ := circlePoint_space (D := D) hf q
    have hloc := IsFitted.isLocalDiffeomorphAt_of_interior he (hint (c q))
    have hsrc : hloc.localInverse.source ∈ 𝓝 (circlePoint f r D.height (c q)) :=
      hτ (c q) ▸ hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source
    have hev : τ ∘ c =ᶠ[𝓝 q] hloc.localInverse ∘ fun p => circlePoint f r D.height (c p) := by
      filter_upwards [hG.continuousAt.preimage_mem_nhds hsrc] with t ht
      exact he.injective ((hτ (c t)).trans (hloc.localInverse_right_inv ht).symm)
    have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (τ ∘ c) q :=
      ((hloc.localInverse.contMDiffOn_toFun.contMDiffAt hsrc).comp q hG).congr_of_eventuallyEq hev
    refine ⟨hs, ?_⟩
    have hcomp : (fun p => circlePoint f r D.height (c p)) = e ∘ (τ ∘ c) :=
      funext fun p => (hτ (c p)).symm
    change (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt _
      (fun p => circlePoint f r D.height (c p)) q at hGp
    rw [hcomp] at hGp
    obtain ⟨A, hA, -⟩ := id hGp
    have hd : ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (e ∘ (τ ∘ c)) q v :
        EuclideanSpace ℝ (Fin 2) × ℝ) = mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e
          ((τ ∘ c) q) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (τ ∘ c) q v) := fun v =>
      mfderiv_comp_apply q (he.contMDiff.mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp)) v
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (τ ∘ c) q) :=
      fun v v' hv => A.injective (by rw [hA, hA, hd, hd, hv])
    have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (τ ∘ c) q) :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
        (f := (show ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) from
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (τ ∘ c) q).toLinearMap)).1 hinj⟩
    refine (Manifold.Orientation.preservesAt_or_neg _ _ hbij).resolve_right fun hn => ?_
    exact hGp.not_neg ((Manifold.Orientation.preservesAt_neg_neg_iff.2 (he.preserves _)).comp hn
      (he.contMDiff.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)))
  -- read on the solid torus
  set L : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ := ⇑Knot.coords3
  have hLs : ∀ v, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ L v := fun v =>
    Knot.coords3.contMDiff v
  have hLp : ∀ v, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) L v :=
    CGP.UnitBall.preserves_coords3
  have hWp : ∀ v, (Manifold.Orientation.euclidean 3).PreservesAt W.orientation ((τ ∘ c) ∘ L) v :=
    fun v => (hψ (L v)).2.comp (hLp v) ((hψ (L v)).1.mdifferentiableAt (by simp))
      ((hLs v).mdifferentiableAt (by simp))
  have hdiff : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ ((τ ∘ c) ∘ L) v := fun v =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun u => (hψ (L u)).1.comp u (hLs u))
      (by obtain ⟨A, hA, -⟩ := hWp v; exact (funext hA : ⇑A = _) ▸ A.bijective)
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ τ := fun p => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
    have hp : Canon.solidTorusCoord !₂[t, p.2.re, p.2.im] = p :=
      Prod.ext (by simp [Canon.solidTorusCoord, ht]) (Complex.ext (by simp [Canon.solidTorusCoord])
        (by simp [Canon.solidTorusCoord]))
    rw [← hp]
    exact (Canon.TubeGluing.isLocalDiffeomorph_solidTorusCoord _).of_comp_right (hdiff _)
  have hl' : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Canon.collarModel 2) ∞
      fun p => W.toOtherPoint (τ p) := fun p =>
    (hl p).comp _ _ (W.toOtherDiffeomorph.isLocalDiffeomorph _)
  have hinjτ : Function.Injective fun p => W.toOtherPoint (τ p) := fun p p' h =>
    circlePoint_injective hf ((hτ p).symm.trans ((congrArg e (W.toOtherPoint.injective h)).trans
      (hτ p')))
  refine ⟨τ, hτ, hint, fun _ => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij,
    inferInstance⟩
  refine Canon.IsOrientedTube.of_preservesOrientationAt
    (hl'.isLocalHomeomorph.isOpenEmbedding_of_injective hinjτ) hl' rfl fun v => ?_
  show Canon.PreservesOrientationAt _ _ (W.toOtherDiffeomorph ∘ ((τ ∘ c) ∘ L)) v
  rw [← Manifold.Orientation.toOther_euclidean]
  refine (Manifold.Orientation.preservesAt_iff_other (Manifold.Orientation.euclidean 3)
    (BordismB.OverCollarModel.orientation W.carrier W.orientation)
    (W.toOtherDiffeomorph ∘ ((τ ∘ c) ∘ L)) v).1 ?_
  exact (Manifold.ModelChange.preserves_equiv (BordismB.contMDiffOn_collarHomeomorph_symm 1)
      (BordismB.contMDiffOn_collarHomeomorph_symm_symm 1) W.orientation _).comp (hWp v)
    (W.toOtherDiffeomorph.mdifferentiable (by simp) _) ((hdiff v).mdifferentiableAt (by simp))

end DefectTQFT.FRS

end
