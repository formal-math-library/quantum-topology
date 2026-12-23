/-
The two tubes of a surgery along a circle to cut along, read in the sheet.
-/
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.BentColours
import Canon.DefectTQFT.Proofs.FRS.Transport.Cobordism
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandLine

/-!
# Reading the tubes in the sheet

A point of the old tube is named by its angle and the two coordinates across it.  Over the level
zero these are the angle and the height of the band, and the second direction across is the
vertical of the sheet.  The surgery carries such a point off the core to the point of the new tube
which the exchange of the circles names, and the vectors along with it.

## Main definitions

* `DefectTQFT.FRS.tubeCoord τ`, `DefectTQFT.FRS.readCoord f r h`: the coordinates of the old tube
  and their reading in `X × ℝ`.
* `DefectTQFT.FRS.exchangeCoord`: the exchange of the circles in these coordinates.

## Main results

* `DefectTQFT.FRS.eq_pushPoint_tubeCoord`: a point of a filling is known from its reading.
* `DefectTQFT.FRS.map_carry_pushPoint`: what it becomes in the new tube.
-/

open CategoryTheory MonoidalCategory MonObj BordismB DGGPR RibbonGraphB Set Filter Real Manifold
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The old tube in its angle and the coordinates across it. -/
def tubeCoord {α : Type*} (τ : Circle × ℂ → α) (q : ℝ × ℝ × ℝ) : α :=
  τ (Circle.exp q.1, ⟨q.2.1, q.2.2⟩)

/-- The exchange of the circles in these coordinates. -/
def exchangeCoord (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  exchangePlace (q.1, ⟨q.2.1, q.2.2⟩)

theorem exchangeCoord_of_pos (φ : ℝ) {x : ℝ} (hx : 0 < x) :
    exchangeCoord (φ, x, 0) = (0, x * cos φ, x * sin φ) := by
  have hn : (⟨x, 0⟩ : ℂ) = (x : ℂ) := rfl
  rw [exchangeCoord, exchangePlace, arcAngle_eq_arg (by rw [hn]; simpa using hx.ne')
    le_rfl, hn, Complex.arg_ofReal_of_nonneg hx.le, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx]

theorem exchangeCoord_of_neg (φ : ℝ) {x : ℝ} (hx : x < 0) :
    exchangeCoord (φ, x, 0) = (π, -x * cos φ, -x * sin φ) := by
  have hn : (⟨x, 0⟩ : ℂ) = (x : ℂ) := rfl
  rw [exchangeCoord, exchangePlace, arcAngle_eq_arg (by rw [hn]; simpa using hx.ne)
    le_rfl, hn, Complex.arg_ofReal_of_neg hx, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg hx]

theorem differentiableAt_exchangeCoord (φ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ exchangeCoord (φ, x, 0) := by
  have hw : -Complex.I * (⟨x, 0⟩ : ℂ) ∈ Complex.slitPlane := Or.inr (by simp [hx])
  exact ((contDiffAt_exchangePlace (q := (φ, ⟨x, 0⟩)) hw).comp (φ, x, (0 : ℝ))
    (contDiff_fst.prodMk ((Complex.equivRealProdCLM.symm.contDiff).comp
      contDiff_snd)).contDiffAt).differentiableAt (by simp)

/-- Across the level the exchange turns along the new core. -/
theorem fderiv_exchangeCoord_up (φ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    fderiv ℝ exchangeCoord (φ, x, 0) (0, 0, 1) = (1 / x, 0, 0) := by
  have h1 := (differentiableAt_exchangeCoord φ hx).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (f := fun t : ℝ => (φ, x, t))
    ((hasDerivAt_const 0 φ).prodMk ((hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0)))
  refine h1.unique ?_
  have hw : HasDerivAt (fun t => (⟨x, t⟩ : ℂ)) Complex.I 0 := by
    refine ((((hasDerivAt_id' (0 : ℝ)).smul_const Complex.I).const_add (x : ℂ)).congr_deriv
      (one_smul _ _)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    apply Complex.ext <;> simp
  have hs : -Complex.I * (⟨x, 0⟩ : ℂ) ∈ Complex.slitPlane := Or.inr (by simp [hx])
  have hn : HasDerivAt (fun t => ‖(⟨x, t⟩ : ℂ)‖) 0 0 := by
    simp only [Complex.norm_eq_sqrt_sq_add_sq]
    refine (((hasDerivAt_pow 2 (0 : ℝ)).const_add (x ^ 2)).sqrt (by simp [hx])).congr_deriv ?_
    simp
  refine ((hasDerivAt_arcAngle hw hs).prodMk
    ((hn.mul_const (cos φ)).prodMk (hn.mul_const (sin φ)))).congr_deriv ?_
  refine Prod.ext ?_ (Prod.ext (zero_mul _) (zero_mul _))
  show (Complex.I / (⟨x, 0⟩ : ℂ)).im = 1 / x
  rw [show (⟨x, 0⟩ : ℂ) = (x : ℂ) from rfl, Complex.div_ofReal_im, Complex.I_im]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {D : Double X}

/-- The old tube in these coordinates, read in `X × ℝ`. -/
def readCoord (f : ℝ × ℝ × ℝ → X.carrier) (r : ℝ) (h : X.carrier → ℝ) (q : ℝ × ℝ × ℝ) :
    X.carrier × ℝ :=
  circlePoint f r h (Circle.exp q.1, ⟨q.2.1, q.2.2⟩)

theorem readCoord_fst (h : X.carrier → ℝ) (φ x y : ℝ) :
    (readCoord f r h (φ, x, y)).1 = bandLine f r φ (discPoint x y).1 := by
  show f (bandPoint r _ _) = f (annulusPoint φ _)
  rw [bandPoint, annulusPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

theorem readCoord_level_zero (h : X.carrier → ℝ) (φ x : ℝ) :
    readCoord f r h (φ, x, 0) = (bandLine f r φ (ringHeight x), 0) := by
  refine Prod.ext ?_ (by simp [readCoord, circlePoint, discPoint])
  rw [readCoord_fst]
  simp [discPoint, ringHeight]

theorem mdifferentiableAt_readCoord (hf : IsCircleCollar X f r) (q : ℝ × ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readCoord f r D.height) q :=
  (circlePoint_space hf q).1.mdifferentiableAt (by simp)

/-- Across the level the reading is vertical. -/
theorem exists_mfderiv_readCoord_up (hf : IsCircleCollar X f r) (φ x : ℝ) :
    ∃ κ > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readCoord f r D.height)
      (φ, x, 0) (0, 0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, κ) := by
  set G := fun t : ℝ => readCoord f r D.height (φ, x, t)
  have hx : 0 < D.height (bandLine f r φ (ringHeight x)) := by
    have h : (readCoord f r D.height (φ, x, 0)).2 ^ 2 <
        D.height (readCoord f r D.height (φ, x, 0)).1 := circlePoint_mem hf _
    rw [readCoord_level_zero] at h
    simpa using h
  set q : ℝ × ℝ × ℝ := (φ, x, 0)
  have hc : HasDerivAt (fun t : ℝ => (φ, x, t)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 φ).prodMk ((hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0))
  have hG := ((mdifferentiableAt_readCoord (D := D) hf q).hasMFDerivAt.comp
    (f := fun t : ℝ => (φ, x, t)) (0 : ℝ) hc.hasFDerivAt.hasMFDerivAt)
  have hd : ∀ t : ℝ, 0 < 1 + x ^ 2 + t ^ 2 := fun t => by positivity
  -- the height of the disc point is stationary on the level
  have h1 : HasDerivAt (fun t => (discPoint x t).1) 0 0 := by
    refine ((hasDerivAt_const (0 : ℝ) x).div
      ((((hasDerivAt_pow 2 (0 : ℝ)).const_add (1 + x ^ 2)).sqrt (hd 0).ne').const_mul 2)
      (by positivity)).congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun t => (discPoint x t).2) (1 / (2 * √(1 + x ^ 2))) 0 := by
    refine ((hasDerivAt_id' (0 : ℝ)).div
      ((((hasDerivAt_pow 2 (0 : ℝ)).const_add (1 + x ^ 2)).sqrt (hd 0).ne').const_mul 2)
      (by positivity)).congr_deriv ?_
    simp
    field_simp
  have hfst : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => (G t).1) 0 0 := by
    have hb : |(φ, (discPoint x 0).1).2| < 2 := by
      show |(discPoint x 0).1| < 2
      linarith [(abs_discPoint_lt x 0).1]
    have hL : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (bandLine f r φ) (discPoint x 0).1 :=
      (((contMDiffAt_band hf hb).comp (discPoint x 0).1 (contMDiffAt_iff_contDiffAt.2
        (contDiffAt_const.prodMk contDiffAt_id))).congr_of_eventuallyEq
        (Eventually.of_forall fun a => by
          show f (annulusPoint φ _) = f (bandPoint r _ _)
          rw [bandPoint, annulusPoint, Complex.exp_ofReal_mul_I_re,
            Complex.exp_ofReal_mul_I_im])).mdifferentiableAt (by simp)
    have h := hL.hasMFDerivAt.comp (0 : ℝ) h1.hasFDerivAt.hasMFDerivAt
    refine (h.congr_of_eventuallyEq
      (Eventually.of_forall fun t => readCoord_fst _ φ x t)).congr_mfderiv ?_
    rw [show ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) = 0 by ext; simp]
    exact ContinuousLinearMap.comp_zero _
  have hsnd : HasDerivAt (fun t => (G t).2)
      (1 / (2 * √(1 + x ^ 2)) * √(D.height (bandLine f r φ (ringHeight x)))) 0 := by
    have hh : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (D.height ∘ fun t => (G t).1) 0
        ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) D.height (G 0).1).comp 0) :=
      ((D.isBoundaryDefining.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hfst
    have hh' : HasDerivAt (fun t => D.height (G t).1) 0 0 := by
      have h0 : HasFDerivAt (fun t => D.height (G t).1) (0 : ℝ →L[ℝ] ℝ) 0 :=
        hasMFDerivAt_iff_hasFDerivAt.1 (hh.congr_mfderiv (ContinuousLinearMap.comp_zero _))
      exact h0.hasDerivAt.congr_deriv (by simp)
    have e0 : (G 0).1 = bandLine f r φ (ringHeight x) := by
      show (readCoord f r D.height (φ, x, 0)).1 = _
      rw [readCoord_level_zero]
    have h := h2.mul (hh'.sqrt (by rw [e0]; exact hx.ne'))
    refine h.congr_deriv ?_
    rw [e0, zero_div, mul_zero, add_zero]
  refine ⟨1 / (2 * √(1 + x ^ 2)) * √(D.height (bandLine f r φ (ringHeight x))),
    mul_pos (by positivity) (Real.sqrt_pos.2 hx), ?_⟩
  have hP := hfst.prodMk hsnd.hasFDerivAt.hasMFDerivAt
  have e := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L 1)
    (hG.mfderiv.symm.trans hP.mfderiv)
  refine (congrArg _ (one_smul ℝ ((0, 0, 1) : ℝ × ℝ × ℝ)).symm).trans (e.trans ?_)
  exact Prod.ext rfl (one_smul ℝ _)

variable [RightRigidCategory C] {M : DecoratedCobordism DecoratedSurface.empty D.surface}
  {e : M.toBordismB.carrier → X.carrier × ℝ} {τ : Circle × ℂ → M.toBordismB.carrier}

/-- The old tube in its coordinates is read by `readCoord`, and is differentiable. -/
theorem mdifferentiableAt_tubeCoord (hf : IsCircleCollar X f r)
    (he : D.IsConnectingManifold M.toBordismB e)
    (hτ : ∀ p, e (τ p) = circlePoint f r D.height p) (q : ℝ × ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubeCoord τ) q := by
  have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (tubeCoord τ q) := by
    refine he.isInteriorPoint_of_sq_lt ?_
    rw [tubeCoord, hτ]
    exact circlePoint_mem hf _
  have hloc := IsFitted.isLocalDiffeomorphAt_of_interior he hint
  have hsrc : hloc.localInverse.source ∈ 𝓝 (readCoord f r D.height q) :=
    (show e (tubeCoord τ q) = readCoord f r D.height q from hτ _) ▸
      hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source
  refine (((hloc.localInverse.contMDiffOn_toFun.contMDiffAt hsrc).mdifferentiableAt (by simp)).comp
    q (mdifferentiableAt_readCoord hf q)).congr_of_eventuallyEq ?_
  filter_upwards [(circlePoint_space hf q).1.continuousAt.preimage_mem_nhds hsrc] with t ht
  exact he.injective ((hτ _).trans (hloc.localInverse_right_inv ht).symm)

/-- **A point of a filling is known from its reading.** -/
theorem eq_pushPoint_tubeCoord (hf : IsCircleCollar X f r)
    (he : D.IsConnectingManifold M.toBordismB e)
    (hτ : ∀ p, e (τ p) = circlePoint f r D.height p)
    (z : Σ x : M.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × C)
    (q v w : ℝ × ℝ × ℝ) (c : C)
    (hz : (⟨e z.1, mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) =
      ⟨readCoord f r D.height q,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readCoord f r D.height) q v,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readCoord f r D.height) q w, c⟩) :
    z = pushPoint (tubeCoord τ) (q, v, w, c) := by
  obtain ⟨x, a, b, c'⟩ := z
  have hx : e x = readCoord f r D.height q := congrArg Sigma.fst hz
  obtain rfl : x = tubeCoord τ q := he.injective (hx.trans (hτ _).symm)
  obtain ⟨L, hL, -⟩ := id (he.preserves (tubeCoord τ q))
  have hcomp : ∀ u, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readCoord f r D.height) q u :
      EuclideanSpace ℝ (Fin 2) × ℝ) = mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e
        (tubeCoord τ q) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubeCoord τ) q u) := fun u => by
    rw [show readCoord f r D.height = e ∘ tubeCoord τ from funext fun t => (hτ _).symm]
    exact mfderiv_comp_apply q (he.contMDiff.mdifferentiableAt (by simp))
      (mdifferentiableAt_tubeCoord hf he hτ q) u
  have h1 := congrArg (fun p : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
    TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C => (p.2.1 : EuclideanSpace ℝ (Fin 2) × ℝ)) hz
  have h2 := congrArg (fun p : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
    TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C => (p.2.2.1 : EuclideanSpace ℝ (Fin 2) × ℝ)) hz
  have h3 : c' = c := congrArg (fun p : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
    TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C => p.2.2.2) hz
  subst h3
  refine DGGPR.figurePoint_ext rfl (L.injective ?_) (L.injective ?_) _ <;> rw [hL, hL]
  exacts [h1.trans (hcomp v), h2.trans (hcomp w)]

/-- The surgery in the coordinates of the two tubes. -/
theorem carry_tubeCoord (Sg : RT.TubeSurgery M.toBordismB τ) {q : ℝ × ℝ × ℝ} (hq : q.2 ≠ 0) :
    Sg.carry (tubeCoord τ q) = tubePlace Sg (exchangeCoord q) := by
  have h : (⟨q.2.1, q.2.2⟩ : ℂ) ≠ 0 := fun h =>
    hq (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  rw [tubeCoord, Sg.carry_tube _ _ h, exchangeCircles_eq (q := (q.1, ⟨q.2.1, q.2.2⟩)) h]
  rfl

/-- **The carried point in the new tube.** -/
theorem map_carry_pushPoint (hf : IsCircleCollar X f r)
    (he : D.IsConnectingManifold M.toBordismB e)
    (hτ : ∀ p, e (τ p) = circlePoint f r D.height p) (Sg : RT.TubeSurgery M.toBordismB τ)
    (φ : ℝ) {x : ℝ} (hx : x ≠ 0) (v w : ℝ × ℝ × ℝ) (c : C) :
    (⟨Sg.carry (tubeCoord τ (φ, x, 0)),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Sg.carry (tubeCoord τ (φ, x, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubeCoord τ) (φ, x, 0) v),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Sg.carry (tubeCoord τ (φ, x, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubeCoord τ) (φ, x, 0) w), c⟩ :
      Σ y : Sg.manifold.carrier,
        TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C) =
      pushPoint (tubePlace Sg) (exchangeCoord (φ, x, 0),
        fderiv ℝ exchangeCoord (φ, x, 0) v, fderiv ℝ exchangeCoord (φ, x, 0) w, c) := by
  have hoff : tubeCoord τ (φ, x, 0) ∉ Canon.coreCircle τ := by
    rintro ⟨z, hz⟩
    have h := congrArg e hz
    rw [hτ, tubeCoord, hτ] at h
    exact hx (congrArg (fun p : Circle × ℂ => p.2.re) (circlePoint_injective hf h)).symm
  rw [← pushPoint_comp (φ := tubePlace Sg) (f := exchangeCoord) ((φ, x, (0 : ℝ)), v, w, c)
      (mdifferentiable_tubePlace Sg _) (differentiableAt_exchangeCoord φ hx),
    ← pushPoint_congr (f := Sg.carry ∘ tubeCoord τ) ((φ, x, (0 : ℝ)), v, w, c) ?_]
  · exact DGGPR.map_pushPoint ((φ, x, (0 : ℝ)), v, w, c)
      ((Sg.isLocalDiffeomorphAt_carry _ hoff).mdifferentiableAt (by simp))
      (mdifferentiableAt_tubeCoord hf he hτ _)
  · filter_upwards [(continuous_snd.continuousAt (x := ((φ, x, 0) : ℝ × ℝ × ℝ))).eventually_ne
      (show ((x, 0) : ℝ × ℝ) ≠ 0 from fun h => hx (congrArg Prod.fst h))] with q hq
    exact carry_tubeCoord Sg hq

end DefectTQFT.FRS

end
