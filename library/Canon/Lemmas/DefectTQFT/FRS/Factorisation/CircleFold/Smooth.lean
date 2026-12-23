/-
The coordinates of the columns given by the fold and, near the poles, by the new core.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Changes
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleFold.Space
import Canon.Lemmas.Manifold.CircleExp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional

/-!
# Coordinates of the columns

Inside a column off the pole the fold is a local diffeomorphism of `S² × ℝ`.  Near the pole the
point of the disc about the new core and the angle along it are coordinates of the column, the
pole included.

## Main results

* `DefectTQFT.FRS.CircleFold.isLocalDiffeomorphAt_sphereFold`.
* `DefectTQFT.FRS.CircleFold.isLocalDiffeomorphAt_axisCoord`.
-/

open Real Set Filter
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint)
open scoped Topology ContDiff Manifold

noncomputable section

namespace DefectTQFT.FRS.CircleFold

/-- The fold of the column over the cap `b`, on the sphere. -/
def sphereFold (r : ℝ) (b : Bool) (x : S2 × ℝ) : S2 × ℝ :=
  (ofSpace (bandFold r b (spacePoint x.1, x.2)).1, (bandFold r b (spacePoint x.1, x.2)).2)

/-- The coordinates of the new core near the pole of the cap `b`. -/
def axisCoord (b : Bool) (x : S2 × ℝ) : Circle × ℂ :=
  (axisTurn b x.2, poleDisc (spacePoint x.1))

variable {r : ℝ} {b : Bool}

/-- Inside the column the fold has a smooth local inverse. -/
theorem exists_fold_chart (hr : 0 < r) (hr' : r ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (-r) 1 ×ˢ Ioo (-1 : ℝ) 1) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), p ∈ e.source ∧
      e.source ⊆ Ioo (-r) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧ (e : ℝ × ℝ → ℝ × ℝ) = fold r ∧
      ∀ a ∈ e.target, ContDiffAt ℝ ∞ e.symm a := by
  have hsub : Ioo (-r) 1 ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_left (by linarith)
  have hd : ∀ q ∈ Ioo (-r) 1 ×ˢ Ioo (-1 : ℝ) 1, ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      HasFDerivAt (fold r) (L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) q := fun q hq => by
    have hbij := bijective_fderiv_fold hr (p := q) ⟨hsub hq.1, hq.2⟩
    refine ⟨(LinearEquiv.ofBijective (fderiv ℝ (fold r) q).toLinearMap
      hbij).toContinuousLinearEquiv, ?_⟩
    have h := ((contDiffAt_fold (r := r) (p := q) hq.1.2 hq.2).differentiableAt
      (by simp)).hasFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  obtain ⟨L, hL⟩ := hd p hp
  set e₀ := (contDiffAt_fold (r := r) (p := p) hp.1.2 hp.2).toOpenPartialHomeomorph (fold r) hL
    (by simp) with he₀
  refine ⟨e₀.restrOpen _ (isOpen_Ioo.prod isOpen_Ioo),
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ hL (by simp), hp⟩, fun q hq => hq.2, rfl,
    fun a ha => ?_⟩
  have hq : e₀.symm a ∈ Ioo (-r) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
    ((e₀.restrOpen _ (isOpen_Ioo.prod isOpen_Ioo)).map_target ha).2
  obtain ⟨L', hL'⟩ := hd _ hq
  refine (e₀.restrOpen _ (isOpen_Ioo.prod isOpen_Ioo)).contDiffAt_symm ha hL' ?_
  exact contDiffAt_fold (r := r) hq.1.2 hq.2

theorem contDiffAt_slideTo {q : (ℝ × ℝ × ℝ) × ℝ} (h : q.1.2.2 ^ 2 < 1) (h' : q.2 ^ 2 < 1) :
    ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ × ℝ) × ℝ => slideTo y.1 y.2) q := by
  have h1 : ContDiffAt ℝ ∞
      (fun y : (ℝ × ℝ × ℝ) × ℝ => √(1 - y.2 ^ 2) / √(1 - y.1.2.2 ^ 2)) q := by
    refine ((contDiffAt_const.sub (contDiffAt_snd.pow 2)).sqrt (by
      show 1 - q.2 ^ 2 ≠ 0
      linarith)).div ?_ (sqrt_pos.2 (by linarith)).ne'
    exact (contDiffAt_const.sub ((contDiff_fst.snd.snd).contDiffAt.pow 2)).sqrt (by linarith)
  exact (h1.mul (contDiff_fst.fst).contDiffAt).prodMk
    ((h1.mul (contDiff_fst.snd.fst).contDiffAt).prodMk contDiffAt_snd)

/-- **Inside a column, off the pole, the fold is a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_sphereFold (hr : 0 < r) (hr' : r ≤ 1) {x : S2 × ℝ}
    (hx : spacePoint x.1 ∈ sphereCap r b) (hne : spacePoint x.1 ≠ pole b)
    (hu : x.2 ∈ Ioo (-1 : ℝ) 1) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (sphereFold r b) x := by
  have hc := mem_column hx hne hr' (Ioo_subset_Icc_self hu)
  obtain ⟨e, hxe, hsub, heq, hsm⟩ := exists_fold_chart hr hr'
    (p := (side b * (spacePoint x.1).2.2, x.2)) ⟨hc.1, hu⟩
  have hz : Continuous fun y : S2 => (spacePoint y).2.2 := contMDiff_spacePoint.continuous.snd.snd
  set a : S2 × ℝ → ℝ × ℝ := fun z => (-side b * (2 / r) * (spacePoint z.1).2.2, z.2) with ha
  have hac : Continuous a :=
    (continuous_const.mul (hz.comp continuous_fst)).prodMk continuous_snd
  set g : S2 × ℝ → S2 × ℝ := fun z =>
    (ofSpace (slideTo (spacePoint z.1) (side b * (e.symm (a z)).1)), (e.symm (a z)).2) with hg
  have hsq : ∀ {c : ℝ}, |c| < 1 → c ^ 2 < 1 := fun h => (sq_lt_one_iff_abs_lt_one _).2 h
  have hin : ∀ {q : ℝ × ℝ}, q ∈ e.source → (side b * q.1) ^ 2 < 1 := fun {q} h => hsq (by
    rw [abs_side_mul']
    exact abs_lt.2 ⟨by linarith [(hsub h).1.1], (hsub h).1.2⟩)
  have hsph : ∀ y : S2, spacePoint y ∈ roundSphere := fun y => spacePoint_mem_roundSphere y
  refine isLocalDiffeomorphAt_of_inverseOn (g := g)
    (U := {y : S2 × ℝ | (side b * (spacePoint y.1).2.2, y.2) ∈ e.source})
    (V := {z : S2 × ℝ | a z ∈ e.target ∧ (spacePoint z.1).2.2 ^ 2 < 1})
    (e.open_source.preimage
      ((continuous_const.mul (hz.comp continuous_fst)).prodMk continuous_snd))
    ((e.open_target.preimage hac).inter
      (isOpen_lt ((hz.comp continuous_fst).pow 2) continuous_const))
    (fun y hy => ?_) (fun z hz' => ?_) hxe
  · set p := spacePoint y.1 with hpdef
    have hzp : p.2.2 ^ 2 < 1 := by simpa [side_mul_side_mul'] using hin hy
    have hmem : (side b * p.2.2, y.2) ∈ column r :=
      ⟨(hsub hy).1, Ioo_subset_Icc_self (hsub hy).2⟩
    set z₁ := -side b * (r / 2) * (fold r (side b * p.2.2, y.2)).1 with hz₁
    have hz1 : z₁ ^ 2 < 1 := hsq (by
      rw [hz₁, neg_mul, neg_mul, abs_neg, mul_assoc, abs_side_mul',
        abs_of_nonneg (mul_nonneg (by linarith) (fold_fst_nonneg hr' hmem))]
      nlinarith [fold_fst_lt_two hr hr' hmem, fold_fst_nonneg hr' hmem])
    have hsp : spacePoint (sphereFold r b y).1 = slideTo p z₁ :=
      spacePoint_ofSpace (slideTo_mem (hsph y.1) hzp hz1.le)
    have hay : a (sphereFold r b y) = e (side b * p.2.2, y.2) := by
      rw [heq, ha]
      refine Prod.ext ?_ rfl
      show -side b * (2 / r) * (spacePoint (sphereFold r b y).1).2.2 = _
      rw [hsp]
      show -side b * (2 / r) * z₁ = _
      rw [hz₁]
      field_simp
      linear_combination (fold r (side b * p.2.2, y.2)).1 * side_mul_side b
    refine ⟨⟨hay ▸ e.map_source hy, by rw [hsp]; exact hz1⟩, ?_, ?_⟩
    · have hl : e.symm (a (sphereFold r b y)) = (side b * p.2.2, y.2) :=
        hay.symm ▸ e.left_inv hy
      show (ofSpace (slideTo (spacePoint (sphereFold r b y).1)
        (side b * (e.symm (a (sphereFold r b y))).1)), (e.symm (a (sphereFold r b y))).2) = y
      rw [hl, hsp, side_mul_side_mul', slideTo_slideTo hzp hz1, slideTo_self hzp,
        hpdef, RoundSheets.ofSpace_spacePoint]
    · have hF : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
          (fun w : S2 × ℝ => fold r (side b * (spacePoint w.1).2.2, w.2)) y :=
        (contDiffAt_fold (r := r) (p := (side b * p.2.2, y.2)) (hsub hy).1.2
          (hsub hy).2).contMDiffAt.comp y ((contMDiffAt_const.mul
            ((contDiff_snd.comp contDiff_snd).contMDiff.contMDiffAt.comp y
              ((contMDiff_spacePoint _).comp y contMDiffAt_fst))).prodMk_space contMDiffAt_snd)
      show ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (fun w : S2 × ℝ =>
        (ofSpace (slideTo (spacePoint w.1)
          (-side b * (r / 2) * (fold r (side b * (spacePoint w.1).2.2, w.2)).1)),
          (fold r (side b * (spacePoint w.1).2.2, w.2)).2)) y
      refine ContMDiffAt.prodMk ?_ (contDiff_snd.contMDiff.contMDiffAt.comp y hF)
      refine ContMDiffAt.comp (g := ofSpace) y (contMDiffAt_ofSpace
        (sqLength_pos_of_mem_roundSphere (slideTo_mem (hsph y.1) hzp hz1.le))) ?_
      exact (contDiffAt_slideTo (q := (p, z₁)) hzp hz1).contMDiffAt.comp y
        (((contMDiff_spacePoint _).comp y contMDiffAt_fst).prodMk_space
          (contMDiffAt_const.mul (contDiff_fst.contMDiff.contMDiffAt.comp y hF)))
  · obtain ⟨hza, hz2⟩ := hz'
    set q := e.symm (a z) with hqdef
    have hq : q ∈ e.source := e.map_target hza
    have hq' : fold r q = a z := by rw [← heq]; exact e.right_inv hza
    have hsp : spacePoint (g z).1 = slideTo (spacePoint z.1) (side b * q.1) :=
      spacePoint_ofSpace (slideTo_mem (hsph z.1) hz2 (hin hq).le)
    have hside : side b * (spacePoint (g z).1).2.2 = q.1 := by
      rw [hsp]
      exact side_mul_side_mul' b _
    refine ⟨show (side b * (spacePoint (g z).1).2.2, (g z).2) ∈ e.source from hside.symm ▸ hq,
      ?_, ?_⟩
    · have hback : -side b * (r / 2) * (a z).1 = (spacePoint z.1).2.2 := by
        rw [ha]
        field_simp
        linear_combination (spacePoint z.1).2.2 * side_mul_side b
      show (ofSpace (slideTo (spacePoint (g z).1)
        (-side b * (r / 2) * (fold r (side b * (spacePoint (g z).1).2.2, q.2)).1)),
        (fold r (side b * (spacePoint (g z).1).2.2, q.2)).2) = z
      rw [hside, hq', hback, hsp, slideTo_slideTo hz2 (hin hq), slideTo_self hz2,
        RoundSheets.ofSpace_spacePoint]
    · have hA : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun w => e.symm (a w)) z :=
        (hsm _ hza).contMDiffAt.comp z ((contMDiffAt_const.mul
          ((contDiff_snd.comp contDiff_snd).contMDiff.contMDiffAt.comp z
            ((contMDiff_spacePoint _).comp z contMDiffAt_fst))).prodMk_space contMDiffAt_snd)
      refine ContMDiffAt.prodMk ?_ (contDiff_snd.contMDiff.contMDiffAt.comp z hA)
      refine ContMDiffAt.comp (g := ofSpace) z (contMDiffAt_ofSpace
        (sqLength_pos_of_mem_roundSphere (slideTo_mem (hsph z.1) hz2 (hin hq).le))) ?_
      exact (contDiffAt_slideTo (q := (spacePoint z.1, side b * q.1)) hz2
        (hin hq)).contMDiffAt.comp z (((contMDiff_spacePoint _).comp z contMDiffAt_fst).prodMk_space
          (contMDiffAt_const.mul (contDiff_fst.contMDiff.contMDiffAt.comp z hA)))

/-- Near a pole the point of the disc about the new core is a coordinate of the sphere. -/
theorem isLocalDiffeomorphAt_poleDisc {y : S2} (hy : 1 / 2 < side b * (spacePoint y).2.2) :
    IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun s => poleDisc (spacePoint s)) y := by
  have hz : Continuous fun s : S2 => side b * (spacePoint s).2.2 :=
    continuous_const.mul contMDiff_spacePoint.continuous.snd.snd
  set H : ℂ → ℝ := fun v => √(1 - 256 * (v.re * v.re + v.im * v.im)) with hH
  set G : ℂ → ℝ × ℝ × ℝ := fun v => (16 * v.re, 16 * v.im, side b * H v) with hG
  refine isLocalDiffeomorphAt_of_inverseOn (g := fun v => ofSpace (G v))
    (U := {s : S2 | 1 / 2 < side b * (spacePoint s).2.2}) (V := {v : ℂ | 1 / 2 < H v})
    (isOpen_lt continuous_const hz) (isOpen_lt continuous_const (by fun_prop))
    (fun s hs => ?_) (fun v hv => ?_) hy
  · set p := spacePoint s with hpdef
    have hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := spacePoint_mem_roundSphere s
    have hre : 16 * (poleDisc p).re = p.1 := by
      rw [poleDisc, Complex.div_ofNat_re]
      simp
      ring
    have him : 16 * (poleDisc p).im = p.2.1 := by
      rw [poleDisc, Complex.div_ofNat_im]
      simp
      ring
    have hHp : H (poleDisc p) = side b * p.2.2 := by
      show √_ = _
      rw [← sqrt_sq (show 0 ≤ side b * p.2.2 by linarith [show 1 / 2 < side b * p.2.2 from hs])]
      congr 1
      rw [mul_pow, sq (side b), side_mul_side]
      linear_combination hp.symm + (16 * (poleDisc p).re + p.1) * hre.symm +
        (16 * (poleDisc p).im + p.2.1) * him.symm
    refine ⟨show 1 / 2 < H _ from hHp.symm ▸ hs, ?_, ?_⟩
    · show ofSpace (G (poleDisc p)) = s
      rw [hG]
      show ofSpace (16 * (poleDisc p).re, 16 * (poleDisc p).im, side b * H (poleDisc p)) = s
      rw [hre, him, hHp, side_mul_side_mul']
      exact RoundSheets.ofSpace_spacePoint s
    · have hd : ContDiffAt ℝ ∞ poleDisc p :=
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp p contDiffAt_fst).add
          ((Complex.ofRealCLM.contDiff.contDiffAt.comp p
            (contDiff_fst.comp contDiff_snd).contDiffAt).mul contDiffAt_const)).div_const _
      exact hd.contMDiffAt.comp s (contMDiff_spacePoint _)
  · have hv' : (0 : ℝ) < 1 - 256 * (v.re * v.re + v.im * v.im) :=
      sqrt_pos.1 (lt_trans (by norm_num) (show 1 / 2 < H v from hv))
    have hmem : G v ∈ roundSphere := by
      show (16 * v.re) ^ 2 + (16 * v.im) ^ 2 + (side b * H v) ^ 2 = 1
      rw [mul_pow (side b), sq (side b), side_mul_side, hH]
      dsimp only
      rw [sq_sqrt hv'.le]
      ring
    have hsp : spacePoint (ofSpace (G v)) = G v := spacePoint_ofSpace hmem
    refine ⟨?_, ?_, ?_⟩
    · show 1 / 2 < side b * (spacePoint (ofSpace (G v))).2.2
      rw [hsp]
      show 1 / 2 < side b * (side b * H v)
      rw [side_mul_side_mul']
      exact hv
    · rw [hsp]
      refine Complex.ext ?_ ?_ <;> simp [hG, poleDisc]
    · have hn : ContDiffAt ℝ ∞ (fun w : ℂ => 1 - 256 * (w.re * w.re + w.im * w.im)) v :=
        contDiffAt_const.sub (contDiffAt_const.mul
          ((Complex.reCLM.contDiff.contDiffAt.mul Complex.reCLM.contDiff.contDiffAt).add
            (Complex.imCLM.contDiff.contDiffAt.mul Complex.imCLM.contDiff.contDiffAt)))
      have hd : ContDiffAt ℝ ∞ G v :=
        (contDiffAt_const.mul Complex.reCLM.contDiff.contDiffAt).prodMk
          ((contDiffAt_const.mul Complex.imCLM.contDiff.contDiffAt).prodMk
            (contDiffAt_const.mul (hn.sqrt hv'.ne')))
      exact (contMDiffAt_ofSpace (sqLength_pos_of_mem_roundSphere hmem)).comp v hd.contMDiffAt

theorem isLocalDiffeomorph_axisTurn (b : Bool) :
    IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ (axisTurn b) := by
  have hπ := pi_ne_zero
  intro u
  refine IsLocalDiffeomorphAt.comp (g := Circle.exp) (𝓡 1) Circle
    (f := fun t : ℝ => if b then π - π * t / 2 else π * t / 2) ?_
    (Manifold.isLocalDiffeomorph_circleExp _)
  cases b
  · refine isLocalDiffeomorphAt_of_inverseOn (g := fun t => 2 * t / π) isOpen_univ isOpen_univ
      (fun t _ => ⟨trivial, ?_, ?_⟩) (fun t _ => ⟨trivial, ?_, ?_⟩) (mem_univ u)
    · show 2 * (π * t / 2) / π = t
      field_simp
    · exact (show ContDiffAt ℝ ∞ (fun s : ℝ => π * s / 2) t by fun_prop).contMDiffAt
    · show π * (2 * t / π) / 2 = t
      field_simp
    · exact (show ContDiffAt ℝ ∞ (fun s : ℝ => 2 * s / π) t by fun_prop).contMDiffAt
  · refine isLocalDiffeomorphAt_of_inverseOn (g := fun t => 2 * (π - t) / π) isOpen_univ
      isOpen_univ (fun t _ => ⟨trivial, ?_, ?_⟩) (fun t _ => ⟨trivial, ?_, ?_⟩) (mem_univ u)
    · show 2 * (π - (π - π * t / 2)) / π = t
      field_simp
      ring
    · exact (show ContDiffAt ℝ ∞ (fun s : ℝ => π - π * s / 2) t by fun_prop).contMDiffAt
    · show π - π * (2 * (π - t) / π) / 2 = t
      field_simp
      ring
    · exact (show ContDiffAt ℝ ∞ (fun s : ℝ => 2 * (π - s) / π) t by fun_prop).contMDiffAt

/-- **Near a pole the coordinates of the new core are coordinates of the column.** -/
theorem isLocalDiffeomorphAt_axisCoord {x : S2 × ℝ}
    (hx : 1 / 2 < side b * (spacePoint x.1).2.2) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (axisCoord b) x :=
  IsLocalDiffeomorphAt.comp (g := Diffeomorph.prodComm 𝓘(ℝ, ℂ) (𝓡 1) ℂ Circle ∞) _ _
    ((isLocalDiffeomorphAt_poleDisc hx).prodMap (isLocalDiffeomorph_axisTurn b x.2))
    ((Diffeomorph.prodComm 𝓘(ℝ, ℂ) (𝓡 1) ℂ Circle ∞).isLocalDiffeomorph _)

end DefectTQFT.FRS.CircleFold

end
