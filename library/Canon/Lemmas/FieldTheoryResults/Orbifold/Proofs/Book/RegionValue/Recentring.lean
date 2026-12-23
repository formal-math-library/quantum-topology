/-
Moving finitely many points of the plane to the middle depth.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Seam
import Canon.Lemmas.RibbonGraph.TailIndep.EventWindow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.PathComposition
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SeamInverse
import Mathlib.LinearAlgebra.Determinant

/-!
# Recentring in the plane

Finitely many points next to the middle depth with distinct places across, each with a direction
towards the viewer, are brought to the middle depth with the direction straight at the viewer by a
path of the plane that keeps their places across and moves all places across as little as wanted.

## Main definitions

* `FieldTheoryResults.Orbifold.depthShear`, `FieldTheoryResults.Orbifold.acrossShear`: the two shears.
* `FieldTheoryResults.Orbifold.centredStrip`: where the path is defined.

## Main results

* `FieldTheoryResults.Orbifold.exists_recentring`: the path.
-/

open Set Filter Topology Real RibbonGraphB
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates
  (plateau plateauSum contDiff_plateauSum plateauSum_near)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The differential of a map of the plane keeping the first coordinate. -/
theorem fderiv_keep_fst {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hg : DifferentiableAt ℝ g q) (v : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => (p.1, g p)) q v = (v.1, fderiv ℝ g q v) := by
  rw [(hasFDerivAt_fst.prodMk hg.hasFDerivAt).fderiv]
  rfl

/-- Its determinant is the derivative along the second coordinate. -/
theorem det_fderiv_keep_fst {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hg : DifferentiableAt ℝ g q) {a : ℝ}
    (ha : HasDerivAt (fun y => g (q.1, y)) a q.2) :
    (fderiv ℝ (fun p : ℝ × ℝ => (p.1, g p)) q).det = a := by
  have h := hg.hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  rw [det_eq_det₂, det₂, fderiv_keep_fst hg, fderiv_keep_fst hg, show fderiv ℝ g q (0, 1) = a from
    h.unique ha]
  simp

/-- The shear of the depth by `D` in the proportion `t`. -/
def depthShear (D : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - t * D p.2, p.2)

/-- The shear across by `M` times a function of the depth, in the proportion `t`. -/
def acrossShear (M σ : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 - t * M p.2 * σ (p.1 - 1 / 2))

/-- The points of depth near the middle that are not near the sides. -/
def centredStrip : Set (ℝ × ℝ) :=
  Ioo (3 / 8) (5 / 8) ×ˢ Ioo (1 / 4) (3 / 4)

/-- The differential of the shear of the depth. -/
theorem fderiv_depthShear {D : ℝ → ℝ} (hD : ContDiff ℝ ∞ D) (t : ℝ) (q v : ℝ × ℝ) :
    fderiv ℝ (depthShear D t) q v = (v.1 - t * deriv D q.2 * v.2, v.2) := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ => D p.2)
      (deriv D q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    ((hD.differentiable (by simp)).differentiableAt.hasDerivAt).comp_hasFDerivAt q hasFDerivAt_snd
  rw [(((hasFDerivAt_fst.sub (hd.const_mul t))).prodMk hasFDerivAt_snd).fderiv
    (f := depthShear D t)]
  simp [mul_assoc]

/-- **The shear of the depth is a path** when it is small. -/
theorem isPlanePath_depthShear {D : ℝ → ℝ} (hD : ContDiff ℝ ∞ D) (hb : ∀ y, |D y| ≤ 1 / 8) :
    IsPlanePath centredStrip (depthShear D) where
  isOpen := isOpen_Ioo.prod isOpen_Ioo
  smooth := (((contDiff_fst.comp contDiff_snd).sub (contDiff_fst.mul
    (hD.comp (contDiff_snd.comp contDiff_snd)))).prodMk
      (contDiff_snd.comp contDiff_snd)).contDiffOn
  zero q _ := by simp [depthShear]
  mem t ht q hq := by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hq
    obtain ⟨b₁, b₂⟩ := abs_le.1 (hb q.2)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [depthShear] <;> nlinarith [ht.1, ht.2]
  injOn t _ p _ q _ e := by
    simp only [depthShear, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂⟩ := e
    rw [e₂] at e₁
    exact Prod.ext (by linarith) e₂
  det_pos t _ q _ := by
    simp [det_eq_det₂, det₂, fderiv_depthShear hD]

variable {ι : Type*} [Fintype ι]

/-- **Recentring**: a path on the strip that brings the points `q i` to the middle depth and their
directions `(1, b i)` to the viewer, their places across staying and every place across moving by
at most `d`. -/
theorem exists_recentring (q : ι → ℝ × ℝ) (b : ι → ℝ)
    (hinj : Function.Injective fun i => (q i).2) (hq : ∀ i, q i ∈ centredStrip)
    {d : ℝ} (hd : 0 < d) :
    ∃ P, IsPlanePath centredStrip P ∧ (∀ p ∈ centredStrip, |(P 1 p).2 - p.2| ≤ d) ∧
      ∀ i, (∀ t, (P t (q i)).2 = (q i).2 ∧
          (∃ s ∈ Icc (0 : ℝ) 1, (P t (q i)).1 = (1 - s) * (q i).1 + s / 2) ∧
          (fderiv ℝ (P t) (q i) (1, b i)).1 = 1) ∧
        P 1 (q i) = (1 / 2, (q i).2) ∧ fderiv ℝ (P 1) (q i) (1, b i) = (1, 0) := by
  classical
  obtain ⟨ρ, hρ, hsep⟩ : ∃ ρ > 0, Pairwise fun i j => 3 * ρ ≤ |(q i).2 - (q j).2| := by
    have h : ∀ᶠ r : ℝ in 𝓝 0, ∀ i j, i ≠ j → 3 * r ≤ |(q i).2 - (q j).2| := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact .of_forall fun r h => absurd hij h
      have hgap : 0 < |(q i).2 - (q j).2| / 3 :=
        div_pos (abs_pos.2 (sub_ne_zero.2 fun e => hij (hinj e))) three_pos
      filter_upwards [Iio_mem_nhds hgap] with r hr _
      linarith [show r < |(q i).2 - (q j).2| / 3 from hr]
    obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨e / 2, half_pos he, fun i j hij => h (y := e / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos he)]; linarith) i j hij⟩
  let qc : ι → ℂ := fun i => ⟨(q i).2, 0⟩
  set D := plateauSum qc (fun i => (q i).1 - 1 / 2) ρ
  set M := plateauSum qc b ρ
  have hD : ContDiff ℝ ∞ D := contDiff_plateauSum _ _ _
  have hM : ContDiff ℝ ∞ M := contDiff_plateauSum _ _ _
  have hDb : ∀ y, |D y| ≤ 1 / 8 := abs_plateauSum_le hρ hsep (by norm_num) fun i => by
    obtain ⟨⟨h₁, h₂⟩, -⟩ := hq i
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((hM.continuous.abs.add (hM.continuous_deriv (by simp)).abs).continuousOn)
  set B' := max B 0 + 1
  have hB' : 0 < B' := by positivity
  set η := min (1 / (4 * B')) (min (1 / (16 * B')) (d / (2 * B')))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set σ := smoothSaturation η
  have hsmall : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ h : ℝ,
      |t * deriv M y * σ h| < 1 ∧ |t * M y * σ h| ≤ d ∧ |t * M y * σ h| ≤ 1 / 8 := by
    intro t ht y hy h
    have hb := (Real.norm_eq_abs _).symm.trans_le (hB y hy)
    simp only [Pi.add_apply] at hb
    have hb' := (le_abs_self _).trans hb
    have hσ : |σ h| ≤ 2 * η := smoothSaturation.abs_le hη h
    have key : ∀ u, |u| ≤ B' → |t * u * σ h| ≤ 2 * η * B' := fun u hu => by
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1]
      calc t * |u| * |σ h| ≤ 1 * B' * (2 * η) :=
            mul_le_mul (mul_le_mul ht.2 hu (abs_nonneg _) zero_le_one) hσ (abs_nonneg _)
              (by positivity)
        _ = 2 * η * B' := by ring
    have h1 : 2 * η * B' ≤ 1 / 2 := by
      have := (le_div_iff₀ (by positivity)).1 (min_le_left _ _ : η ≤ 1 / (4 * B'))
      linarith
    have h2 : 2 * η * B' ≤ 1 / 8 := by
      have := (le_div_iff₀ (by positivity)).1
        ((min_le_right _ _).trans (min_le_left _ _) : η ≤ 1 / (16 * B'))
      linarith
    have h3 : 2 * η * B' ≤ d := by
      have := (le_div_iff₀ (by positivity)).1
        ((min_le_right _ _).trans (min_le_right _ _) : η ≤ d / (2 * B'))
      linarith
    refine ⟨(key _ ?_).trans_lt (by linarith), (key _ ?_).trans h3, (key _ ?_).trans h2⟩ <;>
      linarith [le_max_left B 0, abs_nonneg (M y), abs_nonneg (deriv M y)]
  set V : Set (ℝ × ℝ) := Ioo (1 / 4) (3 / 4) ×ˢ Ioo (1 / 4) (3 / 4)
  have hg : ∀ t, ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 - t * M p.2 * σ (p.1 - 1 / 2) := fun t =>
    contDiff_snd.sub ((contDiff_const.mul (hM.comp contDiff_snd)).mul
      ((smoothSaturation.contDiff η).comp (contDiff_fst.sub contDiff_const)))
  have hpart : ∀ t x y, HasDerivAt (fun y => y - t * M y * σ (x - 1 / 2))
      (1 - t * deriv M y * σ (x - 1 / 2)) y := fun t x y =>
    (hasDerivAt_id y).sub ((((hM.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul
      t).mul_const _)
  have hI : ∀ {p : ℝ × ℝ}, p ∈ V → p.2 ∈ Icc (0 : ℝ) 1 := fun {p} hp =>
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hS : IsPlanePath V (acrossShear M σ) := {
    isOpen := isOpen_Ioo.prod isOpen_Ioo
    smooth := ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).sub ((contDiff_fst.mul
        (hM.comp (contDiff_snd.comp contDiff_snd))).mul ((smoothSaturation.contDiff η).comp
          ((contDiff_fst.comp contDiff_snd).sub contDiff_const))))).contDiffOn
    zero := fun p _ => by simp [acrossShear]
    mem := fun t ht p hp => by
      obtain ⟨b₁, b₂⟩ := abs_le.1 (hsmall t ht p.2 (hI hp) (p.1 - 1 / 2)).2.2
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hp
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [acrossShear] <;> linarith
    injOn := fun t ht p hp p' hp' e => by
      simp only [acrossShear, Prod.mk.injEq] at e
      obtain ⟨e₁, e₂⟩ := e
      rw [← e₁] at e₂
      refine Prod.ext e₁ ((strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (continuous_iff_continuousAt.2 fun y => (hpart t p.1 y).continuousAt).continuousOn
        fun y hy => ?_).injOn (hI hp) (hI hp') e₂)
      rw [(hpart t p.1 y).deriv]
      linarith [(abs_lt.1 (hsmall t ht y (interior_subset hy) (p.1 - 1 / 2)).1).2]
    det_pos := fun t ht p hp => by
      rw [show acrossShear M σ t = fun r => (r.1, r.2 - t * M r.2 * σ (r.1 - 1 / 2)) from rfl,
        det_fderiv_keep_fst ((hg t).differentiable (by simp) p) (hpart t p.1 p.2)]
      linarith [(abs_lt.1 (hsmall t ht p.2 (hI hp) (p.1 - 1 / 2)).1).2] }
  have hT := isPlanePath_depthShear hD hDb
  have hmaps : MapsTo (depthShear D 1) centredStrip V := fun p hp => by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hp
    obtain ⟨b₁, b₂⟩ := abs_le.1 (hDb p.2)
    refine ⟨⟨?_, ?_⟩, h₃⟩ <;> dsimp only [depthShear] <;> linarith
  refine ⟨_, hT.then hS hmaps, fun p hp => ?_, fun i => ?_⟩
  · rw [thenPath_one]
    have := (hsmall 1 ⟨zero_le_one, le_rfl⟩ p.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      ((depthShear D 1 p).1 - 1 / 2)).2.1
    simpa [acrossShear, depthShear, abs_sub_comm] using this
  have hre : |(q i).2 - (qc i).re| ≤ ρ := by simp [qc, hρ.le]
  have hDi : D (q i).2 = (q i).1 - 1 / 2 := plateauSum_near _ hρ hsep hre
  have hDd : deriv D (q i).2 = 0 := by
    have e : D =ᶠ[𝓝 (q i).2] fun _ => (q i).1 - 1 / 2 := by
      filter_upwards [Metric.ball_mem_nhds _ hρ] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      exact plateauSum_near _ hρ hsep (i := i) (x := y) hy.le
    rw [e.deriv_eq, deriv_const]
  have hMi : M (q i).2 = b i := plateauSum_near _ hρ hsep hre
  have hσ0 : σ 0 = 0 := smoothSaturation.of_abs_le hη (by simpa using hη.le)
  have hσd : deriv σ 0 = 1 := by
    have e : σ =ᶠ[𝓝 (0 : ℝ)] id := by
      filter_upwards [Metric.ball_mem_nhds _ hη] with y hy
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      exact smoothSaturation.of_abs_le hη hy.le
    rw [e.deriv_eq, deriv_id]
  have hmid : depthShear D 1 (q i) = (1 / 2, (q i).2) := by
    simp [depthShear, hDi]
  have hdS : ∀ s, fderiv ℝ (acrossShear M σ s) (1 / 2, (q i).2) (1, b i) =
      (1, b i - s * b i) := fun s => by
    have hfix : HasDerivAt (fun x => (q i).2 - s * M (q i).2 * σ (x - 1 / 2)) (-(s * b i))
        (1 / 2) := by
      have hs : HasDerivAt σ 1 0 := hσd ▸
        ((smoothSaturation.contDiff η).differentiable (by simp)).differentiableAt.hasDerivAt
      have := ((hs.comp_of_eq (1 / 2) ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2))
        (by simp)).const_mul (s * M (q i).2)).const_sub (q i).2
      simpa [hMi, Function.comp_def] using this
    have hx := ((hg s).differentiable (by simp) (1 / 2, (q i).2)).hasFDerivAt.comp_hasDerivAt
      (1 / 2 : ℝ) ((hasDerivAt_id (1 / 2 : ℝ)).prodMk (hasDerivAt_const (1 / 2 : ℝ) (q i).2))
    have hy := ((hg s).differentiable (by simp) (1 / 2, (q i).2)).hasFDerivAt.comp_hasDerivAt
      (q i).2 ((hasDerivAt_const (q i).2 (1 / 2 : ℝ)).prodMk (hasDerivAt_id (q i).2))
    have e1 := hx.unique hfix
    have e2 := hy.unique (hpart s (1 / 2) (q i).2)
    rw [show acrossShear M σ s = fun r => (r.1, r.2 - s * M r.2 * σ (r.1 - 1 / 2)) from rfl,
      fderiv_keep_fst ((hg s).differentiable (by simp) _)]
    refine Prod.ext rfl ?_
    rw [show ((1 : ℝ), b i) = ((1 : ℝ), (0 : ℝ)) + b i • ((0 : ℝ), (1 : ℝ)) by simp, map_add,
      map_smul, e1, e2]
    simp [hσ0]
    ring
  have hdT : ∀ s, fderiv ℝ (depthShear D s) (q i) (1, b i) = (1, b i) := fun s => by
    simp [fderiv_depthShear hD, hDd]
  refine ⟨fun t => ?_, ?_, ?_⟩
  · rcases hT.then_cases hS hmaps t (hq i) with ⟨s, hs, e, e'⟩ | ⟨s, hs, e, e'⟩
    · refine ⟨by rw [e]; rfl, ⟨s, hs, ?_⟩, by rw [e', hdT]⟩
      rw [e]
      simp only [depthShear, hDi]
      ring
    · refine ⟨?_, ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩
      · simp [e, hmid, acrossShear, hσ0]
      · simp [e, hmid, acrossShear]
      · rw [e', hdT, hmid, hdS]
  · simp [thenPath_one, hmid, acrossShear, hσ0]
  · rw [hT.fderiv_then_one hS hmaps (hq i), hdT, hmid, hdS]
    simp

end FieldTheoryResults.Orbifold

end
