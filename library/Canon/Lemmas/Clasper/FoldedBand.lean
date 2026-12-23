/-
The folds of the standard band: maps of `ℝ × ℂ` that fix the two discs of the standard edge and
fold its band onto itself.
-/
import Canon.Lemmas.Clasper.ShiftedEdges

/-!
# Folding the band of the standard edge

The fold of the real line is a smooth function which is the identity up to `2` and from `16/5`
on, and the reflection in `13/5` between `11/5` and `3`.  It maps the interval from `2` to
`16/5` onto itself, but not injectively.

The fold of `ℝ × ℂ` at the time `t` moves the real part `x` of the second coordinate to
`x + t (u x - x)`, where `u` is the fold of the real line.  The folds fix the two disk-leaves of
the edge between two disk-leaves, and the fold at the time `1` maps its band, the rectangle over
the real parts from `2` to `16/5`, onto itself, but not injectively.

## Main definitions and results

* `Clasper.foldStep`: the fold of the real line.
* `Clasper.foldFamily`: the folds of `ℝ × ℂ`.
* `Clasper.foldFamily_of_mem_diskLeaf_periodicEdge`: the folds fix the disk-leaves.
* `Clasper.foldFamily_one_image_periodicEdge`: the fold at the time `1` maps the leaves, the
  disk-leaves, the nodes and the edges of the edge between two disk-leaves onto themselves.
* `Clasper.exists_foldFamily_one_eq`: the fold at the time `1` maps two different points of the
  band to the same point.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Clasper

open TreeClasper

/-! ### The fold of the real line -/

/-- A smooth function with values between `0` and `1` which vanishes up to `2` and from `16/5`
on, and equals `1` between `11/5` and `3`. -/
def foldBump (x : ℝ) : ℝ :=
  Real.smoothTransition (5 * (x - 2)) * Real.smoothTransition (5 * (16 / 5 - x))

/-- The fold of the real line: the identity up to `2` and from `16/5` on, and the reflection in
`13/5` between `11/5` and `3`. -/
def foldStep (x : ℝ) : ℝ := x + foldBump x * (26 / 5 - 2 * x)

/-- The bump is smooth. -/
theorem contDiff_foldBump : ContDiff ℝ ∞ foldBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

/-- The fold of the real line is smooth. -/
theorem contDiff_foldStep : ContDiff ℝ ∞ foldStep :=
  contDiff_id.add (contDiff_foldBump.mul (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The bump has values between `0` and `1`. -/
theorem foldBump_mem_Icc (x : ℝ) : foldBump x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The fold of the real line is the identity up to `2`. -/
theorem foldStep_of_le {x : ℝ} (h : x ≤ 2) : foldStep x = x := by
  unfold foldStep foldBump
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul, add_zero]

/-- The fold of the real line is the identity from `16/5` on. -/
theorem foldStep_of_ge {x : ℝ} (h : 16 / 5 ≤ x) : foldStep x = x := by
  unfold foldStep foldBump
  rw [Real.smoothTransition.zero_of_nonpos (x := 5 * (16 / 5 - x)) (by linarith), mul_zero,
    zero_mul, add_zero]

/-- The fold of the real line is the reflection in `13/5` between `11/5` and `3`. -/
theorem foldStep_mid {x : ℝ} (h1 : 11 / 5 ≤ x) (h2 : x ≤ 3) : foldStep x = 26 / 5 - x := by
  unfold foldStep foldBump
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The fold of the real line maps the interval from `2` to `16/5` into itself. -/
theorem foldStep_mem_Icc {x : ℝ} (h : x ∈ Icc (2 : ℝ) (16 / 5)) :
    foldStep x ∈ Icc (2 : ℝ) (16 / 5) := by
  obtain ⟨hb0, hb1⟩ := foldBump_mem_Icc x
  obtain ⟨h1, h2⟩ := h
  unfold foldStep
  constructor
  · nlinarith [mul_nonneg hb0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 h1)]
  · nlinarith [mul_nonneg hb0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 h2)]

/-- The fold of the real line maps the interval from `2` to `16/5` onto itself. -/
theorem foldStep_image_Icc : foldStep '' Icc (2 : ℝ) (16 / 5) = Icc (2 : ℝ) (16 / 5) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact foldStep_mem_Icc hx
  · have h := intermediate_value_Icc (show (2 : ℝ) ≤ 16 / 5 by norm_num)
      contDiff_foldStep.continuous.continuousOn
    rwa [foldStep_of_le le_rfl, foldStep_of_ge le_rfl] at h

/-- The fold of the real line is not injective: it takes the value `13/5`, the value at `13/5`,
also at a point between `2` and `11/5`. -/
theorem exists_foldStep_eq : ∃ x ∈ Icc (2 : ℝ) (11 / 5), foldStep x = 13 / 5 := by
  have h := intermediate_value_Icc (show (2 : ℝ) ≤ 11 / 5 by norm_num)
    contDiff_foldStep.continuous.continuousOn
  rw [foldStep_of_le le_rfl, foldStep_mid le_rfl (by norm_num)] at h
  exact h ⟨by norm_num, by norm_num⟩

/-! ### The folds of the band -/

/-- The fold of `ℝ × ℂ` at the time `t`: the map that moves the real part `x` of the second
coordinate to `x + t (u x - x)`, where `u` is the fold of the real line. -/
def foldFamily (t : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, p.2 + ((t * (foldStep p.2.re - p.2.re) : ℝ) : ℂ))

/-- The folds depend smoothly on the time and the point together. -/
theorem contMDiff_foldFamily :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × (ℝ × ℂ) => foldFamily q.1 q.2) := by
  have hre : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.2.re :=
    Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have h : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) =>
      (q.2.1, q.2.2 + ((q.1 * (foldStep q.2.2.re - q.2.2.re) : ℝ) : ℂ)) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).add
        (Complex.ofRealCLM.contDiff.comp
          (contDiff_fst.mul ((contDiff_foldStep.comp hre).sub hre))))
  have h2 : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞ (fun q : ℝ × (ℝ × ℂ) =>
      (q.2.1, q.2.2 + ((q.1 * (foldStep q.2.2.re - q.2.2.re) : ℝ) : ℂ))) :=
    h.contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
  exact h2

/-- The fold at the time `0` is the identity. -/
theorem foldFamily_zero (p : ℝ × ℂ) : foldFamily 0 p = p := by
  simp [foldFamily]

/-- The folds fix the points whose real part is fixed by the fold of the real line. -/
theorem foldFamily_of_foldStep_eq (t : ℝ) {p : ℝ × ℂ} (h : foldStep p.2.re = p.2.re) :
    foldFamily t p = p := by
  simp [foldFamily, h]

/-- The fold at the time `1` keeps the height and the imaginary part of a point, and applies the
fold of the real line to the real part. -/
theorem foldFamily_one_apply (p : ℝ × ℂ) :
    (foldFamily 1 p).1 = p.1 ∧ (foldFamily 1 p).2.re = foldStep p.2.re ∧
      (foldFamily 1 p).2.im = p.2.im := by
  refine ⟨rfl, ?_, ?_⟩
  · show (p.2 + ((1 * (foldStep p.2.re - p.2.re) : ℝ) : ℂ)).re = foldStep p.2.re
    rw [Complex.add_re, Complex.ofReal_re]
    ring
  · show (p.2 + ((1 * (foldStep p.2.re - p.2.re) : ℝ) : ℂ)).im = p.2.im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]

/-- The fold at the time `1` maps the standard band onto itself. -/
theorem foldFamily_one_image_stdBand : foldFamily 1 '' stdBand = stdBand := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, ⟨hp1, hp2, hp3, hp4⟩, rfl⟩
    obtain ⟨e1, e2, e3⟩ := foldFamily_one_apply p
    have h := foldStep_mem_Icc (x := p.2.re) ⟨hp2, hp3⟩
    exact ⟨e1.trans hp1, e2 ▸ h.1, e2 ▸ h.2, e3 ▸ hp4⟩
  · rintro p ⟨hp1, hp2, hp3, hp4⟩
    obtain ⟨x, hx, hxp⟩ : p.2.re ∈ foldStep '' Icc (2 : ℝ) (16 / 5) := by
      rw [foldStep_image_Icc]
      exact ⟨hp2, hp3⟩
    refine ⟨(p.1, ⟨x, p.2.im⟩), ⟨hp1, hx.1, hx.2, hp4⟩, ?_⟩
    obtain ⟨e1, e2, e3⟩ := foldFamily_one_apply (p.1, (⟨x, p.2.im⟩ : ℂ))
    exact Prod.ext e1 (Complex.ext (e2.trans hxp) e3)

/-- The fold at the time `1` maps two different points of the standard band to the same
point. -/
theorem exists_foldFamily_one_eq :
    ∃ p ∈ stdBand, ∃ q ∈ stdBand, p ≠ q ∧ foldFamily 1 p = foldFamily 1 q := by
  obtain ⟨x, hx, hxe⟩ := exists_foldStep_eq
  refine ⟨((0 : ℝ), (⟨x, 0⟩ : ℂ)), ⟨rfl, hx.1, hx.2.trans (by norm_num), by norm_num⟩,
    ((0 : ℝ), (⟨13 / 5, 0⟩ : ℂ)), ⟨rfl, by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro h
    have h2 : x = 13 / 5 := congrArg (fun p : ℝ × ℂ => p.2.re) h
    have h3 := hx.2
    rw [h2] at h3
    norm_num at h3
  · obtain ⟨e1, e2, e3⟩ := foldFamily_one_apply ((0 : ℝ), (⟨x, 0⟩ : ℂ))
    obtain ⟨e1', e2', e3'⟩ := foldFamily_one_apply ((0 : ℝ), (⟨13 / 5, 0⟩ : ℂ))
    refine Prod.ext (e1.trans e1'.symm) (Complex.ext ?_ (e3.trans e3'.symm))
    rw [e2, e2']
    show foldStep x = foldStep (13 / 5)
    rw [hxe, foldStep_mid (by norm_num) (by norm_num)]
    norm_num

/-! ### The folds and the edge between two disk-leaves -/

/-- The folds fix the points of the standard disc. -/
theorem foldFamily_of_mem_stdDisc (t : ℝ) {p : ℝ × ℂ} (hp : p ∈ stdDisc) :
    foldFamily t p = p := by
  refine foldFamily_of_foldStep_eq t (foldStep_of_le ?_)
  have h := hp.2.2 0
  rwa [slotDir_zero, map_one, one_mul] at h

/-- The folds fix the points of the image of the standard disc under the half turn of the
band. -/
theorem foldFamily_of_mem_stdFlip_stdDisc (t : ℝ) {p : ℝ × ℂ}
    (hp : p ∈ stdFlip false '' stdDisc) : foldFamily t p = p := by
  obtain ⟨q, hq, rfl⟩ := hp
  refine foldFamily_of_foldStep_eq t (foldStep_of_ge ?_)
  have h := hq.2.2 0
  rw [slotDir_zero, map_one, one_mul] at h
  rw [stdFlip_false]
  show 16 / 5 ≤ ((26 / 5 : ℂ) - q.2).re
  have h2 : ((26 / 5 : ℂ) - q.2).re = 26 / 5 - q.2.re := by
    rw [Complex.sub_re]
    norm_num
  rw [h2]
  linarith

/-- The folds fix the points of the two disk-leaves of the edge between two disk-leaves. -/
theorem foldFamily_of_mem_diskLeaf_periodicEdge (t : ℝ) (d : Fin 2) {x : ℝ × ℂ}
    (hx : x ∈ periodicEdge.diskLeaf d) : foldFamily t x = x := by
  fin_cases d
  · have hD : periodicEdge.diskLeaf (0 : Fin 2) = stdDisc := Set.image_id _
    exact foldFamily_of_mem_stdDisc t (hD ▸ hx)
  · exact foldFamily_of_mem_stdFlip_stdDisc t hx

/-- The fold at the time `1` maps the leaves, the disk-leaves, the nodes and the edges of the
edge between two disk-leaves onto its leaves, its disk-leaves, its nodes and its edges. -/
theorem foldFamily_one_image_periodicEdge :
    Set.image (foldFamily 1) '' range periodicEdge.leaf = range periodicEdge.leaf ∧
      Set.image (foldFamily 1) '' range periodicEdge.diskLeaf = range periodicEdge.diskLeaf ∧
      Set.image (foldFamily 1) '' range periodicEdge.node = range periodicEdge.node ∧
      Set.image (foldFamily 1) '' range periodicEdge.edge = range periodicEdge.edge := by
  have hl : IsEmpty (Fin periodicEdge.numLeaves) := Fin.isEmpty
  have hn : IsEmpty (Fin periodicEdge.numNodes) := Fin.isEmpty
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [range_eq_empty, image_empty]
  · rw [← range_comp]
    congr 1
    funext d
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [foldFamily_of_mem_diskLeaf_periodicEdge 1 d hz]
      exact hz
    · intro hy
      exact ⟨y, hy, foldFamily_of_mem_diskLeaf_periodicEdge 1 d hy⟩
  · rw [range_eq_empty, image_empty]
  · rw [← range_comp]
    congr 1
    funext e
    exact foldFamily_one_image_stdBand

end Clasper
