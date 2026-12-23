/-
The bends of `ℝ × ℂ`: maps that fix the vertical axis and bend the planes of constant height
until they are tangent to the axis.
-/
import Canon.Lemmas.Clasper.HairpinEdge

/-!
# Bending a disk-leaf until it is tangent to the axis

The bend by `s` is the map `(h, ζ) ↦ (h + s Re ζ, ζ - s (Re ζ - (Re ζ) ^ 3))` of `ℝ × ℂ`.  It
fixes the points of the vertical axis, and for `0 ≤ s ≤ 1` no other point is mapped to the axis.
For `s = 1` it maps the plane of height `0` onto the surface of the points `(h, ζ)` with
`Re ζ = h ^ 3`, which is tangent to the axis at the origin.

The bends by `sin (π t) ^ 2`, for `t` from `0` to `1`, start and end at the identity, and at the
time `1/2` they are the bend by `1`.  At every time the image of each disk-leaf of the hairpin
edge meets the axis in one point only, the centre of the disk-leaf, but at the time `1/2` the
image is tangent to the axis there.

## Main definitions and results

* `Clasper.bendMap`, `Clasper.bendFamily`: the bends.
* `Clasper.bendMap_mem_vertAxis_iff`: a bend by `s` in `[0, 1]` maps a point to the axis only if
  the point lies on the axis.
* `Clasper.bendMap_injective`: a bend by `s` in `[0, 1]` is injective.
* `Clasper.exists_crossing_bendFamily`: at every time the image of a disk-leaf of the hairpin
  edge meets the axis in one point, the image of an interior point.
* `Clasper.bendFamily_half_mem_cubic`: at the time `1/2` the image of the first disk-leaf lies on
  the surface `Re ζ = h ^ 3`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Clasper

/-- The bend by `s`: the map `(h, ζ) ↦ (h + s Re ζ, ζ - s (Re ζ - (Re ζ) ^ 3))`. -/
def bendMap (s : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 + s * p.2.re, p.2 - ((s * (p.2.re - p.2.re ^ 3) : ℝ) : ℂ))

/-- The bend at the time `t`: the bend by `sin (π t) ^ 2`. -/
def bendFamily (t : ℝ) : ℝ × ℂ → ℝ × ℂ := bendMap (Real.sin (Real.pi * t) ^ 2)

/-- The bends depend smoothly on the time and the point together. -/
theorem contMDiff_bendFamily :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × (ℝ × ℂ) => bendFamily q.1 q.2) := by
  have hs : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => Real.sin (Real.pi * q.1) ^ 2 :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).pow 2
  have hre : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.2.re :=
    Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have h : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) =>
      (q.2.1 + Real.sin (Real.pi * q.1) ^ 2 * q.2.2.re,
        q.2.2 - ((Real.sin (Real.pi * q.1) ^ 2 * (q.2.2.re - q.2.2.re ^ 3) : ℝ) : ℂ)) :=
    ((contDiff_fst.comp contDiff_snd).add (hs.mul hre)).prodMk
      ((contDiff_snd.comp contDiff_snd).sub
        (Complex.ofRealCLM.contDiff.comp (hs.mul (hre.sub (hre.pow 3)))))
  have h2 : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞ (fun q : ℝ × (ℝ × ℂ) =>
      (q.2.1 + Real.sin (Real.pi * q.1) ^ 2 * q.2.2.re,
        q.2.2 - ((Real.sin (Real.pi * q.1) ^ 2 * (q.2.2.re - q.2.2.re ^ 3) : ℝ) : ℂ))) :=
    h.contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
  exact h2

/-- The bend by `0` is the identity. -/
theorem bendMap_zero (p : ℝ × ℂ) : bendMap 0 p = p := by
  simp [bendMap]

/-- The bend at the time `0` is the identity. -/
theorem bendFamily_zero (p : ℝ × ℂ) : bendFamily 0 p = p := by
  simp [bendFamily, bendMap_zero]

/-- The bend at the time `1` is the identity. -/
theorem bendFamily_one (p : ℝ × ℂ) : bendFamily 1 p = p := by
  simp [bendFamily, bendMap_zero]

/-- The bend at the time `1/2` is the bend by `1`. -/
theorem bendFamily_half : bendFamily (1 / 2) = bendMap 1 := by
  have e : Real.pi * (1 / 2) = Real.pi / 2 := by ring
  show bendMap (Real.sin (Real.pi * (1 / 2)) ^ 2) = bendMap 1
  rw [e, Real.sin_pi_div_two, one_pow]

/-- The bends fix the points of the vertical axis. -/
theorem bendMap_of_mem_vertAxis (s : ℝ) {p : ℝ × ℂ} (hp : p ∈ vertAxis) : bendMap s p = p := by
  have h2 : p.2 = 0 := hp
  refine Prod.ext ?_ ?_
  · show p.1 + s * p.2.re = p.1
    rw [h2]
    simp
  · show p.2 - ((s * (p.2.re - p.2.re ^ 3) : ℝ) : ℂ) = p.2
    rw [h2]
    simp

/-- A bend by `s` in `[0, 1]` maps a point to the vertical axis only if the point lies on the
axis. -/
theorem bendMap_mem_vertAxis_iff {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (p : ℝ × ℂ) :
    bendMap s p ∈ vertAxis ↔ p ∈ vertAxis := by
  constructor
  · intro h
    have h2 : p.2 - ((s * (p.2.re - p.2.re ^ 3) : ℝ) : ℂ) = 0 := h
    have hre : p.2.re - s * (p.2.re - p.2.re ^ 3) = 0 := by
      have h3 := congrArg Complex.re h2
      rwa [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at h3
    have him : p.2.im = 0 := by
      have h3 := congrArg Complex.im h2
      rwa [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, sub_zero] at h3
    have hu : p.2.re = 0 := by
      by_contra hne
      have hpos : 0 < p.2.re ^ 2 := by positivity
      have h3 : p.2.re * (1 - s + s * p.2.re ^ 2) = 0 := by
        rw [← hre]
        ring
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact hne h4
      · have h5 : 0 ≤ s * p.2.re ^ 2 := mul_nonneg hs0 hpos.le
        have h6 : s * p.2.re ^ 2 = 0 := by linarith
        have h7 : s = 0 := by
          rcases mul_eq_zero.1 h6 with h | h
          · exact h
          · exact absurd h hpos.ne'
        rw [h7] at h4
        norm_num at h4
    exact Complex.ext hu him
  · intro h
    rw [bendMap_of_mem_vertAxis s h]
    exact h

/-- A bend is smooth. -/
theorem contMDiff_bendMap (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (bendMap s) := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      (p.1 + s * p.2.re, p.2 - ((s * (p.2.re - p.2.re ^ 3) : ℝ) : ℂ)) :=
    (contDiff_fst.add (contDiff_const.mul hre)).prodMk
      (contDiff_snd.sub
        (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hre.sub (hre.pow 3)))))
  exact h.contMDiff

/-- A bend by `s` in `[0, 1]` is injective. -/
theorem bendMap_injective {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Function.Injective (bendMap s) := by
  intro p q h
  have h1 : p.1 + s * p.2.re = q.1 + s * q.2.re := congrArg Prod.fst h
  have h2 : p.2 - ((s * (p.2.re - p.2.re ^ 3) : ℝ) : ℂ) =
      q.2 - ((s * (q.2.re - q.2.re ^ 3) : ℝ) : ℂ) := congrArg Prod.snd h
  have hre : p.2.re - s * (p.2.re - p.2.re ^ 3) = q.2.re - s * (q.2.re - q.2.re ^ 3) := by
    have h3 := congrArg Complex.re h2
    rwa [Complex.sub_re, Complex.ofReal_re, Complex.sub_re, Complex.ofReal_re] at h3
  have him : p.2.im = q.2.im := by
    have h3 := congrArg Complex.im h2
    rwa [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_im, Complex.ofReal_im,
      sub_zero] at h3
  have hu : p.2.re = q.2.re := by
    by_contra hne
    have h3 : (p.2.re - q.2.re) *
        ((1 - s) + s * (p.2.re ^ 2 + p.2.re * q.2.re + q.2.re ^ 2)) = 0 := by
      linear_combination hre
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact hne (sub_eq_zero.1 h4)
    · have hq : 0 < p.2.re ^ 2 + p.2.re * q.2.re + q.2.re ^ 2 := by
        nlinarith [sq_nonneg (p.2.re + q.2.re), sq_pos_of_ne_zero (sub_ne_zero.2 hne)]
      have h6 : 0 ≤ s * (p.2.re ^ 2 + p.2.re * q.2.re + q.2.re ^ 2) := mul_nonneg hs0 hq.le
      have h7 : s * (p.2.re ^ 2 + p.2.re * q.2.re + q.2.re ^ 2) = 0 := by linarith
      have hs : s = 1 := by linarith
      rw [hs, one_mul] at h7
      exact hq.ne' h7
  refine Prod.ext ?_ (Complex.ext hu him)
  rw [hu] at h1
  linarith

/-- The square of a sine lies between `0` and `1`. -/
theorem sin_sq_mem_Icc (x : ℝ) : Real.sin x ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one x⟩

/-- At every time the image under the bend of each disk-leaf of the hairpin edge meets the
vertical axis in one point, the image of a point around which the disk-leaf is homeomorphic to
an open subset of the plane. -/
theorem exists_crossing_bendFamily (t : ℝ) (d : Fin 2) :
    ∃ x, (∃ hx : x ∈ hairpinEdge.diskLeaf d,
        ∃ e : OpenPartialHomeomorph (hairpinEdge.diskLeaf d) ℂ,
          (⟨x, hx⟩ : hairpinEdge.diskLeaf d) ∈ e.source) ∧
      bendFamily t '' hairpinEdge.diskLeaf d ∩ vertAxis = {bendFamily t x} := by
  obtain ⟨x, hx⟩ := hairpinEdge_spec.2.2 d
  have hxm : x ∈ hairpinEdge.diskLeaf d ∩ vertAxis := by
    rw [hx]
    exact mem_singleton x
  have hs := sin_sq_mem_Icc (Real.pi * t)
  refine ⟨x, ⟨hxm.1, hairpinEdge.exists_openPartialHomeomorph_of_mem_inter d hxm⟩, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hzγ⟩
    have : z ∈ hairpinEdge.diskLeaf d ∩ vertAxis :=
      ⟨hz, (bendMap_mem_vertAxis_iff hs.1 hs.2 z).1 hzγ⟩
    rw [hx] at this
    rw [mem_singleton_iff.1 this]
  · rintro rfl
    exact ⟨⟨x, hxm.1, rfl⟩, (bendMap_mem_vertAxis_iff hs.1 hs.2 x).2 hxm.2⟩

/-- At the time `1/2` the image under the bend of the first disk-leaf of the hairpin edge lies
on the surface of the points `(h, ζ)` with `Re ζ = h ^ 3`. -/
theorem bendFamily_half_mem_cubic {x : ℝ × ℂ} (hx : x ∈ hairpinEdge.diskLeaf (0 : Fin 2)) :
    (bendFamily (1 / 2) x).2.re = (bendFamily (1 / 2) x).1 ^ 3 := by
  have h1 : x.1 = 0 := fst_eq_of_mem_diskLeaf_hairpinEdge.1 x hx
  rw [bendFamily_half]
  show (x.2 - ((1 * (x.2.re - x.2.re ^ 3) : ℝ) : ℂ)).re = (x.1 + 1 * x.2.re) ^ 3
  rw [h1, Complex.sub_re, Complex.ofReal_re]
  ring

end Clasper
