/-
Short shifts along bands.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandTops

/-!
# Thin slices of bands

Cut bands across at the points of their cores.  Two points of one thin slice differ along the band
by as little as wished, so a map that keeps the crossings of a family with curves near the cores in
thin slices is a short shift.

## Main definitions

* `FarFloer.Signs.IsBandShift`: a short shift of crossings along bands.

## Main results

* `FarFloer.Signs.exists_slices`: neighbourhoods of the core points within which shifts are short.
-/

noncomputable section

open Set Filter Topology Manifold3 FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff

namespace FarFloer.Signs

/-- `T` moves the common points of `a` and `b` to common points of `a` and `c` along the bands
`G`, by less than `δ`. -/
def IsBandShift {S : Type*} {d : ℕ} (G : Fin d → ℝ × ℝ → S) (δ : ℝ)
    (a b c : Fin d → Circle → S) (T : S → S) : Prop :=
  ∀ q ∈ circleSet a ∩ circleSet b, T q ∈ circleSet a ∩ circleSet c ∧
    ∃ i, ∃ p p' : ℝ × ℝ, |p.2| < 1 ∧ |p'.2| < 1 ∧ |p.1 - p'.1| < δ ∧ G i p = q ∧ G i p' = T q

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {K : Set S}
  {G : Fin d → ℝ × ℝ → S}

/-- **Thin slices.**  Points of the cores have neighbourhoods in which any two points differ along
one band by less than `δ`. -/
theorem exists_slices [RiemannSurface S] (hG : IsBandFamily K G) {B : Set S}
    (hcore : ∀ x ∈ B, ∃ i u, G i (u, 0) = x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : S → Set S, (∀ p ∈ B, V p ∈ 𝓝 p) ∧ ∀ p, ∀ x ∈ V p, ∀ y ∈ V p,
      ∃ i, ∃ q q' : ℝ × ℝ, |q.2| < 1 ∧ |q'.2| < 1 ∧ |q.1 - q'.1| < δ ∧ G i q = x ∧ G i q' = y := by
  classical
  choose I v hIv using hcore
  refine ⟨fun p => if hp : p ∈ B then
      G (I p hp) '' (Ioo (v p hp - δ / 2) (v p hp + δ / 2) ×ˢ Ioo (-1) 1) else ∅,
    fun p hp => ?_, fun p x hx y hy => ?_⟩
  · simp only [dif_pos hp]
    exact (hG.isBandSystem.isOpen_image (I p hp) _ (isOpen_Ioo.prod isOpen_Ioo)
      fun x hx => ⟨mem_univ _, hx.2⟩).mem_nhds
      ⟨(v p hp, 0), ⟨⟨by linarith, by linarith⟩, by norm_num⟩, hIv p hp⟩
  · by_cases hp : p ∈ B
    · simp only [dif_pos hp] at hx hy
      obtain ⟨q, hq, hqx⟩ := hx
      obtain ⟨q', hq', hqy⟩ := hy
      exact ⟨I p hp, q, q', abs_lt.2 hq.2, abs_lt.2 hq'.2,
        abs_lt.2 ⟨by linarith [hq.1.1, hq'.1.2], by linarith [hq.1.2, hq'.1.1]⟩, hqx, hqy⟩
    · simp only [dif_neg hp] at hx
      exact absurd hx (notMem_empty x)

end FarFloer.Signs

end
