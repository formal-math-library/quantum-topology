/-
A band germ with immersed shadow around a closed curve of an `I`-bundle.
-/
import Canon.Lemmas.Diagram.MarkedRealization.Direction
import Canon.Lemmas.Diagram.MarkedRealization.LevelLift
import Canon.Lemmas.Diagram.MarkedRealization.Tube

/-!
# Band germs with immersed shadow

Let `p : M → F` be a smooth `I`-bundle with zero section over a surface, with oriented total
space, and let `c` be a closed curve of period `T` in the interior of `M` whose projection to
`F` is an immersed curve.  Then `c` is the core of a germ of a band whose projection to `F` is
immersed along the core (`Diagram.MarkedRealization.exists_contMDiff_bandGerm`): a smooth map
`G` of the plane with `G (t, 0) = c t` such that `p ∘ G` has injective differential at the points
of the axis, and such that going once around the curve gives the same point of the band or the
point with the opposite transverse coordinate.  The first case is an annulus, the second a
Möbius band; which one occurs is decided by the curve.

The germ is cut out of a tubular map around the curve
(`Skein.Fibred.exists_contMDiff_thickening`) by a direction field which is never sent onto the
tangent line of the projected curve (`Diagram.MarkedRealization.exists_contDiff_direction`).
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram.MarkedRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  [IsManifold J ∞ F]

/-- **A band germ with immersed shadow.**  In an oriented `I`-bundle with zero section over a
surface, a closed curve `c` of period `T` in the interior whose projection is an immersed curve
is the core of a smooth map `G` of the plane such that the projection of `G` has injective
differential along the axis, and such that `G (t + T, w)` is `G (t, w)` for all `(t, w)`, or
`G (t, -w)` for all `(t, w)`. -/
theorem exists_contMDiff_bandGerm [T2Space F] (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) (o : Manifold.Orientation I M) {p : M → F} {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p s) {c : ℝ → M} {T : ℝ} (hT : 0 < T)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hper : ∀ t, c (t + T) = c t)
    (hint : ∀ t, I.IsInteriorPoint (c t))
    (himm : ∀ t, Injective (mfderiv 𝓘(ℝ, ℝ) J (fun t => p (c t)) t)) :
    ∃ G : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G ∧ (∀ t, G (t, 0) = c t) ∧
      ((∀ t w, G (t + T, w) = G (t, w)) ∨ ∀ t w, G (t + T, w) = G (t, -w)) ∧
      ∀ t, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (G x)) (t, 0)) := by
  have hp : ContMDiff I J ∞ p := hps.contMDiff_proj
  have hcimm : ∀ t, Injective (mfderiv 𝓘(ℝ, ℝ) I c t) := fun t =>
    Skein.injective_mfderiv_of_comp (hc.mdifferentiableAt (by simp))
      (hp.mdifferentiableAt (by simp)) (himm t)
  have hfib : Skein.Fibred.IsFibred o p :=
    Skein.Fibred.isFibred_of_isIBundleWithZeroSection hE hE' hps o
  obtain ⟨Φ, hΦ, hΦper, hΦc, hΦbij⟩ :=
    Skein.Fibred.exists_contMDiff_thickening hE hfib hT hc hper hcimm hint
  set Ξ : ℝ × ℝ × ℝ → F := fun x => p (Φ x) with hΞdef
  have hΞ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ Ξ := hp.comp hΦ
  have hΞper : ∀ t a b, Ξ (t + T, a, b) = Ξ (t, a, b) := fun t a b => by
    simp only [hΞdef]
    rw [hΦper]
  have hsurj : ∀ t, Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) J Ξ (t, 0, 0)) := by
    intro t
    have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) J Ξ (t, 0, 0) =
        (mfderiv I J p (Φ (t, 0, 0))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ (t, 0, 0)) :=
      mfderiv_comp (t, 0, 0) (hp.mdifferentiableAt (by simp)) (hΦ.mdifferentiableAt (by simp))
    obtain ⟨Tr, hb, hTr, hTrs, -⟩ := hps (p (Φ (t, 0, 0)))
    have hi : I.IsInteriorPoint (Φ (t, 0, 0)) := by
      rw [hΦc]
      exact hint t
    have h1 : Surjective (mfderiv I J p (Φ (t, 0, 0))) :=
      Skein.Fibred.surjective_mfderiv_proj_of_trivialization hTr hTrs (Tr.mem_source.2 hb) hi
    rw [hcomp]
    exact h1.comp (hΦbij t).2
  have himm' : ∀ t, Injective (mfderiv 𝓘(ℝ, ℝ) J (fun t => Ξ (t, 0, 0)) t) := by
    intro t
    have e : (fun t => Ξ (t, 0, 0)) = fun t => p (c t) := by
      funext t
      simp only [hΞdef]
      rw [hΦc]
    rw [e]
    exact himm t
  obtain ⟨φ, hφ, ⟨σ, hσ, hσφ⟩, hdir⟩ := exists_contDiff_direction hE' hΞ hΞper hsurj himm'
  refine ⟨fun x => Φ (x.1, x.2 * Real.cos (φ x.1), x.2 * Real.sin (φ x.1)), ?_, ?_, ?_, hdir⟩
  · refine hΦ.comp (contMDiff_iff_contDiff.2 ?_)
    exact contDiff_fst.prodMk
      ((contDiff_snd.mul (Real.contDiff_cos.comp (hφ.comp contDiff_fst))).prodMk
        (contDiff_snd.mul (Real.contDiff_sin.comp (hφ.comp contDiff_fst))))
  · intro t
    simp only [zero_mul]
    exact hΦc t
  · rcases hσ with rfl | rfl
    · left
      intro t w
      simp only
      rw [(hσφ t).1, (hσφ t).2, one_mul, one_mul, hΦper]
    · right
      intro t w
      simp only
      rw [(hσφ t).1, (hσφ t).2, hΦper]
      have e1 : w * (-1 * Real.cos (φ t)) = -w * Real.cos (φ t) := by ring
      have e2 : w * (-1 * Real.sin (φ t)) = -w * Real.sin (φ t) := by ring
      rw [e1, e2]

end Diagram.MarkedRealization
