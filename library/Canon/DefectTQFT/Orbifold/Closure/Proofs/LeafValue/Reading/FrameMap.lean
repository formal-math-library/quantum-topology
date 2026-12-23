/-
The map between the frames of a block and what it does to the members of a figure.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Reading.FrameFacts
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.UprightLegs
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.ReferenceBlock
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Shapes

/-!
# The map between the frames

A map of space that keeps the times, after the fan path at the end, is smooth over the domain of
the fan and keeps the times; it shows the slots to the viewer and the points of a lens at the
places in the frames.

## Main results

* `FurtherProofs.Orbifold.frameMap_spec`: smoothness, times and the derivative.
* `FurtherProofs.Orbifold.frameMap_member`: the differential of a place read through the lens.
* `FurtherProofs.Orbifold.frameMap_slot`: a slot is shown.
-/

open Set Filter Function Topology RibbonGraphB Manifold DefectTQFT FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (straightPoint)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (restPath)
open Canon.HandlebodyProfile (edge)
open RibbonGraphB.Diagram (viewerPart)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.Orbifold

variable {M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hM : ContDiff ℝ ∞ M)
  (hMt : ∀ x v, (M x).2.2 = x.2.2 ∧ (fderiv ℝ M x v).2.2 = v.2.2)
  {Pf : ℝ → ℝ × ℝ → ℝ × ℝ} (hPf : IsPlanePath fanDomain Pf)

include hM hMt hPf in
/-- **The map after the path is smooth over the domain and keeps the times**, with the derivative
of the composite. -/
theorem frameMap_spec {y : ℝ × ℝ × ℝ} (hy : (y.1, y.2.1) ∈ fanDomain) :
    let Φ := fun y : ℝ × ℝ × ℝ => M ((Pf 1 (y.1, y.2.1)).1, (Pf 1 (y.1, y.2.1)).2, y.2.2)
    ContDiffAt ℝ ∞ Φ y ∧ (∀ w, (Φ y).2.2 = y.2.2 ∧ (fderiv ℝ Φ y w).2.2 = w.2.2) ∧
      ∀ w : ℝ × ℝ × ℝ, fderiv ℝ Φ y w =
        fderiv ℝ M ((Pf 1 (y.1, y.2.1)).1, (Pf 1 (y.1, y.2.1)).2, y.2.2)
          ((fderiv ℝ (Pf 1) (y.1, y.2.1) (w.1, w.2.1)).1,
            (fderiv ℝ (Pf 1) (y.1, y.2.1) (w.1, w.2.1)).2, w.2.2) := by
  intro Φ
  have hp := (hPf.contDiffAt 1 hy).comp y
    ((contDiff_fst.prodMk contDiff_snd.fst).contDiffAt :
      ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => (y.1, y.2.1)) y)
  have hC : ContDiffAt ℝ ∞ Φ y :=
    hM.contDiffAt.comp y (hp.fst.prodMk (hp.snd.prodMk contDiffAt_snd.snd))
  have h := ((hPf.differentiableAt 1 hy).hasFDerivAt).comp
    (f := fun y : ℝ × ℝ × ℝ => (y.1, y.2.1)) y
    (hasFDerivAt_fst.prodMk hasFDerivAt_snd.fst)
  have hd := (hM.differentiable (by simp) _).hasFDerivAt.comp y
    (h.fst.prodMk (h.snd.prodMk hasFDerivAt_snd.snd))
  have he : ∀ w : ℝ × ℝ × ℝ, fderiv ℝ Φ y w =
      fderiv ℝ M ((Pf 1 (y.1, y.2.1)).1, (Pf 1 (y.1, y.2.1)).2, y.2.2)
        ((fderiv ℝ (Pf 1) (y.1, y.2.1) (w.1, w.2.1)).1,
          (fderiv ℝ (Pf 1) (y.1, y.2.1) (w.1, w.2.1)).2, w.2.2) := fun w =>
    DFunLike.congr_fun hd.fderiv w
  exact ⟨hC, fun w => ⟨(hMt _ 0).1, by rw [he]; exact (hMt _ _).2⟩, he⟩

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {μ : ℝ} {cl : ℝ → ℝ}

include hM hPf in
/-- **A place read through the lens**: its differential is that of the reading in the lens after
the fan box and the map. -/
theorem frameMap_member (hK : IsRegionChart (reference_le g) δ (referenceChart g N))
    (hc : IsBandLevel g μ cl) {t m : ℝ} (ht : t < m)
    {F : ℝ × ℝ × ℝ → (BordismB.cylinder (atomSurface g).surface).carrier} {x : ℝ × ℝ × ℝ}
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F x)
    (hx : ((BordismB.cylinderDiffeomorph (atomSurface g).surface (F x)).1 : ℝ) < 1) :
    let Φ := fun y : ℝ × ℝ × ℝ => M ((Pf 1 (y.1, y.2.1)).1, (Pf 1 (y.1, y.2.1)).2, y.2.2)
    let B := fun z => lensPlace (referenceChart g N) t m (bandMap hc z).1
    let place := fun z => Φ (frameRead N (fun q => q) hc z)
    DifferentiableAt ℝ (fun y => place (F y)) x ∧
      place (F x) = M (fanBox (g + 2) Pf t m (B (F x))) ∧
      ∀ u, fderiv ℝ (fun y => place (F y)) x u =
        fderiv ℝ M (fanBox (g + 2) Pf t m (B (F x)))
          (fderiv ℝ (fanBox (g + 2) Pf t m) (B (F x))
            (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B (F x)
              (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F x u))) := by
  intro Φ B place
  have hread : ∀ z, place z = M (fanBox (g + 2) Pf t m (B z)) := fun z =>
    (congrArg M (fanBox_bandMap hc Pf ht z)).symm
  obtain ⟨hin, hhex⟩ := referenceChart_mem_openHexagon hK hc hx
  have hbd : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B (F x) :=
    ((((hK.contDiffOn_lensPlace t m).contDiffAt
      ((isOpen_openRounded g).mem_nhds hin)).contMDiffAt).comp (F x)
      (contMDiff_bandMap hc (F x))).mdifferentiableAt (by simp)
  have hBF : DifferentiableAt ℝ (B ∘ F) x :=
    mdifferentiableAt_iff_differentiableAt.1 (hbd.comp x hF)
  have hfan : DifferentiableAt ℝ (fanBox (g + 2) Pf t m) (B (F x)) :=
    (contDiffAt_fanBox_of_mem hPf _ _
      (by rw [straightPoint_lens]; exact pagePlace_mem_fanDomain hhex)).differentiableAt (by simp)
  have hd := (hM.differentiable (by simp) _).hasFDerivAt.comp x
    (hfan.hasFDerivAt.comp x hBF.hasFDerivAt)
  have hfun : (fun y => place (F y)) = fun y => M (fanBox (g + 2) Pf t m (B (F y))) :=
    funext fun y => hread (F y)
  refine ⟨hfun ▸ hd.differentiableAt, hread _, fun u => ?_⟩
  rw [hfun]
  refine (DFunLike.congr_fun hd.fderiv u).trans ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [← mfderiv_eq_fderiv (f := B ∘ F), mfderiv_comp x hbd hF]
  rfl

include hM hMt in
/-- **A slot of the block is shown to the viewer**, directed down its times. -/
theorem frameMap_slot {q u : ℝ × ℝ} {c : ℝ} (hPq : Pf 1 q = (1 / 2, c))
    (hPd : fderiv ℝ (Pf 1) q u = (1, 0)) {T : ℝ}
    (hpos : 0 < (fderiv ℝ M ((Pf 1 q).1, (Pf 1 q).2, T)
      ((fderiv ℝ (Pf 1) q u).1, (fderiv ℝ (Pf 1) q u).2, 0)).1) :
    let γ := fun T => M ((Pf 1 q).1, (Pf 1 q).2, T)
    IsToViewer (deriv γ T) (fderiv ℝ M ((1 / 2 : ℝ), c, T) (1, 0, 0)) ∧
      γ T = M ((1 / 2 : ℝ), c, T) ∧
      deriv γ T = fderiv ℝ M ((1 / 2 : ℝ), c, T) (0, 0, 1) := by
  intro γ
  have hγ : γ = fun T => M ((1 / 2 : ℝ), c, T) := funext fun T => by simp only [γ, hPq]
  have hline : HasDerivAt (fun T : ℝ => (((1 / 2 : ℝ), c, T) : ℝ × ℝ × ℝ)) (0, 0, 1) T :=
    (hasDerivAt_const T _).prodMk ((hasDerivAt_const T _).prodMk (hasDerivAt_id T))
  have hτ : deriv γ T = fderiv ℝ M ((1 / 2 : ℝ), c, T) (0, 0, 1) := by
    rw [hγ]
    exact ((hM.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt T hline).deriv
  refine ⟨fun hν => ?_, congrFun hγ T, hτ⟩
  rw [hτ, (hMt _ _).2, (hMt _ _).2] at hν
  simp only [mul_one, zero_mul] at hν
  rw [hτ, viewerPart, (hMt _ _).2, (hMt _ _).2, hν]
  simp only [zero_mul, mul_zero, add_zero, sub_zero, one_pow]
  refine mul_pos ?_ (by positivity)
  rw [hPd, hPq] at hpos
  exact hpos

end FurtherProofs.Orbifold

end
