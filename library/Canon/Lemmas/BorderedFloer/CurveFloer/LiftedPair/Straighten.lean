/-
A chart of the disc in which a lifted embedded line is the axis.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.CylinderCurve
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.DiscCharts

/-!
# Straightening a lifted line

A smooth regular embedded curve of the disc that a non-trivial element `W` shifts by one period is
the horizontal axis of some disc chart of `W`, each point sitting at its parameter.

## Main results

* `BorderedFloer.CurveFloer.exists_discChart_axis`: the chart.
-/

open Complex Filter Topology Set
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer

open CurvePosition

/-- The derivative of a curve read in a disc chart is not zero. -/
theorem DiscChart.hasDerivAt_toFun_comp {W : FreeGroup (Fin 2)} (Φ : DiscChart W)
    {L : ℝ → ℝ × ℝ} {t : ℝ} (hL : DifferentiableAt ℝ L t) (hd : deriv L t ≠ 0)
    (ht : L t ∈ disc) :
    ∃ v, v ≠ 0 ∧ HasDerivAt (fun s => Φ.toFun (L s)) v t := by
  have h := ((Φ.contDiffAt_toFun _ ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    hL.hasDerivAt
  refine ⟨_, fun e => hd ?_, h⟩
  have h2 := ((Φ.contDiff_invFun.differentiable (by simp) (Φ.toFun (L t))).hasFDerivAt).comp_hasDerivAt
    t h
  rw [e, map_zero] at h2
  have h3 : L =ᶠ[𝓝 t] fun s => Φ.invFun (Φ.toFun (L s)) :=
    (hL.continuousAt.eventually_mem (isOpen_disc.mem_nhds ht)).mono fun s hs =>
      (Φ.left_inv _ hs).symm
  exact (h2.congr_of_eventuallyEq h3).deriv

/-- **A lifted embedded line is the axis of a disc chart.** -/
theorem exists_discChart_axis {W : FreeGroup (Fin 2)} (hW : W ≠ 1) {L : ℝ → ℝ × ℝ}
    (hL : IsEquivariantCurve W L) (hs : ContDiff ℝ ∞ L) (hd : ∀ t, deriv L t ≠ 0)
    (hinj : Function.Injective L) :
    ∃ Φ : DiscChart W, ∀ t, Φ.toFun (L t) = (t, 0) := by
  obtain ⟨Φ⟩ := nonempty_discChart hW
  obtain ⟨hLc, hLd, hLW⟩ := hL
  set e : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  have he1 : e.symm (1, 0) = 1 := by apply Complex.ext <;> simp [e]
  have hΦL : ContDiff ℝ ∞ fun t => Φ.toFun (L t) := contDiff_iff_contDiffAt.2 fun t =>
    (Φ.contDiffAt_toFun _ (hLd t)).comp t hs.contDiffAt
  obtain ⟨f, g, hf, hg, hgf, hfg, hf1, hfc⟩ := Cylinder.exists_straightening
    (c := fun t => e.symm (Φ.toFun (L t))) (e.symm.contDiff.comp hΦL)
    (fun t h0 => by
      obtain ⟨v, hv, hv'⟩ := Φ.hasDerivAt_toFun_comp (hs.differentiable (by simp) t) (hd t) (hLd t)
      have h := (e.symm.hasFDerivAt.comp_hasDerivAt t hv').deriv
      rw [show (e.symm ∘ fun s => Φ.toFun (L s)) = fun s => e.symm (Φ.toFun (L s)) from rfl, h0]
        at h
      exact hv (e.symm.map_eq_zero_iff.1 h.symm))
    (fun t t' h => hinj (Φ.injOn_toFun (hLd t) (hLd t') (e.symm.injective h)))
    (fun t => by rw [hLW, Φ.shift _ (hLd t), map_add, he1])
  set F : ℝ × ℝ → ℝ × ℝ := fun z => e (f (e.symm (Φ.toFun z)))
  set G : ℝ × ℝ → ℝ × ℝ := fun p => Φ.invFun (e (g (e.symm p)))
  have hG : ContDiff ℝ ∞ G :=
    Φ.contDiff_invFun.comp (e.contDiff.comp (hg.comp e.symm.contDiff))
  have hF : ∀ z ∈ disc, ContDiffAt ℝ ∞ F z := fun z hz =>
    e.contDiff.contDiffAt.comp z (hf.contDiffAt.comp z
      (e.symm.contDiff.contDiffAt.comp z (Φ.contDiffAt_toFun z hz)))
  have hFG : ∀ p, F (G p) = p := fun p => by simp [F, G, Φ.right_inv, hfg]
  have hGF : ∀ z ∈ disc, G (F z) = z := fun z hz => by simp [F, G, hgf, Φ.left_inv z hz]
  have hshift : ∀ z ∈ disc, F (act W z) = F z + (1, 0) := fun z hz => by
    simp only [F, Φ.shift z hz, map_add, he1, hf1]
    rw [← he1, e.apply_symm_apply]
  have hax : ∀ t, F (L t) = (t, 0) := fun t => by
    simp [F, hfc, e]
  obtain ⟨Ψ, ε, -, hΨ⟩ :=
    exists_discChart_of_inverse F G hF hG (fun p => Φ.invFun_mem _) hGF hFG hshift
  exact ⟨Ψ, fun t => by simp [hΨ, hax]⟩

end BorderedFloer.CurveFloer
