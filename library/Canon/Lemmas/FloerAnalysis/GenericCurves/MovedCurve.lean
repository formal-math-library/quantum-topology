/-
Discs moved with the circles of a diagram are holomorphic curves in the symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Family
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.FloerAnalysis.REG.StripDisc

/-!
# The curves of the moved discs

A family of diffeomorphisms of a symmetric product moves the tori of a diagram and carries discs for
its paths to holomorphic discs.  These depend continuously on the parameter, the disc and the point.

## Main results

* `FloerAnalysis.GenericCurves.IsMovingFamily.contMDiffAt_curve`: they are holomorphic.
* `FloerAnalysis.GenericCurves.IsMovingFamily.continuousAt_curve`: they are continuous.
-/

open Complex.HadamardThreeLines Filter FloerAnalysis.TR HeegaardFloer Metric Set Topology
open SymmetricProductSpace
open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

/-- The value of a disc at a point of the strip is continuous in the disc and the point. -/
theorem continuousAt_stripForm_eval {X : Type*} [TopologicalSpace X]
    (u : C(closedBall (0 : ℂ) 1, X)) {ζ : ℂ} (hζ : ζ ∈ verticalStrip 0 1) :
    ContinuousAt (fun a : C(closedBall (0 : ℂ) 1, X) × ℂ => stripForm a.1 (a.2.re, a.2.im))
      (u, ζ) := by
  have h1 : ContinuousOn (fun a : C(closedBall (0 : ℂ) 1, X) × ℂ => stripForm a.1 (a.2.re, a.2.im))
      (univ ×ˢ verticalStrip 0 1) := by
    have hmem : ∀ a : (univ : Set C(closedBall (0 : ℂ) 1, X)) ×ˢ verticalStrip 0 1,
        HeegaardFloer.stripMap a.1.2 ∈ closedBall (0 : ℂ) 1 := fun a =>
      StripDisc.stripMap_mem_closedBall ⟨a.2.2.1.le, a.2.2.2.le⟩
    rw [continuousOn_iff_continuous_domRestrict]
    have h2 : Continuous fun a : (univ : Set C(closedBall (0 : ℂ) 1, X)) ×ˢ verticalStrip 0 1 =>
        HeegaardFloer.stripMap a.1.2 := continuous_iff_continuousAt.2 fun a =>
      ContinuousAt.comp (f := fun a : (univ : Set C(closedBall (0 : ℂ) 1, X)) ×ˢ
        verticalStrip 0 1 => a.1.2) (StripDisc.contDiffAt_stripMap (n := 0)
          (exp_pi_I_mul_add_I_ne_zero a.2.2.1.le a.2.2.2.le)).continuousAt (by fun_prop)
    exact (continuous_eval.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (h2.subtype_mk hmem))).congr fun a => (StripDisc.diskExtension_apply (hmem a)).symm.trans
        (congrArg (fun z => diskExtension a.1.1 (HeegaardFloer.stripMap z))
          (Complex.re_add_im a.1.2).symm)
  exact h1.continuousAt ((isOpen_univ.prod (isOpen_Ioo.preimage Complex.continuous_re)).mem_nhds
    ⟨mem_univ _, hζ⟩)

variable {D : FarFloer.Based.BasedDiagram} {A : FarFloer.Based.AnalyticData D} {n : ℕ}
  {a b : Fin n → Circle → D.Surface} {φ : OpenPartialHomeomorph D.Surface ℂ}
  {Λ : ℂ → Parameters a b →L[ℝ] ℂ} {U : Set (Parameters a b)}
  {Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
    ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d}
  {G : Parameters a b → A.PathsOf}

/-- The moved discs are holomorphic. -/
theorem IsMovingFamily.contMDiffAt_curve (H : IsMovingFamily A φ Λ U Θ G) {c : Parameters a b}
    (hc : c ∈ U) {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) (G c).1 v) {ζ : ℂ} (hζ : ζ ∈ verticalStrip 0 1) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin D.d → ℂ) ω (fun w : ℂ => Θ c (stripForm v (w.re, w.im))) ζ :=
  (contMDiffAt_stripForm (ModuliTransport.isHolomorphicDisk_comp (H.intertwines _ hc) hv)
    hζ).congr_of_eventuallyEq (.of_forall fun _ => (MaslovTransport.diskExtension_comp
      ((Θ c).toHomeomorph : C(SymmetricProductSpace D.Surface D.d,
        SymmetricProductSpace D.Surface D.d)) v _).symm)

/-- The moved discs depend continuously on the parameter, the disc and the point. -/
theorem IsMovingFamily.continuousAt_curve (H : IsMovingFamily A φ Λ U Θ G) {c : Parameters a b}
    (hc : c ∈ U) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) {ζ : ℂ}
    (hζ : ζ ∈ verticalStrip 0 1) :
    ContinuousAt (fun o : Parameters a b × C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace D.Surface D.d) × ℂ => Θ o.1 (stripForm o.2.1 (o.2.2.re, o.2.2.im)))
      (c, u, ζ) :=
  ContinuousAt.comp (g := fun a : Parameters a b × SymmetricProductSpace D.Surface D.d => Θ a.1 a.2)
    (H.contMDiffOn.continuousOn.continuousAt
      ((H.isOpen.prod isOpen_univ).mem_nhds ⟨hc, mem_univ _⟩))
    (continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (x := (c, u, ζ))
      (continuousAt_stripForm_eval u hζ) continuousAt_snd))

end FloerAnalysis.GenericCurves
