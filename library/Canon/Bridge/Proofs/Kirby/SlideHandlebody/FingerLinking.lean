/-
The self-linking of the finger.
-/
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.FingerIsotopy
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber

/-!
# The self-linking of the finger

The finger is a reparametrised copy of the first curve moved by an isotopy that carries the
framing along, so its vertical framing has the self-linking of that of the first curve.

## Main results

* `Kirby.SlideHandlebody.hasPushOffLinking_comp`: reparametrisations keep self-linking.
* `Kirby.SlideHandlebody.SlideWindow.fingerFraming_linking`: the self-linking of the finger.
-/

noncomputable section

open Set Function Canon Canon.Skein.Slide Real
open scoped ContDiff Topology

namespace Kirby.SlideHandlebody

/-- Reparametrisations keep self-linking. -/
theorem hasPushOffLinking_comp {γ v : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : IsEmbeddedLoop γ)
    (hv : IsFraming γ v) (h : CircleReparam) {k : ℤ} (hk : HasPushOffLinking γ v k) :
    HasPushOffLinking (fun t => γ (h.toFun t)) (fun t => v (h.toFun t)) k := by
  have := HasPushOffLinking.of_family
    (Γ := fun u t => γ ((h.path u).toFun t)) (W := fun u t => v ((h.path u).toFun t))
    (hγ.smooth.comp h.contDiff_path) (hv.smooth.comp h.contDiff_path)
    (fun _ => periodic_comp_circleReparam hγ.periodic _)
    (fun _ s t e => hγ.toLink.exists_int_of_comp_circleReparam_eq (0 : Fin 1) _ e)
    (fun _ => hγ.toLink.deriv_comp_circleReparam_ne_zero (0 : Fin 1) _)
    (fun u => hv.comp (h.path u).smooth
      (fun t => ⟨1, by simp [(h.path u).map_add_one]⟩) hγ.smooth) (k := k)
    (by simpa [CircleReparam.path] using hk)
  simpa [CircleReparam.path] using this

namespace SlideWindow

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {D : SlideData S} (C : SlideWindow D)

/-- The first curve is an embedded loop, framed by its vertical. -/
theorem isEmbeddedLoop_a : IsEmbeddedLoop D.a ∧ IsFraming D.a D.va := by
  refine ⟨⟨D.smooth_a, D.periodic_a, fun t => (D.independent_a t).ne_zero 0, D.injective_a⟩,
    D.smooth_va, D.periodic_va, fun t c e => ?_⟩
  have := (LinearIndependent.pair_iff.1 (D.independent_a t) c (-1) (by rw [e]; module)).2
  norm_num at this

/-- **The finger has the self-linking of the first curve.** -/
theorem fingerFraming_linking {k : ℤ} (hk : HasPushOffLinking D.a D.va k) :
    HasPushOffLinking C.fingerCurve C.fingerFraming k := by
  obtain ⟨H, W, α, hHs, hWs, hHl, hWf, hH1, hW1, hH0, -⟩ := C.exists_fingerMotion
  have := hasPushOffLinking_comp (isEmbeddedLoop_a).1 (isEmbeddedLoop_a).2 α hk
  rw [← funext fun t => (hH0 t).1, ← funext fun t => (hH0 t).2] at this
  rw [← hH1, ← hW1]
  exact this.of_family hHs hWs (fun u => (hHl u).periodic) (fun u => (hHl u).eq_imp)
    (fun u => (hHl u).deriv_ne_zero) hWf

end SlideWindow

end Kirby.SlideHandlebody

end
