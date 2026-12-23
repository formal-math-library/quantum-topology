/-
Planar and flat events have the values of their cobordisms, with one pigment.
-/
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.Values
import Canon.Lemmas.FloerLinks.RootValue.IsotopyBalanced
import Canon.Lemmas.FloerLinks.TraceMatching.Annuli

/-!
# Planar and flat events with one pigment

The trace of an isotopy of the oriented resolution is annuli and the writhe stays.  A flat piece has
the value of its cobordism, and the writhe stays, as the crossings are those outside.

## Main results

* `FloerLinks.OnePigment.hasSphereValue_of_isPlanarEvent`.
* `FloerLinks.OnePigment.hasSphereValue_of_isFlatEvent`.
-/

noncomputable section

open GlFoam hiding Space
open GlFoam.Triangulation FoamCat Knot Set AlgebraicTopology HandleCalculus
open FloerLinks.RootValue FloerLinks.Trace FurtherNotions.CobordismSign

namespace FloerLinks.OnePigment

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {k : Type} [CommRing k] {X Y : DrawnLink} {E : LinkCobordism X.link Y.link}
  {f : KhR 1 k X.diagram →ₗ[k] KhR 1 k Y.diagram}

open Classical in
/-- A planar isotopy has the value of an annulus on each component. -/
theorem hasSphereValue_of_isPlanarEvent (h : IsPlanarEvent 1 k X Y E f) :
    HasSphereValue X Y (eulerCharacteristic E.surface) (sign E • f) := by
  obtain ⟨ψ, σ, F, Φ, H, ⟨-, _, _, -, -, hF⟩, rfl, hΦ, -⟩ := h
  rw [LinkCobordism.eulerCharacteristic_of_traced E _ hΦ.1 hΦ.2, sign_of_traced E _ hΦ.1 hΦ.2,
    one_smul]
  obtain ⟨hD, hD', hσ, hc⟩ := hF
  obtain ⟨W, htr, hcomp⟩ := (hc (orientedState _) (orientedState _)).2 fun _ => rfl
  rw [show renumberSign σ (orientedState X.diagram) = 1 by simp [renumberSign, orientedState],
    one_smul] at hcomp
  obtain ⟨hthin, -⟩ := thin_of_trace htr (thickness_orientedState hD) Nat.one_pos
  obtain ⟨p, hp, hn⟩ := exists_isRootNormal_of_component hD hD' F W hthin htr.1 hcomp
  refine ⟨p, 0, F, rfl, ?_, hn⟩
  have hW : eulerChar W.vertex Finset.univ = 0 := by
    have h0 := TraceMatching.eulerChar_trace_eq_zero htr (singleColouring hthin (0 : Fin 1))
      (isCurveSelection_monochrome 0)
    refine (congrArg (eulerChar W.vertex) (Finset.ext fun t => ?_)).trans h0
    simp [Colouring.pigments, singleColouring]
  have hsign : ∑ c, (if X.diagram.IsPositive c then 1 else -1 : ℤ) =
      ∑ c, if Y.diagram.IsPositive c then 1 else -1 :=
    Fintype.sum_equiv σ _ _ fun c => by simp only [hσ.2.1 c]
  simp only [LocalMaps.rootLevel]
  rw [hp, hW, hsign]
  ring

open Classical in
/-- **A flat event, with the sign of its cobordism, has the value of its cobordism.** -/
theorem hasSphereValue_of_isFlatEvent (h : IsFlatEvent 1 k X Y E f) :
    HasSphereValue X Y (eulerCharacteristic E.surface) (sign E • f) := by
  obtain ⟨p, d, F, hf, hp, hn⟩ := exists_isRootNormal_of_isFlatEvent h
  obtain ⟨U, T, -, -, -, -, ⟨m, ⟨-, -, -, -, -, -, -, -, hcross⟩, hm, hm', -⟩, -⟩ := h
  have hsign : ∑ c, (if X.diagram.IsPositive c then 1 else -1 : ℤ) =
      ∑ c, if Y.diagram.IsPositive c then 1 else -1 :=
    Fintype.sum_equiv (finCongr (hm.trans hm'.symm)) _ _ fun c => by
      obtain ⟨h1, h2, h3, h4⟩ := hcross c (finCongr (hm.trans hm'.symm) c) rfl (hm ▸ c.2)
      have : X.diagram.IsPositive c ↔ Y.diagram.IsPositive (finCongr (hm.trans hm'.symm) c) := by
        simp only [DrawnDiagram.IsPositive, h1, h2, h3, h4]
      simp only [this]
  refine ⟨p, d, F, hf, ?_, hn⟩
  simp only [LocalMaps.rootLevel]
  rw [hsign, hp]
  ring

end FloerLinks.OnePigment

end
