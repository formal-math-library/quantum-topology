/-
Admissibility of the code of a vertex of the cube.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.DeleteAdmissible
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.VertexCode

/-!
# The codes of the vertices are admissible

Deleting the first arcs of several strips, one strip at a time, keeps an admissible code
admissible.  The mirror of an admissible code is admissible, so this also holds when the other
arcs are deleted.

## Main results

* `FloerAnalysis.Gadget.isAdmissibleCode_outsideArcs`: the code without the first arcs.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {ι : Type*}
  {o : ι → Fin m × ZMod 4} {L k N : ι → ℕ}
  (h : ∀ j, IsStrip hc (o j) P (L j) (k j) (N j))
  (hdist : Injective fun j => circ ((o j).1, false))

include h hdist

/-- **An admissible code stays admissible without the first arcs of a set of strips.** -/
theorem isAdmissibleCode_outsideArcs (hgood : IsRigidBase edge P)
    (hadm : IsAdmissibleCode edge P) :
    ∀ (T : Finset ι) {m₁ : ℕ} (e : Fin m₁ → Fin m) (_ : Injective e)
      (hR : MeetsCircles circ (Set.range e)), Set.range e = outsideArcs hc o k T →
      IsAdmissibleCode (deleteEdge e hR (hc := hc)) (deleteBase hc e P) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro m₁ e he hR hr G hG hpos d
    have hall : ∀ p, p ∈ Set.range e := fun p => by rw [hr]; simp [outsideArcs]
    have hd : IsDeletable hc (Set.range e) P := by
      rw [hr] at hR ⊢
      exact isDeletable_outsideArcs h hdist hR hgood.sat (hgood.four hc)
    have hk := hd.isKeptInvariant_liftFun he hG.1 hG.2.1
    have hl := hd.fill_liftFun_liftDart he hG.1 hG.2.1
    have hflat := hd.isFlat_fill hk
    refine (hl d).symm.trans (hadm _ ⟨fun u => hd.fill_faceNext hk u
      fun _ hu => absurd (hall _) hu, fun u hu => hflat.apply_of_mem hd hu, fun p => ?_⟩
      (fun u => ?_) _)
    · obtain ⟨q, rfl⟩ := hall p
      have e1 := hG.2.2 q
      simp only [← hl, liftDart, notMem_empty, if_false] at e1 ⊢
      exact e1
    · obtain ⟨u', rfl⟩ := exists_liftDart_eq (hall u.1)
      rw [hl]
      exact hpos u'
  | insert j T hj ih =>
    intro m₂ e he hR hr
    obtain ⟨m₁, e₁, e₂, he₁, hR₁, o₁, h₁, hd₂, rfl, he₂, hr₁, -, hr₂, hedge, hbase⟩ :=
      exists_step h hdist hgood hj he hR hr fun e₁ he₁ hR₁ hr₁ =>
        (rigid_and_submatrix h hdist hgood T e₁ he₁ hR₁ hr₁).1
    have hres := h₁.isAdmissibleCode_deleteEdge hr₂ hd₂ he₂ (ih e₁ he₁ hR₁ hr₁)
    rwa [hbase, hedge] at hres

end FloerAnalysis.Gadget
