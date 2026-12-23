import Canon.Lemmas.FiniteTypeFoundations.Diagrams.CompositeIntegral
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingSteps
import Canon.Lemmas.FiniteTypeFoundations.Join.SideBySide
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClaspPairing

/-!
# The integrand of a composite

The joined lift of a composite, with a row of clasps in the middle, is the pairing of the glued
series of the kernel of `T_g` with the lifts of the two parts: the integrand of the iteration
theorem for the link of a composite.

## Main definitions and results

* `CompositeKernel.lowerColours`, `CompositeKernel.upperColours`: the colours of the parts.
* `CompositeKernel.ofOpenSeries_eq_integrand`: the theorem.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi StrandChord

namespace CompositeKernel

variable {g f h : ℕ} {K J : Type}

/-- The colours of the lower part: its bottom arcs stay, its link and its top arcs are integrated
or glued. -/
def lowerColours : ArcIndex g f ⊕ K → Fin f ⊕ (K ⊕ Fin g) :=
  Sum.elim (Sum.elim (fun i => Sum.inr (Sum.inr i)) Sum.inl) fun a => Sum.inr (Sum.inl a)

/-- The colours of the upper part: its top arcs stay, its link and its bottom arcs are integrated
or glued. -/
def upperColours : ArcIndex h g ⊕ J → Fin h ⊕ (J ⊕ Fin g) :=
  Sum.elim (Sum.elim Sum.inl fun i => Sum.inr (Sum.inr i)) fun b => Sum.inr (Sum.inl b)

/-- The colours of the integrand as components of a composite. -/
def outColours :
    (Empty ⊕ (Fin f ⊕ Fin h)) ⊕ ((Fin 2 × Fin g) ⊕ (K ⊕ J)) → Components g f h K J :=
  Sum.map (Sum.elim Empty.elim Sum.swap) id

/-- **The pairing of the lifts with the series `λ`** is the integrand of the composite. -/
theorem recolour_pairing_eq_integrand (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (zN : JacobiSeries ℚ (ArcIndex h g ⊕ J)) {zT : JacobiSeries ℚ (ArcIndex g g)}
    (hT : JacobiSeries.recolour ℚ Sum.inr zT = claspRow Φ g)
    (zM : JacobiSeries ℚ (ArcIndex g f ⊕ K)) :
    JacobiSeries.recolour ℚ mergeColours
        (JacobiSeries.pairing ℚ (Kept f h K J) (Fin 2 × Fin g) (Middle g)
          (JacobiSeries.recolour ℚ (splitParts g f h K J)
            (JacobiSeries.recolour ℚ Sum.inl zN * JacobiSeries.recolour ℚ Sum.inr
              (JacobiSeries.recolour ℚ Sum.inl zT * JacobiSeries.recolour ℚ Sum.inr zM)))
          (middleKernel g)) =
      JacobiSeries.recolour ℚ outColours (CompositeIntegral.integrand (TKernel.genusGlued Φ g)
        (JacobiSeries.recolour ℚ lowerColours zM) (JacobiSeries.recolour ℚ upperColours zN)) := by
  set X := JacobiSeries.recolour ℚ (Equiv.sumAssoc (Fin f ⊕ Fin h) (K ⊕ J) (Fin g ⊕ Fin g)).symm
    (CompositeIntegral.parts (JacobiSeries.recolour ℚ lowerColours zM)
      (JacobiSeries.recolour ℚ upperColours zN)) with hX
  let ρ : ((Fin f ⊕ Fin h) ⊕ (K ⊕ J)) ⊕ Empty → Kept f h K J :=
    Sum.elim (Sum.map Sum.swap id) Empty.elim
  have hz : JacobiSeries.recolour ℚ (splitParts g f h K J)
      (JacobiSeries.recolour ℚ Sum.inl zN * JacobiSeries.recolour ℚ Sum.inr
        (JacobiSeries.recolour ℚ Sum.inl zT * JacobiSeries.recolour ℚ Sum.inr zM)) =
      JacobiSeries.recolour ℚ (Sum.map ρ id)
        (JacobiSeries.recolour ℚ (Sum.map Sum.inl Sum.inl) X *
          JacobiSeries.recolour ℚ (Sum.map Sum.inr Sum.inr) (claspRow Φ g)) := by
    rw [hX, ← hT]
    simp only [CompositeIntegral.parts, map_mul, JacobiSeries.recolour_recolour_apply]
    rw [mul_comm (JacobiSeries.recolour ℚ _ zM) (JacobiSeries.recolour ℚ _ zN), mul_assoc,
      mul_comm (JacobiSeries.recolour ℚ _ zM) (JacobiSeries.recolour ℚ _ zT)]
    refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_) <;>
      refine congrArg (fun u => JacobiSeries.recolour ℚ u _) (funext fun x => ?_)
    · rcases x with (i | i) | b <;> rfl
    · rfl
    · rcases x with (i | i) | a <;> rfl
  have hfree := JacobiSeries.pairing_recolour_free (k := ℚ) (S := Middle g)
    (id : Fin 2 × Fin g → Fin 2 × Fin g) ρ (middleKernel g)
    (JacobiSeries.recolour ℚ (Sum.map Sum.inl Sum.inl) X *
      JacobiSeries.recolour ℚ (Sum.map Sum.inr Sum.inr) (claspRow Φ g))
  rw [Sum.map_id_id, JacobiSeries.recolour_id_apply] at hfree
  set A := JacobiSeries.recolour ℚ (Equiv.sumAssoc Empty (Fin 2 × Fin g) (Fin g ⊕ Fin g)).symm
    (JacobiSeries.recolour ℚ (Sum.map id (Equiv.sumAssoc (Fin 2 × Fin g) (Fin g) (Fin g)))
      (TKernel.genusGlued Φ g)) with hA
  have hW : JacobiSeries.recolour ℚ (stepColours ∘ gluedTarget) (TKernel.genusGlued Φ g) =
      JacobiSeries.recolour ℚ (Sum.map Sum.swap id) A := by
    simp only [hA, JacobiSeries.recolour_recolour_apply]
    refine congrArg (fun u => JacobiSeries.recolour ℚ u _) (funext fun x => ?_)
    rcases x with x | ((r | i) | i) <;> first | exact x.elim | rfl
  have hfree' := JacobiSeries.pairing_recolour_free (k := ℚ) (S := Fin g ⊕ Fin g)
    (Sum.swap : Empty ⊕ (Fin 2 × Fin g) → (Fin 2 × Fin g) ⊕ Empty)
    (id : (Fin f ⊕ Fin h) ⊕ (K ⊕ J) → (Fin f ⊕ Fin h) ⊕ (K ⊕ J)) A X
  rw [Sum.map_id_id, JacobiSeries.recolour_id_apply] at hfree'
  rw [hz, JacobiSeries.pairing_comm, hfree,
    JacobiSeries.pairing_sum_left (middleKernel_mem_substantial g) X (claspRow Φ g),
    pairing_middleKernel_clasps, JacobiSeries.recolour_recolour_apply gluedTarget stepColours, hW,
    JacobiSeries.pairing_comm X, hfree', CompositeIntegral.integrand, pairBoth, ← hX, ← hA]
  simp only [JacobiSeries.recolour_recolour_apply]
  refine congrArg (fun u => JacobiSeries.recolour ℚ u _) (funext fun x => ?_)
  rcases x with (x | r) | ((i | i) | x) <;> first | exact x.elim | rfl

variable [Fintype K] [Fintype J] [DecidableEq K] [DecidableEq J]
  (hc : IsJoining (skeletonKinds fun _ : Parts g f h K J => false)
    (skeletonKinds fun _ : Components g f h K J => false) pieces)

/-- **The joined lift of a composite is the integrand of the composite.** -/
theorem ofOpenSeries_eq_integrand (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (GN : GradedCompletion.space
      (TangleSpace.degreePart ℚ (fun _ : ArcIndex h g ⊕ J => SiteKind.asterisk)))
    (GT : GradedCompletion.space
      (TangleSpace.degreePart ℚ (fun _ : ArcIndex g g => SiteKind.asterisk)))
    (GM : GradedCompletion.space
      (TangleSpace.degreePart ℚ (fun _ : ArcIndex g f ⊕ K => SiteKind.asterisk)))
    (hT : JacobiSeries.recolour ℚ Sum.inr (ofOpenSeries (ArcIndex g g) GT) = claspRow Φ g) :
    ofOpenSeries (Components g f h K J)
        (joinPlainSeries hc (sideSeries GN (sideSeries GT GM))) =
      JacobiSeries.recolour ℚ outColours (CompositeIntegral.integrand (TKernel.genusGlued Φ g)
        (JacobiSeries.recolour ℚ lowerColours (ofOpenSeries _ GM))
        (JacobiSeries.recolour ℚ upperColours (ofOpenSeries _ GN))) := by
  rw [ofOpenSeries_joinPlainSeries hc, ofOpenSeries_sideSeries, ofOpenSeries_sideSeries,
    recolour_pairing_eq_integrand Φ _ hT]

end CompositeKernel

end FiniteTypeFoundations

end
