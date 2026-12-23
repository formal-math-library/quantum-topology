/-
The edges at a crossing are large, from the exchanges of the kernels.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.CrossingExchanges
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.EdgeLargeRows

/-!
# The edges at a crossing are large, from the exchanges of the kernels

The unoriented kernel of a crossing, shifted, is a cone of a morphism `δ` between the kernels of
its resolutions.  If the sheaves of crossings exchange the two crossed entries of a direction and
the vertical resolution keeps every direction, a natural map of the layers with the components of
the transform of `δ` is large in the values at objects with bounded coherent components.

## Main results

* `CautisKamnitzer.unorientedCrossing_exchanges`
* `CautisKamnitzer.exists_large_crossingEdge`
-/

noncomputable section

open CategoryTheory Pretriangulated AlgebraicGeometry GradedRingDiagram Diagram

namespace CautisKamnitzer

variable {w : Fin 2 → ℤ} {N m : ℕ} {hm : m + 2 < N} {i : Fin (m + 1)}

/-- The crossing swaps the unit directions at its two places. -/
theorem swapDirection_single (i : Fin (m + 1)) :
    (swapDirection i (fun k : Fin (m + 2) => (Pi.single i.val 1 : ℕ → ℂ) k) =
        fun k : Fin (m + 2) => (Pi.single (i.val + 1) 1 : ℕ → ℂ) k) ∧
      swapDirection i (fun k : Fin (m + 2) => (Pi.single (i.val + 1) 1 : ℕ → ℂ) k) =
        fun k : Fin (m + 2) => (Pi.single i.val 1 : ℕ → ℂ) k := by
  constructor <;> funext k <;>
    simp only [swapDirection, Function.comp_apply, Equiv.swap_apply_def, Pi.single_apply] <;>
    split_ifs <;> simp_all [Fin.ext_iff]

/-- **The shifts of the unoriented kernel of a crossing exchange its two dots.** -/
theorem unorientedCrossing_exchanges (hZ : HasCrossingExchanges w N) (o : Bool) {s : ℤ}
    {K : DerivedCategory (crossingProduct hm.le 2 w).Modules}
    (e : K ≅ (unorientedCrossingKernel w hm.le (crossingType false false o) i)⟦s⟧)
    {A : DerivedCategory (chartDiagram hm.le 2 w).Modules} (hA : isBoundedCoherent _ A) :
    TransformsDot hm.le 2 w K (placeTheta w hm i.val) (placeTheta w hm (i.val + 1)) A ∧
      TransformsDot hm.le 2 w K (placeTheta w hm (i.val + 1)) (placeTheta w hm i.val) A := by
  obtain ⟨M, k, hM, hU⟩ : ∃ (M : (crossingProduct hm.le 2 w).Modules) (k : ℤ),
      (M = crossingSheaf 2 w hm.le i ∨ M = twistedCrossingSheaf 2 w hm.le i) ∧
        unorientedCrossingKernel w hm.le (crossingType false false o) i = shiftedSheaf M 0 k := by
    rw [unorientedCrossingKernel_crossingType]
    cases o
    exacts [⟨_, _, .inr rfl, rfl⟩, ⟨_, _, .inl rfl, rfl⟩]
  rw [hU] at e
  have hK := hZ hm i s k M hM K
    ⟨e ≪≫ (((crossingProduct hm.le 2 w).derivedTwist k).commShiftIso s).symm.app _⟩
  obtain ⟨h₁, h₂⟩ := swapDirection_single i
  have hi := hK (fun k : Fin (m + 2) => (Pi.single i.val 1 : ℕ → ℂ) k) hA
  have hj := hK (fun k : Fin (m + 2) => (Pi.single (i.val + 1) 1 : ℕ → ℂ) k) hA
  rw [h₁] at hi
  rw [h₂] at hj
  exact ⟨hi, hj⟩

variable (hN : 0 < N)

/-- **The edges at a crossing are large**: a map of the values that comes from the morphism of a
cone on the unoriented kernel kills only what the sum of two dots next to the crossing kills, or
reaches all that it reaches, at objects with bounded coherent components. -/
theorem exists_large_crossingEdge (hE : HasDotExchanges w N) (hZ : HasCrossingExchanges w N)
    {B : List LayerStep} {i : ℕ} (hi : i < m + 1) {b : Bool}
    (δ : ∀ hm : m + 2 < N, resolutionKernel w hm.le b false ⟨i, hi⟩ ⟶
      resolutionKernel w hm.le (!b) true ⟨i, hi⟩)
    (hT : ∀ hm, ∃ (j : resolutionKernel w hm.le (!b) true ⟨i, hi⟩ ⟶
        (unorientedCrossingKernel w hm.le (crossingType false false (!b)) ⟨i, hi⟩)⟦(1 : ℤ)⟧)
      (p : (unorientedCrossingKernel w hm.le (crossingType false false (!b)) ⟨i, hi⟩)⟦(1 : ℤ)⟧ ⟶
        (resolutionKernel w hm.le b false ⟨i, hi⟩)⟦(1 : ℤ)⟧),
      Triangle.mk (δ hm) j p ∈ distTriang _)
    (e : (layerFunctors w hN).along (.inr ((b, false), i) :: B) (m + 2) ⟶
      (layerFunctors w hN).along (.inr ((!b, true), i) :: B) (m + 2))
    (he : ∀ Y, ∃ η : (layerStepFunctor w N (.inr ((b, false), i)) (m + 2)).obj Y ⟶
        (layerStepFunctor w N (.inr ((!b, true), i)) (m + 2)).obj Y,
      (∀ hm : m + 2 < N, η ⟨hm⟩ = (crossingStepEvalIso w hi b false hm).hom.app Y ≫
        ((selfTransform hm.le 2 w).map (δ hm)).app (Y ⟨hm⟩) ≫
          (crossingStepEvalIso w hi (!b) true hm).inv.app Y) ∧
      e.app Y = ((layerFunctors w hN).along B (m + 2)).map η) :
    ∃ p q : ℕ × ℕ, (p.1 = B.length ∨ p.1 = B.length + 1) ∧ p.2 < i + 2 ∧
      (q.1 = B.length ∨ q.1 = B.length + 1) ∧ q.2 < i + 2 ∧
      ((∀ Y : RowCategory w N (m + 2), (∀ h, isBoundedCoherent _ (Y h)) →
          LinearMap.ker (e.app Y).hom ≤ LinearMap.ker
            ((layerFunctors w hN).dotEnd (.inr ((b, false), i) :: B) Y p +
              (layerFunctors w hN).dotEnd (.inr ((b, false), i) :: B) Y q)) ∨
        ∀ Y : RowCategory w N (m + 2), (∀ h, isBoundedCoherent _ (Y h)) →
          LinearMap.range
            ((layerFunctors w hN).dotEnd (.inr ((!b, true), i) :: B) Y p +
              (layerFunctors w hN).dotEnd (.inr ((!b, true), i) :: B) Y q) ≤
            LinearMap.range (e.app Y).hom) := by
  refine ⟨(B.length, i), (B.length, i + 1), Or.inl rfl, by simp, Or.inl rfl, by simp, ?_⟩
  choose j p hd using hT
  cases b
  · left
    intro Y hY
    obtain ⟨η, hη, hη'⟩ := he Y
    rw [hη']
    exact ker_crossingEdge_le hN hi hη (fun hm => inv_rot_of_distTriang _ (hd hm))
      (fun hm => unorientedCrossing_exchanges hZ true (i := ⟨i, hi⟩) (s := 0)
        ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (add_neg_cancel 1)).app _ ≪≫
          ((shiftFunctorZero _ ℤ).app _).symm) (hY ⟨hm⟩))
      fun hm a => hE.still hm ⟨i, hi⟩ false _ (hY ⟨hm⟩)
  · right
    intro Y hY
    obtain ⟨η, hη, hη'⟩ := he Y
    rw [hη']
    exact range_crossingEdge_le hN hi hη hd
      (fun hm => unorientedCrossing_exchanges hZ false (i := ⟨i, hi⟩) (Iso.refl _) (hY ⟨hm⟩))
      fun hm a => hE.still hm ⟨i, hi⟩ true _ (hY ⟨hm⟩)

end CautisKamnitzer

end
