/-
The cohomology of the kernels of diagrams without ends in a larger ambient space.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Ambient.Diagrams
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.Unoriented

/-!
# The cohomology of a closed diagram in a larger ambient space

The transport from a larger ambient space is restriction along an identification of the opens and
weights, an exact functor, so it keeps the bigraded cohomology of objects on the point.  Hence the
cohomology of the kernel of a diagram without ends, and of its unoriented kernel, does not depend
on the ambient space, and it may be taken in one whose blocks are longer than every line.

## Main results

* `CautisKamnitzer.nonempty_bigradedCohomology_tangleKernel_ambient`
* `CautisKamnitzer.nonempty_bigradedCohomology_unorientedKernel_ambient`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) {N M : ℕ}

/-- Transport keeps the bigraded cohomology of objects on the point. -/
theorem nonempty_bigradedCohomology_ambientTransport (h : N ≤ M)
    (K : DerivedCategory
      ((chartDiagram (Nat.zero_le M) 2 w).prod (chartDiagram (Nat.zero_le M) 2 w)).Modules)
    (i j : ℤ) :
    Nonempty (bigradedCohomology w ((ambientTransport w h (Nat.zero_le N) (Nat.zero_le M)
      (Nat.zero_le N) (Nat.zero_le M)).obj K) i j ≃ₗ[ℂ] bigradedCohomology w K i j) := by
  obtain ⟨e⟩ := DerivedCategory.nonempty_homology_mapDerivedCategory_iso
    (isReindexing_ambientPairMap h 2 w (Nat.zero_le N) (Nat.zero_le M) (Nat.zero_le N)
      (Nat.zero_le M)).restriction K i
  exact ⟨((evaluation _ _).obj (weightSite w N j)).mapIso
    ((ObjectProperty.ι _).mapIso e) |>.toLinearEquiv⟩

/-- **The cohomology of the kernel of a closed diagram does not depend on the ambient space.** -/
theorem nonempty_bigradedCohomology_tangleKernel_ambient (D : TangleDiagram [] [])
    (h : N ≤ M) (hD : D.width ≤ N) (i j : ℤ) :
    Nonempty (bigradedCohomology w (tangleKernel w D N (Nat.zero_le N) (Nat.zero_le N)) i j ≃ₗ[ℂ]
      bigradedCohomology w (tangleKernel w D M (Nat.zero_le M) (Nat.zero_le M)) i j) := by
  obtain ⟨e⟩ := nonempty_transport_tangleKernel (w := w) (h := h) D hD (Nat.zero_le N)
    (Nat.zero_le N)
  obtain ⟨f⟩ := nonempty_bigradedCohomology_ambientTransport w h
    (tangleKernel w D M (Nat.zero_le M) (Nat.zero_le M)) i j
  exact ⟨(((evaluation _ _).obj (weightSite w N j)).mapIso ((ObjectProperty.ι _).mapIso
    ((DerivedCategory.homologyFunctor _ i).mapIso e.symm))).toLinearEquiv.trans f⟩

/-- **The cohomology of the unoriented kernel of a closed diagram does not depend on the ambient
space.** -/
theorem nonempty_bigradedCohomology_unorientedKernel_ambient (D : TangleDiagram [] [])
    (h : N ≤ M) (hD : D.width ≤ N) (i j : ℤ) :
    Nonempty (bigradedCohomology w (unorientedKernel w D N (Nat.zero_le N) (Nat.zero_le N)) i j
      ≃ₗ[ℂ]
      bigradedCohomology w (unorientedKernel w D M (Nat.zero_le M) (Nat.zero_le M)) i j) := by
  have key : ∀ (L : ℕ), ∀ i' j' : ℤ, Nonempty
      (bigradedCohomology w (tangleKernel w D L (Nat.zero_le L) (Nat.zero_le L)) i' j' ≃ₗ[ℂ]
        bigradedCohomology w (unorientedKernel w D L (Nat.zero_le L) (Nat.zero_le L))
          (i' + ((numPositive D : ℤ) - numNegative D))
          (j' - (2 * (numNegative D : ℤ) - numPositive D))) := fun L i' j' => by
    obtain ⟨e⟩ := nonempty_tangleKernel_iso_shiftTwist w D (Nat.zero_le L) (Nat.zero_le L)
    obtain ⟨f⟩ := nonempty_bigradedCohomology_shiftTwist w
      (unorientedKernel w D L (Nat.zero_le L) (Nat.zero_le L))
      ((numPositive D : ℤ) - numNegative D) (2 * (numNegative D : ℤ) - numPositive D) i' j'
    exact ⟨(((evaluation _ _).obj (weightSite w L j')).mapIso ((ObjectProperty.ι _).mapIso
      ((DerivedCategory.homologyFunctor _ i').mapIso e))).toLinearEquiv.trans f⟩
  have := key N (i - ((numPositive D : ℤ) - numNegative D))
    (j + (2 * (numNegative D : ℤ) - numPositive D))
  have hM := key M (i - ((numPositive D : ℤ) - numNegative D))
    (j + (2 * (numNegative D : ℤ) - numPositive D))
  rw [Int.sub_add_cancel, Int.add_sub_cancel] at this hM
  obtain ⟨a⟩ := this
  obtain ⟨b⟩ := hM
  obtain ⟨c⟩ := nonempty_bigradedCohomology_tangleKernel_ambient w D h hD
    (i - ((numPositive D : ℤ) - numNegative D)) (j + (2 * (numNegative D : ℤ) - numPositive D))
  exact ⟨a.symm.trans (c.trans b)⟩

end CautisKamnitzer

end
