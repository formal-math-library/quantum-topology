/-
The kernels of tangle diagrams are bounded coherent.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Kernels
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.ConvolutionCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.EvaluationInduction
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelSheavesCoherent

/-!
# The kernels of tangle diagrams are bounded coherent

The kernels of caps, cups and crossings are coherent sheaves in one degree up to twist, and
convolution keeps bounded coherent cohomology, so the kernel of a diagram has bounded coherent
cohomology.

## Main results

* `CautisKamnitzer.isBoundedCoherent_capKernel`, `isBoundedCoherent_cupKernel`,
  `isBoundedCoherent_crossingKernel`
* `CautisKamnitzer.isBoundedCoherent_composedKernel`, `isBoundedCoherent_tangleKernel`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram Limits

open ZeroObject

noncomputable section

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) {N a : ℕ}

/-- A coherent sheaf in one degree, twisted, is bounded coherent. -/
theorem isBoundedCoherent_shiftedSheaf {P : Type} [Preorder P] {X : GradedRingDiagram P}
    {M : X.Modules} (hM : IsCoherent M) (m k : ℤ) : isBoundedCoherent X (shiftedSheaf M m k) :=
  isBoundedCoherent_derivedTwist (isBoundedCoherent_singleFunctor hM m) k

/-- **The kernel of a cap is bounded coherent.** -/
theorem isBoundedCoherent_capKernel (ha : a ≤ N) (ha₂ : a + 2 ≤ N) (i : Fin (a + 1)) :
    isBoundedCoherent _ (capKernel w ha ha₂ i) :=
  isBoundedCoherent_shiftedSheaf (isCoherent_capSheaf _ _ _ _ i) _ _

/-- **The kernel of a cup is bounded coherent.** -/
theorem isBoundedCoherent_cupKernel (ha₂ : a + 2 ≤ N) (ha : a ≤ N) (i : Fin (a + 1)) :
    isBoundedCoherent _ (cupKernel w ha₂ ha i) :=
  isBoundedCoherent_shiftedSheaf (isCoherent_cupSheaf _ _ _ _ i) _ _

/-- **The kernels of the crossings are bounded coherent.** -/
theorem isBoundedCoherent_crossingKernel (ha₂ : a + 2 ≤ N) (l : Fin 4) (i : Fin (a + 1)) :
    isBoundedCoherent _ (crossingKernel w ha₂ l i) :=
  match l with
  | 0 => isBoundedCoherent_shiftedSheaf (isCoherent_crossingSheaf _ _ _ i) _ _
  | 1 => isBoundedCoherent_shiftedSheaf (isCoherent_twistedCrossingSheaf _ _ _ i) _ _
  | 2 => isBoundedCoherent_shiftedSheaf (isCoherent_crossingSheaf _ _ _ i) _ _
  | 3 => isBoundedCoherent_shiftedSheaf (isCoherent_twistedCrossingSheaf _ _ _ i) _ _

variable {u v : List Bool}

/-- **The composite kernel of a diagram is bounded coherent** if those of the crossings are. -/
theorem isBoundedCoherent_composedKernel
    {T : ∀ (_ : Fin 4) (a : ℕ) (ha₂ : a + 2 ≤ N) (_ : Fin (a + 1)),
      DerivedCategory ((chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)).Modules}
    (hT : ∀ l a ha₂ i, isBoundedCoherent _ (T l a ha₂ i)) (D : TangleDiagram u v)
    (hv : v.length ≤ N) (hu : u.length ≤ N) :
    isBoundedCoherent _ (composedKernel w T D hv hu) := by
  refine D.evaluate_induction (K := fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules)
    (fun a b f => ∀ (ha : a ≤ N) (hb : b ≤ N), isBoundedCoherent _ (f ha hb)) ?_ ?_ ?_ ?_ ?_ hv hu
  · exact fun k ha _ => isBoundedCoherent_singleFunctor (isCoherent_diagonalSheaf ha 2 w) 0
  · intro a b c x y hx hy ha hc
    by_cases hb : b ≤ N
    · let := wordOrder b
      simp only [dif_pos hb]
      exact isBoundedCoherent_convolution hb 2 w
        (isPolynomialLocalization_chartDiagram ha 2 w) (isPolynomialLocalization_chartDiagram hc 2 w)
        (hx hb hc) (hy ha hb)
    · simp only [dif_neg hb]
      exact (isBoundedCoherent _).prop_of_isZero (isZero_zero _)
  · exact fun k i ha ha₂ => isBoundedCoherent_capKernel w ha ha₂ i
  · exact fun k i ha₂ ha => isBoundedCoherent_cupKernel w ha₂ ha i
  · exact fun l k i ha₂ _ => hT l k ha₂ i

/-- **The kernel of a diagram is bounded coherent.** -/
theorem isBoundedCoherent_tangleKernel (D : TangleDiagram u v) (hv : v.length ≤ N)
    (hu : u.length ≤ N) : isBoundedCoherent _ (tangleKernel w D N hv hu) :=
  isBoundedCoherent_composedKernel w (fun _ _ ha₂ i => isBoundedCoherent_crossingKernel w ha₂ _ i)
    D hv hu

end CautisKamnitzer
