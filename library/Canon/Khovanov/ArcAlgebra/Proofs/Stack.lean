/-
The complex of stacked tangle diagrams is the tensor product over the middle arc algebra.
-/
import Canon.Khovanov.ArcAlgebra.Proofs.Invariance
import Canon.Khovanov.ArcAlgebra.Statements
import Canon.Lemmas.Khovanov.ArcAlgebra.StackIsotopy
import Canon.Lemmas.Khovanov.ArcAlgebra.StackTensorIso

/-!
# Composition of tangles is the tensor product

The proof of Khovanov's proposition on the complex of a composite of tangles.
-/

open CategoryTheory TangleB RightGradedModuleCat

namespace KhovanovArc

/-- **Composition of tangles is the tensor product over the arc algebra**, proved.

Route: a resolution of the stack is a pair of resolutions, and Khovanov's contraction is a
bijection from the tensor product of their bimodules (`KhovanovArc.composeMap_lift_bijective`)
that commutes with the saddles (`KhovanovArc.saddleMap_composeMap_left`,
`KhovanovArc.saddleMap_composeMap_right`); with the sign of the shifts these bijections form an
isomorphism of complexes (`KhovanovArc.exists_isContraction_iso`).  The stacked code presents a
tangle isotopic to the composite (`TangleB.PD.exists_presents_stack_isotopicB`), and diagram
independence (`KhovanovArc.tangleComplex_invariant_proved`) gives the homotopy equivalence. -/
theorem tangleComplex_stack_proved {k m n : ℕ} :
    (∀ (D₂ : PD (2 * m) (2 * k)) (D₁ : PD (2 * n) (2 * m)) (o₂ : D₂.Orientation)
        (o₁ : D₁.Orientation)
        (h : ∀ j : Fin (2 * m),
          o₂.out (Sum.inr (α := Fin D₂.numCrossings × ZMod 4) (Sum.inl j)) =
            !o₁.out (Sum.inr (α := Fin D₁.numCrossings × ZMod 4) (Sum.inr j))),
      ∃ e : GradedBimodule.tensorComplex (tangleComplex D₂ o₂) (tangleComplex D₁ o₁) ≅
          tangleComplex (D₂.stack D₁) (o₂.stack o₁ h), IsContraction h e.hom) ∧
    ∀ {a₂ c₂ a₁ c₁ a c : ℕ} (T₂ T₂' : TangleB a₂ c₂) (T₁ T₁' : TangleB a₁ c₁)
      (T T' : TangleB a c), IsStacking T₂ T₁ T → T₂.IsotopicB T₂' → T₁.IsotopicB T₁' →
      T.IsotopicB T' →
      ∀ (D₂ : PD (2 * m) (2 * k)) (D₁ : PD (2 * n) (2 * m)) (D : PD (2 * n) (2 * k))
        (o₂ : D₂.Orientation) (o₁ : D₁.Orientation) (o : D.Orientation),
        D₂.Presents o₂ T₂' → D₁.Presents o₁ T₁' → D.Presents o T' →
        Nonempty (HomotopyEquiv (tangleComplex D o)
          (GradedBimodule.tensorComplex (tangleComplex D₂ o₂) (tangleComplex D₁ o₁))) := by
  refine ⟨exists_tensorComplex_iso_stack, ?_⟩
  intro a₂ c₂ a₁ c₁ a c T₂ T₂' T₁ T₁' T T' hT i₂ i₁ i D₂ D₁ D o₂ o₁ o h₂ h₁ hD
  obtain ⟨hmid, S, hS, hiso⟩ := PD.exists_presents_stack_isotopicB hT i₂ i₁ h₂ h₁
  obtain ⟨e, -⟩ := exists_tensorComplex_iso_stack D₂ D₁ o₂ o₁ hmid
  obtain ⟨H⟩ := tangleComplex_invariant_proved T' S (i.symm.trans hiso) D (D₂.stack D₁) o
    (o₂.stack o₁ hmid) hD hS
  exact ⟨H.trans (HomotopyEquiv.ofIso e.symm)⟩

end KhovanovArc
