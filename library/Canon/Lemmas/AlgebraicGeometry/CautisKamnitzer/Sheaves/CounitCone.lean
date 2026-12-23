/-
The cone of the counit at a cap.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.TwistKernels
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingRelations
import Canon.Lemmas.FurtherTheory.KernelCones.CounitCones
import Canon.Lemmas.FurtherNotions.EquivariantSheaf.ConvolveAdjunction
import Canon.Lemmas.StatementNotions.EquivariantSheaf.TransformComposition

/-!
# The cone of the counit at a cap

The twisted sheaf of a crossing is a cone of the counit at the kernel of a cap.

## Main results

* `CautisKamnitzer.isCounitCone_of_iso_twistedObject`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram

open FurtherTheory.EquivariantSheaf FurtherNotions.EquivariantSheaf

namespace CautisKamnitzer

/-- The third vertex of a distinguished triangle may be moved along an isomorphism. -/
theorem exists_distTriang_of_iso_third {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {x y z z' : C}
    {f : x ⟶ y} {g : y ⟶ z} {h : z ⟶ x⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (e : z ≅ z') :
    ∃ (g' : y ⟶ z') (h' : z' ⟶ x⟦(1 : ℤ)⟧), Triangle.mk f g' h' ∈ distTriang C :=
  ⟨g ≫ e.hom, e.inv ≫ h, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl x) (Iso.refl y) e.symm (show f ≫ 𝟙 y = 𝟙 x ≫ f by simp)
      (show (g ≫ e.hom) ≫ e.inv = 𝟙 y ≫ g by simp)
      (show (e.inv ≫ h) ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 x) = e.inv ≫ h by simp))⟩

attribute [local instance] wordOrder

variable {w : Fin 2 → ℤ} {N n : ℕ} {hn : n + 2 ≤ N} {hn' : n ≤ N} {i : Fin (n + 1)}

/-- **The twisted sheaf of a crossing is a cone of the counit at a cap.** -/
theorem isCounitCone_of_iso_twistedObject
    {P : BoundedDerived ((chartDiagram hn' 2 w).prod (chartDiagram hn 2 w))}
    {C : BoundedDerived ((chartDiagram hn 2 w).prod (chartDiagram hn 2 w))}
    (p : (toModules _).obj P ≅ capKernel w hn' hn i)
    (c : (toModules _).obj C ≅ twistedObject hn 2 w i) : IsCounitCone P C := by
  have hΔ := isCoherent_diagonalSheaf hn 2 w
  obtain ⟨_, _, adj, hadj⟩ := exists_adjunction_capKernel_convolution w hn hn' i
  obtain ⟨s, t, hC⟩ := hadj ⟨_, isBoundedCoherent_diagonalObject hn⟩
  obtain ⟨R, ⟨r⟩⟩ := mem_essImage_toModules (isBoundedCoherent_rightAdjointKernel w hn hn' i)
  obtain ⟨γ, hγ, -⟩ := exists_adjunction_convolve p r adj
  obtain ⟨e, he⟩ := hγ _ ⟨_, isBoundedCoherent_diagonalObject hn⟩ (ofSheafZeroToModules _ hΔ 0)
  obtain ⟨T, g, h, hT⟩ := distinguished_cocone_triangle (γ.counit.app (ofSheaf _ hΔ 0 0))
  obtain ⟨u⟩ :=
    nonempty_obj_iso_of_distTriang (toModules _) hT hC e (ofSheafZeroToModules _ hΔ 0) he
  exact ⟨R, γ, exists_distTriang_of_iso_third hT ((toModules _).preimageIso (u ≪≫
    (convolutionDiagonalSheafLeftIso hn 2 w _).app ⟨_, isBoundedCoherent_twistedObject i⟩ ≪≫
      c.symm))⟩

end CautisKamnitzer

end
