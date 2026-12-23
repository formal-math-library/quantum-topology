/-
The transformations of a bubble.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.AdjointObjects
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.AdjointKernels
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.KernelComposition

/-!
# The transformations of a bubble

The composite of the kernels of a cap and its cup is an extension of `O_Δ[-1]` by `O_Δ[1]{-d}`.
Transformed, this is a triangle from the transform of `O_Δ[1]{-d}` through the composite of the
transforms of the cap and the cup to that of `O_Δ[-1]`, natural in the object.  These are the two
maps at a circle in the induction on flat diagrams.

## Main results

* `CautisKamnitzer.exists_distTriang_cupCapConvolution`
* `CautisKamnitzer.exists_bubbleTransformations`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram DerivedCategory

namespace CautisKamnitzer

variable {N n : ℕ} (hN : n + 2 ≤ N) (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))
  [LinearOrder (Fin (n + 2) → Fin 2)]

/-- **The triangle `O_Δ[1]{-d} ⟶ U * C ⟶ O_Δ[-1]`.** -/
theorem exists_distTriang_cupCapConvolution :
    ∃ (k : (shiftTwist _ 1 (-d)).obj ((singleFunctor _ 0).obj (diagonalSheaf hn d w)) ⟶
        cupCapConvolution hN hn d w i)
      (p : cupCapConvolution hN hn d w i ⟶
        ((singleFunctor _ 0).obj (diagonalSheaf hn d w))⟦(-1 : ℤ)⟧)
      (δ : ((singleFunctor _ 0).obj (diagonalSheaf hn d w))⟦(-1 : ℤ)⟧ ⟶
        ((shiftTwist _ 1 (-d)).obj ((singleFunctor _ 0).obj (diagonalSheaf hn d w)))⟦(1 : ℤ)⟧),
      Triangle.mk k p δ ∈ distTriang _ := by
  obtain ⟨T, hT, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_triangle_cupCapConvolution hN hn d w i
  obtain ⟨e⟩ := nonempty_pushforwardSnd_bubbleTwistSheaf_iso hN hn d w i
  exact exists_distTriang_of_isos hT
    ((derivedTwistSingleShiftIso _ (diagonalSheaf hn d w) (-1) (-d)).symm ≪≫ e₁.symm) e₂.symm
    (e.symm ≪≫ e₃.symm)

variable [LinearOrder (Fin n → Fin 2)]

/-- The composite of the transforms of a cap and its cup is that of their convolution. -/
def transformCupCapIso :
    (fourierMukai (chartDiagram hn d w) (chartDiagram hn d w)).obj
        (cupCapConvolution hN hn d w i) ≅
      (fourierMukai (chartDiagram hn d w) (chartDiagram hN d w)).obj
          ((singleFunctor _ 0).obj (capSheaf hn d w hN i)) ⋙
        (fourierMukai (chartDiagram hN d w) (chartDiagram hn d w)).obj
          ((singleFunctor _ 0).obj (cupSheaf hn d w hN i)) :=
  fourierMukaiConvolutionObjIso _ _ _ _ _

/-- **The two transformations of a bubble** form a triangle at every object. -/
theorem exists_bubbleTransformations :
    let F := fourierMukai (chartDiagram hn d w) (chartDiagram hn d w)
    let O := (singleFunctor _ 0).obj (diagonalSheaf hn d w)
    ∃ (ι : F.obj ((shiftTwist _ 1 (-d)).obj O) ⟶
        (fourierMukai (chartDiagram hn d w) (chartDiagram hN d w)).obj
            ((singleFunctor _ 0).obj (capSheaf hn d w hN i)) ⋙
          (fourierMukai (chartDiagram hN d w) (chartDiagram hn d w)).obj
            ((singleFunctor _ 0).obj (cupSheaf hn d w hN i)))
      (π : (fourierMukai (chartDiagram hn d w) (chartDiagram hN d w)).obj
            ((singleFunctor _ 0).obj (capSheaf hn d w hN i)) ⋙
          (fourierMukai (chartDiagram hN d w) (chartDiagram hn d w)).obj
            ((singleFunctor _ 0).obj (cupSheaf hn d w hN i)) ⟶ F.obj (O⟦(-1 : ℤ)⟧)),
      ∀ A, ∃ δ, Triangle.mk (ι.app A) (π.app A) δ ∈ distTriang _ := by
  intro F O
  obtain ⟨k, p, δ, hT⟩ := exists_distTriang_cupCapConvolution hN hn d w i
  let c := transformCupCapIso hN hn d w i
  refine ⟨F.map k ≫ c.hom, c.inv ≫ F.map p, fun A => ?_⟩
  obtain ⟨ε, hε⟩ := exists_distTriang_fourierMukai_app A hT
  have h₁ : ((F.map k).app A ≫ c.hom.app A) ≫ c.inv.app A = 𝟙 _ ≫ (F.map k).app A :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (c.hom_inv_id_app A)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  have h₂ : (c.inv.app A ≫ (F.map p).app A) ≫ 𝟙 _ = c.inv.app A ≫ (F.map p).app A :=
    Category.comp_id _
  refine ⟨ε, isomorphic_distinguished _ hε _ (Triangle.isoMk (Triangle.mk _ _ _) _ (Iso.refl _)
    (c.app A).symm (Iso.refl _) h₁ h₂ ?_)⟩
  show ε ≫ (shiftFunctor _ (1 : ℤ)).map (𝟙 _) = 𝟙 _ ≫ ε
  exact ((congrArg (ε ≫ ·) ((shiftFunctor _ (1 : ℤ)).map_id _)).trans (Category.comp_id ε)).trans
    (Category.id_comp ε).symm

end CautisKamnitzer

end
