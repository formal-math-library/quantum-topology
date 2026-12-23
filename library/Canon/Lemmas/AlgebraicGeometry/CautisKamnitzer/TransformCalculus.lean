/-
The transforms of convolutions and of composite kernels on the varieties of Cautis and Kamnitzer.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.DiagonalUnit
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.TransformComposite
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.KernelComposition

/-!
# The calculus of kernels on the varieties `Y_k`

On bounded coherent objects the transform of a convolution is the composite and that of the
diagonal the identity, so the transform of the composite kernel of a diagram is the composite of
those of its pieces.

## Main results

* `CautisKamnitzer.nonempty_transform_convolution_iso`
* `CautisKamnitzer.nonempty_transform_composedKernel_iso_composedTransform`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- **The transform of a convolution is the composite**, on bounded coherent objects. -/
theorem nonempty_transform_convolution_iso {k m n : ℕ} (hk : k ≤ N) (hm : m ≤ N) (hn : n ≤ N)
    (P : DerivedCategory ((chartDiagram hk 2 w).prod (chartDiagram hm 2 w)).Modules)
    (Q : DerivedCategory ((chartDiagram hm 2 w).prod (chartDiagram hn 2 w)).Modules) :
    letI := wordOrder k
    letI := wordOrder m
    Nonempty ((isBoundedCoherent (chartDiagram hk 2 w)).ι ⋙
        (fourierMukai (chartDiagram hk 2 w) (chartDiagram hn 2 w)).obj
          (((convolution (chartDiagram hk 2 w) (chartDiagram hm 2 w)
            (chartDiagram hn 2 w)).obj Q).obj P) ≅
      (isBoundedCoherent (chartDiagram hk 2 w)).ι ⋙
        (fourierMukai (chartDiagram hk 2 w) (chartDiagram hm 2 w)).obj P ⋙
          (fourierMukai (chartDiagram hm 2 w) (chartDiagram hn 2 w)).obj Q) :=
  letI := wordOrder k
  letI := wordOrder m
  ⟨Functor.isoWhiskerLeft _ (fourierMukaiConvolutionObjIso _ _ _ Q P)⟩

attribute [local instance] wordOrder in
/-- **The transform of the composite kernel of a diagram is the composite of the transforms of its
pieces**, on bounded coherent objects, for bounded coherent kernels of the crossings. -/
theorem nonempty_transform_composedKernel_iso_composedTransform {u v : List Bool}
    {T : ∀ (_ : Fin 4) (a : ℕ) (ha₂ : a + 2 ≤ N) (_ : Fin (a + 1)),
      DerivedCategory ((chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)).Modules}
    (hT : ∀ l a ha₂ i, isBoundedCoherent _ (T l a ha₂ i)) (D : TangleDiagram u v)
    (hv : v.length ≤ N) (hu : u.length ≤ N) (hD : D.width ≤ N) :
    Nonempty ((isBoundedCoherent (chartDiagram hv 2 w)).ι ⋙
        (fourierMukai (chartDiagram hv 2 w) (chartDiagram hu 2 w)).obj
          (composedKernel w T D hv hu) ≅
      (isBoundedCoherent (chartDiagram hv 2 w)).ι ⋙ composedTransform w T D hv hu) :=
  nonempty_transform_composedKernel_iso w
    (fun n hn => letI := wordOrder n; ⟨fourierMukaiDiagonalSheafIso hn 2 w⟩)
    (fun _ _ _ hk hm hn P Q _ _ => nonempty_transform_convolution_iso w hk hm hn P Q) hT D hv hu hD

end CautisKamnitzer

end
