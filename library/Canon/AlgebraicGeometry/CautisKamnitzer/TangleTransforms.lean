/-
The composite of the transforms of the pieces of a tangle diagram.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Kernels

/-!
# Composites of the transforms of the pieces of a tangle diagram

Scanning a diagram from the top down, the transforms of the kernels of its pieces are composed.

## Main definitions

* `CautisKamnitzer.composedTransform`: the composite functor.
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

open ZeroObject

noncomputable section

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) {N : ℕ} {u v : List Bool}

/-- **The composite of the transforms of the pieces of a diagram** from the top down.  The crossings
get the kernels `T`; these are the kernels `crossingKernel` unless others are given.

See more: cautis-kamnitzer-knot-homology-derived p.17
See more: cautis-kamnitzer-knot-homology-derived p.16
Convention: by default T l is the kernel crossingKernel of type l+1, and then this is the functor Ψ of the diagram; w as for capKernel; functors on complexes of all modules; straight strands give the identity; the blocks have a length N at least the width of the diagram (else a line too wide gives zero). -/
def composedTransform
    (T : ∀ (_ : Fin 4) (a : ℕ) (ha₂ : a + 2 ≤ N) (_ : Fin (a + 1)),
      DerivedCategory ((chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)).Modules :=
      fun l _ ha₂ i => crossingKernel w ha₂ l i)
    (D : TangleDiagram u v) (hv : v.length ≤ N) (hu : u.length ≤ N) :
    DerivedCategory (chartDiagram hv 2 w).Modules ⥤ DerivedCategory (chartDiagram hu 2 w).Modules :=
  D.evaluate (K := fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory (chartDiagram ha 2 w).Modules ⥤ DerivedCategory (chartDiagram hb 2 w).Modules)
    (fun _ _ _ => 𝟭 _)
    (fun {_ b _} G F ha hc => if hb : b ≤ N then F ha hb ⋙ G hb hc else (Functor.const _).obj 0)
    (fun a i ha ha₂ =>
      letI := wordOrder a
      (fourierMukai (chartDiagram ha 2 w) (chartDiagram ha₂ 2 w)).obj (capKernel w ha ha₂ i))
    (fun a i ha₂ ha =>
      letI := wordOrder (a + 2)
      (fourierMukai (chartDiagram ha₂ 2 w) (chartDiagram ha 2 w)).obj (cupKernel w ha₂ ha i))
    (fun l a i ha₂ _ =>
      letI := wordOrder (a + 2)
      (fourierMukai (chartDiagram ha₂ 2 w) (chartDiagram ha₂ 2 w)).obj (T l a ha₂ i)) hv hu

end CautisKamnitzer

end
