/-
Fourier–Mukai transforms and convolution on bounded derived categories of coherent sheaves.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.Lemmas.StatementNotions.EquivariantSheaf.CoherentPushforward

/-!
# Fourier–Mukai transforms between bounded derived categories

A kernel `P` in `D(X × Y)` gives the functor `F ↦ π₂₊ (π₁⁺ F ⊗ P)` from `D(X)` to `D(Y)`, and
kernels `P` in `D(X × Y)` and `Q` in `D(Y × Z)` have the convolution
`Q * P = π₁₃₊ (π₁₂⁺ P ⊗ π₂₃⁺ Q)` in `D(X × Z)`.  Here `⁺` stands for the derived pullback and `₊`
for the derived pushforward, its right adjoint.

## Main definitions

* `FurtherTheory.EquivariantSheaf.transform P`: the functor of a kernel `P`.
* `FurtherTheory.EquivariantSheaf.convolve Q`: the functor `P ↦ Q * P`.
-/

open CategoryTheory AlgebraicGeometry

open AlgebraicGeometry.GradedRingDiagram (Map)

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {ι P Q : Type} [Preorder P] [Preorder Q]

section Transform

variable {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}
  [IsSmoothProjective X] [IsSmoothVariety Y]

/-- **The Fourier–Mukai transform** `F ↦ π₂₊ (π₁⁺ F ⊗ K)` of a kernel `K` on `X × Y`, all functors
derived; the pushforward `π₂₊` is the right adjoint of the pullback `π₂⁺`.

See more: cautis-kamnitzer-knot-homology-derived p.9 -/
def transform (K : BoundedDerived (X.prod Y)) : BoundedDerived X ⥤ BoundedDerived Y :=
  pullback (Map.fst X Y) ⋙ tensor K ⋙ (pullback (Map.snd X Y)).rightAdjoint

end Transform

section Convolution

variable {X : GradedRingDiagram P} {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {Z : GradedRingDiagram Q} [IsSmoothVariety X] [IsSmoothProjective Y] [IsSmoothVariety Z]

/-- **Convolution with a kernel** `L` on `Y × Z`: the functor `K ↦ L * K = π₁₃₊ (π₁₂⁺ K ⊗ π₂₃⁺ L)`
from kernels on `X × Y` to kernels on `X × Z`, all functors derived; the pushforward `π₁₃₊` is the
right adjoint of the pullback `π₁₃⁺`.

See more: cautis-kamnitzer-knot-homology-derived p.10
Convention: the triple product is written `Y × (X × Z)`, so that `π₁₃` is its second projection. -/
def convolve (L : BoundedDerived (Y.prod Z)) :
    BoundedDerived (X.prod Y) ⥤ BoundedDerived (X.prod Z) :=
  pullback (Map.proj₁₂ X Y Z) ⋙ tensor ((pullback (Map.proj₂₃ X Y Z)).obj L) ⋙
    (pullback (Map.snd Y (X.prod Z))).rightAdjoint

end Convolution

end FurtherTheory.EquivariantSheaf

end
