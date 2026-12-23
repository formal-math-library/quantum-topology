/-
Fourier–Mukai transforms and convolution of kernels.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor
import Canon.AlgebraicGeometry.EquivariantSheaf.Pushforward

/-!
# Fourier–Mukai transforms and convolution

A kernel `P` on `X × Y` gives the functor `A ↦ π₂₊ (π₁⁺ A ⊗ P)` from sheaves on `X` to sheaves on
`Y`, and kernels `P` on `X × Y` and `Q` on `Y × Z` have the convolution
`Q * P = π₁₃₊ (π₁₂⁺ P ⊗ π₂₃⁺ Q)` on `X × Z`.  All functors are derived; here `⁺` stands for a
pullback and `₊` for a pushforward.

Both are defined on complexes of all modules on the covers.  For smooth projective varieties they
keep the complexes with bounded coherent cohomology, which form the bounded derived categories of
equivariant coherent sheaves.

## Main definitions

* `GradedRingDiagram.fourierMukai`: the functors of kernels.
* `GradedRingDiagram.convolution`: the convolution of kernels.
-/

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

section FourierMukai

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

/-- **The Fourier–Mukai transform of a kernel** `P` on `X × Y`: the functor
`A ↦ π₂₊ (π₁⁺ A ⊗ P)`, all functors derived, as a functor of `P`.

See more: cautis-kamnitzer-knot-homology-derived p.9
Convention: X is given by a finite affine cover, its opens being all intersections of the charts; the pushforward is the Čech complex in them. Wider than the page: on complexes of all modules; D(X), D(Y), D(X × Y) are the full subcategories isBoundedCoherent, kept for smooth projective varieties. -/
def fourierMukai :
    DerivedCategory (X.prod Y).Modules ⥤
      DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules :=
  (derivedTensor (X.prod Y)).flip ⋙
    (Functor.whiskeringLeft _ _ _).obj (derivedPullback (Map.fst X Y)) ⋙
    (Functor.whiskeringRight _ _ _).obj (derivedPushforwardSnd X Y)

end FourierMukai

section Convolution

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {P R : Type} [Preorder P] [Preorder R]
  (X : GradedRingDiagram P) (Y : GradedRingDiagram {s : Finset ι // s.Nonempty})
  (Z : GradedRingDiagram R)

/-- The projection of `X × Y × Z`, written `Y × (X × Z)`, to `X × Y`. -/
def Map.proj₁₂ : Map (Y.prod (X.prod Z)) (X.prod Y) :=
  Map.lift ((Map.snd Y (X.prod Z)).comp (Map.fst X Z)) (Map.fst Y (X.prod Z))

/-- The projection of `X × Y × Z`, written `Y × (X × Z)`, to `Y × Z`. -/
def Map.proj₂₃ : Map (Y.prod (X.prod Z)) (Y.prod Z) :=
  Map.lift (Map.fst Y (X.prod Z)) ((Map.snd Y (X.prod Z)).comp (Map.snd X Z))

/-- **Convolution of kernels**: `Q * P = π₁₃₊ (π₁₂⁺ P ⊗ π₂₃⁺ Q)` on `X × Z`, for `P` on `X × Y`
and `Q` on `Y × Z`, all functors derived; the value at `Q` and then at `P`.

See more: cautis-kamnitzer-knot-homology-derived p.10
Convention: the triple product is written Y × (X × Z): π₁₃ is its second projection; Y is given by a finite affine cover whose Čech complex computes it. Wider than the page: on complexes of all modules; D(X × Y), D(Y × Z), D(X × Z) are the full subcategories isBoundedCoherent, kept for smooth projective Y. -/
def convolution :
    DerivedCategory (Y.prod Z).Modules ⥤
      DerivedCategory (X.prod Y).Modules ⥤ DerivedCategory (X.prod Z).Modules :=
  derivedPullback (Map.proj₂₃ X Y Z) ⋙ (derivedTensor (Y.prod (X.prod Z))).flip ⋙
    (Functor.whiskeringLeft _ _ _).obj (derivedPullback (Map.proj₁₂ X Y Z)) ⋙
    (Functor.whiskeringRight _ _ _).obj (derivedPushforwardSnd Y (X.prod Z))

end Convolution

end AlgebraicGeometry.GradedRingDiagram

end
