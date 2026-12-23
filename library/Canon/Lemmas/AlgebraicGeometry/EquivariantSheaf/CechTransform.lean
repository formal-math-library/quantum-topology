import Canon.Lemmas.StatementNotions.EquivariantSheaf.TransformToModules

/-!
# Transforms and convolutions by Čech complexes

The transform `F ↦ π₂₊ (π₁⁺ F ⊗ K)` of a kernel `K`, and the convolution of two kernels, are defined
with the right adjoint of a pullback as pushforward. Their values are those with the pushforward of
complexes of modules that is given by the Čech complex in the charts of the fibre.

## Main results

* `FurtherTheory.EquivariantSheaf.nonempty_transform_obj_iso`
* `FurtherTheory.EquivariantSheaf.nonempty_convolve_obj_iso`
-/

open CategoryTheory AlgebraicGeometry

open AlgebraicGeometry.GradedRingDiagram (Map derivedPullback derivedTensor derivedPushforwardSnd)

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {ι P Q : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [Preorder P] [Preorder Q]

/-- **The Fourier–Mukai transform by Čech complexes**: the value at `F` of the transform of a kernel
`K` on `X × Y` is, as a complex of modules on `Y`, the derived pushforward along the second
projection of the derived tensor product of `K` with the derived pullback of `F` along the first. -/
theorem nonempty_transform_obj_iso {X : GradedRingDiagram {s : Finset ι // s.Nonempty}}
    {Y : GradedRingDiagram Q} [IsSmoothProjective X] [IsSmoothVariety Y]
    (K : BoundedDerived (X.prod Y)) (F : BoundedDerived X) :
    Nonempty ((toModules Y).obj ((transform K).obj F) ≅ (derivedPushforwardSnd X Y).obj
      (((derivedTensor (X.prod Y)).obj ((derivedPullback (Map.fst X Y)).obj
        ((toModules X).obj F))).obj ((toModules (X.prod Y)).obj K))) :=
  ⟨(transformToModules K).app F⟩

/-- **Convolution by Čech complexes**: the convolution of the kernels `K` on `X × Y` and `L` on
`Y × Z` is, as a complex of modules on `X × Z`, the derived pushforward of the derived tensor
product of their derived pullbacks to the triple product. -/
theorem nonempty_convolve_obj_iso {X : GradedRingDiagram P}
    {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Z : GradedRingDiagram Q}
    [IsSmoothVariety X] [IsSmoothProjective Y] [IsSmoothVariety Z] (L : BoundedDerived (Y.prod Z))
    (K : BoundedDerived (X.prod Y)) :
    Nonempty ((toModules (X.prod Z)).obj ((convolve L).obj K) ≅
      (derivedPushforwardSnd Y (X.prod Z)).obj (((derivedTensor (Y.prod (X.prod Z))).obj
        ((derivedPullback (Map.proj₁₂ X Y Z)).obj ((toModules (X.prod Y)).obj K))).obj
          ((derivedPullback (Map.proj₂₃ X Y Z)).obj ((toModules (Y.prod Z)).obj L)))) :=
  ⟨(convolveToModules L).app K⟩

end FurtherTheory.EquivariantSheaf

end
