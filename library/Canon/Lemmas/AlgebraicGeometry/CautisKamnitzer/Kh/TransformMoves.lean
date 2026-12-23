/-
Exchanges and zigzags of the transforms of caps and cups at objects.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelsCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CapExchange
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.DiagonalUnit
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.Zigzag
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.KernelComposition

/-!
# Exchanges and zigzags of the transforms of caps and cups at objects

The isomorphisms of composites of the kernels of caps and cups become isomorphisms of the values
of the composites of their transforms at each object, bounded coherent for the zigzags.  These are
the moves of the objects made from the point by caps alone.

## Main results

* `CautisKamnitzer.nonempty_capTransform_capTransform`
* `CautisKamnitzer.nonempty_cupTransform_capTransform_left`,
  `CautisKamnitzer.nonempty_cupTransform_capTransform_right`
* `CautisKamnitzer.nonempty_cupTransform_capTransform_zigzag`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The transform of the kernel of a cap. -/
abbrev capTransform {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (i : Fin (n + 1)) :
    DerivedCategory (chartDiagram hn 2 w).Modules ⥤ DerivedCategory (chartDiagram hn₂ 2 w).Modules :=
  letI := wordOrder n
  (fourierMukai (chartDiagram hn 2 w) (chartDiagram hn₂ 2 w)).obj (capKernel w hn hn₂ i)

/-- The transform of the kernel of a cup. -/
abbrev cupTransform {n : ℕ} (hn₂ : n + 2 ≤ N) (hn : n ≤ N) (i : Fin (n + 1)) :
    DerivedCategory (chartDiagram hn₂ 2 w).Modules ⥤ DerivedCategory (chartDiagram hn 2 w).Modules :=
  letI := wordOrder (n + 2)
  (fourierMukai (chartDiagram hn₂ 2 w) (chartDiagram hn 2 w)).obj (cupKernel w hn₂ hn i)

/-- The transform of a kernel, the charts of the source ordered as words. -/
abbrev kernelTransform {a b : ℕ} {ha : a ≤ N} {hb : b ≤ N}
    (K : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) :
    DerivedCategory (chartDiagram ha 2 w).Modules ⥤ DerivedCategory (chartDiagram hb 2 w).Modules :=
  letI := wordOrder a
  (fourierMukai (chartDiagram ha 2 w) (chartDiagram hb 2 w)).obj K

/-- Kernels with isomorphic composites have isomorphic composites of transforms. -/
theorem nonempty_kernelTransform_comp_iso {a b b' c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hb' : b' ≤ N}
    {hc : c ≤ N}
    {K : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)).Modules}
    {L : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    {K' : DerivedCategory ((chartDiagram hb' 2 w).prod (chartDiagram hc 2 w)).Modules}
    {L' : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb' 2 w)).Modules}
    (h : Nonempty (kernelComp K L ≅ kernelComp K' L')) :
    Nonempty (kernelTransform w L ⋙ kernelTransform w K ≅
      kernelTransform w L' ⋙ kernelTransform w K') := by
  let _ := wordOrder a
  let _ := wordOrder b
  let _ := wordOrder b'
  obtain ⟨e⟩ := h
  exact ⟨(fourierMukaiConvolutionObjIso (chartDiagram ha 2 w) (chartDiagram hb 2 w)
    (chartDiagram hc 2 w) K L).symm ≪≫ (fourierMukai _ _).mapIso e ≪≫
    fourierMukaiConvolutionObjIso (chartDiagram ha 2 w) (chartDiagram hb' 2 w)
      (chartDiagram hc 2 w) K' L'⟩

/-- Kernels with isomorphic composites have composites of transforms with isomorphic values. -/
theorem nonempty_transform_transform_iso {a b b' c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hb' : b' ≤ N}
    {hc : c ≤ N}
    {K : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)).Modules}
    {L : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    {K' : DerivedCategory ((chartDiagram hb' 2 w).prod (chartDiagram hc 2 w)).Modules}
    {L' : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb' 2 w)).Modules}
    (h : Nonempty (kernelComp K L ≅ kernelComp K' L'))
    (X : DerivedCategory (chartDiagram ha 2 w).Modules) :
    Nonempty ((kernelTransform w K).obj ((kernelTransform w L).obj X) ≅
      (kernelTransform w K').obj ((kernelTransform w L').obj X)) :=
  (nonempty_kernelTransform_comp_iso w h).map fun e => e.app X

variable {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N)

/-- **Two caps are applied in either order.** -/
theorem nonempty_capTransform_capTransform (hn₄ : n + 2 + 2 ≤ N) (i j : Fin (n + 1))
    (hij : i.val ≤ j.val) (X : DerivedCategory (chartDiagram hn 2 w).Modules) :
    Nonempty ((capTransform w hn₂ hn₄ ⟨j.val + 2, by omega⟩).obj
        ((capTransform w hn hn₂ i).obj X) ≅
      (capTransform w hn₂ hn₄ ⟨i.val, by omega⟩).obj ((capTransform w hn hn₂ j).obj X)) :=
  nonempty_transform_transform_iso w
    ((nonempty_capKernel_capKernel hn hn₂ hn₄ w i j hij).map Iso.symm) X

/-- **A cup on the left of a cap.** -/
theorem nonempty_cupTransform_capTransform_left (hn₄ : n + 2 + 2 ≤ N) (i j : Fin (n + 1))
    (hij : i.val ≤ j.val) (X : DerivedCategory (chartDiagram hn₂ 2 w).Modules) :
    Nonempty ((cupTransform w hn₄ hn₂ ⟨i.val, by omega⟩).obj
        ((capTransform w hn₂ hn₄ ⟨j.val + 2, by omega⟩).obj X) ≅
      (capTransform w hn hn₂ j).obj ((cupTransform w hn₂ hn i).obj X)) :=
  nonempty_transform_transform_iso w (nonempty_cupKernel_capKernel hn hn₂ hn₄ w i j hij) X

/-- **A cup on the right of a cap.** -/
theorem nonempty_cupTransform_capTransform_right (hn₄ : n + 2 + 2 ≤ N) (i j : Fin (n + 1))
    (hji : j.val ≤ i.val) (X : DerivedCategory (chartDiagram hn₂ 2 w).Modules) :
    Nonempty ((cupTransform w hn₄ hn₂ ⟨i.val + 2, by omega⟩).obj
        ((capTransform w hn₂ hn₄ ⟨j.val, by omega⟩).obj X) ≅
      (capTransform w hn hn₂ j).obj ((cupTransform w hn₂ hn i).obj X)) :=
  nonempty_transform_transform_iso w
    ((nonempty_capKernel_cupKernel hn hn₂ hn₄ w j i hji).map Iso.symm) X

/-- **Both zigzags are isomorphisms at bounded coherent objects.** -/
theorem nonempty_cupTransform_capTransform_zigzag {j : ℕ} (hj : j < n)
    (X : DerivedCategory (chartDiagram hn 2 w).Modules) (hX : isBoundedCoherent _ X) :
    Nonempty ((cupTransform w hn₂ hn ⟨j + 1, by omega⟩).obj
        ((capTransform w hn hn₂ ⟨j, by omega⟩).obj X) ≅ X) ∧
      Nonempty ((cupTransform w hn₂ hn ⟨j, by omega⟩).obj
        ((capTransform w hn hn₂ ⟨j + 1, by omega⟩).obj X) ≅ X) := by
  let _ := wordOrder n
  let _ := wordOrder (n + 2)
  obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := nonempty_cupKernel_conv_capKernel hn hn₂ w hj
  let u := (fourierMukaiDiagonalSheafIso hn 2 w).app ⟨X, hX⟩
  exact ⟨⟨((fourierMukaiConvolutionObjIso (chartDiagram hn 2 w) (chartDiagram hn₂ 2 w)
      (chartDiagram hn 2 w) _ _).symm ≪≫ (fourierMukai _ _).mapIso e₂).app X ≪≫ u⟩,
    ⟨((fourierMukaiConvolutionObjIso (chartDiagram hn 2 w) (chartDiagram hn₂ 2 w)
      (chartDiagram hn 2 w) _ _).symm ≪≫ (fourierMukai _ _).mapIso e₁).app X ≪≫ u⟩⟩

/-- The transform of a cap keeps bounded coherent objects. -/
theorem isBoundedCoherent_capTransform (i : Fin (n + 1))
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (hX : isBoundedCoherent _ X) :
    isBoundedCoherent _ ((capTransform w hn hn₂ i).obj X) :=
  letI := wordOrder n
  isBoundedCoherent_fourierMukai hn 2 w (isPolynomialLocalization_chartDiagram hn₂ 2 w)
    (isBoundedCoherent_capKernel w hn hn₂ i) hX

/-- Shifts and twists of the structure sheaf of the point are bounded coherent. -/
theorem isBoundedCoherent_shiftTwist_unit (s t : ℤ) :
    isBoundedCoherent _ ((shiftTwist (chartDiagram (Nat.zero_le N) 2 w) s t).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        (unitSheaf (chartDiagram (Nat.zero_le N) 2 w)))) :=
  isBoundedCoherent_derivedTwist (isBoundedCoherent_shift (isBoundedCoherent_singleFunctor
    (Subquotient.isCoherent_toModule (Subquotient.isQuasicoherent_unit _)) 0) s) t

end CautisKamnitzer

end
