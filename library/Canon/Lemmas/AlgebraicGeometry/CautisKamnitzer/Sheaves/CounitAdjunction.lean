/-
The counit of the right adjoint of a cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.AdjointTransforms
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CurlKink
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.AdjointKernels
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.AdjointKernelSplitting
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformSplitting

/-!
# The counit of the right adjoint of a cap

The cap composed with `U[-1]{1}` is `Q{2}[-1]`, which maps to the diagonal by the extension in the
twisted sheaf `T` of a crossing.  This map splits after the cap, on which `T` lies in degree one,
and after `U[-1]{1}`, whose only nonzero endomorphisms are invertible.  So it induces the counit of
an adjunction, with `T` as its cone.

## Main results

* `CautisKamnitzer.exists_distTriang_counitCone`
* `CautisKamnitzer.exists_adjunction_counit`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram

open DerivedCategory (homologyFunctor singleFunctor)

namespace CautisKamnitzer

attribute [local instance] wordOrder

variable (w : Fin 2 → ℤ) {N n : ℕ} (hn : n + 2 ≤ N) (hn' : n ≤ N) (i : Fin (n + 1))

/-- **The triangle `C * U[-1]{1} ⟶ O_Δ ⟶ T`.** -/
theorem exists_distTriang_counitCone :
    ∃ (β : kernelComp (capKernel w hn' hn i) (rightAdjointKernel w hn hn' i) ⟶
        diagonalObject hn 2 w)
      (γ : diagonalObject hn 2 w ⟶ twistedObject hn 2 w i)
      (h : twistedObject hn 2 w i ⟶
        (kernelComp (capKernel w hn' hn i) (rightAdjointKernel w hn hn' i))⟦(1 : ℤ)⟧),
      Triangle.mk β γ h ∈ distTriang _ := by
  obtain ⟨ι, π, δ, hT⟩ := exists_distTriang_twistedCrossing hn 2 w i
  obtain ⟨q⟩ := nonempty_capObject_conv_cupObject hn hn' 2 w i
  let a : kernelComp (capKernel w hn' hn i) (rightAdjointKernel w hn hn' i) ≅
      (inDegreeZero hn 2 w (normalisedCapComponent hn 2 w i))⟦(-1 : ℤ)⟧ :=
    kernelCompCapCupIso w hn hn' i (show (1 : ℤ) + 1 = 2 by omega) ≪≫
      (shiftTwist _ (-1) 2).mapIso (q ≪≫ (shiftTwistZeroIso _).app _) ≪≫
      ((((crossingProduct hn 2 w).derivedTwist 2).commShiftIso (-1 : ℤ))).app _ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso ((derivedTwistSingleIso _ 2 0).app _)
  exact exists_distTriang_of_isos (inv_rot_of_distTriang _ hT) a (Iso.refl _) (Iso.refl _)

/-- The kernel of a cap has cohomology in degree zero only. -/
theorem isZero_homology_capKernel {k : ℤ} (hk : k ≠ 0) :
    IsZero ((homologyFunctor _ k).obj (capKernel w hn' hn i)) := by
  refine IsZero.of_iso ?_ ((homologyFunctor _ k).mapIso (capKernelIso w hn hn' i))
  refine isZero_homology_shiftTwist (zero_add k) ?_
  rcases hk.lt_or_gt with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 k h
  · exact DerivedCategory.isZero_of_isLE _ 0 k h

/-- **The twisted sheaf of a crossing moves the kernel of the cap one degree up.** -/
theorem nonempty_twistedObject_conv_capKernel_iso :
    Nonempty (kernelComp (twistedObject hn 2 w i) (capKernel w hn' hn i) ≅
      (shiftTwist _ (-1) 2).obj (capKernel w hn' hn i)) := by
  obtain ⟨t⟩ := nonempty_twistedCrossing_conv_capObject_iso hn hn' 2 w i
  exact ⟨((kernelConvolution hn' hn hn 2 w).obj _).mapIso (capKernelIso w hn hn' i) ≪≫
    kernelShiftTwistRightIso hn' hn hn 2 w 0 _ _ _ ≪≫ (shiftTwist _ 0 _).mapIso t ≪≫
    (shiftTwistAddIso _ (add_zero (-1)) rfl).app _ ≪≫
    ((shiftTwistAddIso _ (zero_add (-1))
      (show -(i.val : ℤ) + 2 = 2 + -(i.val : ℤ) by omega)).app _).symm ≪≫
    (shiftTwist _ (-1) 2).mapIso (capKernelIso w hn hn' i).symm⟩

/-- **The map to the diagonal is split after the cap.** -/
theorem isSplitEpi_kernelComp_map_app
    {β : kernelComp (capKernel w hn' hn i) (rightAdjointKernel w hn hn' i) ⟶
      diagonalObject hn 2 w}
    {γ : diagonalObject hn 2 w ⟶ twistedObject hn 2 w i}
    {h : twistedObject hn 2 w i ⟶
      (kernelComp (capKernel w hn' hn i) (rightAdjointKernel w hn hn' i))⟦(1 : ℤ)⟧}
    (hT : Triangle.mk β γ h ∈ distTriang _) :
    IsSplitEpi (((kernelConvolution hn' hn hn 2 w).map β).app (capKernel w hn' hn i)) := by
  obtain ⟨u⟩ := nonempty_kernelComp_diagonalSheaf_left hn 2 w (capKernel w hn' hn i)
    (isBoundedCoherent_capKernel w hn' hn i)
  obtain ⟨t⟩ := nonempty_twistedObject_conv_capKernel_iso w hn hn' i
  exact isSplitEpi_convolution_map_app hT 0
    ((DerivedCategory.isLE_iff _ _).2 fun k hk =>
      (isZero_homology_capKernel w hn hn' i hk.ne').of_iso ((homologyFunctor _ k).mapIso u))
    ((DerivedCategory.isGE_iff _ _).2 fun k hk =>
      (isZero_homology_shiftTwist rfl
        (isZero_homology_capKernel w hn hn' i (show -1 + k ≠ 0 by omega))).of_iso
          ((homologyFunctor _ k).mapIso t))

/-- **The map to the diagonal is split before `U[-1]{1}`.** -/
theorem isSplitEpi_kernelComp_obj_map
    {β : kernelComp (capKernel w hn' hn i) (rightAdjointKernel w hn hn' i) ⟶
      diagonalObject hn 2 w}
    {γ : diagonalObject hn 2 w ⟶ twistedObject hn 2 w i}
    {h : twistedObject hn 2 w i ⟶
      (kernelComp (capKernel w hn' hn i) (rightAdjointKernel w hn hn' i))⟦(1 : ℤ)⟧}
    (hC : Triangle.mk β γ h ∈ distTriang _) :
    IsSplitEpi (((kernelConvolution hn hn hn' 2 w).obj (rightAdjointKernel w hn hn' i)).map β) := by
  obtain ⟨η, g, δ, hT⟩ := exists_distTriang_rightAdjointKernel w hn hn' i
  obtain ⟨⟨a₀⟩, -, hz⟩ := homology_rightAdjointKernel_conv_capKernel w hn hn' i
  let Q := rightAdjointKernel w hn hn' i
  have hQ := isBoundedCoherent_rightAdjointKernel w hn hn' i
  obtain ⟨a⟩ := nonempty_kernelComp_assoc Q (capKernel w hn' hn i) Q
  obtain ⟨l⟩ := nonempty_kernelComp_diagonalSheaf_left hn' 2 w Q hQ
  obtain ⟨r⟩ := nonempty_kernelComp_diagonalSheaf_right hn 2 w Q hQ
  obtain ⟨t⟩ := nonempty_twistedObject_conv_capKernel_iso w hn hn' i
  obtain ⟨b⟩ := nonempty_kernelComp_assoc Q (twistedObject hn 2 w i) (capKernel w hn' hn i)
  refine isSplitEpi_convolution_obj_map hT hC a.symm l r
    (fun e he => isIso_end_shiftTwist (shiftTwistCupKernelIso w hn hn' i rfl)
      (isIso_single_cupSheaf hn' 2 w hn i) e he) 0 ?_ ?_ (G := capKernel w hn' hn i) ?_
  · exact (isZero_homology_shiftTwist rfl (hz (-1 + 0) (by omega) (by omega))).of_iso
      ((homologyFunctor _ 0).mapIso (b ≪≫ ((kernelConvolution hn' hn hn' 2 w).obj Q).mapIso t ≪≫
        kernelShiftTwistRightIso hn' hn hn' 2 w (-1) 2 _ _))
  · exact (isZero_homology_shiftTwist rfl (hz (-2 + 0) (by omega) (by omega))).of_iso
      ((homologyFunctor _ 0).mapIso
        (((kernelConvolution hn' hn hn' 2 w).mapIso
          (kernelShiftTwistLeftIso hn hn' hn' 2 w (-2) 2 _ Q ≪≫
            (shiftTwist _ (-2) 2).mapIso l)).app _ ≪≫
          kernelShiftTwistLeftIso hn' hn hn' 2 w (-2) 2 _ _))
  · exact fun hz0 => not_isZero_diagonalSheaf hn hn' 2 w (hz0.of_iso a₀.symm)

/-- **The transform of `U[-1]{1}` is right adjoint to that of a cap**, the counit induced by the
map to the diagonal. -/
theorem exists_adjunction_counit
    {β : kernelComp (capKernel w hn' hn i) (rightAdjointKernel w hn hn' i) ⟶
      diagonalObject hn 2 w}
    {γ : diagonalObject hn 2 w ⟶ twistedObject hn 2 w i}
    {h : twistedObject hn 2 w i ⟶
      (kernelComp (capKernel w hn' hn i) (rightAdjointKernel w hn hn' i))⟦(1 : ℤ)⟧}
    (hC : Triangle.mk β γ h ∈ distTriang _) :
    ∃ adj : boundedCoherentRestrict
        ((fourierMukai (chartDiagram hn' 2 w) (chartDiagram hn 2 w)).obj (capKernel w hn' hn i))
        (isBoundedCoherent_fourierMukai_capKernel w hn hn' i) ⊣
      boundedCoherentRestrict
        ((fourierMukai (chartDiagram hn 2 w) (chartDiagram hn' 2 w)).obj
          (rightAdjointKernel w hn hn' i))
        (isBoundedCoherent_fourierMukai_of_kernel w hn hn'
          (isBoundedCoherent_rightAdjointKernel w hn hn' i)),
      ∀ B : BoundedCoherentDerived (chartDiagram hn 2 w),
        ((fourierMukai (chartDiagram hn 2 w) (chartDiagram hn 2 w)).map β).app B.obj =
          (kernelTransformCompIso w (capKernel w hn' hn i)
              (rightAdjointKernel w hn hn' i)).hom.app B ≫
            (isBoundedCoherent (chartDiagram hn 2 w)).ι.map (adj.counit.app B) ≫
              (fourierMukaiDiagonalSheafIso hn 2 w).inv.app B := by
  obtain ⟨η, g, δ, hT⟩ := exists_distTriang_rightAdjointKernel w hn hn' i
  have s₁ := isSplitEpi_kernelComp_map_app w hn hn' i hC
  have s₂ := isSplitEpi_kernelComp_obj_map w hn hn' i hC
  have := isSplitEpi_whiskerLeft_fourierMukai (X := chartDiagram hn' 2 w) β (capKernel w hn' hn i)
  have := isSplitEpi_whiskerRight_fourierMukai (Z := chartDiagram hn' 2 w) β
    (rightAdjointKernel w hn hn' i)
  exact exists_counit_of_kernels (capKernel w hn' hn i) (rightAdjointKernel w hn hn' i)
    (isBoundedCoherent_fourierMukai_capKernel w hn hn' i)
    (isBoundedCoherent_fourierMukai_of_kernel w hn hn'
      (isBoundedCoherent_rightAdjointKernel w hn hn' i))
    (kernelTransformCompIso w (rightAdjointKernel w hn hn' i) (capKernel w hn' hn i))
    (fourierMukaiDiagonalSheafIso hn' 2 w)
    (kernelTransformCompIso w (capKernel w hn' hn i) (rightAdjointKernel w hn hn' i))
    (fourierMukaiDiagonalSheafIso hn 2 w) 2 η g δ hT
    (nonempty_fourierMukai_shiftTwist_diagonal_iso w hn' (-2) 2) β
    (isZero_homology_fourierMukai_capKernel w hn hn' i)
    (isZero_homology_fourierMukai_rightAdjointKernel w hn hn' i)
    (exists_cover_rightAdjointKernel w hn hn' i)
    (fun A _ => isSplitEpi_app_obj _ _ A) (fun B _ => isSplitEpi_map_app _ _ B)

end CautisKamnitzer

end
