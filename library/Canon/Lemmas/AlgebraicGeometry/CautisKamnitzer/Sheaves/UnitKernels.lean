/-
The morphism of kernels that induces the unit at a cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.AdjointObjects
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.AdjointTransforms
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CurlKink
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.AdjointKernelSplitting

/-!
# The morphism of kernels that induces the unit at a cap

With `G` the kernel of a cap and `G' = U[1]{-1}` that of its left adjoint, `G * G'` is `Q[1]` for
the component `Q` of a crossing, and the extension class of `O_Z` is a morphism `O_Δ ⟶ G * G'` with
cone `O_Z[1]`.  Since `O_Z[1] * G` is `G[2]{-2}` and `G' * G` has cohomology in degrees `-2` and
`0` only, the morphism is split mono after `G` and before `G'`.

## Main results

* `CautisKamnitzer.exists_distTriang_leftUnit`
* `CautisKamnitzer.isSplitMono_leftUnit_conv_capKernel`
* `CautisKamnitzer.isSplitMono_leftAdjointKernel_conv_leftUnit`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram DerivedCategory

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) {N n : ℕ} (hn : n + 2 ≤ N) (hn' : n ≤ N) (i : Fin (n + 1))

/-- The cap followed by the shifted cup of the left adjoint is `Q[1]`. -/
theorem nonempty_capKernel_conv_leftAdjointKernel :
    Nonempty (kernelComp (capKernel w hn' hn i) (leftAdjointKernel w hn hn' i) ≅
      (inDegreeZero hn 2 w (capComponentSheaf hn 2 w i))⟦(1 : ℤ)⟧) := by
  obtain ⟨q⟩ := nonempty_capObject_conv_cupObject hn hn' 2 w i
  exact ⟨kernelCompCapCupIso w hn hn' i (show (1 : ℤ) + -1 = 0 by omega) ≪≫
    (shiftTwist _ 1 0).mapIso (q ≪≫ (shiftTwistZeroIso _).app _) ≪≫
    (shiftTwistShiftIso _ 1).app _⟩

/-- **The triangle `O_Δ ⟶ G * G' ⟶ O_Z[1]`.** -/
theorem exists_distTriang_leftUnit :
    ∃ (β : (singleFunctor _ 0).obj (diagonalSheaf hn 2 w) ⟶
        kernelComp (capKernel w hn' hn i) (leftAdjointKernel w hn hn' i))
      (γ : kernelComp (capKernel w hn' hn i) (leftAdjointKernel w hn hn' i) ⟶
        (inDegreeZero hn 2 w (crossingSheaf 2 w hn i))⟦(1 : ℤ)⟧)
      (h : (inDegreeZero hn 2 w (crossingSheaf 2 w hn i))⟦(1 : ℤ)⟧ ⟶
        ((singleFunctor _ 0).obj (diagonalSheaf hn 2 w))⟦(1 : ℤ)⟧),
      Triangle.mk β γ h ∈ distTriang _ := by
  obtain ⟨e⟩ := nonempty_capKernel_conv_leftAdjointKernel w hn hn' i
  obtain ⟨j, p, δ, hT⟩ := exists_distTriang_crossing hn 2 w i
  exact exists_distTriang_of_isos (rot_of_distTriang _ (rot_of_distTriang _ hT))
    (Iso.refl _) e (Iso.refl _)

/-- The shifted kernel of a crossing on the cap is the cap, shifted by two and twisted. -/
theorem nonempty_shiftedCrossing_conv_capKernel :
    Nonempty (kernelComp ((inDegreeZero hn 2 w (crossingSheaf 2 w hn i))⟦(1 : ℤ)⟧)
        (capKernel w hn' hn i) ≅
      (shiftTwist _ 2 (-2)).obj (capKernel w hn' hn i)) := by
  obtain ⟨z⟩ := nonempty_crossingSheaf_conv_capObject_iso hn hn' 2 w i
  let C := inDegreeZero hn 2 w (crossingSheaf 2 w hn i)
  exact ⟨((kernelConvolution hn' hn hn 2 w).mapIso ((shiftTwistShiftIso _ 1).app C).symm).app _ ≪≫
    kernelShiftTwistLeftIso hn' hn hn 2 w 1 0 _ _ ≪≫
    (shiftTwist _ 1 0).mapIso
      (((kernelConvolution hn' hn hn 2 w).obj C).mapIso (capKernelIso w hn hn' i) ≪≫
        kernelShiftTwistRightIso hn' hn hn 2 w 0 _ _ _ ≪≫
        (shiftTwist _ 0 _).mapIso z) ≪≫
    (shiftTwist _ 1 0).mapIso ((shiftTwistAddIso _ (add_zero 1) (add_comm _ _)).app _) ≪≫
    (shiftTwistAddIso _ (show (1 : ℤ) + 1 = 2 by omega) (add_zero _)).app _ ≪≫
    ((shiftTwistAddIso _ (zero_add 2) rfl).app _).symm ≪≫
    (shiftTwist _ 2 (-2)).mapIso (capKernelIso w hn hn' i).symm⟩

/-- **A morphism from the identity with cone `O_Z[1]` is split mono after the cap.** -/
theorem isSplitMono_leftUnit_conv_capKernel
    {β : (singleFunctor _ 0).obj (diagonalSheaf hn 2 w) ⟶
      kernelComp (capKernel w hn' hn i) (leftAdjointKernel w hn hn' i)}
    {γ : kernelComp (capKernel w hn' hn i) (leftAdjointKernel w hn hn' i) ⟶
      (inDegreeZero hn 2 w (crossingSheaf 2 w hn i))⟦(1 : ℤ)⟧}
    {h : (inDegreeZero hn 2 w (crossingSheaf 2 w hn i))⟦(1 : ℤ)⟧ ⟶
      ((singleFunctor _ 0).obj (diagonalSheaf hn 2 w))⟦(1 : ℤ)⟧}
    (hC : Triangle.mk β γ h ∈ distTriang _) :
    IsSplitMono (((kernelConvolution hn' hn hn 2 w).map β).app (capKernel w hn' hn i)) := by
  let := wordOrder (n + 2)
  let K := capKernel w hn' hn i
  have : ((shiftTwist _ 0 (-(i.val : ℤ))).obj (capObject hn hn' 2 w i)).IsGE 0 :=
    isGE_shiftTwist _ (add_zero 0)
  have : K.IsGE 0 := TStructure.t.isGE_of_iso (capKernelIso w hn hn' i).symm 0
  have : ((shiftTwist _ 0 (-(i.val : ℤ))).obj (capObject hn hn' 2 w i)).IsLE 0 :=
    isLE_shiftTwist _ (add_zero 0)
  have : K.IsLE 0 := TStructure.t.isLE_of_iso (capKernelIso w hn hn' i).symm 0
  have : ((shiftTwist _ 2 (-2)).obj K).IsLE (-2) :=
    isLE_shiftTwist _ (show (2 : ℤ) + -2 = 0 by omega)
  obtain ⟨d⟩ := nonempty_kernelComp_diagonalSheaf_left (hn := hn) (d := 2) (w := w) K
    (isBoundedCoherent_capKernel w hn' hn i)
  obtain ⟨c⟩ := nonempty_shiftedCrossing_conv_capKernel w hn hn' i
  exact isSplitMono_convolution_map_app hC (-2)
    (by rw [show (-2 : ℤ) + 2 = 0 by omega]; exact TStructure.t.isGE_of_iso d.symm 0)
    (TStructure.t.isLE_of_iso c.symm (-2))

/-- **A morphism from the identity with cone `O_Z[1]` is split mono before the left adjoint.** -/
theorem isSplitMono_leftAdjointKernel_conv_leftUnit
    {β : (singleFunctor _ 0).obj (diagonalSheaf hn 2 w) ⟶
      kernelComp (capKernel w hn' hn i) (leftAdjointKernel w hn hn' i)}
    {γ : kernelComp (capKernel w hn' hn i) (leftAdjointKernel w hn hn' i) ⟶
      (inDegreeZero hn 2 w (crossingSheaf 2 w hn i))⟦(1 : ℤ)⟧}
    {h : (inDegreeZero hn 2 w (crossingSheaf 2 w hn i))⟦(1 : ℤ)⟧ ⟶
      ((singleFunctor _ 0).obj (diagonalSheaf hn 2 w))⟦(1 : ℤ)⟧}
    (hC : Triangle.mk β γ h ∈ distTriang _) :
    IsSplitMono (((kernelConvolution hn hn hn' 2 w).obj (leftAdjointKernel w hn hn' i)).map β) := by
  let := wordOrder n
  let := wordOrder (n + 2)
  let Q := leftAdjointKernel w hn hn' i
  let G := capKernel w hn' hn i
  have hQ : isBoundedCoherent _ Q := isBoundedCoherent_leftAdjointKernel w hn hn' i
  obtain ⟨k, ε, δ, hT⟩ := exists_distTriang_leftAdjointKernel w hn hn' i
  obtain ⟨⟨a⟩, -, hz⟩ := homology_leftAdjointKernel_conv_capKernel w hn hn' i
  obtain ⟨l⟩ := nonempty_kernelComp_diagonalSheaf_left (hn := hn') (d := 2) (w := w) Q hQ
  obtain ⟨r⟩ := nonempty_kernelComp_diagonalSheaf_right (hn := hn) (d := 2) (w := w) Q hQ
  obtain ⟨as⟩ := nonempty_kernelComp_assoc Q G Q
  obtain ⟨c⟩ := nonempty_shiftedCrossing_conv_capKernel w hn hn' i
  obtain ⟨as'⟩ := nonempty_kernelComp_assoc Q
    ((inDegreeZero hn 2 w (crossingSheaf 2 w hn i))⟦(1 : ℤ)⟧) G
  let eC := as' ≪≫ ((kernelConvolution hn' hn hn' 2 w).obj Q).mapIso c ≪≫
    kernelShiftTwistRightIso hn' hn hn' 2 w 2 (-2) Q G
  let eT := ((kernelConvolution hn' hn hn' 2 w).mapIso
      (kernelShiftTwistLeftIso hn hn' hn' 2 w 2 (-2) _ Q ≪≫
        (shiftTwist _ 2 (-2)).mapIso l)).app G ≪≫
    kernelShiftTwistLeftIso hn' hn hn' 2 w 2 (-2) Q G
  refine isSplitMono_convolution_obj_map (G := G) hT hC as.symm l r
    (isIso_end_shiftTwist (shiftTwistCupKernelIso w hn hn' i rfl)
      (isIso_single_cupSheaf hn' 2 w hn i)) (-1) 0 (neg_add_cancel 1) ?_ ?_ ?_
  · exact (isZero_homology_shiftTwist (show (2 : ℤ) + -1 = 1 by omega)
      (hz 1 (by omega) (by omega))).of_iso ((homologyFunctor _ (-1)).mapIso eC)
  · exact (isZero_homology_shiftTwist (show (2 : ℤ) + 0 = 2 by omega)
      (hz 2 (by omega) (by omega))).of_iso ((homologyFunctor _ 0).mapIso eT)
  · exact fun h0 => not_isZero_diagonalSheaf hn hn' 2 w (h0.of_iso a.symm)

end CautisKamnitzer

end
