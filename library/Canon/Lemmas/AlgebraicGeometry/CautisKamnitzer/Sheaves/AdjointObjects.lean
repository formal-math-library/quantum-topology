/-
The shifted cups that give the adjoints of a cap.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.TwoDegrees
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CapCupComponent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CapEnd
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingRelations
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CupCapConvolution
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ShiftTwistHomology

/-!
# The shifted cups that give the adjoints of a cap

With `U` the kernel of a cup, `U[-1]{1}` and `U[1]{-1}` give the right and the left adjoint of the
transform of the cap.  The composite of the first with the cap has the diagonal as cohomology in
degree zero and the diagonal twisted by two in degree two, that of the second the diagonal in degree
zero and twisted by `-2` in degree `-2`, and nothing else; composed the other way round both are
`Q{2}[-1]` and `Q[1]` with `Q` the sheaf of the component of a crossing over the cap.

## Main definitions and results

* `CautisKamnitzer.rightAdjointKernel`, `CautisKamnitzer.leftAdjointKernel`
* `CautisKamnitzer.exists_distTriang_rightAdjointKernel`,
  `CautisKamnitzer.exists_distTriang_leftAdjointKernel`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram
  AlgebraicGeometry.GradedRingDiagram DerivedCategory

open KernelCalculus.StatementNotions (obj_eq_of_functorValue_eq)

namespace CautisKamnitzer

/-- A triangle moved along isomorphisms of its three objects. -/
theorem exists_distTriang_of_isos {C : Type*} [Category* C] [HasShift C ℤ] [HasZeroObject C]
    [Preadditive C] [∀ k : ℤ, (shiftFunctor C k).Additive] [Pretriangulated C] {T : Triangle C}
    (hT : T ∈ distTriang C) {A B D : C} (a : A ≅ T.obj₁) (b : B ≅ T.obj₂) (d : D ≅ T.obj₃) :
    ∃ (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ A⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C := by
  have h₁ : (a.hom ≫ T.mor₁ ≫ b.inv) ≫ b.hom = a.hom ≫ T.mor₁ := by simp
  have h₂ : (b.hom ≫ T.mor₂ ≫ d.inv) ≫ d.hom = b.hom ≫ T.mor₂ := by simp
  have h₃ : (d.hom ≫ T.mor₃ ≫ a.inv⟦(1 : ℤ)⟧' ) ≫ a.hom⟦(1 : ℤ)⟧' = d.hom ≫ T.mor₃ := by
    simp [← Functor.map_comp]
  exact ⟨_, _, _, isomorphic_distinguished _ hT _ (Triangle.isoMk (Triangle.mk _ _ _) _ a b d
    h₁ h₂ h₃)⟩

variable (w : Fin 2 → ℤ) {N n : ℕ} (hn : n + 2 ≤ N) (hn' : n ≤ N) (i : Fin (n + 1))

/-- The kernel `U[-1]{1}` of the right adjoint of the transform of a cap. -/
@[reducible] def rightAdjointKernel :
    DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hn' 2 w)).Modules :=
  (shiftTwist _ (-1) 1).obj (cupKernel w hn hn' i)

/-- The kernel `U[1]{-1}` of the left adjoint of the transform of a cap. -/
abbrev leftAdjointKernel :
    DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hn' 2 w)).Modules :=
  (shiftTwist _ 1 (-1)).obj (cupKernel w hn hn' i)

/-- A shift and a twist of the kernel of a cup, by those of its sheaf. -/
def shiftTwistCupKernelIso {s m k : ℤ} (h : (i.val : ℤ) + 1 + m = k) :
    (shiftTwist _ s m).obj (cupKernel w hn hn' i) ≅
      (shiftTwist _ s k).obj (cupObject hn hn' 2 w i) :=
  (shiftTwist _ s m).mapIso (cupKernelIso w hn hn' i) ≪≫
    (shiftTwistAddIso _ (zero_add s) h).app _

/-- The composite of a shifted and twisted cup with the cap. -/
def kernelCompCupCapIso {s m k : ℤ} (h : 1 + m = k) :
    kernelComp ((shiftTwist _ s m).obj (cupKernel w hn hn' i)) (capKernel w hn' hn i) ≅
      (shiftTwist _ s k).obj (kernelComp (cupObject hn hn' 2 w i) (capObject hn hn' 2 w i)) :=
  ((kernelConvolution hn' hn hn' 2 w).mapIso (shiftTwistCupKernelIso w hn hn' i rfl)).app _ ≪≫
    ((kernelConvolution hn' hn hn' 2 w).obj _).mapIso (capKernelIso w hn hn' i) ≪≫
    kernelShiftTwistIso (zero_add s) (show -(i.val : ℤ) + ((i.val : ℤ) + 1 + m) = k by omega) _ _

/-- The composite of the cap with a shifted and twisted cup. -/
def kernelCompCapCupIso {s m k : ℤ} (h : 1 + m = k) :
    kernelComp (capKernel w hn' hn i) ((shiftTwist _ s m).obj (cupKernel w hn hn' i)) ≅
      (shiftTwist _ s k).obj (kernelComp (capObject hn hn' 2 w i) (cupObject hn hn' 2 w i)) :=
  ((kernelConvolution hn hn' hn 2 w).mapIso (capKernelIso w hn hn' i)).app _ ≪≫
    ((kernelConvolution hn hn' hn 2 w).obj _).mapIso (shiftTwistCupKernelIso w hn hn' i rfl) ≪≫
    kernelShiftTwistIso (add_zero s) (show (i.val : ℤ) + 1 + m + -(i.val : ℤ) = k by omega) _ _

/-- The composite of kernels equal to the given ones. -/
theorem kernelComp_eq_of_eq {a b c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N} {d : ℤ}
    {K A : DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules}
    {L B : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules}
    (hK : K = A) (hL : L = B) :
    kernelComp K L = letI := wordOrder b
      ((convolution (chartDiagram ha d w) (chartDiagram hb d w) (chartDiagram hc d w)).obj
        A).obj B := by
  subst hK hL
  exact kernelComp_eq K L

/-- A cup composed with its cap, as the value of the convolution. -/
theorem kernelComp_cupObject_capObject :
    kernelComp (cupObject hn hn' 2 w i) (capObject hn hn' 2 w i) =
      letI := wordOrder (n + 2)
      cupCapConvolution hn hn' 2 w i :=
  kernelComp_eq_of_eq w (obj_eq_of_functorValue_eq rfl)
    (obj_eq_of_functorValue_eq rfl)

/-- The cohomology of a cup composed with its cap. -/
theorem homology_cupObject_conv_capObject :
    Nonempty ((homologyFunctor _ (-1)).obj
        (kernelComp (cupObject hn hn' 2 w i) (capObject hn hn' 2 w i)) ≅
          (((chartDiagram hn' 2 w).prod (chartDiagram hn' 2 w)).twist (-2)).obj
            (diagonalSheaf hn' 2 w)) ∧
      Nonempty ((homologyFunctor _ 1).obj
        (kernelComp (cupObject hn hn' 2 w i) (capObject hn hn' 2 w i)) ≅
          diagonalSheaf hn' 2 w) ∧
      ∀ k : ℤ, k ≠ -1 → k ≠ 1 → IsZero ((homologyFunctor _ k).obj
        (kernelComp (cupObject hn hn' 2 w i) (capObject hn hn' 2 w i))) := by
  rw [kernelComp_cupObject_capObject]
  let := wordOrder (n + 2)
  exact homology_cupCapConvolution hn hn' 2 w i

/-- The cohomology of the right adjoint kernel composed with the cap. -/
theorem homology_rightAdjointKernel_conv_capKernel :
    Nonempty ((homologyFunctor _ 0).obj
        (kernelComp (rightAdjointKernel w hn hn' i) (capKernel w hn' hn i)) ≅
          diagonalSheaf hn' 2 w) ∧
      Nonempty ((homologyFunctor _ 2).obj
        (kernelComp (rightAdjointKernel w hn hn' i) (capKernel w hn' hn i)) ≅
          (((chartDiagram hn' 2 w).prod (chartDiagram hn' 2 w)).twist 2).obj
            (diagonalSheaf hn' 2 w)) ∧
      ∀ k : ℤ, k ≠ 0 → k ≠ 2 → IsZero ((homologyFunctor _ k).obj
        (kernelComp (rightAdjointKernel w hn hn' i) (capKernel w hn' hn i))) := by
  obtain ⟨⟨a⟩, ⟨b⟩, hz⟩ := homology_cupObject_conv_capObject w hn hn' i
  let e := kernelCompCupCapIso w hn hn' i (s := -1) (show (1 : ℤ) + 1 = 2 by omega)
  refine ⟨⟨(homologyFunctor _ 0).mapIso e ≪≫
      (homologyShiftTwistIso (-1) 2 0 (-1) (by omega)).app _ ≪≫
      (GradedRingDiagram.twist _ 2).mapIso a ≪≫ twistTwistIso _ (by omega)⟩,
    ⟨(homologyFunctor _ 2).mapIso e ≪≫ (homologyShiftTwistIso (-1) 2 2 1 (by omega)).app _ ≪≫
      (GradedRingDiagram.twist _ 2).mapIso b⟩, fun k h h' => ?_⟩
  exact (isZero_homology_shiftTwist rfl (hz (-1 + k) (by omega) (by omega))).of_iso
    ((homologyFunctor _ k).mapIso e)

/-- The cohomology of the left adjoint kernel composed with the cap. -/
theorem homology_leftAdjointKernel_conv_capKernel :
    Nonempty ((homologyFunctor _ 0).obj
        (kernelComp (leftAdjointKernel w hn hn' i) (capKernel w hn' hn i)) ≅
          diagonalSheaf hn' 2 w) ∧
      Nonempty ((homologyFunctor _ (-2)).obj
        (kernelComp (leftAdjointKernel w hn hn' i) (capKernel w hn' hn i)) ≅
          (((chartDiagram hn' 2 w).prod (chartDiagram hn' 2 w)).twist (-2)).obj
            (diagonalSheaf hn' 2 w)) ∧
      ∀ k : ℤ, k ≠ -2 → k ≠ 0 → IsZero ((homologyFunctor _ k).obj
        (kernelComp (leftAdjointKernel w hn hn' i) (capKernel w hn' hn i))) := by
  obtain ⟨⟨a⟩, ⟨b⟩, hz⟩ := homology_cupObject_conv_capObject w hn hn' i
  let e := kernelCompCupCapIso w hn hn' i (s := 1) (show (1 : ℤ) + -1 = 0 by omega)
  refine ⟨⟨(homologyFunctor _ 0).mapIso e ≪≫
      (homologyShiftTwistIso 1 0 0 1 (by omega)).app _ ≪≫
      (GradedRingDiagram.twist _ 0).mapIso b ≪≫ twistZeroIso _⟩,
    ⟨(homologyFunctor _ (-2)).mapIso e ≪≫
      (homologyShiftTwistIso 1 0 (-2) (-1) (by omega)).app _ ≪≫
      (GradedRingDiagram.twist _ 0).mapIso a ≪≫ twistZeroIso _⟩, fun k h h' => ?_⟩
  exact (isZero_homology_shiftTwist rfl (hz (1 + k) (by omega) (by omega))).of_iso
    ((homologyFunctor _ k).mapIso e)

/-- A twist of the diagonal in one degree is a shift and twist of the diagonal in degree zero. -/
def singleTwistDiagonalIso (j m : ℤ) :
    (singleFunctor _ j).obj
        ((((chartDiagram hn' 2 w).prod (chartDiagram hn' 2 w)).twist m).obj
          (diagonalSheaf hn' 2 w)) ≅
      (shiftTwist _ (-j) m).obj ((singleFunctor _ 0).obj (diagonalSheaf hn' 2 w)) :=
  ((derivedTwistSingleIso _ m j).app _).symm ≪≫ derivedTwistSingleShiftIso _ _ j m

/-- **The triangle `O_Δ ⟶ U[-1]{1} * C ⟶ O_Δ[-2]{2}`.** -/
theorem exists_distTriang_rightAdjointKernel :
    ∃ (η : (singleFunctor _ 0).obj (diagonalSheaf hn' 2 w) ⟶
        kernelComp (rightAdjointKernel w hn hn' i) (capKernel w hn' hn i))
      (g : kernelComp (rightAdjointKernel w hn hn' i) (capKernel w hn' hn i) ⟶
        (shiftTwist _ (-2) 2).obj ((singleFunctor _ 0).obj (diagonalSheaf hn' 2 w)))
      (δ : (shiftTwist _ (-2) 2).obj ((singleFunctor _ 0).obj (diagonalSheaf hn' 2 w)) ⟶
        ((singleFunctor _ 0).obj (diagonalSheaf hn' 2 w))⟦(1 : ℤ)⟧),
      Triangle.mk η g δ ∈ distTriang _ := by
  obtain ⟨⟨a⟩, ⟨b⟩, hz⟩ := homology_rightAdjointKernel_conv_capKernel w hn hn' i
  obtain ⟨T, hT, h₂, ⟨e₁⟩, ⟨e₃⟩⟩ := exists_triangle_of_two_degrees
    (kernelComp (rightAdjointKernel w hn hn' i) (capKernel w hn' hn i))
    (show (0 : ℤ) < 2 by omega) hz
  let u : (singleFunctor _ 0).obj (diagonalSheaf hn' 2 w) ≅ T.obj₁ :=
    ((singleFunctor _ 0).mapIso a).symm ≪≫ e₁.symm
  let v : (shiftTwist _ (-2) 2).obj ((singleFunctor _ 0).obj (diagonalSheaf hn' 2 w)) ≅ T.obj₃ :=
    (singleTwistDiagonalIso w hn' 2 2).symm ≪≫ ((singleFunctor _ 2).mapIso b).symm ≪≫ e₃.symm
  exact exists_distTriang_of_isos hT u (eqToIso h₂.symm) v

/-- **The triangle `O_Δ[2]{-2} ⟶ U[1]{-1} * C ⟶ O_Δ`.** -/
theorem exists_distTriang_leftAdjointKernel :
    ∃ (k : (shiftTwist _ 2 (-2)).obj ((singleFunctor _ 0).obj (diagonalSheaf hn' 2 w)) ⟶
        kernelComp (leftAdjointKernel w hn hn' i) (capKernel w hn' hn i))
      (ε : kernelComp (leftAdjointKernel w hn hn' i) (capKernel w hn' hn i) ⟶
        (singleFunctor _ 0).obj (diagonalSheaf hn' 2 w))
      (δ : (singleFunctor _ 0).obj (diagonalSheaf hn' 2 w) ⟶
        ((shiftTwist _ 2 (-2)).obj ((singleFunctor _ 0).obj (diagonalSheaf hn' 2 w)))⟦(1 : ℤ)⟧),
      Triangle.mk k ε δ ∈ distTriang _ := by
  obtain ⟨⟨a⟩, ⟨b⟩, hz⟩ := homology_leftAdjointKernel_conv_capKernel w hn hn' i
  obtain ⟨T, hT, h₂, ⟨e₁⟩, ⟨e₃⟩⟩ := exists_triangle_of_two_degrees
    (kernelComp (leftAdjointKernel w hn hn' i) (capKernel w hn' hn i))
    (show (-2 : ℤ) < 0 by omega) hz
  let u : (shiftTwist _ 2 (-2)).obj ((singleFunctor _ 0).obj (diagonalSheaf hn' 2 w)) ≅ T.obj₁ :=
    (singleTwistDiagonalIso w hn' (-2) (-2)).symm ≪≫ ((singleFunctor _ (-2)).mapIso b).symm ≪≫
      e₁.symm
  let v : (singleFunctor _ 0).obj (diagonalSheaf hn' 2 w) ≅ T.obj₃ :=
    ((singleFunctor _ 0).mapIso a).symm ≪≫ e₃.symm
  exact exists_distTriang_of_isos hT u (eqToIso h₂.symm) v

end CautisKamnitzer

end
