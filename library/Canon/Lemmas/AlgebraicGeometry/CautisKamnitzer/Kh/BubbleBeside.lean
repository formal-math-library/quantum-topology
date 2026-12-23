/-
The transforms at a bubble beside strands.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.CircleSlide
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.ModelHoms
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CapCupComponent

/-!
# The transforms at a bubble beside strands

What `Diagram.FlatWord.FlatFunctors.HasSlides` asks of transforms besides the slide: the transform
of a cap keeps shifts and twists, a cup at the left end moves past a cap, and an object without maps
to its shifts down has none between the two ends of a bubble.  A shifted and twisted turn back is
the transform of a cup followed by a shifted and twisted cap, so it carries a linking arrow at a
bubble to one.

## Main definitions and results

* `CautisKamnitzer.kernelTransformShiftTwistIso`
* `CautisKamnitzer.nonempty_cupTransform_capTransform_natural`
* `CautisKamnitzer.HasNoNegativeHom.bubble_ends`
* `CautisKamnitzer.nonempty_turnTransform_iso`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) {N : ℕ}

attribute [local instance] wordOrder

/-- A shift and a twist of the object come out of a transform. -/
def kernelTransformShiftTwistIso {a b : ℕ} {ha : a ≤ N} {hb : b ≤ N}
    (K : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) (s t : ℤ) :
    (chartDiagram ha 2 w).shiftTwist s t ⋙ kernelTransform w K ≅
      kernelTransform w K ⋙ (chartDiagram hb 2 w).shiftTwist s t :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((fourierMukaiObjectTwistIso t _ _).app K) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((fourierMukaiObjectShiftIso s _ _).app K) _ ≪≫
    Functor.associator _ _ _

variable {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N)

/-- **A cup at the left end moves past a cap**, naturally in the object. -/
theorem nonempty_cupTransform_capTransform_natural (hn₄ : n + 2 + 2 ≤ N) (j : Fin (n + 1)) :
    Nonempty (capTransform w hn₂ hn₄ ⟨j.val + 2, by omega⟩ ⋙
        cupTransform w hn₄ hn₂ ⟨0, Nat.succ_pos _⟩ ≅
      cupTransform w hn₂ hn ⟨0, Nat.succ_pos _⟩ ⋙ capTransform w hn hn₂ j) :=
  nonempty_kernelTransform_comp_iso w
    (nonempty_cupKernel_capKernel hn hn₂ hn₄ w ⟨0, Nat.succ_pos _⟩ j (Nat.zero_le _))

variable {w hn} in
/-- **No maps between the two ends of a bubble.** -/
theorem HasNoNegativeHom.bubble_ends {X : DerivedCategory (chartDiagram hn 2 w).Modules}
    (h : HasNoNegativeHom X) :
    (∀ u : ((chartDiagram hn 2 w).shiftTwist 1 (-1)).obj X ⟶
        ((chartDiagram hn 2 w).shiftTwist (-1) 1).obj X, u = 0) ∧
      ∀ u : (shiftFunctor (DerivedCategory (chartDiagram hn 2 w).Modules) (1 : ℤ)).obj
          (((chartDiagram hn 2 w).shiftTwist 1 (-1)).obj X) ⟶
        ((chartDiagram hn 2 w).shiftTwist (-1) 1).obj X, u = 0 := by
  refine ⟨h.eq_zero (by omega), fun u => ?_⟩
  let e := ((((chartDiagram hn 2 w).derivedTwist (-1)).commShiftIso (1 : ℤ)).app
      ((shiftFunctor _ (1 : ℤ)).obj X)).symm ≪≫
    ((chartDiagram hn 2 w).derivedTwist (-1)).mapIso
      ((shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).app X).symm
  rw [← cancel_epi e.inv, Limits.comp_zero]
  exact h.eq_zero (show (-1 : ℤ) < 2 by omega) _

/-- **A shifted and twisted turn back is a cup followed by such a cap.** -/
theorem nonempty_turnTransform_iso (i : Fin (n + 1)) {s t u : ℤ} (h : u + 1 = t) :
    Nonempty (kernelTransform w ((shiftTwist _ s t).obj
        (inDegreeZero hn₂ 2 w (capComponentSheaf hn₂ 2 w i))) ≅
      cupTransform w hn₂ hn i ⋙
        kernelTransform w ((shiftTwist _ s u).obj (capKernel w hn hn₂ i))) := by
  obtain ⟨q⟩ := nonempty_capObject_conv_cupObject hn₂ hn 2 w i
  let k : kernelComp ((shiftTwist _ s u).obj (capKernel w hn hn₂ i)) (cupKernel w hn₂ hn i) ≅
      (shiftTwist _ s t).obj (inDegreeZero hn₂ 2 w (capComponentSheaf hn₂ 2 w i)) :=
    ((kernelConvolution hn₂ hn hn₂ 2 w).mapIso ((shiftTwist _ s u).mapIso
        (capKernelIso w hn₂ hn i) ≪≫ (shiftTwistAddIso _ (zero_add s) rfl).app _)).app _ ≪≫
      ((kernelConvolution hn₂ hn hn₂ 2 w).obj _).mapIso (cupKernelIso w hn₂ hn i) ≪≫
      kernelShiftTwistIso (zero_add s) rfl _ _ ≪≫
      (shiftTwist _ s _).mapIso (q ≪≫ (shiftTwistZeroIso _).app _) ≪≫
      eqToIso (by congr 3; omega)
  exact ⟨(fourierMukai _ _).mapIso k.symm ≪≫ fourierMukaiConvolutionObjIso _ _ _ _ _⟩

end CautisKamnitzer

end
