/-
The kernels of two distant crossings commute.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelsCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingRelations

/-!
# The kernels of two distant crossings commute

Let `P` be an invertible kernel that passes through the cap and the cup at the place `i`, becoming
on the ends below them a kernel with an inverse.  Conjugation by `P` then fixes the kernel of the
identity and `Q{d}` at `i`, so it fixes the normalised twisted kernel `T` at `i`: the two commute.
A crossing at a place distant from `i` is such a kernel, the exchanges of heights of a crossing
with a cap and with a cup giving the two hypotheses.  So two distant crossings of any types
commute, without a computation of the composite of their loci.

## Main results

* `CautisKamnitzer.nonempty_comm_twistedObject`: such a kernel commutes with `T`.
* `CautisKamnitzer.nonempty_crossingKernel_exchange`: distant crossings commute.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

section Conjugation

variable {N n : ℕ} {hn : n + 2 ≤ N} {hn' : n ≤ N} {d : ℤ} {w : Fin 2 → ℤ}
  (assoc : ∀ {a b c e : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N} {he : e ≤ N}
    (K : DerivedCategory ((chartDiagram hc d w).prod (chartDiagram he d w)).Modules)
    (L : DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules)
    (M : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules),
      Nonempty (kernelComp (kernelComp K L) M ≅ kernelComp K (kernelComp L M)))
  {P P' : DerivedCategory (crossingProduct hn d w).Modules}

include assoc in
/-- An object fixed by conjugation commutes with the kernel conjugating it. -/
theorem nonempty_comm_of_conj_iso {X : DerivedCategory (crossingProduct hn d w).Modules}
    (h : Nonempty (kernelComp P (kernelComp X P') ≅ X))
    (hP' : Nonempty (kernelComp P' P ≅ diagonalObject hn d w))
    (oneX : Nonempty (kernelComp X (diagonalObject hn d w) ≅ X)) :
    Nonempty (kernelComp X P ≅ kernelComp P X) :=
  ⟨((kernelConvolution hn hn hn d w).mapIso h.some.symm).app P ≪≫ (assoc P _ P).some ≪≫
    ((kernelConvolution hn hn hn d w).obj P).mapIso ((assoc X P' P).some ≪≫
      ((kernelConvolution hn hn hn d w).obj X).mapIso hP'.some ≪≫ oneX.some)⟩

include assoc in
/-- A kernel commuting with another commutes with its inverse. -/
theorem nonempty_comm_of_inverse {X : DerivedCategory (crossingProduct hn d w).Modules}
    (h : Nonempty (kernelComp X P ≅ kernelComp P X))
    (hP : Nonempty (kernelComp P P' ≅ diagonalObject hn d w))
    (hP' : Nonempty (kernelComp P' P ≅ diagonalObject hn d w))
    (Xone : Nonempty (kernelComp X (diagonalObject hn d w) ≅ X))
    (oneX : Nonempty (kernelComp (diagonalObject hn d w) X ≅ X)) :
    Nonempty (kernelComp X P' ≅ kernelComp P' X) :=
  ⟨((kernelConvolution hn hn hn d w).mapIso
      (oneX.some.symm ≪≫ ((kernelConvolution hn hn hn d w).mapIso hP'.some.symm).app X ≪≫
        (assoc P' P X).some ≪≫
        ((kernelConvolution hn hn hn d w).obj P').mapIso h.some.symm)).app P' ≪≫
    (assoc P' _ P').some ≪≫ ((kernelConvolution hn hn hn d w).obj P').mapIso ((assoc X P P').some ≪≫
      ((kernelConvolution hn hn hn d w).obj X).mapIso hP.some ≪≫ Xone.some)⟩

variable {A B : DerivedCategory ((chartDiagram hn' d w).prod (chartDiagram hn' d w)).Modules}
  {i : Fin (n + 1)} {e : ℤ}
  (hQ : ∀ j, Nonempty (kernelComp (capObject hn hn' d w j) (cupObject hn hn' d w j) ≅
    (shiftTwist _ 0 e).obj (inDegreeZero hn d w (capComponentSheaf hn d w j))))
  (hC : Nonempty (kernelComp P (capObject hn hn' d w i) ≅
    kernelComp (capObject hn hn' d w i) A))
  (hU : Nonempty (kernelComp (cupObject hn hn' d w i) P' ≅
    kernelComp B (cupObject hn hn' d w i)))
  (hAB : Nonempty (kernelComp A (kernelComp B (cupObject hn hn' d w i)) ≅
    cupObject hn hn' d w i))
  (hP : Nonempty (kernelComp P P' ≅ diagonalObject hn d w))
  (hP' : Nonempty (kernelComp P' P ≅ diagonalObject hn d w))
  (inv : Nonempty (kernelComp (twistedObject hn d w i) (crossingObject hn d w i) ≅
    diagonalObject hn d w))
  (inv' : Nonempty (kernelComp (crossingObject hn d w i) (twistedObject hn d w i) ≅
    diagonalObject hn d w))
  (oneT : Nonempty (kernelComp (diagonalObject hn d w) (twistedObject hn d w i) ≅
    twistedObject hn d w i))
  (oneZ : Nonempty (kernelComp (diagonalObject hn d w) (crossingObject hn d w i) ≅
    crossingObject hn d w i))
  (oneC : ∀ j, Nonempty (kernelComp (diagonalObject hn d w) (capObject hn hn' d w j) ≅
    capObject hn hn' d w j))
  (oneP' : Nonempty (kernelComp (diagonalObject hn d w) P' ≅ P'))
  (oneΔ : Nonempty (kernelComp (diagonalObject hn d w) (diagonalObject hn d w) ≅
    diagonalObject hn d w))
  (Tone : Nonempty (kernelComp (twistedObject hn d w i) (diagonalObject hn d w) ≅
    twistedObject hn d w i))

include assoc hQ hC hU hAB in
/-- Conjugation by such a kernel fixes `Q{d}`. -/
theorem nonempty_conj_normalisedCapComponent_iso :
    Nonempty (kernelComp P
        (kernelComp (inDegreeZero hn d w (normalisedCapComponent hn d w i)) P') ≅
      inDegreeZero hn d w (normalisedCapComponent hn d w i)) :=
  ⟨((kernelConvolution hn hn hn d w).obj P).mapIso
      (((kernelConvolution hn hn hn d w).mapIso (normalisedCapComponentIso (hQ i).some)).app P' ≪≫
        kernelShiftTwistLeftIso hn hn hn d w 0 (d - e) _ _) ≪≫
    kernelShiftTwistRightIso hn hn hn d w 0 (d - e) _ _ ≪≫
    (shiftTwist _ 0 (d - e)).mapIso (((kernelConvolution hn hn hn d w).obj P).mapIso
        ((assoc _ _ _).some ≪≫ ((kernelConvolution hn hn' hn d w).obj _).mapIso hU.some) ≪≫
      (assoc _ _ _).some.symm ≪≫ ((kernelConvolution hn hn' hn d w).mapIso hC.some).app _ ≪≫
      (assoc _ _ _).some ≪≫ ((kernelConvolution hn hn' hn d w).obj _).mapIso hAB.some) ≪≫
    (normalisedCapComponentIso (hQ i).some).symm⟩

include assoc hQ hC hU hAB hP hP' inv inv' oneT oneZ oneC oneP' oneΔ Tone in
/-- **An invertible kernel passing through the cap and the cup commutes with `T`.** -/
theorem nonempty_comm_twistedObject :
    Nonempty (kernelComp (twistedObject hn d w i) P ≅ kernelComp P (twistedObject hn d w i)) := by
  let := wordOrder (n + 2)
  have conj {X X' : DerivedCategory (crossingProduct hn d w).Modules}
      (one : Nonempty (kernelComp (diagonalObject hn d w) X' ≅ X'))
      (h : Nonempty (kernelComp X X' ≅ diagonalObject hn d w)) :
      Nonempty (kernelComp (kernelComp P (kernelComp X P')) (kernelComp P (kernelComp X' P')) ≅
          diagonalObject hn d w) :=
    ⟨(nonempty_conj_conv_conj assoc hP' one).some ≪≫
      ((kernelConvolution hn hn hn d w).obj P).mapIso
        (((kernelConvolution hn hn hn d w).mapIso h.some).app P' ≪≫ oneP'.some) ≪≫ hP.some⟩
  have hΔ : ¬ IsZero (diagonalObject hn d w) := fun h => not_isZero_capObject (hQ i)
    ((((kernelConvolution hn' hn hn d w).flip.obj (capObject hn hn' d w i)).map_isZero h).of_iso
      (oneC i).some.symm)
  have hQd : ¬ IsZero (inDegreeZero hn d w (normalisedCapComponent hn d w i)) := fun h =>
    not_isZero_single_capComponentSheaf hn d w i (isZero_of_isZero_shiftTwist (s := 0) (m := d)
      (h.of_iso (((crossingProduct hn d w).derivedTwist d).mapIso ((shiftFunctorZero _ ℤ).app _) ≪≫
        (derivedTwistSingleIso (crossingProduct hn d w) d 0).app _)))
  have oneQd := nonempty_diagonal_conv_capComponent assoc hQ oneC i
  exact nonempty_comm_of_conj_iso assoc (nonempty_obj_normalisedTwistedCrossing_iso hn d w i i
    ((kernelConvolution hn hn hn d w).flip.obj P' ⋙ (kernelConvolution hn hn hn d w).obj P)
    ((kernelConvolution hn hn hn d w).obj (kernelComp P (kernelComp (crossingObject hn d w i) P')))
    ((kernelConvolution hn hn hn d w).obj (crossingObject hn d w i))
    (((kernelConvolution hn hn hn d w).obj P).mapIso oneP'.some ≪≫ hP.some)
    (nonempty_conj_normalisedCapComponent_iso assoc hQ hC hU hAB).some
    (conj oneT inv').some inv'.some
    (fun h => hΔ (isZero_of_isZero_conv assoc (conj oneZ inv) oneΔ h))
    (fun h => hΔ (isZero_of_isZero_conv assoc inv oneΔ h))
    (fun h => hQd (isZero_of_isZero_conv assoc (conj oneZ inv) oneQd h))
    (fun h => hQd (isZero_of_isZero_conv assoc inv oneQd h))) hP' Tone

end Conjugation

variable {N n : ℕ} {w : Fin 2 → ℤ} {hn : n + 2 ≤ N} {hn' : n ≤ N} {e : ℤ}

/-- Shifts and twists of two commuting kernels commute. -/
theorem nonempty_comm_of_forms {A B : DerivedCategory (crossingProduct hn 2 w).Modules}
    (h : Nonempty (kernelComp A B ≅ kernelComp B A)) {s m s' m' : ℤ}
    {K L : DerivedCategory (crossingProduct hn 2 w).Modules}
    (k : K ≅ (shiftTwist _ s m).obj A) (l : L ≅ (shiftTwist _ s' m').obj B) :
    Nonempty (kernelComp K L ≅ kernelComp L K) :=
  ⟨((kernelConvolution hn hn hn 2 w).mapIso k).app _ ≪≫
    ((kernelConvolution hn hn hn 2 w).obj _).mapIso l ≪≫ kernelShiftTwistIso rfl rfl _ _ ≪≫
    (shiftTwist _ _ _).mapIso h.some ≪≫
    (kernelShiftTwistIso (add_comm s s') (add_comm m m') _ _).symm ≪≫
    ((kernelConvolution hn hn hn 2 w).obj _).mapIso k.symm ≪≫
    ((kernelConvolution hn hn hn 2 w).mapIso l.symm).app _⟩

variable
  (assoc : ∀ {a b c e : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N} {he : e ≤ N}
    (K : DerivedCategory ((chartDiagram hc 2 w).prod (chartDiagram he 2 w)).Modules)
    (L : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)).Modules)
    (M : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules),
      Nonempty (kernelComp (kernelComp K L) M ≅ kernelComp K (kernelComp L M)))
  (oneL : ∀ {a : ℕ} {ha : a ≤ N}
    (K : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hn 2 w)).Modules),
      isBoundedCoherent _ K → Nonempty (kernelComp (diagonalObject hn 2 w) K ≅ K))
  (oneR : ∀ {c : ℕ} {hc : c ≤ N}
    (K : DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hc 2 w)).Modules),
      isBoundedCoherent _ K → Nonempty (kernelComp K (diagonalObject hn 2 w) ≅ K))
  (hQ : ∀ j : Fin (n + 1), Nonempty (kernelComp (capObject hn hn' 2 w j) (cupObject hn hn' 2 w j) ≅
    (shiftTwist _ 0 e).obj (inDegreeZero hn 2 w (capComponentSheaf hn 2 w j))))
  (kinkTwo : ∀ j : Fin (n + 1), Nonempty (kernelComp (crossingKernel w hn 2 j)
      (capKernel w hn' hn j) ≅
    capKernel w hn' hn j))
  (kinkThree : ∀ j : Fin (n + 1), Nonempty (kernelComp (crossingKernel w hn 3 j)
      (capKernel w hn' hn j) ≅
    capKernel w hn' hn j))
  {i j : Fin (n + 1)}
  {A B : DerivedCategory ((chartDiagram hn' 2 w).prod (chartDiagram hn' 2 w)).Modules}
  (exchangeCap : Nonempty (kernelComp (crossingKernel w hn 3 j) (capKernel w hn' hn i) ≅
    kernelComp (capKernel w hn' hn i) A))
  (exchangeCup : Nonempty (kernelComp (cupKernel w hn hn' i) (crossingKernel w hn 2 j) ≅
    kernelComp B (cupKernel w hn hn' i)))
  (cancel : Nonempty (kernelComp A (kernelComp B (cupKernel w hn hn' i)) ≅
    cupKernel w hn hn' i))

include assoc oneL oneR hQ kinkTwo kinkThree exchangeCap exchangeCup cancel in
/-- **Two distant crossings commute**: if a crossing at `j` moves past the cap and the cup at `i`,
the kernels of crossings of any types at `i` and `j` commute. -/
theorem nonempty_crossingKernel_exchange (l l' : Fin 4) :
    Nonempty (kernelComp (crossingKernel w hn l i) (crossingKernel w hn l' j) ≅
      kernelComp (crossingKernel w hn l' j) (crossingKernel w hn l i)) := by
  obtain ⟨hT, hZ⟩ := nonempty_twistedObject_inverse assoc oneR hQ kinkTwo kinkThree i
  obtain ⟨gT, gZ⟩ := nonempty_twistedObject_inverse assoc oneR hQ kinkTwo kinkThree j
  have oneT := oneL _ (isBoundedCoherent_twistedObject (hn := hn) (w := w) i)
  have oneZ := oneL _ (isBoundedCoherent_crossingObject (hn := hn) (w := w) i)
  have Tone := oneR _ (isBoundedCoherent_twistedObject (hn := hn) (w := w) i)
  have oneC := fun k => oneL _
    (isBoundedCoherent_singleFunctor (isCoherent_capSheaf hn' 2 w hn k) 0)
  -- conjugation by the crossing of type 4 at `j`
  have hP := nonempty_conv_of_cancel (by ring) (by ring) gT (crossingKernelThreeIso w hn j)
    (crossingKernelTwoIso w hn j)
  have hP' := nonempty_conv_of_cancel (by ring) (by ring) gZ (crossingKernelTwoIso w hn j)
    (crossingKernelThreeIso w hn j)
  have hC : Nonempty (kernelComp (crossingKernel w hn 3 j) (capObject hn hn' 2 w i) ≅
      kernelComp (capObject hn hn' 2 w i) A) :=
    ⟨(nonempty_iso_of_shiftTwist_iso (zero_add 0) (zero_add _)
      ⟨(kernelShiftTwistRightIso hn' hn hn 2 w 0 (-(i.val : ℤ)) _ _).symm ≪≫
        ((kernelConvolution hn' hn hn 2 w).obj _).mapIso (capKernelIso w hn hn' i).symm ≪≫
        exchangeCap.some ≪≫
        ((kernelConvolution hn' hn' hn 2 w).mapIso (capKernelIso w hn hn' i)).app A ≪≫
        kernelShiftTwistLeftIso hn' hn' hn 2 w 0 (-(i.val : ℤ)) _ _⟩).some ≪≫
      (shiftTwistZeroIso _).app _⟩
  have hU : Nonempty (kernelComp (cupObject hn hn' 2 w i) (crossingKernel w hn 2 j) ≅
      kernelComp B (cupObject hn hn' 2 w i)) :=
    ⟨(nonempty_iso_of_shiftTwist_iso (zero_add 0) (zero_add _)
      ⟨(kernelShiftTwistLeftIso hn hn hn' 2 w 0 ((i.val : ℤ) + 1) _ _).symm ≪≫
        ((kernelConvolution hn hn hn' 2 w).mapIso (cupKernelIso w hn hn' i).symm).app _ ≪≫
        exchangeCup.some ≪≫
        ((kernelConvolution hn hn' hn' 2 w).obj B).mapIso (cupKernelIso w hn hn' i) ≪≫
        kernelShiftTwistRightIso hn hn' hn' 2 w 0 ((i.val : ℤ) + 1) _ _⟩).some ≪≫
      (shiftTwistZeroIso _).app _⟩
  have hAB : Nonempty (kernelComp A (kernelComp B (cupObject hn hn' 2 w i)) ≅
      cupObject hn hn' 2 w i) :=
    ⟨(nonempty_iso_of_shiftTwist_iso (zero_add 0) (zero_add _)
      ⟨(kernelShiftTwistRightIso hn hn' hn' 2 w 0 ((i.val : ℤ) + 1) _ _).symm ≪≫
        ((kernelConvolution hn hn' hn' 2 w).obj A).mapIso
          ((kernelShiftTwistRightIso hn hn' hn' 2 w 0 ((i.val : ℤ) + 1) _ _).symm ≪≫
            ((kernelConvolution hn hn' hn' 2 w).obj B).mapIso (cupKernelIso w hn hn' i).symm) ≪≫
        cancel.some ≪≫ cupKernelIso w hn hn' i⟩).some ≪≫ (shiftTwistZeroIso _).app _⟩
  have hTP := nonempty_comm_twistedObject assoc hQ hC hU hAB hP hP' hT hZ oneT oneZ oneC
    (oneL _ (isBoundedCoherent_crossingKernel w hn 2 j))
    (oneL _ (isBoundedCoherent_diagonalObject (w := w) hn)) Tone
  have hTP' := nonempty_comm_of_inverse assoc hTP hP hP' Tone oneT
  have hZP := nonempty_comm_of_inverse assoc ⟨hTP.some.symm⟩ hT hZ
    (oneR _ (isBoundedCoherent_crossingKernel w hn 3 j))
    (oneL _ (isBoundedCoherent_crossingKernel w hn 3 j))
  have hZP' := nonempty_comm_of_inverse assoc ⟨hTP'.some.symm⟩ hT hZ
    (oneR _ (isBoundedCoherent_crossingKernel w hn 2 j))
    (oneL _ (isBoundedCoherent_crossingKernel w hn 2 j))
  have kT (k : Fin (n + 1)) : twistedObject hn 2 w k ≅
      (shiftTwist _ (-1) 2).obj (crossingKernel w hn 3 k) :=
    ((shiftTwist _ (-1) 2).mapIso (crossingKernelThreeIso w hn k) ≪≫
      (shiftTwistAddIso _ (by ring) (by ring)).app _ ≪≫ (shiftTwistZeroIso _).app _).symm
  have kZ (k : Fin (n + 1)) : crossingObject hn 2 w k ≅
      (shiftTwist _ 1 (-2)).obj (crossingKernel w hn 2 k) :=
    ((shiftTwist _ 1 (-2)).mapIso (crossingKernelTwoIso w hn k) ≪≫
      (shiftTwistAddIso _ (by ring) (by ring)).app _ ≪≫ (shiftTwistZeroIso _).app _).symm
  -- the four pairs of the sheaves
  have tt := nonempty_comm_of_forms hTP ((shiftTwistZeroIso _).app _).symm (kT j)
  have tz := nonempty_comm_of_forms hTP' ((shiftTwistZeroIso _).app _).symm (kZ j)
  have zt := nonempty_comm_of_forms ⟨hZP.some.symm⟩ ((shiftTwistZeroIso _).app _).symm (kT j)
  have zz := nonempty_comm_of_forms ⟨hZP'.some.symm⟩ ((shiftTwistZeroIso _).app _).symm (kZ j)
  have key (l : Fin 4) (k : Fin (n + 1)) :
      (∃ s m, Nonempty (crossingKernel w hn l k ≅
        (shiftTwist _ s m).obj (twistedObject hn 2 w k))) ∨
      ∃ s m, Nonempty (crossingKernel w hn l k ≅
        (shiftTwist _ s m).obj (crossingObject hn 2 w k)) :=
    match l with
    | 0 => .inr ⟨_, _, ⟨crossingKernelZeroIso w hn k⟩⟩
    | 1 => .inl ⟨_, _, ⟨crossingKernelOneIso w hn k⟩⟩
    | 2 => .inr ⟨_, _, ⟨crossingKernelTwoIso w hn k⟩⟩
    | 3 => .inl ⟨_, _, ⟨crossingKernelThreeIso w hn k⟩⟩
  rcases key l i with ⟨_, _, ⟨a⟩⟩ | ⟨_, _, ⟨a⟩⟩ <;>
    rcases key l' j with ⟨_, _, ⟨b⟩⟩ | ⟨_, _, ⟨b⟩⟩
  exacts [nonempty_comm_of_forms tt a b, nonempty_comm_of_forms tz a b,
    nonempty_comm_of_forms zt a b, nonempty_comm_of_forms zz a b]

end CautisKamnitzer

end
