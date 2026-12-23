/-
The objects of the states of a diagram and the dimensions of their values.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.Heights
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.StateDimensions
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.TransformMoves
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.TransformValues
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformShiftNatural
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformShiftTwist
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingTriangles
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CapCupComponent

/-!
# The objects of the states

An object of height `r` along a flat word is the composite of the transforms of the word at the
structure sheaf of the point, twisted down by `r`.  The layers of a state act on these: caps and
cups put themselves under the word, and the two ends of the triangle of a crossing either keep the
word or put a cap and a cup under it, the latter one higher.  At the end the bigraded
pieces have as many dimensions as the state has labellings of their quantum degree.

## Main results

* `CautisKamnitzer.IsFlatValue.capTransform`, `CautisKamnitzer.IsFlatValue.cupTransform`
* `CautisKamnitzer.IsFlatValue.capComponent`
* `CautisKamnitzer.IsFlatValue.finrank_pointPiece`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram

open Diagram Diagram.Layered Diagram.Sliced FoamCat

noncomputable section

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The object is the value of the word, twisted down by the height. -/
def IsFlatValue (r : ℤ) (W : List (Bool × ℕ)) {n : ℕ} (hn : n ≤ N)
    (X : DerivedCategory (chartDiagram hn 2 w).Modules) : Prop :=
  Nonempty (X ≅ ((chartDiagram hn 2 w).derivedTwist (-r)).obj (transformValue w W n hn))

variable {w} {r : ℤ} {W : List (Bool × ℕ)}

theorem IsFlatValue.of_iso {n : ℕ} {hn : n ≤ N}
    {X Y : DerivedCategory (chartDiagram hn 2 w).Modules} (h : IsFlatValue w r W hn X)
    (e : Y ≅ X) : IsFlatValue w r W hn Y :=
  h.map (e ≪≫ ·)

/-- A flat value is bounded coherent. -/
theorem IsFlatValue.isBoundedCoherent {n : ℕ} {hn : n ≤ N}
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (h : IsFlatValue w r W hn X) :
    GradedRingDiagram.isBoundedCoherent _ X := by
  obtain ⟨e⟩ := h
  have hu : GradedRingDiagram.isBoundedCoherent _ (pointUnit w N) :=
    (GradedRingDiagram.isBoundedCoherent _).prop_of_iso ((shiftTwistZeroIso _).app _)
      (isBoundedCoherent_shiftTwist_unit w (N := N) 0 0)
  let := wordOrder 0
  exact (GradedRingDiagram.isBoundedCoherent _).prop_of_iso e.symm (isBoundedCoherent_derivedTwist
    (isBoundedCoherent_fourierMukai (Nat.zero_le N) 2 w
      (isPolynomialLocalization_chartDiagram hn 2 w) (isBoundedCoherent_flatKernel w W n hn) hu) _)

/-- A twist raises the height. -/
theorem IsFlatValue.derivedTwist {n : ℕ} {hn : n ≤ N}
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (h : IsFlatValue w r W hn X) {m r' : ℤ}
    (hm : r' = r - m) :
    IsFlatValue w r' W hn (((chartDiagram hn 2 w).derivedTwist m).obj X) := by
  obtain ⟨e⟩ := h
  exact ⟨((chartDiagram hn 2 w).derivedTwist m).mapIso e ≪≫
    (derivedTwistAddIso _ (show -r + m = -r' by omega)).app _⟩

/-- A transform of a kernel puts a step under the word. -/
theorem IsFlatValue.step {m n : ℕ} {hm : m ≤ N} {hn : n ≤ N}
    {X : DerivedCategory (chartDiagram hm 2 w).Modules} (h : IsFlatValue w r W hm X)
    (K : DerivedCategory ((chartDiagram hm 2 w).prod (chartDiagram hn 2 w)).Modules)
    (W' : List (Bool × ℕ))
    (e : letI := wordOrder m
      Nonempty (transformValue w W' n hn ≅ ((fourierMukai (chartDiagram hm 2 w)
        (chartDiagram hn 2 w)).obj K).obj (transformValue w W m hm))) :
    letI := wordOrder m
    IsFlatValue w r W' hn
      (((fourierMukai (chartDiagram hm 2 w) (chartDiagram hn 2 w)).obj K).obj X) := by
  let _ := wordOrder m
  obtain ⟨f⟩ := h
  obtain ⟨e⟩ := e
  exact ⟨((fourierMukai _ _).obj K).mapIso f ≪≫
    ((fourierMukaiObjectTwistIso (-r) (chartDiagram hm 2 w) (chartDiagram hn 2 w)).app K).app _ ≪≫
    ((chartDiagram hn 2 w).derivedTwist (-r)).mapIso e.symm⟩

/-- **A cap puts a maximum under the word.** -/
theorem IsFlatValue.capTransform {n : ℕ} {hn : n ≤ N}
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (h : IsFlatValue w r W hn X)
    (hn₂ : n + 2 ≤ N) (i : Fin (n + 1)) :
    IsFlatValue w r ((true, i.val) :: W) hn₂ ((CautisKamnitzer.capTransform w hn hn₂ i).obj X) :=
  h.step _ _ (nonempty_transform_flatKernel_true w W hn hn₂ i.2)

/-- **A cup puts a minimum under the word.** -/
theorem IsFlatValue.cupTransform {n : ℕ} {hn₂ : n + 2 ≤ N}
    {X : DerivedCategory (chartDiagram hn₂ 2 w).Modules} (h : IsFlatValue w r W hn₂ X)
    (hn : n ≤ N) (i : Fin (n + 1)) :
    IsFlatValue w r ((false, i.val) :: W) hn ((CautisKamnitzer.cupTransform w hn₂ hn i).obj X) :=
  h.step _ _ (nonempty_transform_flatKernel_false w W hn hn₂ i.2)

/-- The diagonal keeps a flat value. -/
theorem IsFlatValue.diagonal {n : ℕ} {hn : n ≤ N}
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (h : IsFlatValue w r W hn X) :
    letI := wordOrder n
    IsFlatValue w r W hn (((fourierMukai (chartDiagram hn 2 w) (chartDiagram hn 2 w)).obj
      ((DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn 2 w))).obj X) := by
  let _ := wordOrder n
  exact h.of_iso ((fourierMukaiDiagonalSheafIso hn 2 w).app ⟨X, h.isBoundedCoherent⟩)

/-- **The component of a crossing over its cap puts a turn under the word, one higher.** -/
theorem IsFlatValue.capComponent {n : ℕ} {hn₂ : n + 2 ≤ N}
    {X : DerivedCategory (chartDiagram hn₂ 2 w).Modules} (h : IsFlatValue w r W hn₂ X)
    (i : Fin (n + 1)) :
    letI := wordOrder (n + 2)
    IsFlatValue w (r + 1) ((true, i.val) :: (false, i.val) :: W) hn₂
      (((fourierMukai (chartDiagram hn₂ 2 w) (chartDiagram hn₂ 2 w)).obj
        (inDegreeZero hn₂ 2 w (capComponentSheaf hn₂ 2 w i))).obj X) := by
  have hn : n ≤ N := by omega
  let _ := wordOrder (n + 2)
  let _ := wordOrder n
  let Z := (chartDiagram hn₂ 2 w).prod (chartDiagram hn₂ 2 w)
  obtain ⟨q⟩ := nonempty_capKernel_cupKernel_iso w hn hn₂ i
  let q' : inDegreeZero hn₂ 2 w (capComponentSheaf hn₂ 2 w i) ≅ (Z.shiftTwist 0 (-1)).obj
      (kernelComp (capKernel w hn hn₂ i) (cupKernel w hn₂ hn i)) :=
    ((shiftTwistZeroIso Z).app _).symm ≪≫
      ((shiftTwistAddIso Z (add_zero 0) (add_neg_cancel 1)).app _).symm ≪≫
      (Z.shiftTwist 0 (-1)).mapIso q.symm
  have h' := (((h.cupTransform hn i).capTransform hn₂ i).derivedTwist
    (m := -1) (r' := r + 1) (by omega))
  exact h'.of_iso (((fourierMukai _ _).mapIso q').app X ≪≫
    fourierMukaiShiftTwistAppIso _ _ _ 0 (-1) X ≪≫
    (GradedRingDiagram.derivedTwist _ (-1)).mapIso ((shiftFunctorZero _ ℤ).app _) ≪≫
    (GradedRingDiagram.derivedTwist _ (-1)).mapIso
      ((fourierMukaiConvolutionObjIso (chartDiagram hn₂ 2 w) (chartDiagram hn 2 w)
        (chartDiagram hn₂ 2 w) _ _).app X))

/-- **The bigraded pieces of the object of a state have the dimensions of its labellings.** -/
theorem IsFlatValue.finrank_pointPiece (D : TangleDiagram [] []) (hN : D.width ≤ N)
    (st : (toPD D.toSliced).State)
    {X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules}
    (h : IsFlatValue w (KhovanovB.stateHeight st) (FlatResolution.flatWord D.1 (stateBit st))
      (Nat.zero_le N) X) (i j : ℤ) :
    Module.Finite ℂ ((pointPiece w N i j).obj X) ∧
      Module.finrank ℂ ((pointPiece w N i j).obj X) =
        if i - j = KhovanovB.stateHeight st then
          Fintype.card {ℓ : (toPD D.toSliced).Circle st → Bool //
            (⟨st, ℓ⟩ : KhovanovB.EnhancedState (toPD D.toSliced)).qDegree = -j} else 0 := by
  obtain ⟨e⟩ := h
  let _ := wordOrder 0
  obtain ⟨hF, hr⟩ := hasDimensions_shiftTwist_flatWord w D hN st i j
  obtain ⟨f⟩ := nonempty_pointPiece_transform w
    ((GradedRingDiagram.shiftTwist _ 0 (-KhovanovB.stateHeight st)).obj
      (flatKernel w (FlatResolution.flatWord D.1 (stateBit st)) 0 (Nat.zero_le N))) i j
  let g := ((pointPiece w N i j).mapIso (e ≪≫
    (GradedRingDiagram.derivedTwist _ _).mapIso ((shiftFunctorZero _ ℤ).app _).symm ≪≫
    (fourierMukaiShiftTwistAppIso _ _ _ 0 _ _).symm)).toLinearEquiv.trans f
  exact ⟨Module.Finite.equiv g.symm, g.finrank_eq.trans hr⟩

end CautisKamnitzer

end
