/-
The functors and dots of the layers of a diagram on the derived categories of Cautis and Kamnitzer.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.ThetaShift
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.CircleSlide
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.DirectionTheta
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.ResolutionKernels
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.TransformMoves
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.TotalValue
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformShiftNatural
import Canon.Lemmas.CategoryTheory.Abelian.Pi
import Canon.Lemmas.Diagram.LayerModels
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The functors and dots of the layers on the varieties of Cautis and Kamnitzer

In a fixed ambient space the category of a row of `n` points is the derived category of `Y_n` if
`n < N`, so that the deformations of `Y_n` exist, and is trivial for longer rows.  A layer acts by
the transform of its kernel: the cap, the cup, or a resolution of a crossing.  The dot at
the place `a` is `(-1) ^ a` times the obstruction of the direction of `a`, the shift its twist and
shift, and the value at the empty row the total cohomology at the point.

## Main definitions

* `CautisKamnitzer.RowCategory`, `CautisKamnitzer.layerFunctors`
* `CautisKamnitzer.layerStepEvalIso`: the functor of a layer on the rows that fit.
* `CautisKamnitzer.pointBase`

## Main results

* `CautisKamnitzer.layerFunctors_isCompatible`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram

open ZeroObject

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) (N : ℕ)

/-- The derived category of a row that fits. -/
abbrev rowModules (n : ℕ) (h : PLift (n < N)) : Type 1 :=
  DerivedCategory (chartDiagram h.down.le 2 w).Modules

/-- The category of a row. -/
abbrev RowCategory (n : ℕ) : Type 1 := ∀ h : PLift (n < N), rowModules w N n h

instance rowPreadditive (n : ℕ) : Preadditive (RowCategory w N n) :=
  PiAbelian.preadditive

/-- The row `n` as an object of the derived category. -/
abbrev rowEval (n : ℕ) (h : n < N) : RowCategory w N n ⥤ rowModules w N n ⟨h⟩ :=
  Pi.eval (rowModules w N n) ⟨h⟩

/-- The twist and shift of the dots on a row that fits. -/
abbrev rowDotShift (n : ℕ) (h : PLift (n < N)) : rowModules w N n h ⥤ rowModules w N n h :=
  (chartDiagram h.down.le 2 w).derivedTwist (-2) ⋙
    shiftFunctor (DerivedCategory (chartDiagram h.down.le 2 w).Modules) (2 : ℤ)

/-- The shift of a row. -/
def rowShift (n : ℕ) : RowCategory w N n ⥤ RowCategory w N n :=
  Functor.pi (rowDotShift w N n)

variable {w N}

/-- A functor that acts as `F` under a condition and vanishes otherwise. -/
def guardedFunctor {A B : Type*} [Category* A] [Category* B] [HasZeroObject B] (p : Prop)
    [Decidable p] (F : p → A ⥤ B) : A ⥤ B :=
  if h : p then F h else (Functor.const A).obj 0

/-- Under the condition it is `F`. -/
def guardedFunctorIso {A B : Type*} [Category* A] [Category* B] [HasZeroObject B] {p : Prop}
    [Decidable p] {F : p → A ⥤ B} (h : p) : guardedFunctor p F ≅ F h :=
  eqToIso (dif_pos h)

/-- It commutes with endofunctors that `F` commutes with. -/
def guardedFunctorCommIso {A B : Type*} [Category* A] [Category* B] [HasZeroObject B]
    [HasZeroMorphisms B] {S : A ⥤ A} {T : B ⥤ B} [T.PreservesZeroMorphisms] {p : Prop}
    [Decidable p] {F : p → A ⥤ B} (e : ∀ h, S ⋙ F h ≅ F h ⋙ T) :
    S ⋙ guardedFunctor p F ≅ guardedFunctor p F ⋙ T :=
  if h : p then
    Functor.isoWhiskerLeft S (guardedFunctorIso h) ≪≫ e h ≪≫
      Functor.isoWhiskerRight (guardedFunctorIso h).symm T
  else
    Functor.isoWhiskerLeft S
        (eqToIso (dif_neg h : guardedFunctor p F = (Functor.const A).obj (0 : B))) ≪≫
      (NatIso.ofComponents (fun _ => T.mapZeroObject.symm)
          (fun _ => (isZero_zero B).eq_of_src _ _) :
        S ⋙ (Functor.const A).obj (0 : B) ≅ (Functor.const A).obj (0 : B) ⋙ T) ≪≫
      Functor.isoWhiskerRight
        (eqToIso (dif_neg h : guardedFunctor p F = (Functor.const A).obj (0 : B))).symm T

theorem guardedFunctorCommIso_eq {A B : Type*} [Category* A] [Category* B] [HasZeroObject B]
    [HasZeroMorphisms B] {S : A ⥤ A} {T : B ⥤ B} [T.PreservesZeroMorphisms] {p : Prop}
    [Decidable p] {F : p → A ⥤ B} (e : ∀ h, S ⋙ F h ≅ F h ⋙ T) (h : p) :
    guardedFunctorCommIso e = Functor.isoWhiskerLeft S (guardedFunctorIso h) ≪≫ e h ≪≫
      Functor.isoWhiskerRight (guardedFunctorIso h).symm T :=
  dif_pos h

variable (w N) in
/-- The transform of a kernel between two rows. -/
def rowTransform (n m : ℕ) (K : ∀ (hn : n ≤ N) (hm : m ≤ N),
      DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hm 2 w)).Modules) :
    RowCategory w N n ⥤ RowCategory w N m :=
  Functor.pi' fun h' => guardedFunctor (n < N) fun h =>
    rowEval w N n h ⋙ kernelTransform w (K h.le h'.down.le)

section Transform

variable {n m : ℕ} {K : ∀ (hn : n ≤ N) (hm : m ≤ N),
    DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hm 2 w)).Modules}

/-- A component of the transform between rows. -/
def rowTransformEvalIso (hn : n < N) (hm : m < N) :
    rowTransform w N n m K ⋙ rowEval w N m hm ≅
      rowEval w N n hn ⋙ kernelTransform w (K hn.le hm.le) :=
  Functor.pi'CompEval _ _ ≪≫ guardedFunctorIso hn

variable (K) in
/-- The transforms between rows keep the shift. -/
def rowTransformShiftIso :
    rowShift w N n ⋙ rowTransform w N n m K ≅ rowTransform w N n m K ⋙ rowShift w N m :=
  NatIso.pi' fun h' => guardedFunctorCommIso (S := rowShift w N n) (T := rowDotShift w N m h')
    fun h =>
      letI := wordOrder n
      Functor.isoWhiskerLeft (rowEval w N n h)
        ((fourierMukaiObjectTwistShiftIso 2 (-2) (chartDiagram h.le 2 w)
          (chartDiagram h'.down.le 2 w)).app (K h.le h'.down.le))

end Transform

variable (w N)

/-- The kernel of a layer, zero if it does not fit. -/
def layerKernel : ∀ (s : LayerStep) (n : ℕ) (hn : n ≤ N) (hm : afterLayer s n ≤ N),
    DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hm 2 w)).Modules
  | .inl (false, i), n, hn, hm => if h : i < n + 1 then capKernel w hn hm ⟨i, h⟩ else 0
  | .inl (true, i), m + 2, hn, hm => if h : i < m + 1 then cupKernel w hn hm ⟨i, h⟩ else 0
  | .inl (true, _), 0, _, _ => 0
  | .inl (true, _), 1, _, _ => 0
  | .inr ((t, e), i), m + 2, hn, _ =>
      if h : i < m + 1 then resolutionKernel w hn t e ⟨i, h⟩ else 0
  | .inr _, 0, _, _ => 0
  | .inr _, 1, _, _ => 0

/-- The functor of a layer. -/
def layerStepFunctor (s : LayerStep) (n : ℕ) :
    RowCategory w N n ⥤ RowCategory w N (afterLayer s n) :=
  rowTransform w N n (afterLayer s n) (layerKernel w N s n)

/-- The functor of a layer on rows that fit. -/
def layerStepEvalIso (s : LayerStep) {n : ℕ} (hn : n < N) (hm : afterLayer s n < N) :
    layerStepFunctor w N s n ⋙ rowEval w N (afterLayer s n) hm ≅
      rowEval w N n hn ⋙ kernelTransform w (layerKernel w N s n hn.le hm.le) :=
  rowTransformEvalIso hn hm

/-- The functors of the layers keep the shift. -/
def layerStepShiftIso (s : LayerStep) (n : ℕ) :
    rowShift w N n ⋙ layerStepFunctor w N s n ≅
      layerStepFunctor w N s n ⋙ rowShift w N (afterLayer s n) :=
  rowTransformShiftIso (layerKernel w N s n)

/-- The dot of a direction on a row. -/
def rowTheta (n : ℕ) : (ℕ → ℂ) →+ (𝟭 (RowCategory w N n) ⟶ rowShift w N n) :=
  AddMonoidHom.mk'
    (fun c =>
      { app := fun X h => (directionTheta h.down 2 w c).app (X h)
        naturality := fun _ _ f =>
          funext fun h => (directionTheta h.down 2 w c).naturality (f h) })
    fun c c' => NatTrans.ext <| funext fun X => funext fun h =>
      congrArg (fun t => t.app (X h)) (map_add (directionTheta h.down 2 w) c c')

/-- The dot at a place of a row. -/
def rowDot (n a : ℕ) : 𝟭 (RowCategory w N n) ⟶ rowShift w N n :=
  ((-1 : ℤ) ^ a) • rowTheta w N n (Pi.single a 1)

variable {N} (hN : 0 < N)

/-- The value of the empty row is the total cohomology at the point. -/
def rowValue : ∀ n, RowCategory w N n ⥤ ModuleCat.{0} ℂ
  | 0 => rowEval w N 0 hN ⋙ totalValue w N
  | _ + 1 => (Functor.const _).obj (ModuleCat.of ℂ PUnit)

/-- The value forgets the shift. -/
def rowValueShiftIso : ∀ n, rowShift w N n ⋙ rowValue w hN n ≅ rowValue w hN n
  | 0 => NatIso.ofComponents (fun X => (totalShiftIso w (-2) 2).app (X ⟨hN⟩))
      fun f => (totalShiftIso w (-2) 2).hom.naturality (f ⟨hN⟩)
  | _ + 1 => NatIso.ofComponents (fun _ => Iso.refl _)

/-- **The functors and dots of the layers.** -/
def layerFunctors : LayerFunctors ℂ (RowCategory w N) where
  step := layerStepFunctor w N
  shift := rowShift w N
  stepShift := layerStepShiftIso w N
  dot := rowDot w N
  value := rowValue w hN
  valueShift := rowValueShiftIso w hN

/-- The base models: the shifts and twists of the point. -/
def pointBase (X : RowCategory w N 0) : Prop :=
  ∃ s t : ℤ, Nonempty (X ⟨hN⟩ ≅ (GradedRingDiagram.shiftTwist _ s t).obj (pointUnit w N))

/-- **The dots commute and keep the shift.** -/
theorem layerFunctors_isCompatible : (layerFunctors w hN).IsCompatible where
  dot_comm {n} a b X := by
    show (rowDot w N n a).app X ≫ (rowShift w N n).map ((rowDot w N n b).app X) =
      (rowDot w N n b).app X ≫ (rowShift w N n).map ((rowDot w N n a).app X)
    rw [rowDot, rowDot, ← map_zsmul, ← map_zsmul]
    exact funext fun h => deformedTheta_comm h.down _ _ 2 w (X h)
  dot_shift {n} a X := by
    show (rowDot w N n a).app ((rowShift w N n).obj X) =
      (rowShift w N n).map ((rowDot w N n a).app X)
    rw [rowDot, ← map_zsmul]
    exact funext fun h => deformedTheta_app_shiftTwist h.down _ 2 w (X h)

end CautisKamnitzer

end
