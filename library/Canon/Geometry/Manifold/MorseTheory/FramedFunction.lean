import Canon.Geometry.Manifold.Jet.Transversality
import Canon.Geometry.Manifold.MorseTheory.Fiberwise
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary


open Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Manifold

def morseNormalForm (n m : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, if (i : ℕ) < m then -x i ^ 2 else x i ^ 2

def birthDeathNormalForm (n m : ℕ) (x : Fin (n + 1) → ℝ) : ℝ :=
  morseNormalForm n m (fun i => x i.castSucc) + x (Fin.last n) ^ 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def IsBirthDeathPoint (f : M → ℝ) (b : M) (m : ℕ) : Prop :=
  ∃ (n : ℕ) (e : Module.Basis (Fin (n + 1)) ℝ E) (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞),
    b ∈ φ.source ∧ φ b = 0 ∧ m ≤ n ∧
      ∀ y ∈ φ.source, f y = f b + birthDeathNormalForm n m (e.repr (φ y))

variable [FiniteDimensional ℝ E]

def IsGeneralizedMorseFunction (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) : Prop :=
  ∀ b, IsRegularPoint I 𝓘(ℝ) f b ∨ (I.IsInteriorPoint b ∧
    (IsNondegenerateCriticalPoint I f b ∨ ∃ m, IsBirthDeathPoint I f b m))

variable (M) in
structure FramedFunction where
  toFun : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯
  isGeneralizedMorse : IsGeneralizedMorseFunction I toFun
  frame : ∀ b, ¬ IsRegularPoint I 𝓘(ℝ) toFun b → Fin (morseIndex I toFun b) → E
  hessian_frame : ∀ b hb i j,
    hessian I toFun b (frame b hb i) (frame b hb j) = if i = j then -2 else 0

variable {I} in
def FramedFunction.IsKTypical (F : FramedFunction I M) (k : ℤ) : Prop :=
  ∀ b, ¬ IsRegularPoint I 𝓘(ℝ) F.toFun b →
    (IsNondegenerateCriticalPoint I F.toFun b ∧ (morseIndex I F.toFun b : ℤ) ≤ k) ∨
      ∃ m : ℕ, (m : ℤ) < k ∧ IsBirthDeathPoint I F.toFun b m

structure HandleBordism (n : ℕ) where
  region : Set (Fin n → ℝ)
  height : (Fin n → ℝ) → ℝ
  lower : ℝ
  upper : ℝ

def HandleBordism.incoming {n : ℕ} (W : HandleBordism n) : Set (Fin n → ℝ) :=
  W.region ∩ W.height ⁻¹' {W.lower}

def HandleBordism.outgoing {n : ℕ} (W : HandleBordism n) : Set (Fin n → ℝ) :=
  W.region ∩ W.height ⁻¹' {W.upper}

def gammaHandle (n m : ℕ) (_hm : m ≤ n) (ε : ℝ) (_hε : 0 < ε) : HandleBordism n where
  region := {x | ∑ i, x i ^ 2 ≤ 2 * ε ∧ -ε ≤ morseNormalForm n m x ∧ morseNormalForm n m x ≤ ε}
  height := morseNormalForm n m
  lower := -ε
  upper := ε

structure FramedHandleBordism (n k : ℕ) extends HandleBordism n where
  frame : Fin k → Fin n → ℝ

def alphaHandle (n k : ℕ) (hk : k ≤ n) : FramedHandleBordism n k where
  region :=
    {x | ∑ i, x i ^ 2 ≤ 1 ∧ -(1 / 2) ≤ morseNormalForm n k x ∧ morseNormalForm n k x ≤ 1 / 2}
  height x := 1 / 2 + morseNormalForm n k x
  lower := 0
  upper := 1
  frame i := Pi.single (Fin.castLE hk i) 1

structure ModelManifold where
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier] [chartedSpace : ChartedSpace H carrier]
  [isManifold : IsManifold I ∞ carrier]

attribute [instance] ModelManifold.topologicalSpace ModelManifold.chartedSpace
  ModelManifold.isManifold

structure FramedModelManifold where
  manifold : ModelManifold.{u} I
  framedFunction : FramedFunction I manifold.carrier

variable {I} in
def FramedModelManifold.forget (X : FramedModelManifold.{u} I) : ModelManifold.{u} I :=
  X.manifold

end Manifold
