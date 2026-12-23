import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Topology.OpenPartialHomeomorph.Defs

open scoped ContDiff

namespace CoordinateSpace

def SmoothOn {A E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → A → ℝ) (U : Set E) : Prop :=
  ∀ a : A, ContDiffOn ℝ ∞ (fun u => f u a) U

noncomputable def partialDeriv {A : Type*} {n : ℕ} (f : (Fin n → ℝ) → A → ℝ) (i : Fin n)
    (u : Fin n → ℝ) : A → ℝ :=
  fun a => fderiv ℝ (fun w => f w a) u (Pi.single i 1)

structure LocalParametrization {A : Type*} (M : Set (A → ℝ)) (n : ℕ) extends
    OpenPartialHomeomorph (Fin n → ℝ) M where
  smoothOn : SmoothOn (fun u => ((toFun u : M) : A → ℝ)) source
  linearIndependent : ∀ u ∈ source,
    LinearIndependent ℝ (fun i : Fin n => partialDeriv (fun w => ((toFun w : M) : A → ℝ)) i u)

namespace LocalParametrization

variable {A : Type*} {M : Set (A → ℝ)} {n : ℕ}

def toAmbient (φ : LocalParametrization M n) : (Fin n → ℝ) → A → ℝ :=
  fun u => ((φ.toOpenPartialHomeomorph u : M) : A → ℝ)

def coordNeighborhood (φ : LocalParametrization M n) : Set (A → ℝ) :=
  Subtype.val '' φ.target

def chart (φ : LocalParametrization M n) : OpenPartialHomeomorph M (Fin n → ℝ) :=
  φ.toOpenPartialHomeomorph.symm

end LocalParametrization

def IsSmoothManifold {A : Type*} (M : Set (A → ℝ)) (n : ℕ) : Prop :=
  ∀ x (hx : x ∈ M), ∃ φ : LocalParametrization M n, (⟨x, hx⟩ : M) ∈ φ.target

structure SmoothPath {A : Type*} (M : Set (A → ℝ)) (x : A → ℝ) where
  ε : ℝ
  ε_pos : 0 < ε
  toFun : ℝ → A → ℝ
  smoothOn : SmoothOn toFun (Set.Ioo (-ε) ε)
  mapsTo : Set.MapsTo toFun (Set.Ioo (-ε) ε) M
  map_zero : toFun 0 = x

noncomputable def SmoothPath.velocity {A : Type*} {M : Set (A → ℝ)} {x : A → ℝ}
    (p : SmoothPath M x) : A → ℝ :=
  fun a => deriv (fun t => p.toFun t a) 0

def tangentSpace {A : Type*} (M : Set (A → ℝ)) (x : A → ℝ) : Set (A → ℝ) :=
  Set.range (SmoothPath.velocity (M := M) (x := x))

end CoordinateSpace
