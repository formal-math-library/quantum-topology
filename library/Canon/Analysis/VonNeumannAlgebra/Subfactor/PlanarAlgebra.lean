import Canon.Analysis.VonNeumannAlgebra.Subfactor.CentralVector
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Connected.Clopen


open Set Filter Topology Function VonNeumannAlgebra VonNeumannAlgebra.RelTensorPow
open Complex (I)
open scoped ContDiff InnerProductSpace

noncomputable section

namespace PlanarAlgebra

structure KPicture (k : ℕ) where
  m : ℕ
  l : ℕ
  curve : Fin m ⊕ Fin l → ℝ → ℂ
  smooth : ∀ s, ContDiff ℝ ∞ (curve s)
  regular : ∀ s t, deriv (curve s) t ≠ 0
  injOn_arc : ∀ a, InjOn (curve (.inl a)) (Ico 0 1)
  periodic : ∀ c, Periodic (curve (.inr c)) 1
  injOn_loop : ∀ c, InjOn (curve (.inr c)) (Ico 0 1)
  cusps : Finset ℂ
  cusps_sub : ↑cusps ⊆ Ioo 0 1 ×ℂ Ioo 0 1
  marks : Finset ℝ
  card_marks : marks.card = 2 * k
  marks_sub : (marks : Set ℝ) ⊆ Ioo 0 1
  inner : ∀ (s : Fin m ⊕ Fin l) (t : ℝ), (t ∈ Ioo 0 1 ∨ s.isRight) →
    curve s t ∈ Ioo 0 1 ×ℂ Ioo 0 1 \ ↑cusps
  meet : Pairwise fun s s' => curve s '' Icc 0 1 ∩ curve s' '' Icc 0 1 ⊆ ↑cusps
  ends : ∀ a (b : Bool), curve (.inl a) (bif b then 1 else 0) ∈ cusps ∨ ∃ x ∈ marks,
    curve (.inl a) (bif b then 1 else 0) = x + I ∧
      (deriv (curve (.inl a)) (bif b then 1 else 0)).im ≠ 0
  ends_marks : ∀ x ∈ marks, ∃! e : Fin m × Bool, curve (.inl e.1) (bif e.2 then 1 else 0) = x + I
  valence : ∀ c ∈ cusps, ∃ n : ℕ,
    Nat.card {e : Fin m × Bool // curve (.inl e.1) (bif e.2 then 1 else 0) = c} = 2 * (n + 1)
  regions : Set ℂ
  regions_eq : regions = Ioo 0 1 ×ℂ Ioo 0 1 \ ⋃ s, curve s '' Icc 0 1
  black : Set ℂ
  black_sub : black ⊆ regions
  black_union : ∀ x ∈ black, connectedComponentIn regions x ⊆ black
  alternate : ∀ x ∈ regions, ∀ y ∈ regions, connectedComponentIn regions x ≠
    connectedComponentIn regions y → ((closure (connectedComponentIn regions x) ∩
      closure (connectedComponentIn regions y)) \ ↑cusps).Nonempty → (x ∈ black ↔ y ∉ black)
  left_white : ∃ ε > 0, ∀ z ∈ black, ε ≤ z.re

namespace KPicture

variable {k : ℕ} (P : KPicture k)

def support : Set ℂ := ⋃ s, P.curve s '' Icc 0 1

def valenceAt (c : ℂ) : ℕ :=
  Nat.card {e : Fin P.m × Bool // P.curve (.inl e.1) (bif e.2 then 1 else 0) = c}

def blackCount (y x : ℝ) : ℕ :=
  Nat.card (ConnectedComponents {t : ℝ // t < x ∧ (t : ℂ) + y * I ∈ P.black})

def OpensUpward (S : Set ℂ) (z : ℂ) : Prop := ∀ᶠ w in 𝓝[≠] z, w ∈ S → z.im < w.im

def IsStandardCusp (c : ℂ) : Prop := c ∈ P.cusps ∧ OpensUpward P.support c

def criticalPoints : Set ℂ := {z | ∃ (s : Fin P.m ⊕ Fin P.l) (t : ℝ), (t ∈ Ioo 0 1 ∨ s.isRight) ∧
  deriv (fun u => (P.curve s u).im) t = 0 ∧ P.curve s t = z}

def criticalSet : Set ℝ := Complex.im '' (↑P.cusps ∪ P.criticalPoints)

def IsStandard : Prop :=
  (∀ c ∈ P.cusps, P.IsStandardCusp c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), c - (ε : ℝ) * I ∉ P.black) ∧
  (∀ (s : Fin P.m ⊕ Fin P.l) (t : ℝ), (t ∈ Ioo 0 1 ∨ s.isRight) →
    deriv (fun u => (P.curve s u).im) t = 0 →
    deriv (deriv fun u => (P.curve s u).im) t ≠ 0) ∧
  P.criticalPoints.Finite ∧ InjOn Complex.im (↑P.cusps ∪ P.criticalPoints)

end KPicture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

structure LabelledPicture (h : N ≤ M) (k : ℕ) extends KPicture k where
  isStandard : toKPicture.IsStandard
  label : {c // c ∈ cusps} → Σ n : ℕ, centralVectorSpace h (n + 1)
  valenceAt_label : ∀ c, toKPicture.valenceAt c.1 = 2 * ((label c).1 + 1)

end PlanarAlgebra
