import Canon.AlgebraicTopology.InstantonFloer.Singular.UnlinkFrobenius
import Canon.AlgebraicTopology.InstantonFloer.Cube.SpectralSequence
import Canon.AlgebraicTopology.InstantonFloer.Cobordism.BrokenMetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.UnitaryGroup


open Set DirectSum Metric

local notation "E⁴" => EuclideanSpace ℝ (Fin 4)
local notation "SU₂" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

namespace InstantonFloer

variable {M : OrientedThreeManifold} {N n : ℕ} {C : CubeOfResolutions M 1}

def cubeEdgeSign (v u : Fin N → ℤ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i => ∀ j ≤ i, v j = u j), v i

inductive PentagonCut
  | slice₂ | slice₁ | sphere₃₁ | sphere₃₀ | sphere₂₀

noncomputable def PentagonCut.Adjacent (S S' : PentagonCut) : Prop :=
  let i : PentagonCut → ZMod 5 := fun T => T.casesOn (motive := fun _ => ZMod 5) 0 1 2 3 4
  i S' - i S = 1 ∨ i S - i S' = 1

def brokenPentagon : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1 ∩ {p | -3 / 2 ≤ p.1 + p.2}

def pentagonFace : PentagonCut → Set (ℝ × ℝ)
  | .slice₂ => brokenPentagon ∩ {p | p.1 = 1}
  | .slice₁ => brokenPentagon ∩ {p | p.2 = 1}
  | .sphere₃₁ => brokenPentagon ∩ {p | p.1 = -1}
  | .sphere₂₀ => brokenPentagon ∩ {p | p.2 = -1}
  | .sphere₃₀ => brokenPentagon ∩ {p | p.1 + p.2 = -3 / 2}

def pentagonOpenFace (S : PentagonCut) : Set (ℝ × ℝ) :=
  pentagonFace S \ ⋃ (T) (_ : T ≠ S), pentagonFace T

noncomputable def pentagonChart (τ : Fin 3 → ℝ) : ℝ × ℝ :=
  ((τ 1 - τ 0 - 1) / (τ 1 - τ 0), (τ 2 - τ 1 - 1) / (τ 2 - τ 1))

def pentagonCubeParameters (w u : Fin (n + 1) → ℤ) :
    Set (CubeParameters (Fin.init w) (Fin.init u) × ℝ × ℝ) :=
  {p | w (Fin.last n) - u (Fin.last n) = 3 ∧ Fin.init u ≤ Fin.init w ∧
    Fin.init w ≤ Fin.init u + 1 ∧ p.2 ∈ interior brokenPentagon}

def PentagonBoundaryFace (w u : Fin (n + 1) → ℤ) : Type :=
  let G : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℤ) → Type := fun v u =>
    if v (Fin.last n) - u (Fin.last n) = 3 then ↥(pentagonCubeParameters v u)
    else if v (Fin.last n) - u (Fin.last n) = 2 then ↥(normalizedExtendedCubeParameters v u)
    else ↥(normalizedCubeParameters v u)
  let R : Prop := w (Fin.last n) - u (Fin.last n) = 3 ∧ Fin.init u ≤ Fin.init w ∧
    Fin.init w ≤ Fin.init u + 1
  (Σ v : {v // R ∧ u < v ∧ v < w}, G w v.1 × G v.1 u) ⊕
    {_τ : CubeParameters (Fin.init w) (Fin.init u) // R} ×
      Σ S : {S : PentagonCut // S ≠ .slice₂ ∧ S ≠ .slice₁},
        ↥(pentagonFace S.1 \ ⋃ (T) (_ : T ≠ S.1), pentagonFace T)

def doubleDiskModel : Set E⁴ :=
  {x | x 2 = 0 ∧ (x 3 = 1 / 2 ∨ x 3 = -1 / 2) ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 3 / 4}

variable {D : CubeSaddleData C}

def UnlinkCriticalPoint : Type :=
  Quot fun ρ ρ' : {ρ : FreeGroup (Fin 2) →* SU₂ // ∀ k, Matrix.trace (ρ (.of k) : M₂) = 0} =>
    ∃ g, ∀ x, ρ'.1 x = g * ρ.1 x * g⁻¹

noncomputable def UnlinkCriticalPoint.angle : UnlinkCriticalPoint → ℝ :=
  Quot.lift (fun ρ => Real.arccos (-(Matrix.trace ((ρ.1 (.of 0) * ρ.1 (.of 1) : SU₂) : M₂)).re / 2))
    fun ρ ρ' ⟨g, hg⟩ => by
      have key : ∀ X : SU₂, Matrix.trace ((g * X * g⁻¹ : SU₂) : M₂) = Matrix.trace (X : M₂) :=
        fun X => by rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_cycle,
          ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, Matrix.one_mul]
      rw [hg, hg, show g * ρ.1 (.of 0) * g⁻¹ * (g * ρ.1 (.of 1) * g⁻¹) =
        g * (ρ.1 (.of 0) * ρ.1 (.of 1)) * g⁻¹ by group, key]

variable {Cr₁ Cr₀ : Type} [DecidableEq Cr₁] [DecidableEq Cr₀] {Λ₁ : Cr₁ → Type}
  {Λ₀ : Cr₀ → Type} [∀ β, InvolutiveNeg (Λ₁ β)] [∀ α, InvolutiveNeg (Λ₀ α)]

open Classical in
noncomputable def filteredCubeMap (pts : Cr₁ → Cr₀ → Type) [Fintype (Σ β α, pts β α)]
    (Q : ∀ β α, pts β α → Prop) (e : ∀ β α, pts β α → Λ₁ β ≃ Λ₀ α)
    (he : ∀ β α p o, e β α p (-o) = -e β α p o) : FloerChainGroup Λ₁ →+ FloerChainGroup Λ₀ :=
  Cobordism.OrientedPoints.count (P := {p : Σ β α, pts β α // Q _ _ p.2.2})
    ⟨fun p => p.1.1, fun p => p.1.2.1, fun p => e _ _ p.1.2.2, fun p => he _ _ p.1.2.2⟩

def pentagonComponent (v u : Fin (n + 1) → ℤ) (pts : Cr₁ → Cr₀ → Type)
    [Fintype (Σ β α, pts β α)] (e : ∀ β α, pts β α → Λ₁ β ≃ Λ₀ α)
    (he : ∀ β α p o, e β α p (-o) = -e β α p o) : FloerChainGroup Λ₁ →+ FloerChainGroup Λ₀ :=
  if v (Fin.last n) - u (Fin.last n) = 3 ∧
      ∀ j : Fin n, u j.castSucc ≤ v j.castSucc ∧ v j.castSucc ≤ u j.castSucc + 1
  then cubeHomotopyComponent v u pts e he else 0

noncomputable def pentagonBlockMap (Cc : (Fin (n + 1) → ℤ) → Type) [∀ w, AddCommGroup (Cc w)]
    (k : ∀ v u, Cc v →+ Cc u) : CubeBlock Cc 3 →+ CubeBlock Cc 0 :=
  cubeBlockMap Cc k 3 0

noncomputable def remainderComponent (w u : Fin (n + 1) → ℤ) (ends : Cr₁ → Cr₀ → Type)
    [Fintype (Σ γ α, ends γ α)] (face : ∀ γ α, ends γ α → PentagonBoundaryFace w u)
    (e : ∀ γ α, ends γ α → Λ₁ γ ≃ Λ₀ α) (he : ∀ γ α p o, e γ α p (-o) = -e γ α p o) :
    FloerChainGroup Λ₁ →+ FloerChainGroup Λ₀ :=
  filteredCubeMap ends (fun γ α p => ∃ q, face γ α p = .inr q ∧ q.2.1.1 = .sphere₃₀) e he

noncomputable def auxiliaryComponent (pts : Cr₁ → Cr₀ → Type) [Fintype (Σ γ α, pts γ α)]
    (r : ∀ γ α, pts γ α → UnlinkCriticalPoint) (e : ∀ γ α, pts γ α → Λ₁ γ ≃ Λ₀ α)
    (he : ∀ γ α p o, e γ α p (-o) = -e γ α p o) : FloerChainGroup Λ₁ →+ FloerChainGroup Λ₀ :=
  filteredCubeMap pts (fun γ α p => (r γ α p).angle ∈ Ioo 0 Real.pi) e he

end InstantonFloer
