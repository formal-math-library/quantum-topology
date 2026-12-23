import Canon.Geometry.Manifold.Bordism.Corners.Duality

open Set Function Manifold Bundle Matrix Real Module
open scoped ContDiff

noncomputable section

universe u

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m
local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

namespace Bordism

open XStructure

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {ζ : Y → Type*} [∀ y, AddCommGroup (ζ y)]
  [∀ y, Module ℝ (ζ y)] [TopologicalSpace (TotalSpace (𝔼 n) ζ)] [Bundle.IsRankVectorBundle n ζ]

namespace DepthMorphism

variable {k d : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant k) X]
  [IsManifold (𝓠 k) ∞ X] [CompactSpace X] [T2Space X]

local notation "ℝᵏ" => 𝔼 (n - finrank ℝ (𝔼 k))
local notation "T̃X" => TotalSpace (𝔼 k × ℝᵏ) ((TangentSpace (𝓠 k) : X → Type _) ×ᵇ Trivial X ℝᵏ)

/-- The data of `X^R` (`right`) or `X^L` of a depth-1 `k`-morphism, `k < n`: half-open collars
`c_δ : [0,1) × X^δ_{-1} → X` as in (A.16) (the map `collar δ` is given on `[0,1] × X^δ_{-1}`, a
smooth embedding on `[0,1) × X^δ_{-1}`; no embedding or continuity is asked at `s = 1`;
`transport_collar` still binds at `collar δ (1, z)`, asking there the same reflection as for
`s ≥ 1/2`; that the image is open is not a field), an angle `θ` from `0` to
`∓π` at `s = 1/2`, and the transport `g` of `T̃X`: `ρ_{-(n-k)}` off the half-collars; at
`c_δ(s,z)`, `rot(θ s) ∘ ρ_f` on `V = ⟨e, f⟩` (`e` spans `R_{-(n-k)}`, `f = ∓∂ₛ` the arrow of time
of `X^A`), the identity on a complement. Here `δ = false, true` stand for `δ = 0, 1`.
Composition order: the reflection `ρ_f` (flipping `f`) first, then the rotation by `θ s`, which
turns `e` towards `f` for `θ s > 0`; footnote 19's counterclockwise sense. `X^A` carries the
pull-back of `S` along `g` (`AdjointData.adjoint`). The tangential structures of the strata
`X^δ_{-1}` are not carried. Not claimed: that this order (rather than `ρ_f ∘ rot(θ s)`, which is
`rot(-θ s) ∘ ρ_f`) gives `X ⊣ X^R` on Figure 30; the print does not fix it.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered, eqs.
(A.16)-(A.19), pdf pp. 34-35.
Catalogue: qt-con-right-and-left-adjoints-x-r-x-l-of-a-depth-1-k-morphism. -/
structure AdjointData (B : DepthMorphism n k 1 X) (S : XStructure n ζ (𝓠 k) X) (right : Bool) where
  hk : finrank ℝ (𝔼 k) < n
  /-- The collar `c_δ`. -/
  collar : ∀ δ, unitInterval × B.piece δ 0 → X
  isSmoothEmbedding_collar : ∀ δ, IsSmoothEmbedding ((𝓡∂ 1).prod (𝓠 (k - (0 + 1)))) (𝓠 k) ∞
    fun q : (⟨{q : unitInterval × B.piece δ 0 | (q.1 : ℝ) < 1},
      isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const⟩ :
        TopologicalSpace.Opens (unitInterval × B.piece δ 0)) => collar δ q
  collar_zero : ∀ δ z, collar δ (0, z) = B.ψ δ 0 (Fin.elim0, z)
  /-- The rotation angle `θ(s)`. -/
  angle : C(unitInterval, ℝ)
  angle_zero : angle 0 = 0
  angle_half : ∀ s : unitInterval, 1 / 2 ≤ (s : ℝ) → angle s = bif right then -π else π
  /-- The transport `g`. -/
  transport : ∀ x : X, (TangentSpace (𝓠 k) x × ℝᵏ) ≃ₗ[ℝ] (TangentSpace (𝓠 k) x × ℝᵏ)
  continuous_transport : Continuous fun p : T̃X => (⟨p.proj, transport p.proj p.2⟩ : T̃X)
  continuous_transport_symm :
    Continuous fun p : T̃X => (⟨p.proj, (transport p.proj).symm p.2⟩ : T̃X)
  transport_outside : ∀ x, (∀ δ (s : unitInterval) z, (s : ℝ) < 1 / 2 → collar δ (s, z) ≠ x) →
    ∀ v, transport x v = (v.1, trivialReflection hk v.2)
  transport_collar : ∀ δ (s : unitInterval) z,
    let dc := mfderiv ((𝓡∂ 1).prod (𝓠 (k - (0 + 1)))) (𝓠 k) (collar δ) (s, z)
    let f := (bif δ then 1 else -1 : ℝ) • dc (EuclideanSpace.single 0 1, 0)
    let e : ℝᵏ := EuclideanSpace.single (lastTrivial hk) 1
    transport (collar δ (s, z)) (0, e) = (sin (angle s) • f, cos (angle s) • e) ∧
    transport (collar δ (s, z)) (f, 0) = (-cos (angle s) • f, sin (angle s) • e) ∧
    (∀ w, transport (collar δ (s, z)) (dc (0, w), 0) = (dc (0, w), 0)) ∧
    ∀ i ≠ lastTrivial hk, transport (collar δ (s, z)) (0, EuclideanSpace.single i 1) =
      (0, EuclideanSpace.single i 1)

/-- The adjoint `X^A`: `X` with `X^δ_{-1} ↔ X^{1-δ}_{-1}` and tangential structure `S ∘ g`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered, eqs.
(A.16)-(A.19).
Catalogue: qt-con-right-and-left-adjoints-x-r-x-l-of-a-depth-1-k-morphism. -/
def AdjointData.adjoint {B : DepthMorphism n k 1 X} {S : XStructure n ζ (𝓠 k) X} {right : Bool}
    (A : AdjointData B S right) : DepthMorphism n k 1 X × XStructure n ζ (𝓠 k) X :=
  (B.swapLevel 0 le_rfl, S.precomp A.transport A.continuous_transport A.continuous_transport_symm)

/-- The choices of the second stage of the counit `X ∘ X^R ⇒ id`: the data of a cobordism Morse
function on `X`. Here
`f : X → ℝ` is smooth; off the half-open collar `c` of `(X^R)^1_{-1} = X^0_{-1}` (the image of
`[0,1) × X^0_{-1}` under `A.collar false`; `δ = false, true` stand for `δ = 0, 1`) it is valued in
`[0,1)`, vanishes exactly on `(X^R)^0_{-1} = X^1_{-1}`, has nonzero differential there (`0` is a
regular level), and its critical points off that face are non-degenerate.
Not claimed: the first stage (Figure 31), the surgeries, the output bordism to the cylinder.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered, the
second stage of the counit, p. 36 (Figure 31 shows the first stage).
Catalogue: qt-con-two-stage-construction-of-the-unit-and-counit-of-x-x-r. -/
structure CounitMorseData {B : DepthMorphism n k 1 X} {S : XStructure n ζ (𝓠 k) X}
    (A : AdjointData B S true) where
  /-- The Morse function `f`. -/
  morse : X → ℝ
  contMDiff : ContMDiff (𝓠 k) 𝓘(ℝ, ℝ) ∞ morse
  nondegenerate : ∀ p ∉ A.collar false '' {q | (q.1 : ℝ) < 1}, p ∉ range (B.ψ true 0) →
    IsConeCriticalPoint (𝓠 k) morse p → HasNondegenerateKernelHessianAt (𝓠 k) morse p
  mem_Ico : ∀ p ∉ A.collar false '' {q | (q.1 : ℝ) < 1}, morse p ∈ Ico 0 1
  eq_zero_iff : ∀ p ∉ A.collar false '' {q | (q.1 : ℝ) < 1},
    morse p = 0 ↔ p ∈ range (B.ψ true 0)
  mfderiv_ne_zero : ∀ p ∉ A.collar false '' {q | (q.1 : ℝ) < 1}, p ∈ range (B.ψ true 0) →
    mfderiv (𝓠 k) 𝓘(ℝ, ℝ) morse p ≠ 0

end DepthMorphism

end Bordism
