import Canon.Algebra.Vertex.Orbifold.Modular
import Canon.RepresentationTheory.FiniteGroup.Character
import Canon.GroupTheory.SpecificGroups.BinaryPolyhedral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section

open Complex Metric Quaternion
open scoped Real

namespace ComplementaryLemmas

/-- The level `∑ (k + 1) n k` of a state with `n k` oscillators `a_{-(k+1)}` of a free boson. -/
def oscillatorLevel (n : ℕ →₀ ℕ) : ℕ := n.sum fun k j => (k + 1) * j

/-- The trace of `h ∈ SU(2)` on the states of conformal weight `μ` of the level-one space `[1] ⊕ [φ]`.
By bosonization this space has a basis of states with a charge `J³ = m/2`, `m ∈ ℤ`, and oscillators,
of weight `(J³)²` plus their level, and the rotation by `θ` in the maximal torus acts on them by
`e^{imθ}`; every `h` is conjugate to the rotation with `cos θ = Re h`. -/
def suTwoLevelOneTrace (h : sphere (0 : ℍ[ℝ]) 1) (μ : ℂ) : ℂ :=
  ∑ᶠ i : ℤ × (ℕ →₀ ℕ), if ((i.1 : ℂ) / 2) ^ 2 + oscillatorLevel i.2 = μ then
    cexp (I * i.1 * (Real.arccos (h : ℍ[ℝ]).re : ℂ)) else 0

end ComplementaryLemmas

namespace Orbifold

/-- The twined block `χ_s(h, τ) = Tr_{[s]} h q^{L₀ - 1/24}` of the `SU(2)` level-1 model, bosonized:
`η(τ)⁻¹ Σ_{m ∈ ℤ} q^{(m + s/2)²} e^{i(2m + s)θ}` with `cos θ = Re h`; `s = 0` is `[1]`, `s = 1`
is `[φ]`. The centre `z = -1` acts by `(-1)^s`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.4.2, eqs. (6.71)-(6.73).
Catalogue: qt-def-characters-of-untwisted-su-2-g-orbifold-operators. -/
def suTwoTwinedBlock (s : Fin 2) (h : sphere (0 : ℍ[ℝ]) 1) (τ : UpperHalfPlane) : ℂ :=
  (ModularForm.eta τ)⁻¹ * ∑' m : ℤ, cexp ((π : ℂ) * I * τ * (2 * m + (s : ℕ)) ^ 2 / 2) *
    cexp (I * (2 * m + (s : ℕ)) * (Real.arccos (h : ℍ[ℝ]).re : ℂ))

/-- The characters of the untwisted operators of `SU(2)/G`: `χ^±_ρ = (1/|G̃|) Σ_{h ∈ G̃} χ_ρ(h⁻¹)
χ_s(h, τ)` with `s = 0` (`χ^+`, from `[1]`) or `s = 1` (`χ^-`, from `[φ]`). Labels `ρ` with
`ρ(z) = ∓1` give `0`: `[1]` carries the linear, `[φ]` the projective representations.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.4.2, eqs. (6.71)-(6.73).
Catalogue: qt-def-characters-of-untwisted-su-2-g-orbifold-operators. -/
def suTwoUntwistedCharacter (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Fintype G] (s : Fin 2)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (τ : UpperHalfPlane) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ h : G, ρ.character h⁻¹ * suTwoTwinedBlock s h τ

/-- Fusion-compatible cocycles of a chiral action: each `c_i` is a 2-cocycle for the trivial action,
`c_i(gh, l) c_i(g, h) = c_i(h, l) c_i(g, hl)`; the vacuum label carries a true action, `c_0 = 1`;
and `c_i(g, h) c_j(g, h) = c_l(g, h)` whenever `N_{ijl} ≠ 0` (`[φ_l]` occurs in `[φ_i] × [φ_j]`),
the reading of the garbled (6.69). For `φ × φ = 1` it forces `c_φ = ±1`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.4.2, eq. (6.69).
Catalogue: qt-def-fusion-compatible-cocycle-condition-for-projective-orbifold. -/
def IsFusionCompatibleCocycle {ι G M : Type*} [Mul G] [CommGroup M] (N : ι → ι → ι → ℕ)
    (vacuum : ι) (c : ι → G → G → M) : Prop :=
  (∀ i g h l, c i (g * h) l * c i g h = c i h l * c i g (h * l)) ∧ (∀ g h, c vacuum g h = 1) ∧
    ∀ i j l, N i j l ≠ 0 → ∀ g h, c i g h * c j g h = c l g h

/-- The `G̃`-orbifold of the single-block non-local model `[1] ⊕ [φ]` (`φ` adjoined to the chiral
algebra) with the residual `ℤ₂` grading: graded twisted sectors `H_g`, `g ∈ G̃ ∋ z = -1`, and the
sign `ζ_g = ±1` by which `z` acts on the states of `H_g` kept by the projection; `ζ_1 = 1` (the
untwisted projection keeps `[1]`) and `ζ` is a class function, so sectors stay labelled by classes.
The central charge is `1`. The untwisted sector is `[1] ⊕ [φ]`: every `h ∈ G̃` has on its states of
weight `μ` the trace that it has in the level-one model of `SU(2)`. The states of `H_g` that are kept
are as many as those of `[1]` with the charges `J³` moved from `ℤ` to `θ/2π + ℤ`, `cos θ = Re g`, by
the twist: for `g = z` as many as those of `[φ]`. The action of the fields of the chiral algebra on
the sectors is not part of the structure.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.4.2, p.110, prose.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
structure SUTwoDoubledModel (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [DecidableEq G] (W : Type*)
    [AddCommGroup W] [Module ℂ W] extends GradedTwistedSectors ℂ G W where
  neg_one_mem : (-1 : sphere (0 : ℍ[ℝ]) 1) ∈ G
  c_eq_one : c = 1
  trace_weightRep_one : ∀ (h : Subgroup.centralizer ({1} : Set G)) (μ : ℂ),
    LinearMap.trace ℂ _ (toGradedTwistedSectors.weightRep 1 μ h) =
      ComplementaryLemmas.suTwoLevelOneTrace (h : G) μ
  /-- The sign `ζ_g` of `z` on the surviving states of `H_g`. -/
  zSign : G → ℂ
  zSign_mul_self : ∀ g, zSign g * zSign g = 1
  zSign_one : zSign 1 = 1
  zSign_conj : ∀ g h, zSign (h * g * h⁻¹) = zSign g
  finrank_surviving : ∀ (g : G) (μ : ℂ),
    Module.finrank ℂ ↥(sector g ⊓ Module.End.eigenspace (ρ ⟨-1, neg_one_mem⟩) (zSign g) ⊓
      L₀.eigenspace μ) = Nat.card {i : ℤ × (ℕ →₀ ℕ) // ((i.1 : ℂ) +
        Real.arccos ((g : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]).re / (2 * π)) ^ 2 +
          ComplementaryLemmas.oscillatorLevel i.2 = μ}

namespace SUTwoDoubledModel

variable {G : Subgroup (sphere (0 : ℍ[ℝ]) 1)} [DecidableEq G] {W : Type*} [AddCommGroup W]
  [Module ℂ W] (S : SUTwoDoubledModel G W)

/-- The centre `z = -1` of `SU(2)` as an element of the stabilizer `N_g ⊆ G̃` of any `g`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.4.2, p.110, prose.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def center (g : G) : Subgroup.centralizer ({g} : Set G) :=
  ⟨⟨-1, S.neg_one_mem⟩, Subgroup.mem_centralizer_singleton_iff.2 <|
    Subtype.ext <| by simp only [Subgroup.coe_mul, neg_one_mul, mul_neg_one]⟩

/-- The surviving `g`-twisted sector of `SU(2)/G`: the states of `H_g` on which `z` acts by `ζ_g`.
For `g = 1` it is the block `[1]`; the sector twisted by `z` plays the role of `[φ]`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.4.2, p.110, prose.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def survivingSector (g : G) : Submodule ℂ W :=
  S.sector g ⊓ Module.End.eigenspace (S.ρ (S.center 1 : G)) (S.zSign g)

open Classical in
/-- The character of the twisted operator `(g, ρ)` of `SU(2)/G`, as a `q`-series (coefficient of
`q^e`): `χ_g^ρ = (1/|Ñ_g|) Σ_{h ∈ Ñ_g} χ_ρ(h⁻¹) ½({}_h□_g + ζ_g {}_{hz}□_g)`, the projection
`½(1 + ζ_g z)` applied to the block `{}_h□_g = Tr_{H_g} h q^{L₀ - c/24}` of the single-block model.
Labels with `ρ(z) = -ζ_g` do not survive and get `0`.

On the page (p. 111) the box is drawn with `h` at its left and `ĝ`
below it. The printed blocks are theta series, complex functions of `τ`; the page names no
field. This declaration differs from the printed (6.76) in the readings stated in the module
header (the label is taken at `h⁻¹` where the page has `ρ(h)`; the sum runs over the stabilizer
`Ñ_g` in `G̃` with `1/|Ñ_g|` and the projection `½(1 + ζ_g z)`, where the page sums over
`N_ĝ ⊂ SO(3)`), and its block is the model's `holomorphicBlock`, a formal `q`-series: the theta
series of (6.77) is not part of this declaration.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.4.2, eqs. (6.76)-(6.77), p. 111.
Catalogue: qt-def-characters-of-twisted-su-2-g-orbifold-operators. -/
def twistedCharacter [Fintype G] (g : G) {R : Type*} [AddCommGroup R] [Module ℂ R]
    [FiniteDimensional ℂ R] (ρ : Representation ℂ (Subgroup.centralizer ({g} : Set G)) R)
    (e : ℂ) : ℂ :=
  (Fintype.card (Subgroup.centralizer ({g} : Set G)) : ℂ)⁻¹ * ∑ h, ρ.character h⁻¹ *
    ((S.holomorphicBlock g h e + S.zSign g * S.holomorphicBlock g (h * S.center g) e) / 2)

end SUTwoDoubledModel

end Orbifold
