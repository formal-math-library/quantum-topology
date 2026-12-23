import Canon.Algebra.Vertex.Orbifold.Modular
import Canon.Algebra.Vertex.Conformal.ModularFunctor
import Canon.Algebra.Vertex.FreeBoson.Potts
import Canon.AlgebraicTopology.TQFT.ModularFunctor.BasicData

noncomputable section

open Complex
open scoped Real UpperHalfPlane

namespace Orbifold

/-- The chiral sectors `[φ_i]` (`i` in the finite label set `ι`) of an RCFT with a symmetry group
`G`: a chiral state space `W = ⊕_i [φ_i]` with zero mode `L₀` and central charge `c`, each sector
`L₀`-stable and the sum of its finite-dimensional `L₀`-weight spaces, and a projective action
`act` of `G` with a cocycle `phase_i` for each sector (`act 1 = 1`,
`act (g h) v = phase_i(g, h) act g (act h v)` for `v ∈ [φ_i]`) commuting with `L₀` and mapping
`[φ_i]` onto `[φ_{perm g i}]` for a permutation action `perm` of `G` on the labels.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.5, p. 85, eq. (5.109); §6.4.2, p. 109,
eq. (6.69) (the cocycle `c_i(g, h)` of the action on `[φ_i]`).
Catalogue: qt-con-chiral-blocks-of-a-general-non-holomorphic-rcft-orbifold. -/
structure ChiralSectors (G ι W : Type*) [Group G] [Finite ι] [AddCommGroup W] [Module ℂ W] where
  /-- The chiral sector `[φ_i]`. -/
  sector : ι → Submodule ℂ W
  iSupIndep_sector : iSupIndep sector
  iSup_sector : ⨆ i, sector i = ⊤
  /-- The chiral Virasoro zero mode `L₀`. -/
  L₀ : Module.End ℂ W
  /-- The central charge `c`. -/
  c : ℂ
  le_comap_L₀ : ∀ i, sector i ≤ (sector i).comap L₀
  finiteDimensional : ∀ i μ, FiniteDimensional ℂ ↥(sector i ⊓ L₀.eigenspace μ)
  iSup_eigenspace : ∀ i, ⨆ μ, sector i ⊓ L₀.eigenspace μ = sector i
  /-- The permutation `i ↦ g i` of the labels. -/
  perm : G →* Equiv.Perm ι
  /-- The operator by which `g` acts on the chiral states. -/
  act : G → Module.End ℂ W
  /-- The phase `phase_i(g, h)` of the projective action on the sector `[φ_i]`. -/
  phase : ι → G → G → ℂˣ
  act_one : act 1 = 1
  act_mul : ∀ g h i, ∀ v ∈ sector i, act (g * h) v = (phase i g h : ℂ) • act g (act h v)
  map_sector : ∀ g i, (sector i).map (act g) = sector (perm g i)
  commute_L₀ : ∀ g, Commute (act g) L₀

namespace ChiralSectors

variable {G ι W : Type*} [Group G] [Finite ι] [AddCommGroup W] [Module ℂ W]
  (X : ChiralSectors G ι W)

/-- The action of `g` on the weight space `{v ∈ [φ_i] | L₀ v = μ v}`, for `g` fixing the label
`i`: the restriction of `act g`, which preserves `[φ_i]` (`g i = i`) and commutes with `L₀`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.5, p. 85, eq. (5.109).
Catalogue: qt-con-chiral-blocks-of-a-general-non-holomorphic-rcft-orbifold. -/
def weightAction {i : ι} {g : G} (hg : X.perm g i = i) (μ : ℂ) :
    Module.End ℂ ↥(X.sector i ⊓ X.L₀.eigenspace μ) :=
  (X.act g).restrict fun x hx => by
    obtain ⟨hs, he⟩ := Submodule.mem_inf.1 hx
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · have h := X.map_sector g i
      rw [hg] at h
      exact h ▸ Submodule.mem_map_of_mem hs
    · rw [Module.End.mem_eigenspace_iff] at he ⊢
      rw [← Module.End.mul_apply, ← (X.commute_L₀ g).eq, Module.End.mul_apply, he, map_smul]

/-- The chiral block `Tr_{[φ_i]}(g q^{L₀ - c/24})` of a general RCFT orbifold (5.109),
`q = e^{2πiτ}`, for `g` fixing the label `i`: `Σ_μ Tr(g | L₀ = μ on [φ_i]) e^{2πiτ(μ - c/24)}`
(junk `0` if the series is not summable). At `g = 1` it is the character `CFT.character` of
`[φ_i]`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.5, p. 85, eq. (5.109).
Catalogue: qt-con-chiral-blocks-of-a-general-non-holomorphic-rcft-orbifold. -/
def chiralBlock {i : ι} {g : G} (hg : X.perm g i = i) (τ : ℍ) : ℂ :=
  ∑' μ : ℂ, LinearMap.trace ℂ _ (X.weightAction hg μ) * cexp (2 * π * I * τ * (μ - X.c / 24))

end ChiralSectors

end Orbifold
