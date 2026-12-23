import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup

noncomputable section

open WithConv HopfAlgebra

namespace AlgebraicGeometry

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The affine Grassmannian `G(K_x)/G(O_x)` of `G` at a point `x`: left cosets of the image of
`G(O_x) → G(K_x)`, for `O_x` a `k`-subalgebra of `K_x` (the local ring inside the local field).
See more: beilinson-drinfeld-hitchin, §4.3.14, unnumbered.
Catalogue: rt-def-affine-grassmannian. -/
abbrev AffineGrassmannian.atPoint {K : Type*} [CommRing K] [Algebra k K] (O : Subalgebra k K) :=
  Points k H K ⧸ (pointsMap k H O.val).range

/-- The pro-unipotent radical `I₀ ⊆ G(O)` of the Iwahori: the preimage of the unipotent radical
`U ⊆ G(k)` of a Borel under reduction modulo `t`, i.e. Basic's `parahoricSubgroup` at `U`.
See more: bezrukavnikov-two-realizations-affine-hecke, §1.2.1, unnumbered.
Catalogue: rt-def-extended-affine-flag-variety. -/
def ArcGroup.proUnipotentIwahori (U : Subgroup (Points k H k)) : Subgroup (ArcGroup k H k) :=
  parahoricSubgroup k H U

/-- The extended affine flag variety `F̃ℓ = G(F)/I₀` (points over `k`), `F = k((t))`, for `U` the
unipotent radical of a Borel of `G(k)`: Basic's `PartialAffineFlag` at `U`.
See more: bezrukavnikov-two-realizations-affine-hecke, §1.2.1, unnumbered.
Catalogue: rt-def-extended-affine-flag-variety. -/
abbrev ExtendedAffineFlag (U : Subgroup (Points k H k)) :=
  PartialAffineFlag k H U

end AlgebraicGeometry

namespace Matrix.specialOrthogonalGroup

variable {n : ℕ}

/-- The polynomial based loop group `ΩK` of `K ⊆ SO(n, ℝ)`: loops `γ : S¹ → K` with `γ(1) = 1`
whose matrix entries are Laurent polynomials in `z = e^{iφ}`, under pointwise multiplication.
Warning: once the matrix topology is imported, `ΩK` infers the subspace topology of the ambient
Pi (pointwise-convergence) topology on `S¹ → SO(n)`. That is not the source's topology:
statements must name the direct limit over the degree filtration
(`TopologicalSpace.directLimit`) explicitly.
See more: zhu-intro-affine-grassmannians, §1.6, unnumbered.
See more: ginzburg-perverse-loop-group, §1.2, unnumbered (p.8).
Catalogue: rt-con-based-loop-group. -/
def basedPolynomialLoopGroup (K : Subgroup (specialOrthogonalGroup (Fin n) ℝ)) :
    Subgroup (Circle → specialOrthogonalGroup (Fin n) ℝ) where
  carrier := {γ | γ 1 = 1 ∧ (∀ z, γ z ∈ K) ∧ ∀ i j, ∃ p : LaurentPolynomial ℂ, ∀ z,
    (((γ z : Matrix (Fin n) (Fin n) ℝ) i j : ℝ) : ℂ) =
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits z) p}
  mul_mem' := by
    rintro γ δ ⟨hγ1, hγK, hγ⟩ ⟨hδ1, hδK, hδ⟩
    refine ⟨by simp only [Pi.mul_apply, hγ1, hδ1, mul_one], fun z => K.mul_mem (hγK z) (hδK z),
      fun i j => ?_⟩
    choose p hp using hγ
    choose q hq using hδ
    refine ⟨∑ l, p i l * q l j, fun z => ?_⟩
    simp only [Pi.mul_apply, Submonoid.coe_mul, Matrix.mul_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, hp, hq, map_sum, map_mul]
  one_mem' := ⟨rfl, fun _ => K.one_mem, fun i j =>
    ⟨LaurentPolynomial.C ((1 : Matrix (Fin n) (Fin n) ℝ) i j : ℂ), fun z => by
      rw [LaurentPolynomial.eval₂_C]; rfl⟩⟩
  inv_mem' := by
    rintro γ ⟨hγ1, hγK, hγ⟩
    refine ⟨by simp only [Pi.inv_apply, hγ1, inv_one], fun z => K.inv_mem (hγK z), fun i j => ?_⟩
    obtain ⟨p, hp⟩ := hγ j i
    exact ⟨p, fun z => by rw [← hp z]; rfl⟩

end Matrix.specialOrthogonalGroup

/-- The direct-limit topology of an exhaustion `X₁ ⊆ X₂ ⊆ ⋯` of `α` by topological spaces: the
finest topology making every inclusion `X_i → α` continuous (`U` open iff every `U ∩ X_i` is).
See more: ginzburg-perverse-loop-group, §1.2, unnumbered (p.8).
Catalogue: rt-con-topology-gr-multiplication-map-m. -/
@[instance_reducible]
def TopologicalSpace.directLimit {α : Type*} (X : ℕ → Set α) (τ : ∀ i, TopologicalSpace (X i)) :
    TopologicalSpace α :=
  ⨆ i, TopologicalSpace.coinduced (Subtype.val : X i → α) (τ i)

/-- The multiplication `m : Gr × Gr → Gr`, `m(x, y) = e⁻¹(e(x) e(y))`, transported from the based
loop group `ΩK` along an identification `e : Gr ≃ ΩK` (`Gr = G(ℂ((z)))/G(ℂ[[z]])`): Mathlib's
transported multiplication `Equiv.mul e`.
See more: ginzburg-perverse-loop-group, §1.2, unnumbered (p.8).
Catalogue: rt-con-topology-gr-multiplication-map-m. -/
def AlgebraicGeometry.AffineGrassmannian.loopMul (H : Type*) [CommRing H] [HopfAlgebra ℂ H]
    {n : ℕ} (K : Subgroup (Matrix.specialOrthogonalGroup (Fin n) ℝ))
    (e : AffineGrassmannian ℂ H ℂ ≃ Matrix.specialOrthogonalGroup.basedPolynomialLoopGroup K)
    (x y : AffineGrassmannian ℂ H ℂ) : AffineGrassmannian ℂ H ℂ :=
  letI := e.mul
  x * y

namespace MulAction

variable {L M : Type*} [Group L] [MulAction L M] (Lsub : ℕ → Subgroup L)

/-- The map `M → ∏_μ L_μ\M`, `x ↦ (L_μ x)_μ`, whose image lies in `M̂`.
See more: ginzburg-perverse-loop-group, §6.2, unnumbered.
Catalogue: rt-con-m-dense-imbedding-m-m-l-space. -/
def toOrbitTower (x : M) : ∀ μ, orbitRel.Quotient (Lsub μ) M :=
  fun _ => Quotient.mk _ x

/-- The projection `p_{ν,μ} : L_ν\M → L_μ\M` for `μ ≤ ν` (so `L_ν ⊆ L_μ`).
See more: ginzburg-perverse-loop-group, §6.2, unnumbered.
Catalogue: rt-con-m-dense-imbedding-m-m-l-space. -/
def orbitTransition (hL : Antitone Lsub) {μ ν : ℕ} (h : μ ≤ ν) :
    orbitRel.Quotient (Lsub ν) M → orbitRel.Quotient (Lsub μ) M :=
  Quotient.map' id fun _ _ hab => by
    obtain ⟨g, hg⟩ := hab
    exact ⟨⟨g, hL h g.2⟩, hg⟩

/-- The stage `M̂_λ = lim_μ L_μ\M_λ`: compatible families `(x_μ)` with every `x_μ ∈ L_μ\M_λ`.
See more: ginzburg-perverse-loop-group, §6.2, unnumbered.
Catalogue: rt-con-m-dense-imbedding-m-m-l-space. -/
def completionStage (hL : Antitone Lsub) (Mex : ℕ → Set M) (lam : ℕ) :
    Set (∀ μ, orbitRel.Quotient (Lsub μ) M) :=
  {x | (∀ μ ν (h : μ ≤ ν), orbitTransition Lsub hL h (x ν) = x μ) ∧
    ∀ μ, x μ ∈ Quotient.mk _ '' Mex lam}

/-- The completion `M̂ = ⋃_λ M̂_λ` of an `L`-space with exhaustion `M_λ` and chain `L_μ`.
See more: ginzburg-perverse-loop-group, §6.2, unnumbered.
Catalogue: rt-con-m-dense-imbedding-m-m-l-space. -/
def completion (hL : Antitone Lsub) (Mex : ℕ → Set M) : Set (∀ μ, orbitRel.Quotient (Lsub μ) M) :=
  ⋃ lam, completionStage Lsub hL Mex lam

/-- The topology of `M̂`: each `M̂_λ` carries the inverse-limit (product) topology of the given
topologies on the `L_μ\M`, and `M̂` the direct limit of these.
See more: ginzburg-perverse-loop-group, §6.2, unnumbered.
Catalogue: rt-con-m-dense-imbedding-m-m-l-space. -/
@[instance_reducible]
def completionTopology (hL : Antitone Lsub) (Mex : ℕ → Set M)
    (τ : ∀ μ, TopologicalSpace (orbitRel.Quotient (Lsub μ) M)) :
    TopologicalSpace (∀ μ, orbitRel.Quotient (Lsub μ) M) :=
  TopologicalSpace.directLimit (completionStage Lsub hL Mex) fun _ =>
    @instTopologicalSpaceSubtype _ _ (@Pi.topologicalSpace ℕ _ τ)

/-- The topology on `M` induced from that of `M̂` through `M → M̂`.
See more: ginzburg-perverse-loop-group, p.70, unnumbered (end of §6.3).
Catalogue: rt-con-topology-m-via-n-6-1-construction. -/
@[instance_reducible]
def inducedTopology (hL : Antitone Lsub) (Mex : ℕ → Set M)
    (τ : ∀ μ, TopologicalSpace (orbitRel.Quotient (Lsub μ) M)) : TopologicalSpace M :=
  (completionTopology Lsub hL Mex τ).induced (toOrbitTower Lsub)

end MulAction
