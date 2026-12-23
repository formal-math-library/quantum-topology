import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Canon.AlgebraicTopology.SingularHomology.GromovNorm

open CategoryTheory Simplicial Opposite MeasureTheory
open scoped ContDiff

universe u

noncomputable section

namespace TopCat

variable (X : TopCat.{u})

/-- The space `C(Δᵏ, X)` of singular `k`-simplices of `X`, with the compact-open topology.
See more: thurston-gt3m-notes, §6.1, prose definition (preceding Definition 6.1.8).
Catalogue: qt-def-measure-chain-gromov-measure-homology-chain. -/
def SimplexSpace (k : ℕ) : Type u := C(stdSimplex ℝ (Fin (k + 1)), X)

/-- The compact-open topology on `C(Δᵏ, X)`.
See more: thurston-gt3m-notes, §6.1, prose definition (preceding Definition 6.1.8).
Catalogue: qt-def-measure-chain-gromov-measure-homology-chain. -/
instance (k : ℕ) : TopologicalSpace (X.SimplexSpace k) := ContinuousMap.compactOpen

/-- The Borel σ-algebra of `C(Δᵏ, X)`.
See more: thurston-gt3m-notes, §6.1, prose definition (preceding Definition 6.1.8).
Catalogue: qt-def-measure-chain-gromov-measure-homology-chain. -/
instance (k : ℕ) : MeasurableSpace (X.SimplexSpace k) := borel _

/-- The σ-algebra of `C(Δᵏ, X)` is the Borel one.
See more: thurston-gt3m-notes, §6.1, prose definition (preceding Definition 6.1.8).
Catalogue: qt-def-measure-chain-gromov-measure-homology-chain. -/
instance (k : ℕ) : BorelSpace (X.SimplexSpace k) := ⟨rfl⟩

/-- The measure chains `C_k(X)`: signed Borel measures on `C(Δᵏ, X)` vanishing off a compact set.
See more: thurston-gt3m-notes, §6.1, prose definition (preceding Definition 6.1.8).
Catalogue: qt-def-measure-chain-gromov-measure-homology-chain. -/
def measureChains (k : ℕ) : Submodule ℝ (SignedMeasure (X.SimplexSpace k)) where
  carrier := {μ | ∃ K, IsCompact K ∧ ∀ s, MeasurableSet s → Disjoint s K → μ s = 0}
  add_mem' := by
    rintro μ ν ⟨K, hK, hμ⟩ ⟨L, hL, hν⟩
    exact ⟨K ∪ L, hK.union hL, fun s hs hd => by
      rw [add_apply, hμ s hs (Set.disjoint_union_right.1 hd).1,
        hν s hs (Set.disjoint_union_right.1 hd).2, add_zero]⟩
  zero_mem' := ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩
  smul_mem' c μ := by
    rintro ⟨K, hK, hμ⟩
    exact ⟨K, hK, fun s hs hd => by rw [smul_apply, hμ s hs hd, smul_zero]⟩

variable {X} in
/-- The `i`-th face `σ ↦ σ ∘ δⁱ : C(Δᵏ⁺¹, X) → C(Δᵏ, X)`, continuous for the
compact-open topology.
See more: thurston-gt3m-notes, §6.1, prose definition (preceding Definition 6.1.8).
Catalogue: qt-def-measure-chain-gromov-measure-homology-chain. -/
def simplexFace {k : ℕ} (i : Fin (k + 2)) : C(X.SimplexSpace (k + 1), X.SimplexSpace k) :=
  ContinuousMap.compRightContinuousMap X
    ⟨stdSimplex.map (SimplexCategory.δ (n := k) i), stdSimplex.continuous_map _⟩

/-- The boundary `∂μ = Σᵢ (-1)ⁱ (dᵢ)_* μ` of signed measures on simplices.
See more: thurston-gt3m-notes, §6.1, prose definition (preceding Definition 6.1.8).
Catalogue: qt-def-measure-chain-gromov-measure-homology-chain. -/
def measureBoundary (k : ℕ) :
    SignedMeasure (X.SimplexSpace (k + 1)) →ₗ[ℝ] SignedMeasure (X.SimplexSpace k) :=
  ∑ i : Fin (k + 2), ((-1 : ℝ) ^ (i : ℕ)) • VectorMeasure.mapₗ (simplexFace i)

variable {X} in
/-- The norm `‖μ‖ = μ⁺(C(Δᵏ, X)) + μ⁻(C(Δᵏ, X))` of a measure chain: its total
variation.
See more: thurston-gt3m-notes, §6.1, prose definition (preceding Definition 6.1.8).
Catalogue: qt-def-measure-chain-gromov-measure-homology-chain. -/
def measureChainNorm {k : ℕ} (μ : SignedMeasure (X.SimplexSpace k)) : ℝ :=
  (μ.totalVariation Set.univ).toReal

/-- The measure `k`-cycles: all measure chains for `k = 0`, the chains with `∂μ = 0` otherwise.
See more: thurston-gt3m-notes, Definition 6.1.8 (Second definition).
Catalogue: qt-def-gromov-s-norm-second-definition-via-measure-chains. -/
def measureCycles (k : ℕ) : Submodule ℝ (SignedMeasure (X.SimplexSpace k)) :=
  match k with
  | 0 => X.measureChains 0
  | k + 1 => X.measureChains (k + 1) ⊓ LinearMap.ker (X.measureBoundary k)

/-- The measure `k`-boundaries `∂ C_{k+1}(X)`.
See more: thurston-gt3m-notes, Definition 6.1.8 (Second definition).
Catalogue: qt-def-gromov-s-norm-second-definition-via-measure-chains. -/
def measureBoundaries (k : ℕ) : Submodule ℝ (SignedMeasure (X.SimplexSpace k)) :=
  (X.measureChains (k + 1)).map (X.measureBoundary k)

/-- The Dirac chain `Σ aᵢ δ_{σᵢ}` of a real singular chain `Σ aᵢ σᵢ`.
See more: thurston-gt3m-notes, Definition 6.1.8 (Second definition).
Catalogue: qt-def-gromov-s-norm-second-definition-via-measure-chains. -/
def diracChain (k : ℕ) : X.RealSingularChain k →ₗ[ℝ] SignedMeasure (X.SimplexSpace k) :=
  Finsupp.linearCombination ℝ fun σ =>
    (Measure.dirac (show X.SimplexSpace k from X.toSSetObjEquiv _ σ)).toSignedMeasure

variable {X} in
/-- `μ` represents `α ∈ H_k(X; ℝ)`: a measure cycle differing by a measure boundary from the
Dirac chain of a singular cycle representing `α`.
See more: thurston-gt3m-notes, Definition 6.1.8 (Second definition).
Catalogue: qt-def-gromov-s-norm-second-definition-via-measure-chains. -/
def IsMeasureRepresentative {k : ℕ} (μ : SignedMeasure (X.SimplexSpace k))
    (α : X.RealSingularHomology k) : Prop :=
  μ ∈ X.measureCycles k ∧ ∃ z : X.realSingularCycles k,
    (LinearMap.range (X.realSingularBoundary k)).mkQ z = α.1 ∧
      μ - X.diracChain k z ∈ X.measureBoundaries k

variable {X} in
/-- Gromov's norm, second definition: `‖α‖ = inf {‖μ‖ : μ ∈ C_k(X) represents α}`, for a real
singular homology class `α ∈ H_k(X; ℝ)`.

The source states this as Definition 6.1.8 (p. 127). Three of its symbols are read otherwise
here, on the evidence of the same page:
* `H^k` is read `H_k`: `α` is a homology class. Theorem 6.2, directly below the definition,
  applies the norm to the fundamental class `[M]`.
* `𝒞^k(M)` is read `𝒞_k(M)`, the measure `k`-chains: these are introduced a few lines above
  the definition, and the proof below writes `smear_M(σ) ∈ 𝒞_k(M)`.
* `‖u‖` is read `‖μ‖`, the norm of the chain `μ` that the same formula ranges over: the source
  introduces no `u`, and the norm of a measure chain is defined just before.

Wider than the source: `X` is any topological space, where the source has a more restricted
setting. The source does not say what "represents" means for a measure chain: here it is read
as `IsMeasureRepresentative` (a measure cycle that differs by a measure boundary from the Dirac
chain of a singular cycle of the class). This is a convention of this library; the source does
not settle it.
See more: Thurston, The Geometry and Topology of Three-Manifolds (notes), Definition 6.1.8
(Second definition).
Catalogue: qt-def-gromov-s-norm-second-definition-via-measure-chains. -/
def measureGromovNorm {k : ℕ} (α : X.RealSingularHomology k) : ℝ :=
  ⨅ μ : {μ : SignedMeasure (X.SimplexSpace k) // IsMeasureRepresentative μ α},
    measureChainNorm μ.1

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- `smear(σ)`: the pushforward of `μ` on `Γ \ G`, realised on a fundamental domain `F`, along
`Γg ↦ p ∘ g ∘ σ`, for `G` acting on `X`, `Γ ≤ G` and `p : X → M` (Thurston:
`Isom⁺(Hⁿ)`, `π₁ M`).
The body is the pushforward `(μ.restrict F).map` of Mathlib, which is the zero measure when the
map `g ↦ p ∘ g ∘ σ` is not almost everywhere measurable for `μ.restrict F`. No measurability of
the action is asked here, so in that case `smear` is `0`.
The hypothesis `_hF`, that `F` is a fundamental domain of `Γ`, is not used by the body: it
records the setting only. `p` is not asked to be invariant under `Γ`.
See more: Thurston, The Geometry and Topology of Three-Manifolds (notes), §6.1, prose
construction (proof of Theorem 6.2).
Catalogue: qt-con-smearing-construction. -/
def smear (μ : Measure G) (Γ : Subgroup G) (F : Set G) (_hF : IsFundamentalDomain Γ F μ)
    {X M : TopCat.{u}} [MulAction G X] [ContinuousConstSMul G X] (p : C(X, M)) {k : ℕ}
    (σ : X.SimplexSpace k) : Measure (M.SimplexSpace k) :=
  (μ.restrict F).map fun g =>
    show M.SimplexSpace k from
      p.comp ((⟨(g • ·), continuous_const_smul g⟩ : C(X, X)).comp σ)

/-- Smearing extended linearly to real singular chains `C_k(X; ℝ) → C_k(M)`.
It inherits the zero value of `smear`: a simplex `σ` whose map `g ↦ p ∘ g ∘ σ` is not almost
everywhere measurable for `μ.restrict F` is sent to the zero measure, so on a chain that has
such a simplex this map is not the smearing of the source. No measurability of the action is
asked here; a statement that needs the source's smearing carries it. Such a simplex exists in the
declared class: `GromovNormMeasureSanity.smear_coarseC2_eq_zero_and_dirac_univ`
exhibits one for `smear` (the group with two elements and the trivial σ-algebra acting
on itself: `smear` of a vertex is `0` although the domain has measure `1`). The consequence for
`smearChain` is not stated as a separate result.
See more: thurston-gt3m-notes, §6.1, prose construction (proof of Theorem 6.2).
Catalogue: qt-con-smearing-construction. -/
def smearChain (μ : Measure G) (Γ : Subgroup G) (F : Set G) (hF : IsFundamentalDomain Γ F μ)
    [IsFiniteMeasure (μ.restrict F)] {X M : TopCat.{u}} [MulAction G X] [ContinuousConstSMul G X]
    (p : C(X, M)) (k : ℕ) : X.RealSingularChain k →ₗ[ℝ] SignedMeasure (M.SimplexSpace k) :=
  Finsupp.linearCombination ℝ fun σ =>
    haveI : IsFiniteMeasure (smear μ Γ F hF p (X.toSSetObjEquiv _ σ)) :=
      Measure.isFiniteMeasure_map _ _
    (smear μ Γ F hF p (X.toSSetObjEquiv _ σ)).toSignedMeasure

/-- A lift `τ̃ : Δᵏ → X` of a simplex `τ` of `N` through a covering `q : X → N` (a chosen
one).
See more: thurston-gt3m-notes, §6.2, unnumbered.
Catalogue: qt-con-smearing-chain-map-between-two-g-x-manifolds. -/
def liftSimplex {X N : TopCat.{u}} (q : C(X, N)) (hq : IsCoveringMap q)
    (hs : Function.Surjective q) {k : ℕ} (τ : (toSSet.obj N) _⦋k⦌) :
    (toSSet.obj X) _⦋k⦌ :=
  haveI := (convex_stdSimplex ℝ (Fin (k + 1))).contractibleSpace
    ⟨_, single_mem_stdSimplex ℝ (0 : Fin (k + 1))⟩
  haveI : SimplyConnectedSpace (stdSimplex ℝ (Fin (k + 1))) := inferInstance
  haveI := (convex_stdSimplex ℝ (Fin (k + 1))).locallyPathConnectedSpace
  (X.toSSetObjEquiv _).symm (hq.existsUnique_continuousMap_lifts (N.toSSetObjEquiv _ τ)
    (stdSimplex.vertex 0) _ (hs _).choose_spec).exists.choose

/-- `smear_{N,M} : C_k(N; ℝ) → C_k(M)`: lift each simplex of `N = Γ_N \ X` to `X`, then smear
it into `M` over `Γ_M \ G`; extended linearly.
Through `smearChain` it inherits the zero value of `smear`: a simplex `τ` of `N` whose chosen
lift `τ̃` has a map `g ↦ p ∘ g ∘ τ̃` that is not almost everywhere measurable for `μ.restrict F`
is sent to the zero measure, and there this map is not the smearing of the source. No
measurability of the action is asked here; a statement that needs the source's map carries it.
See more: thurston-gt3m-notes, §6.2, unnumbered.
Catalogue: qt-con-smearing-chain-map-between-two-g-x-manifolds. -/
def smearBetween (μ : Measure G) (Γ : Subgroup G) (F : Set G) (hF : IsFundamentalDomain Γ F μ)
    [IsFiniteMeasure (μ.restrict F)] {X N M : TopCat.{u}} [MulAction G X] [ContinuousConstSMul G X]
    (q : C(X, N)) (hq : IsCoveringMap q) (hs : Function.Surjective q) (p : C(X, M)) (k : ℕ) :
    N.RealSingularChain k →ₗ[ℝ] SignedMeasure (M.SimplexSpace k) :=
  smearChain μ Γ F hF p k ∘ₗ Finsupp.lmapDomain ℝ ℝ (liftSimplex q hq hs)

/-- The averaging transfer `C_k(X; ℝ) → C_k(Y; ℝ)` of `p : Y → X`: a simplex goes to the
average `(1/d) Σ σ̃` of its `d` lifts (`0` if it has infinitely many).
See more: thurston-gt3m-notes, §6.5, unnumbered.
Catalogue: qt-con-transfer-map-2. -/
def averagingTransfer {X Y : TopCat.{u}} (p : Y ⟶ X) (k : ℕ) :
    X.RealSingularChain k →ₗ[ℝ] Y.RealSingularChain k :=
  Finsupp.linearCombination ℝ fun σ =>
    (Nat.card {τ : (toSSet.obj Y) _⦋k⦌ // (toSSet.map p).app (op ⦋k⦌) τ = σ} :
      ℝ)⁻¹ •
      ∑ᶠ τ : {τ : (toSSet.obj Y) _⦋k⦌ // (toSSet.map p).app (op ⦋k⦌) τ = σ},
        Finsupp.single τ.1 (1 : ℝ)

end TopCat

namespace MulAction

variable (G : Type*) [Group G] (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MulAction G E]

/-- The smooth `G`-invariant `k`-forms on `E`: `(g^*w)_x = w_{gx} ∘ D(g·)_x` equals `w_x`.
See more: thurston-gt3m-notes, §6.2, unnumbered.
Catalogue: qt-def-g-invariant-cohomology-of-the-model-space-x. -/
def invariantForms (k : ℕ) : Submodule ℝ (E → E [⋀^Fin k]→L[ℝ] ℝ) where
  carrier := {w | ContDiff ℝ ∞ w ∧ ∀ (g : G) (x : E),
    ContinuousAlternatingMap.compContinuousLinearMapₗ (fderiv ℝ (fun y : E => g • y) x)
      (w (g • x)) = w x}
  add_mem' hw hv := ⟨hw.1.add hv.1, fun g x => by rw [Pi.add_apply, map_add, hw.2, hv.2]; rfl⟩
  zero_mem' := ⟨contDiff_const, fun g x => map_zero _⟩
  smul_mem' c w hw := ⟨hw.1.const_smul c, fun g x => by rw [Pi.smul_apply, map_smul, hw.2]; rfl⟩

/-- The exterior derivative `d` on invariant forms.
See more: thurston-gt3m-notes, §6.2, unnumbered.
Catalogue: qt-def-g-invariant-cohomology-of-the-model-space-x. -/
def invariantExtDeriv (k : ℕ) :
    invariantForms G E k →ₗ[ℝ] (E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ) where
  toFun w := extDeriv w.1
  map_add' w v := funext fun _ =>
    extDeriv_add ((w.2.1.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)).differentiableAt)
      ((v.2.1.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)).differentiableAt)
  map_smul' c w := funext fun _ => extDeriv_smul c w.1

/-- The closed invariant `k`-forms.
See more: thurston-gt3m-notes, §6.2, unnumbered.
Catalogue: qt-def-g-invariant-cohomology-of-the-model-space-x. -/
def invariantClosedForms (k : ℕ) : Submodule ℝ (E → E [⋀^Fin k]→L[ℝ] ℝ) :=
  (LinearMap.ker (invariantExtDeriv G E k)).map (invariantForms G E k).subtype

/-- The invariantly exact `k`-forms: `0` for `k = 0`, else `dv` for invariant `(k-1)`-forms `v`.
See more: thurston-gt3m-notes, §6.2, unnumbered.
Catalogue: qt-def-g-invariant-cohomology-of-the-model-space-x. -/
def invariantExactForms (k : ℕ) : Submodule ℝ (E → E [⋀^Fin k]→L[ℝ] ℝ) :=
  match k with
  | 0 => ⊥
  | k + 1 => LinearMap.range (invariantExtDeriv G E k)

/-- The invariant cohomology `H_G^k(E)`: closed invariant forms modulo invariantly exact ones.
The source defines this in §6.2 (p. 129) for the model space `X` of a geometry `(G, X)`, a
manifold; here it is a real normed space `E` only, with any group action (the module header
says what this leaves out).
The source goes on to use an invariant class to induce a class `α_M`; that induced class is not
declared here.
See more: Thurston, The Geometry and Topology of Three-Manifolds (notes), §6.2, unnumbered.
Catalogue: qt-def-g-invariant-cohomology-of-the-model-space-x. -/
abbrev InvariantCohomology (k : ℕ) : Type _ :=
  (invariantClosedForms G E k).map (invariantExactForms G E k).mkQ

end MulAction
