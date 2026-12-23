import Canon.AlgebraicGeometry.Variety.Zariski
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.VectorBundle.Basic

universe u v

open scoped LinearAlgebra.Projectivization Manifold

open Bundle Topology

namespace Projectivization

/-- The Euclidean (classical) topology on the projective space `ℙ K V`: the quotient topology of
`V ∖ {0}` under `v ↦ [v]`. For `K = ℂ` and `V = Fin (N + 1) → ℂ` this is the complex-manifold
topology of `ℙᴺ`; a quasi-projective variety `X ⊆ ℙᴺ` carries the induced subspace topology.

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §5.1, unnumbered, p. 80, prose.
Catalogue: rt-def-euclidean-topology-complex-variety. -/
@[instance_reducible]
def euclideanTopology (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] : TopologicalSpace (ℙ K V) :=
  .coinduced (mk' K) inferInstance

variable {k : Type u} [Field k] {σ : Type v}

/-- A quasi-projective variety in `ℙ k (σ → k)`: a difference `Z₁ ∖ Z₂` of two projective
varieties, each the common zero locus of a set of homogeneous polynomials. The pieces need not be
irreducible, and the empty set is quasi-projective. This is the embedded notion; the source's
notion on an abstract variety is `AlgebraicGeometry.IsQuasiProjective`.

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §5.1, unnumbered, p. 80, prose.
Catalogue: rt-def-quasi-projective-variety. -/
def IsQuasiProjective (X : Set (ℙ k (σ → k))) : Prop :=
  ∃ S T : Set (MvPolynomial σ k), (∀ p ∈ S ∪ T, ∃ n, p.IsHomogeneous n) ∧
    X = {x | ∀ p ∈ S, MvPolynomial.eval x.rep p = 0} \ {x | ∀ p ∈ T, MvPolynomial.eval x.rep p = 0}

/-- The hyperplane line bundle `O(1)` on `ℙ K V`, by its fibres: the fibre over a line `x` is its
dual `x^∨ = Hom(x, K)`, a one-dimensional space. A linear form `ℓ` on `V` gives the section
`x ↦ ℓ|ₓ`, which vanishes exactly on the hyperplane `ker ℓ`. The bundle structure over
`(ℙ K (σ → K), euclideanTopology)` is `hyperplaneVectorPrebundle`; over the complex manifold
`ℙᴺ(ℂ)` it is holomorphic (`ContMDiffVectorBundle ⊤`). The hyperplane bundle of
`X ⊆ ℙ K V` is the restriction `fun x : X ↦ hyperplaneBundle K V x`.

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.6, unnumbered (p. 14).
Catalogue: rt-def-hyperplane-line-bundle. -/
abbrev hyperplaneBundle (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (x : ℙ K V) :=
  Module.Dual K x.submodule

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] in
/-- The topology on the fibre `O(1)ₓ = x^∨`, induced by evaluation at the representative `x.rep`
(a linear isomorphism `x^∨ ≃ K`).

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.6, unnumbered (p. 14).
Catalogue: rt-def-hyperplane-line-bundle. -/
noncomputable instance [TopologicalSpace K] (x : ℙ K V) :
    TopologicalSpace (hyperplaneBundle K V x) :=
  .induced (fun φ : Module.Dual K x.submodule ↦
    φ ⟨x.rep, x.submodule_eq ▸ Submodule.mem_span_singleton_self x.rep⟩) inferInstance

variable (k) in
/-- The standard open `Uᵢ = {x | xᵢ ≠ 0}` of `ℙ k (σ → k)`; Miličić's `U₀` is `affineOpen k 0`
in `ℙⁿ = ℙ k (Fin (n + 1) → k)`.

See more: Miličić, Lectures on D-modules, §5, unnumbered, p. 90.
Catalogue: rt-con-punctured-affine-cone-projective-space-projection. -/
def affineOpen (i : σ) : Set (ℙ k (σ → k)) :=
  {x | x.rep i ≠ 0}

variable (k) in
/-- The affine chart `c : kⁿ → U₀ ⊆ ℙⁿ`, `c(z₁, …, zₙ) = [1 : z₁ : … : zₙ]`.

See more: Miličić, Lectures on D-modules, §5, unnumbered, p. 90.
Catalogue: rt-con-punctured-affine-cone-projective-space-projection. -/
def affineChart (n : ℕ) (z : Fin n → k) : ℙ k (Fin (n + 1) → k) :=
  mk k (Fin.cons 1 z) fun h ↦
    one_ne_zero (by simpa only [Fin.cons_zero, Pi.zero_apply] using congrFun h 0)

variable (k) in
/-- The chart `φ : k* × kⁿ → π⁻¹(U₀) ⊆ Y* = kⁿ⁺¹ ∖ {0}`, `φ(t, z) = (t, t z₁, …, t zₙ)`.

See more: Miličić, Lectures on D-modules, §5, unnumbered, p. 90.
Catalogue: rt-con-punctured-affine-cone-projective-space-projection. -/
def puncturedConeChart (n : ℕ) (p : kˣ × (Fin n → k)) : {v : Fin (n + 1) → k // v ≠ 0} :=
  ⟨Fin.cons (p.1 : k) ((p.1 : k) • p.2),
    fun h ↦ p.1.ne_zero (by simpa only [Fin.cons_zero, Pi.zero_apply] using congrFun h 0)⟩

variable (k) in
/-- The trivialisation `α : k* × Uᵢ → π⁻¹(Uᵢ) ⊆ Y*` of `π = mk'` over `Uᵢ`,
`α(t, x) = t · x.rep / (x.rep)ᵢ`, the representative of `x` with `i`-th coordinate `t`; for `i = 0`
it is Miličić's `α(t, [1 : x₁ : … : xₙ]) = (t, t x₁, …, t xₙ)`. The domain
`{x // x.rep i ≠ 0}` is `affineOpen k i`.

See more: Miličić, Lectures on D-modules, §5, unnumbered, p. 90.
Catalogue: rt-con-punctured-affine-cone-projective-space-projection. -/
noncomputable def puncturedConeTrivialization (i : σ)
    (p : kˣ × {x : ℙ k (σ → k) // x.rep i ≠ 0}) : {v : σ → k // v ≠ 0} :=
  ⟨(p.1 : k) • (p.2.1.rep i)⁻¹ • p.2.1.rep,
    smul_ne_zero p.1.ne_zero (smul_ne_zero (inv_ne_zero p.2.2) p.2.1.rep_nonzero)⟩

section HyperplaneBundle

attribute [local instance] euclideanTopology

variable {K : Type u} [NontriviallyNormedField K]

variable {σ : Type v}

variable (K) in
/-- The local trivialisation of `O(1)` over `Uᵢ`, `(x, φ) ↦ (x, φ(x.rep) / (x.rep)ᵢ)`: the fibre
coordinate of `φ ∈ x^∨` against the nowhere-vanishing section `x ↦ xᵢ|ₓ` of `O(1)` over `Uᵢ`. Its
inverse is `(x, c) ↦ c · xᵢ|ₓ`.

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.6, unnumbered (p. 14).
Catalogue: rt-def-hyperplane-line-bundle. -/
noncomputable def hyperplaneBundleTrivialization (i : σ) :
    Pretrivialization K (π K (hyperplaneBundle K (σ → K))) :=
  have hU : IsOpen (affineOpen K i) := by
    change IsOpen (mk' K ⁻¹' {x : ℙ K (σ → K) | x.rep i ≠ 0})
    have : mk' K ⁻¹' {x : ℙ K (σ → K) | x.rep i ≠ 0} = {v : {v : σ → K // v ≠ 0} | v.1 i ≠ 0} := by
      ext v
      obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v.1 v.2
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, mk'_eq_mk, ← ha, Units.smul_def,
        Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, a.ne_zero, false_or]
    rw [this]
    exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const
  { toFun p := (p.proj, p.2 ⟨p.proj.rep, p.proj.submodule_eq ▸
      Submodule.mem_span_singleton_self _⟩ / p.proj.rep i)
    invFun q := ⟨q.1, q.2 • (LinearMap.proj i : (σ → K) →ₗ[K] K).domRestrict q.1.submodule⟩
    source := π K (hyperplaneBundle K (σ → K)) ⁻¹' affineOpen K i
    target := affineOpen K i ×ˢ Set.univ
    map_source' _ hp := ⟨hp, Set.mem_univ _⟩
    map_target' _ hq := hq.1
    left_inv' := by
      rintro ⟨x, φ⟩ (hx : x.rep i ≠ 0)
      refine congrArg (TotalSpace.mk x) (LinearMap.ext fun ⟨v, hv⟩ ↦ ?_)
      rw [x.submodule_eq] at hv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
      have hrep : x.rep ∈ x.submodule := x.submodule_eq ▸ Submodule.mem_span_singleton_self _
      have hφ : φ ⟨a • x.rep, x.submodule_eq ▸ hv⟩ = a * φ ⟨x.rep, hrep⟩ :=
        φ.map_smul a ⟨x.rep, hrep⟩
      change _ * (a * x.rep i) = _
      rw [hφ]
      field_simp
    right_inv' := by
      rintro ⟨x, c⟩ ⟨hx : x.rep i ≠ 0, -⟩
      refine Prod.ext rfl ?_
      change c * x.rep i / x.rep i = c
      exact mul_div_cancel_right₀ c hx
    open_target := hU.prod isOpen_univ
    baseSet := affineOpen K i
    open_baseSet := hU
    source_eq := rfl
    target_eq := rfl
    proj_toFun _ _ := rfl }

variable (K σ) in
/-- The hyperplane line bundle `O(1)` on `(ℙ K (σ → K), euclideanTopology)` as a topological
vector bundle with model fibre `K`: the trivialisations are those over the `Uᵢ`, with transition
functions `xᵢ / xⱼ` on `Uᵢ ∩ Uⱼ`.

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.6, unnumbered (p. 14).
Catalogue: rt-def-hyperplane-line-bundle. -/
noncomputable def hyperplaneVectorPrebundle :
    VectorPrebundle K K (hyperplaneBundle K (σ → K)) where
  pretrivializationAtlas := Set.range (hyperplaneBundleTrivialization K)
  pretrivialization_linear' := by
    rintro _ ⟨i, rfl⟩
    refine ⟨fun x _ ↦ ⟨fun φ ψ ↦ ?_, fun c φ ↦ ?_⟩⟩
    · exact add_div _ _ _
    · exact mul_div_assoc _ _ _
  pretrivializationAt x :=
    hyperplaneBundleTrivialization K (Classical.choose (Function.ne_iff.1 x.rep_nonzero))
  mem_base_pretrivializationAt x := by
    show x.rep (Classical.choose (Function.ne_iff.1 x.rep_nonzero)) ≠ 0
    exact Classical.choose_spec (Function.ne_iff.1 x.rep_nonzero)
  pretrivialization_mem_atlas _ := ⟨_, rfl⟩
  exists_coordChange := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine ⟨fun x ↦ (x.rep i / x.rep j) • ContinuousLinearMap.id K K, ?_, fun x hx c ↦ ?_⟩
    · have h : ContinuousOn (fun x : ℙ K (σ → K) ↦ x.rep i / x.rep j) (affineOpen K j) := by
        have hV : IsOpen (affineOpen K j) := (hyperplaneBundleTrivialization K j).open_baseSet
        rw [continuousOn_open_iff hV]
        intro t ht
        have hg : ContinuousOn (fun v : {v : σ → K // v ≠ 0} ↦ v.1 i / v.1 j) {v | v.1 j ≠ 0} :=
          (((continuous_apply i).comp continuous_subtype_val).continuousOn).div
            (((continuous_apply j).comp continuous_subtype_val).continuousOn) fun _ hv ↦ hv
        have hset : mk' K ⁻¹' (affineOpen K j ∩ (fun x ↦ x.rep i / x.rep j) ⁻¹' t) =
            {v : {v : σ → K // v ≠ 0} | v.1 j ≠ 0} ∩ (fun v ↦ v.1 i / v.1 j) ⁻¹' t := by
          ext v
          obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v.1 v.2
          simp only [affineOpen, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
            mk'_eq_mk, ← ha, Units.smul_def, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero,
            a.ne_zero, false_or, mul_div_mul_left _ _ a.ne_zero]
        change IsOpen (mk' K ⁻¹' (affineOpen K j ∩ (fun x ↦ x.rep i / x.rep j) ⁻¹' t))
        rw [hset]
        exact (continuousOn_open_iff (isOpen_ne_fun
          ((continuous_apply j).comp continuous_subtype_val) continuous_const)).1 hg t ht
      exact (h.mono fun x hx ↦ hx.2).smul continuousOn_const
    · have hs : (hyperplaneBundleTrivialization K i).symm x c =
          c • (LinearMap.proj i : (σ → K) →ₗ[K] K).domRestrict x.submodule := by
        rw [Pretrivialization.symm_apply _ hx.1]
        rfl
      rw [hs]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      show _ = (c • (LinearMap.proj i : (σ → K) →ₗ[K] K).domRestrict x.submodule) ⟨x.rep, _⟩ /
        x.rep j
      rw [LinearMap.smul_apply, LinearMap.domRestrict_apply, LinearMap.proj_apply, smul_eq_mul,
        mul_div_assoc, mul_comm]
  totalSpaceMk_isInducing x := by
    have hi : x.rep (Classical.choose (Function.ne_iff.1 x.rep_nonzero)) ≠ 0 :=
      Classical.choose_spec (Function.ne_iff.1 x.rep_nonzero)
    have h : IsInducing fun φ : hyperplaneBundle K (σ → K) x ↦
        φ ⟨x.rep, x.submodule_eq ▸ Submodule.mem_span_singleton_self _⟩ /
          x.rep (Classical.choose (Function.ne_iff.1 x.rep_nonzero)) := by
      simp only [div_eq_mul_inv]
      exact (Homeomorph.mulRight₀ _ (inv_ne_zero hi)).isInducing.comp ⟨rfl⟩
    exact isInducing_const_prod.2 h

/-- The topology of the total space of `O(1)` over `(ℙ K (σ → K), euclideanTopology)`.

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.6, unnumbered (p. 14).
Catalogue: rt-def-hyperplane-line-bundle. -/
noncomputable instance : TopologicalSpace (TotalSpace K (hyperplaneBundle K (σ → K))) :=
  (hyperplaneVectorPrebundle K σ).totalSpaceTopology

/-- `O(1)` is a fibre bundle over `(ℙ K (σ → K), euclideanTopology)` with fibre `K`.

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.6, unnumbered (p. 14).
Catalogue: rt-def-hyperplane-line-bundle. -/
noncomputable instance : FiberBundle K (hyperplaneBundle K (σ → K)) :=
  (hyperplaneVectorPrebundle K σ).toFiberBundle

/-- `O(1)` is a (topological) line bundle over `(ℙ K (σ → K), euclideanTopology)`.

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.6, unnumbered (p. 14).
Catalogue: rt-def-hyperplane-line-bundle. -/
instance : VectorBundle K K (hyperplaneBundle K (σ → K)) :=
  (hyperplaneVectorPrebundle K σ).toVectorBundle

end HyperplaneBundle

section ComplexManifold

attribute [local instance] euclideanTopology

variable {N : ℕ}

variable (N) in
/-- The chart of `ℙᴺ(ℂ)` on `Uᵢ`, `x ↦ (x_{i.succAbove j} / xᵢ)_j`: the inverse of the affine chart
`z ↦ [z₀ : … : 1 : … : z_{N-1}]` with `1` in position `i`. For `i = 0` its inverse is
`affineChart ℂ N`, Miličić's `c`. The charts for `i : Fin (N + 1)` make `ℙᴺ(ℂ)`, with the
Euclidean topology, a complex manifold, on which `O(1)` is a holomorphic line bundle.

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.6, unnumbered (p. 14).
Catalogue: rt-def-hyperplane-line-bundle. -/
noncomputable def affineOpenChart (i : Fin (N + 1)) :
    OpenPartialHomeomorph (ℙ ℂ (Fin (N + 1) → ℂ)) (Fin N → ℂ) where
  toFun x j := x.rep (i.succAbove j) / x.rep i
  invFun z := mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 1 z) fun h ↦
    one_ne_zero (by simpa only [Fin.insertNth_apply_same, Pi.zero_apply] using congrFun h i)
  source := affineOpen ℂ i
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' z _ := by
    obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 1 z) fun h ↦
      one_ne_zero (by simpa only [Fin.insertNth_apply_same, Pi.zero_apply] using congrFun h i)
    change (mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 1 z) _).rep i ≠ 0
    rw [← ha, Units.smul_def, Pi.smul_apply, Fin.insertNth_apply_same, smul_eq_mul, mul_one]
    exact a.ne_zero
  left_inv' x (hx : x.rep i ≠ 0) := by
    conv_rhs => rw [← mk_rep x]
    refine (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(x.rep i)⁻¹, ?_⟩
    refine (Fin.insertNth_eq_iff.2 ⟨?_, funext fun j ↦ ?_⟩).symm
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hx]
    · simp only [Fin.removeNth, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  right_inv' z _ := by
    obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 1 z) fun h ↦
      one_ne_zero (by simpa only [Fin.insertNth_apply_same, Pi.zero_apply] using congrFun h i)
    funext j
    change (mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 1 z) _).rep (i.succAbove j) /
      (mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 1 z) _).rep i = z j
    rw [← ha, Units.smul_def, Pi.smul_apply, Pi.smul_apply, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, smul_eq_mul, smul_eq_mul, mul_one,
      mul_div_cancel_left₀ _ a.ne_zero]
  open_source := (hyperplaneBundleTrivialization ℂ i).open_baseSet
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hU : IsOpen {v : {v : Fin (N + 1) → ℂ // v ≠ 0} | v.1 i ≠ 0} :=
      isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const
    have hV : IsOpen (affineOpen ℂ i) := (hyperplaneBundleTrivialization ℂ i).open_baseSet
    rw [continuousOn_open_iff hV]
    intro t ht
    have hg : ContinuousOn (fun (v : {v : Fin (N + 1) → ℂ // v ≠ 0}) (j : Fin N) ↦
        v.1 (i.succAbove j) / v.1 i) {v | v.1 i ≠ 0} :=
      continuousOn_pi.2 fun j ↦
        (((continuous_apply _).comp continuous_subtype_val).continuousOn).div
          (((continuous_apply i).comp continuous_subtype_val).continuousOn) fun _ hv ↦ hv
    change IsOpen (mk' ℂ ⁻¹' ({x : ℙ ℂ (Fin (N + 1) → ℂ) | x.rep i ≠ 0} ∩
      (fun x j ↦ x.rep (i.succAbove j) / x.rep i) ⁻¹' t))
    have hset : mk' ℂ ⁻¹' ({x : ℙ ℂ (Fin (N + 1) → ℂ) | x.rep i ≠ 0} ∩
        (fun x j ↦ x.rep (i.succAbove j) / x.rep i) ⁻¹' t) =
        {v : {v : Fin (N + 1) → ℂ // v ≠ 0} | v.1 i ≠ 0} ∩
          (fun v j ↦ v.1 (i.succAbove j) / v.1 i) ⁻¹' t := by
      ext v
      obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ v.1 v.2
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, mk'_eq_mk, ← ha,
        Units.smul_def, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, a.ne_zero, false_or,
        mul_div_mul_left _ _ a.ne_zero]
    rw [hset]
    exact (continuousOn_open_iff hU).1 hg t ht
  continuousOn_invFun := by
    have h : Continuous fun z : Fin N → ℂ ↦ Fin.insertNth (α := fun _ ↦ ℂ) i 1 z :=
      continuous_const.finInsertNth i continuous_id
    exact (continuous_coinduced_rng.comp (h.subtype_mk fun z h ↦ one_ne_zero (by
      simpa only [Fin.insertNth_apply_same, Pi.zero_apply] using congrFun h i))).continuousOn

/-- `ℙᴺ(ℂ)` with the Euclidean topology is charted by the `affineOpenChart N i`, `i ≤ N`; the chart
at `x` is the one for a coordinate `i` with `xᵢ ≠ 0`.

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.6, unnumbered (p. 14).
Catalogue: rt-def-hyperplane-line-bundle. -/
noncomputable instance : ChartedSpace (Fin N → ℂ) (ℙ ℂ (Fin (N + 1) → ℂ)) where
  atlas := Set.range (affineOpenChart N)
  chartAt x := affineOpenChart N (Classical.choose (Function.ne_iff.1 x.rep_nonzero))
  mem_chart_source x := Classical.choose_spec (Function.ne_iff.1 x.rep_nonzero)
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- `ℙᴺ(ℂ)` is a complex manifold: the transition maps
`affineOpenChart N l ∘ (affineOpenChart N k)⁻¹` are rational, hence holomorphic (analytic) where
defined.

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.6, unnumbered (p. 14).
Catalogue: rt-def-hyperplane-line-bundle. -/
instance : IsManifold 𝓘(ℂ, Fin N → ℂ) ⊤ (ℙ ℂ (Fin (N + 1) → ℂ)) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
  have hw : ∀ z : Fin N → ℂ, Fin.insertNth (α := fun _ ↦ ℂ) k 1 z ≠ 0 := fun z h ↦
    one_ne_zero (by simpa only [Fin.insertNth_apply_same, Pi.zero_apply] using congrFun h k)
  have hd : ∀ a, ContDiff ℂ ⊤ fun z : Fin N → ℂ ↦ Fin.insertNth (α := fun _ ↦ ℂ) k 1 z a := by
    intro a
    rcases Fin.eq_self_or_eq_succAbove k a with rfl | ⟨b, rfl⟩
    · simp only [Fin.insertNth_apply_same]
      exact contDiff_const
    · simp only [Fin.insertNth_apply_succAbove]
      exact contDiff_apply ℂ ℂ b
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
    Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id,
    OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.coe_trans,
    OpenPartialHomeomorph.symm_source]
  refine contDiffOn_pi.2 fun j ↦ ?_
  refine ((hd (l.succAbove j)).contDiffOn.div (hd l).contDiffOn fun z hz ↦ ?_).congr fun z hz ↦ ?_
  · obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ _ (hw z)
    have hz : (mk ℂ _ (hw z)).rep l ≠ 0 := hz.2
    rw [← ha, Units.smul_def, Pi.smul_apply, smul_eq_mul] at hz
    exact right_ne_zero_of_mul hz
  · obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ _ (hw z)
    change (mk ℂ _ (hw z)).rep (l.succAbove j) / (mk ℂ _ (hw z)).rep l = _
    rw [← ha, Units.smul_def, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ a.ne_zero]
    rfl

/-- `O(1)` is a holomorphic line bundle over the complex manifold `ℙᴺ(ℂ)`: its transition
functions `xᵢ / xⱼ` on `Uᵢ ∩ Uⱼ` are holomorphic. Its holomorphic sections are the sections
`s` with `ContMDiff 𝓘(ℂ, Fin N → ℂ) (𝓘(ℂ, Fin N → ℂ).prod 𝓘(ℂ, ℂ)) ⊤ (fun x ↦ ⟨x, s x⟩)`.

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.6, unnumbered (p. 14).
Catalogue: rt-def-hyperplane-line-bundle. -/
instance : ContMDiffVectorBundle ⊤ ℂ (hyperplaneBundle ℂ (Fin (N + 1) → ℂ)) 𝓘(ℂ, Fin N → ℂ) :=
  haveI : (hyperplaneVectorPrebundle ℂ (Fin (N + 1))).IsContMDiff 𝓘(ℂ, Fin N → ℂ) ⊤ := by
    refine ⟨?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine ⟨fun x ↦ (x.rep i / x.rep j) • ContinuousLinearMap.id ℂ ℂ, ?_, fun x hx c ↦ ?_⟩
    · refine ContMDiffOn.smul (show ContMDiffOn 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, ℂ) ⊤
        (fun x : ℙ ℂ (Fin (N + 1) → ℂ) ↦ x.rep i / x.rep j) _ from ?_) contMDiffOn_const
      rcases eq_or_ne i j with rfl | hij
      · exact contMDiffOn_const.congr fun x hx ↦ div_self hx.1
      · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hij
        have hc : ContMDiffOn 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) ⊤ (affineOpenChart N j)
            (affineOpenChart N j).source :=
          contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨j, rfl⟩)
        refine (((contDiff_apply ℂ ℂ m).contMDiff.comp_contMDiffOn hc).mono
          fun x hx ↦ hx.2).congr fun x _ ↦ ?_
        change x.rep i / x.rep j = x.rep (j.succAbove m) / x.rep j
        rw [hm]
    · have hs : (hyperplaneBundleTrivialization ℂ i).symm x c =
          c • (LinearMap.proj i : (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ).domRestrict x.submodule := by
        rw [Pretrivialization.symm_apply _ hx.1]
        rfl
      rw [hs]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      show _ = (c • (LinearMap.proj i : (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ).domRestrict x.submodule)
        ⟨x.rep, _⟩ / x.rep j
      rw [LinearMap.smul_apply, LinearMap.domRestrict_apply, LinearMap.proj_apply, smul_eq_mul,
        mul_div_assoc, mul_comm]
  (hyperplaneVectorPrebundle ℂ (Fin (N + 1))).contMDiffVectorBundle 𝓘(ℂ, Fin N → ℂ)

end ComplexManifold

end Projectivization

namespace AlgebraicGeometry

open CategoryTheory

/-- A quasi-projective variety over a field `k`: a `k`-variety `f : X ⟶ Spec k` which admits an
immersion `X ⟶ ℙᴺ_k` over `Spec k` for some `N`, with `ℙᴺ_k = Proj k[x₀, …, x_N]` graded by
degree. An immersion is an open immersion followed by a closed one, so its image is a difference
`Z₁ ∖ Z₂` of two projective varieties. The embedded notion on subsets of `ℙᴺ(k)` is
`Projectivization.IsQuasiProjective`.

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §5.1, unnumbered, p. 80, prose.
Catalogue: rt-def-quasi-projective-variety. -/
def IsQuasiProjective {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) : Prop :=
  IsVariety f ∧ ∃ N : ℕ,
    letI := MvPolynomial.gradedAlgebra (σ := Fin (N + 1)) (R := k)
    ∃ i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k), IsImmersion i ∧
      i ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k _)) = f

end AlgebraicGeometry

/-- A holomorphic symplectic form on a complex manifold `M` modelled on a finite-dimensional
complex space `E` (for a nonsingular quasi-projective complex variety `X`: on `X(ℂ)`): a 2-form
`ω`, with `ω x ∈ ⋀²(TₓM)^∨` and `TₓM = E` read in the chart at `x`, which is nondegenerate at every
point and, in every chart `c`, holomorphic and closed (`dω = 0`, Mathlib's `extDerivWithin` on
`c.target`). Its local expression is `ω` pulled back by the transition maps. Once `X(ℂ)` carries
its complex-manifold structure, `X` is holomorphic symplectic when
`Nonempty (HolomorphicSymplecticForm E X(ℂ))`; no Canon module provides that structure yet.

See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2, prose.
Catalogue: rt-def-holomorphic-symplectic-variety. -/
structure HolomorphicSymplecticForm (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (M : Type v) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ⊤ M] where
  /-- The alternating form `ω x : TₓM × TₓM → ℂ`, with `TₓM = E` via the chart at `x`. -/
  form : M → E [⋀^Fin 2]→L[ℂ] ℂ
  nondegenerate : ∀ x v, (∀ w, form x ![v, w] = 0) → v = 0
  holomorphic_closed : ∀ x₀ : M,
    let c := chartAt E x₀
    let ω : E → E [⋀^Fin 2]→L[ℂ] ℂ := fun y ↦
      (form (c.symm y)).compContinuousLinearMap (fderiv ℂ (chartAt E (c.symm y) ∘ c.symm) y)
    DifferentiableOn ℂ ω c.target ∧ ∀ y ∈ c.target, extDerivWithin ω c.target y = 0
