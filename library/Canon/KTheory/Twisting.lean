/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Equivariant.Idempotent
import Canon.Lemmas.KTheory.Frames
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Algebra.MulAction

/-!
# Equivariant bundles of algebras of compact operators and twisted `K`-groups

Let a topological group `G` act continuously on a space `X`, and let `H` be a complex Hilbert
space.  The twisted forms of the `G`-equivariant `K`-theory of `X` are attached to the
`G`-equivariant bundles over `X` of algebras of compact operators, with fibres isomorphic to the
algebra `K(H)` of the compact operators of `H`.  Such a bundle is given here by its bundle of
frames: a space `P` over `X` on which the unitary group of `H` acts from the right, simply
transitively on each fibre up to the scalars, and on which `G` acts from the left; the points
of `P` over `x` are the isomorphisms of `K(H)` with the fibre over `x`.  A section of the bundle
of algebras is a function `f : P → K(H)` with `f (p u) = u⁻¹ f(p) u`.

The sections that are continuous and vanish at infinity form an algebra `Γ₀`, on which `G` acts;
it has no unit when `H` has infinite dimension or `X` is not compact.  The twisted equivariant
`K`-group is the kernel of the map from the equivariant `K_0` of the algebra `Γ₀⁺`, with a unit
adjoined, to the equivariant `K_0` of `ℂ`, the representation ring of `G`.

## Main definitions

* `KTheory.CompactOperatorBundle G X H P`: the structure of an equivariant bundle of algebras
  of compact operators on the space `P` of frames.
* `KTheory.CompactOperatorBundle.sectionAlgebra`: the algebra `Γ₀` of the sections vanishing at
  infinity.
* `KTheory.CompactOperatorBundle.action`: the action of `G` on the algebra `Γ₀⁺`.
* `KTheory.CompactOperatorBundle.twistedK`: the twisted equivariant `K`-group.
-/

open scoped Topology

namespace KTheory

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]

/-- A **`G`-equivariant bundle of algebras of compact operators** over a space `X` with a
continuous action of the group `G`: a locally trivial bundle with fibres isomorphic to the
algebra `K(H)` of the compact operators of a Hilbert space `H` that is not zero, the bundle of
the compact endomorphisms of a bundle of projective Hilbert spaces, presented by its bundle `P`
of frames.

The space `P` has a continuous map `proj` to `X` and a right action `act` of the group of the
unitary operators of `H` along the fibres, and is locally a product with the projective unitary
group `PU(H) = U(H) / U(1)`: each point of `X` has an open neighbourhood `U` with a homeomorphism
of the part of `P` over `U` with `U × Frame H` that commutes with the projections and with the
actions of the unitary group.  Here `Frame H` is `PU(H)` as the group of the automorphisms
`T ↦ w⁻¹ T w` of the operators, with the topology of the convergence in norm at each compact
operator, and `u` acts on it by `ψ ↦ u⁻¹ ψ(-) u`.  So `P` is a principal `PU(H)`-bundle.  The
group `G` acts continuously on `P`, the map `proj` is equivariant, and the two actions commute.

The fibre over `x` of the bundle of algebras consists of the functions `a` on the fibre `P_x`
with compact operators as values and with `a (p u) = u⁻¹ a(p) u`; the evaluation at a point of
`P_x` identifies it with `K(H)`.  These bundles are the twistings of the equivariant
`K`-theory of `X`; for `H` of finite dimension `n` the fibres are algebras of `n × n` matrices.

See more: teleman-five-lectures-tft p.10
Convention: the bundle of algebras is given by its bundle of frames `P`, a locally trivial principal bundle for the projective unitary group, whose topology is that of norm convergence on each compact operator (the strong topology on unitary operators, modulo scalars); `H` is any nonzero complex Hilbert space, of finite dimension for matrix algebras; `G` is any topological group; no grading. -/
structure CompactOperatorBundle (G X H P : Type*) [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P]
    [MulAction G P] where
  /-- The projection of the bundle of frames to `X`. -/
  proj : P → X
  /-- The projection is continuous. -/
  continuous_proj : Continuous proj
  /-- The right action of the unitary group of `H` on the frames. -/
  act : P → unitary (H →L[ℂ] H) → P
  /-- The identity fixes every frame. -/
  act_one : ∀ p, act p 1 = p
  /-- It is a right action. -/
  act_mul : ∀ p u v, act (act p u) v = act p (u * v)
  /-- The action preserves the fibres. -/
  proj_act : ∀ p u, proj (act p u) = proj p
  /-- The bundle is locally the product with the projective unitary group, compatibly with the
  projection and the right action. -/
  exists_trivialization : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ φ : proj ⁻¹' U ≃ₜ U × Frame H, (∀ p, ((φ p).1 : X) = proj p.1) ∧
      ∀ (p : proj ⁻¹' U) (u : unitary (H →L[ℂ] H)) (h : act p.1 u ∈ proj ⁻¹' U),
        (φ ⟨act p.1 u, h⟩).2 = (φ p).2.act u
  /-- The projection is equivariant. -/
  proj_smul : ∀ (g : G) (p : P), proj (g • p) = g • proj p
  /-- The action of `G` commutes with that of the unitary group. -/
  smul_act : ∀ (g : G) (p : P) (u : unitary (H →L[ℂ] H)), g • act p u = act (g • p) u
  /-- The group `G` acts continuously on the frames. -/
  continuous_smul : Continuous fun q : G × P => q.1 • q.2

namespace CompactOperatorBundle

variable (τ : CompactOperatorBundle G X H P)

/-- A function `f` on the frames of such a bundle with operators of `H` as values is a **section
vanishing at infinity** of the bundle of algebras of compact operators when it is continuous
for the operator norm, its values are compact operators, `f (p u) = u⁻¹ f(p) u` for all frames
`p` and unitary `u`, and it vanishes at infinity: for each `ε > 0` there is a compact subset of
`X` outside of which `‖f‖ < ε`. -/
def IsSection (f : P → H →L[ℂ] H) : Prop :=
  Continuous f ∧ (∀ p, IsCompactOperator (f p)) ∧
    (∀ (p : P) (u : unitary (H →L[ℂ] H)), f (τ.act p u) = star (u : H →L[ℂ] H) * f p * u) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ p, τ.proj p ∉ K → ‖f p‖ < ε

variable {τ}

theorem IsSection.add {f f' : P → H →L[ℂ] H} (h : τ.IsSection f) (h' : τ.IsSection f') :
    τ.IsSection (f + f') := by
  obtain ⟨hf, hc, he, hv⟩ := h
  obtain ⟨hf', hc', he', hv'⟩ := h'
  refine ⟨hf.add hf', fun p => (hc p).add (hc' p), fun p u => ?_, fun ε hε => ?_⟩
  · simp only [Pi.add_apply, he, he', mul_add, add_mul]
  · obtain ⟨K, hK, h⟩ := hv (ε / 2) (half_pos hε)
    obtain ⟨K', hK', h'⟩ := hv' (ε / 2) (half_pos hε)
    refine ⟨K ∪ K', hK.union hK', fun p hp => ?_⟩
    rw [Set.mem_union, not_or] at hp
    calc ‖f p + f' p‖ ≤ ‖f p‖ + ‖f' p‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (h p hp.1) (h' p hp.2)
      _ = ε := add_halves ε

theorem IsSection.mul {f f' : P → H →L[ℂ] H} (h : τ.IsSection f) (h' : τ.IsSection f') :
    τ.IsSection (f * f') := by
  obtain ⟨hf, hc, he, hv⟩ := h
  obtain ⟨hf', hc', he', hv'⟩ := h'
  refine ⟨hf.mul hf', fun p => (hc' p).clm_comp (f p), fun p u => ?_, fun ε hε => ?_⟩
  · have hu : (u : H →L[ℂ] H) * star (u : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem u.2
    simp only [Pi.mul_apply, he, he']
    calc star (u : H →L[ℂ] H) * f p * u * (star (u : H →L[ℂ] H) * f' p * u)
        = star (u : H →L[ℂ] H) * f p * (u * star (u : H →L[ℂ] H)) * f' p * u := by
          simp only [mul_assoc]
      _ = star (u : H →L[ℂ] H) * (f p * f' p) * u := by rw [hu, mul_one, mul_assoc _ (f p)]
  · obtain ⟨K, hK, h⟩ := hv ε hε
    obtain ⟨K', hK', h'⟩ := hv' 1 one_pos
    refine ⟨K ∪ K', hK.union hK', fun p hp => ?_⟩
    rw [Set.mem_union, not_or] at hp
    calc ‖f p * f' p‖ ≤ ‖f p‖ * ‖f' p‖ := norm_mul_le _ _
      _ ≤ ‖f p‖ * 1 := mul_le_mul_of_nonneg_left (h' p hp.2).le (norm_nonneg _)
      _ = ‖f p‖ := mul_one _
      _ < ε := h p hp.1

theorem isSection_zero : τ.IsSection 0 := by
  refine ⟨continuous_const, fun p => isCompactOperator_zero, fun p u => ?_, fun ε hε => ?_⟩
  · simp only [Pi.zero_apply, mul_zero, zero_mul]
  · exact ⟨∅, isCompact_empty, fun p _ => by simpa only [Pi.zero_apply, norm_zero] using hε⟩

theorem IsSection.smul (c : ℂ) {f : P → H →L[ℂ] H} (h : τ.IsSection f) :
    τ.IsSection (c • f) := by
  obtain ⟨hf, hc, he, hv⟩ := h
  refine ⟨hf.const_smul c, fun p => (hc p).smul c, fun p u => ?_, fun ε hε => ?_⟩
  · simp only [Pi.smul_apply, he, mul_smul_comm, smul_mul_assoc]
  · obtain ⟨K, hK, h⟩ := hv (ε / (‖c‖ + 1)) (div_pos hε (by positivity))
    refine ⟨K, hK, fun p hp => ?_⟩
    calc ‖c • f p‖ = ‖c‖ * ‖f p‖ := norm_smul _ _
      _ ≤ (‖c‖ + 1) * ‖f p‖ := by
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) := by
          exact mul_lt_mul_of_pos_left (h p hp) (by positivity)
      _ = ε := by field_simp

/-- The translate `p ↦ f (g⁻¹ p)` of a section by an element `g` of the group is a section. -/
theorem IsSection.comp_inv_smul (g : G) {f : P → H →L[ℂ] H} (h : τ.IsSection f) :
    τ.IsSection fun p => f (g⁻¹ • p) := by
  obtain ⟨hf, hc, he, hv⟩ := h
  have hg : Continuous fun p : P => g⁻¹ • p :=
    τ.continuous_smul.comp (Continuous.prodMk continuous_const continuous_id)
  refine ⟨hf.comp hg, fun p => hc _, fun p u => ?_, fun ε hε => ?_⟩
  · change f (g⁻¹ • τ.act p u) = star (u : H →L[ℂ] H) * f (g⁻¹ • p) * u
    rw [τ.smul_act, he]
  · obtain ⟨K, hK, h⟩ := hv ε hε
    refine ⟨(fun x => g • x) '' K, hK.image (continuous_const_smul g), fun p hp => h _ ?_⟩
    intro hmem
    refine hp ⟨_, hmem, ?_⟩
    change g • τ.proj (g⁻¹ • p) = τ.proj p
    rw [τ.proj_smul, smul_inv_smul]

variable (τ)

/-- The algebra `Γ₀` of the **sections vanishing at infinity** of the bundle of algebras of
compact operators given by `τ`: the functions `f` on the frames with compact operators of `H`
as values that are continuous for the operator norm, satisfy `f (p u) = u⁻¹ f(p) u` for unitary
`u`, and vanish at infinity: for each `ε > 0` there is a compact subset of `X` outside of which
`‖f‖ < ε`.  The operations are those of the values; there is no unit, unless `H` has finite
dimension and `X` is compact. -/
def sectionAlgebra : NonUnitalSubalgebra ℂ (P → H →L[ℂ] H) where
  carrier := {f | τ.IsSection f}
  add_mem' h h' := h.add h'
  mul_mem' h h' := h.mul h'
  zero_mem' := isSection_zero
  smul_mem' c _ h := h.smul c

instance : Semiring (Unitization ℂ τ.sectionAlgebra) :=
  Unitization.instSemiring

instance : Algebra ℂ (Unitization ℂ τ.sectionAlgebra) :=
  Unitization.instAlgebra ℂ ℂ τ.sectionAlgebra

/-- The translate `p ↦ f (g⁻¹ p)` of a section by an element `g` of the group, as a map of the
algebra of sections. -/
def translate (g : G) : τ.sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra where
  toFun f := ⟨fun p => f.1 (g⁻¹ • p), IsSection.comp_inv_smul g f.2⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The action of the group on the algebra `Γ₀⁺` of the sections with a unit
adjoined: an element `g` takes `z + f` to `z + (p ↦ f (g⁻¹ p))`. -/
def action : G →* (Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] Unitization ℂ τ.sectionAlgebra) where
  toFun g := Unitization.lift ((Unitization.inrNonUnitalAlgHom ℂ τ.sectionAlgebra).comp
    (τ.translate g))
  map_one' := by
    refine Unitization.algHom_ext'' fun f => ?_
    simp only [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, AlgHom.one_apply]
    simp only [Unitization.fst_inr, map_zero, Unitization.snd_inr, zero_add,
      NonUnitalAlgHom.comp_apply, Unitization.inrNonUnitalAlgHom_toFun]
    congr 1
    ext p : 2
    simp only [translate, NonUnitalAlgHom.coe_mk, inv_one, one_smul]
  map_mul' g h := by
    refine Unitization.algHom_ext'' fun f => ?_
    simp only [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, AlgHom.mul_apply]
    simp only [Unitization.fst_inr, map_zero, Unitization.snd_inr, zero_add,
      NonUnitalAlgHom.comp_apply, Unitization.inrNonUnitalAlgHom_toFun]
    congr 1
    ext p : 2
    simp only [translate, NonUnitalAlgHom.coe_mk, mul_inv_rev, mul_smul]

/-- The augmentation `z + f ↦ z` of the algebra of sections with a unit adjoined commutes with
the action of the group, which is trivial on `ℂ`. -/
theorem fstHom_action (g : G) (a : Unitization ℂ τ.sectionAlgebra) :
    Unitization.fstHom ℂ τ.sectionAlgebra (τ.action g a) =
      (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (Unitization.fstHom ℂ τ.sectionAlgebra a) := by
  simp only [action, MonoidHom.coe_mk, OneHom.coe_mk, Unitization.lift_apply,
    NonUnitalAlgHom.toAlgHom_apply, Unitization.fstHom_apply, MonoidHom.one_apply,
    AlgHom.one_apply]
  simp [Unitization.algebraMap_eq_inl]

/-- The homomorphism from the equivariant `K_0` of the algebra `Γ₀⁺` of sections with a unit
adjoined to the equivariant `K_0` of `ℂ`, the representation ring of the group, induced by the
augmentation `z + f ↦ z`. -/
def augmentation : equivariantK0 τ.action →+ equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) :=
  equivariantK0.map (Unitization.fstHom ℂ τ.sectionAlgebra) τ.fstHom_action

/-- The **twisted equivariant `K`-group** `K_G^τ(X)` of an equivariant bundle `τ` of algebras of
compact operators, for a compact group `G`: the group `K_0` of the algebra `Γ₀` of the sections
vanishing at infinity of the bundle, with its action of `G`.  As this algebra has no unit in
general, it is the kernel of the homomorphism from the equivariant `K_0` of the algebra `Γ₀⁺`
with a unit adjoined to the equivariant `K_0` of `ℂ` that the augmentation `z + f ↦ z` induces:
the classes of rank zero.

Its elements are differences `[e] - [f]` of classes of equivariant idempotent matrices over
`Γ₀⁺` whose scalar parts have the same class in the representation ring of `G`.  When `Γ₀`
has a unit, it is the equivariant `K_0` of `Γ₀` itself.  For a locally compact Hausdorff space
`X` it is the `K_0` of the crossed product of `G` with `Γ₀`; for a compact space `X` and the
trivial group it is the twisted `K`-group `K_0(Γ(A_τ))`, and for a space that is not compact it
is the twisted `K`-theory with compact supports.

See more: teleman-five-lectures-tft p.10
Convention: in the form of Green and Julg: equivariant idempotent matrices over `Γ₀⁺` in place of the crossed product, to which it is isomorphic as `G` is compact; sections vanish at infinity, so for a locally compact space that is not compact the group is the one with compact supports. -/
def twistedK [IsTopologicalGroup G] [CompactSpace G] : AddSubgroup (equivariantK0 τ.action) :=
  τ.augmentation.ker

end CompactOperatorBundle

end KTheory
