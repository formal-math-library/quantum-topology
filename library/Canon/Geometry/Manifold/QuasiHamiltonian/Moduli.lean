/-
The quasi-Hamiltonian space of flat connections on a surface, and forms induced by reduction.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.FusionProduct
import Canon.Geometry.Orbifold.SymplecticAtlas
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Algebra.Group.Commutator

/-!
# The quasi-Hamiltonian space of a surface

The flat connections on a surface of genus `k` with `r + 1` boundary circles, framed at a point of
each circle, form the space `G^{2(r+k)}`, with a moment map to `G^{r+1}`. If the holonomies round
the circles are to lie in conjugacy classes `C₁, …, Cᵣ` and a disc is glued into the last circle,
one reduces the fusion product `G^{2k} × C₁ × ⋯ × Cᵣ` of `k` fused doubles and the classes. At a
regular value the reduced space is an orbifold whose form comes from the two-form of the space.

## Main definitions

* `LieGroup.surfaceMomentMap`: the moment map of the framed flat connections on a surface.
* `LieGroup.OrthogonalStructure.IsSurfaceFusionForm`: the two-form of the fusion product.
* `LieGroup.IsReducedAtlas`: orbifold atlases of a reduced space with the induced form.
-/

open scoped Manifold ContDiff Topology commutatorElement

universe u v w

noncomputable section

namespace LieGroup

section MomentMap

variable {G : Type u} [Group G] {k r : ℕ}

/-- The **moment map of a surface** `Σ` of genus `k` with `r + 1` boundary circles, from the space
`M(Σ) = G^{2(r+k)}` of flat connections framed at a point of every circle to `G^{r+1}`. A point has
the coordinates `aᵢ, bᵢ`, the holonomies along the handles, and `uⱼ, vⱼ`, those along a path from
the `j`-th circle to the circle with number zero and round the `j`-th circle. The components are
`μ₀ = u₁ v₁ u₁⁻¹ ⋯ uᵣ vᵣ uᵣ⁻¹ ⁅a₁, b₁⁆ ⋯ ⁅aₖ, bₖ⁆` and `μⱼ = vⱼ⁻¹` for `j > 0`.

See more: amm-lie-group-valued p.22
See more: amm-lie-group-valued p.19
See more: berest-samuelson-double-affine-hecke p.16
See more: amm-lie-group-valued p.24
See more: amm-lie-group-valued p.12
See more: amm-lie-group-valued p.14
See more: ganev-jordan-safronov p.40
See more: alekseev-schomerus-representation-theory-chern p.4
Convention: `⁅a, b⁆ = a b a⁻¹ b⁻¹`; `G` may be any group. -/
def surfaceMomentMap (p : (Fin k → G × G) × (Fin r → G × G)) : Fin (r + 1) → G :=
  Fin.cons
    ((List.ofFn fun j => (p.2 j).1 * (p.2 j).2 * (p.2 j).1⁻¹).prod *
      (List.ofFn fun i => ⁅(p.1 i).1, (p.1 i).2⁆).prod)
    fun j => (p.2 j).2⁻¹

end MomentMap

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] {F K : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] (J : ModelWithCorners ℝ F K)

/-- On a manifold structure of `G^{2g} × C₁ × ⋯ × Cᵣ` in which it sits in `G^{2g+r}` by an
immersion, `ν` is the two-form of the **fusion product of `g` fused doubles and the conjugacy
classes**: the iterated fusion of the forms of the doubles and of the classes along the moment
maps `⁅aᵢ, bᵢ⁆` and `cⱼ`.

See more: amm-lie-group-valued p.19
Convention: the doubles come first and fusion is bracketed from the right; the space has the product topology. -/
structure OrthogonalStructure.IsSurfaceFusionForm [LieGroup I ∞ G] [FiniteDimensional ℝ E]
    (m : OrthogonalStructure I G) {g r : ℕ}
    {κ : Fin r → G}
    [ChartedSpace K ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)))]
    [IsManifold J ∞ ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)))]
    (ν : (p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) →
      TangentSpace J p [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  /-- The manifold structure is that of the product: the projections are smooth and together
  form an immersion. -/
  isImmersion :
    (∀ i, ContMDiff J (I.prod I) ∞
      fun p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)) => p.1 i) ∧
    (∀ j, ContMDiff J I ∞
      fun p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)) => (p.2 j).1) ∧
    ∀ (p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)))
      (v : TangentSpace J p), (∀ i, mfderiv J (I.prod I) (fun q => q.1 i) p v = 0) →
        (∀ j, mfderiv J I (fun q => (q.2 j).1) p v = 0) → v = 0
  /-- The form is the iterated fusion. -/
  exists_classForms : ∃ τ : Fin r →
      (p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) →
        TangentSpace J p [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ j, m.IsConjugacyClassForm J (fun p => (p.2 j).1) (τ j)) ∧
    ν = m.fusionProductForm J ((List.ofFn fun i =>
        (Manifold.pullback J (I.prod I) (fun p => p.1 i) m.fusedDoubleForm,
          fun p => ⁅(p.1 i).1, (p.1 i).2⁆)) ++
      List.ofFn fun j => (τ j, fun p => (p.2 j).1))

variable {M : Type v} [TopologicalSpace M] [ChartedSpace K M] [MulAction G M]

/-- A symplectic orbifold atlas gives the family of the forms of its charts. -/
instance {n : ℕ} {X : Type v} [TopologicalSpace X] : CoeFun (SymplecticOrbifoldAtlas n X) fun A =>
    (c : A.charts) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ :=
  ⟨fun A c => (A.form c c.2).toFun⟩

/-- The charts `𝒜`, with two-forms `τ` on their covers, make the reduced space at `μ` of the smooth
manifold `M` an orbifold with the form **induced by reduction** from the two-form `ν`. They are an
atlas: the space is Hausdorff, the charts cover it, their groups act smoothly, and near a common
point of two charts there is a third with smooth open embeddings in both that preserve the forms.
The smooth structure is that of the level set: near each of its points the level set is projected
smoothly to every chart, and every chart lifts smoothly to the level set. The groups are those of
the action: the lift of a chart is a slice for the centraliser of `μ`, whose elements carry one
point of it to another just as those of the group of the chart do in the cover. So the isotropy
group of a point of the orbifold is the stabiliser, in the centraliser, of a point of the level set
over it, and it is finite. Along every smooth lift the form of the chart is the pullback of `ν`.

See more: amm-lie-group-valued p.10
Convention: `G` is the factor `G₁` of the source; a second factor `G₂` needs no data here, it acts on the reduced space by its action on `M`; smoothness of a projection or a lift is meant in `M`, the level set getting no manifold structure; every chart must be small enough to lift to the level set, as a slice. -/
structure IsReducedAtlas [IsManifold J ∞ M] (Φ : M → G) (μ : G)
    (ν : (p : M) → TangentSpace J p [⋀^Fin 2]→L[ℝ] ℝ)
    {n : ℕ} {𝒜 : Set (TopologicalOrbifold.Chart n (reducedSpace Φ μ))}
    (τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  /-- The reduced space is Hausdorff. -/
  t2Space : T2Space (reducedSpace Φ μ)
  /-- The charts cover the reduced space. -/
  exists_mem_domain : ∀ x, ∃ c ∈ 𝒜, x ∈ c.domain
  /-- The group of a chart acts smoothly. -/
  contMDiff_smul : ∀ c ∈ 𝒜, ∀ γ : c.Γ, ContMDiff (𝓡 n) (𝓡 n) ∞ fun w : c.cover => γ • w
  /-- Near a common point of two charts there is a third with embeddings in both that preserve the
  forms. -/
  compatible : ∀ c (hc : c ∈ 𝒜), ∀ d (hd : d ∈ 𝒜), ∀ x, x ∈ c.domain → x ∈ d.domain →
    ∃ e, ∃ he : e ∈ 𝒜, x ∈ e.domain ∧ ∃ (s : e.Transition c) (t : e.Transition d),
      (ContMDiff (𝓡 n) (𝓡 n) ∞ s.lift ∧ (∀ w, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) s.lift w)) ∧
        Manifold.pullback (𝓡 n) (𝓡 n) s.lift (τ ⟨c, hc⟩) = τ ⟨e, he⟩) ∧
      ContMDiff (𝓡 n) (𝓡 n) ∞ t.lift ∧ (∀ w, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) t.lift w)) ∧
        Manifold.pullback (𝓡 n) (𝓡 n) t.lift (τ ⟨d, hd⟩) = τ ⟨e, he⟩
  /-- On a neighbourhood of each of its points the level set projects smoothly to the cover of a
  chart. -/
  exists_proj : ∀ c ∈ 𝒜, ∀ z : {p : M // Φ p = μ}, Quotient.mk _ z ∈ c.domain →
    ∃ U ∈ 𝓝 z.1, ∃ s : M → c.cover, ContMDiffOn J (𝓡 n) ∞ s U ∧
      ∀ p : {p : M // Φ p = μ}, p.1 ∈ U → Quotient.mk _ p = c.proj (s p)
  /-- Every chart lifts smoothly to the level set, as a slice: its group embeds in the centraliser,
  and an element of the centraliser carries one point of the lift to another just when it comes from
  an element of the group that does so in the cover. -/
  exists_lift : ∀ c ∈ 𝒜, ∃ f : c.cover → {p : M // Φ p = μ},
    ContMDiff (𝓡 n) J ∞ (fun w => (f w).1) ∧ (∀ w, Quotient.mk _ (f w) = c.proj w) ∧
    ∃ ρ : c.Γ →* Subgroup.centralizer ({μ} : Set G), Function.Injective ρ ∧
      ∀ w w' g, g • (f w).1 = (f w').1 ↔ ∃ γ, ρ γ = g ∧ γ • w = w'
  /-- Along every smooth lift the form is the pullback. -/
  eq_pullback : ∀ (c : 𝒜) (f : c.1.cover → {p : M // Φ p = μ}),
    ContMDiff (𝓡 n) J ∞ (fun w => (f w).1) → (∀ w, Quotient.mk _ (f w) = c.1.proj w) →
      τ c = Manifold.pullback (𝓡 n) J (fun w => (f w).1) ν

end LieGroup
