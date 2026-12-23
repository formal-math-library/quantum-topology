import Canon.AlgebraicTopology.Spectrum.Orthogonal.CoordinateFree
import Canon.Geometry.Manifold.Instances.Grassmannian

open scoped OnePoint InnerProductSpace

universe u

noncomputable section

variable {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

namespace OrthogonalEmbeddingSpace

/-- The right action of an isometry `g` of `V` on `O(V, W)`, `(φ, w) ↦ (φ ∘ g, w)`,
`∞ ↦ ∞`; `G` acts on `O(V, W)` through `ρ` by these maps.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def precomp (g : V ≃ₗᵢ[ℝ] V) : OrthogonalEmbeddingSpace V W → OrthogonalEmbeddingSpace V W :=
  OnePoint.map fun p => ⟨(p.1.1.comp g.toLinearIsometry.toContinuousLinearMap, p.1.2),
    fun v => (p.2.1 (g v)).trans (g.norm_map v), fun v => p.2.2 (g v)⟩

variable (W) in
/-- The orbit relation of `G` on `O(V, W)`: `y = x · ρ(g)` for some `g`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def orbitRel {G : Type*} [Group G] (ρ : G →* (V ≃ₗᵢ[ℝ] V))
    (x y : OrthogonalEmbeddingSpace V W) : Prop :=
  ∃ g, y = precomp (ρ g) x

variable (W) in
/-- The level `(F_{G,V})(W) = (F_{G,V} S⁰)(W) = O(V, W) ∧_G S⁰ = O(V, W)/G` of the semifree
orthogonal spectrum of a representation `ρ` of `G` on `V`: the orbits of `O(V, W)` under
`(φ, w) · g = (φ ∘ ρ(g), w)`, with the quotient topology, based at the class of `∞`. For
`dim W < dim V` it is one point. `G` is any group and `ρ` need not be continuous (the print: `G`
compact Lie, `V` a `G`-representation); these hypotheses play no part in the orbit space.
Not claimed: that these are the levels of `OrthogonalSpectrum.semifreeSpectrum`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
abbrev SemifreeLevel {G : Type*} [Group G] (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : Type u :=
  Quot (orbitRel W ρ)

variable (W) in
/-- The base point of `O(V, W)/G`: the class of `∞`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def SemifreeLevel.base {G : Type*} [Group G] (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : SemifreeLevel W ρ :=
  Quot.mk _ ∞

variable (W) in
/-- The total space of the bundle over `Gr_m(W)` whose fibre over an `m`-plane is its orthogonal
complement. Its points are pairs `(P, w)` of an `m`-plane `P ⊆ W` and `w ⊥ P`, and it is a
subspace of `Gr_m(W) × W`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
abbrev GrassmannComplement (m : ℕ) : Type u :=
  {q : Grassmannian ℝ W m × W // q.2 ∈ (q.1.1)ᗮ}

variable (W) in
/-- The Thom space of the orthogonal-complement bundle over `Gr_m(W)`. It is the one-point
compactification of the total space `GrassmannComplement W m` (the base `Gr_m(W)` is compact),
based at `∞`. For `W = ℝ^{m+n}` it is the `(m + n)`th space of `MTO(m)`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
abbrev GrassmannComplementThom (m : ℕ) : Type u :=
  OnePoint (GrassmannComplement W m)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The embedding part of a point of `ξ(V, W)` is injective (it is isometric).
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem injective_of_mem (p : OrthogonalComplementBundle V W) :
    Function.Injective (p.1.1 : V →ₗ[ℝ] W) := fun a b h => by
  have hn := p.2.1 (a - b)
  rw [map_sub] at hn
  change ‖p.1.1 a - p.1.1 b‖ = ‖a - b‖ at hn
  change p.1.1 a = p.1.1 b at h
  rw [h, sub_self, norm_zero] at hn
  exact sub_eq_zero.1 (norm_eq_zero.1 hn.symm)

/-- The point `(φ(V), w)` of the complement bundle over `Gr_{dim V}(W)` of a point
`(φ, w)` of `ξ(V, W)`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def imagePoint (p : OrthogonalComplementBundle V W) :
    GrassmannComplement W (Module.finrank ℝ V) :=
  ⟨(⟨LinearMap.range (p.1.1 : V →ₗ[ℝ] W),
      (rank_range_of_injective _ (injective_of_mem p)).trans
        (Module.finrank_eq_rank ℝ V).symm⟩, p.1.2), by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨x, rfl⟩
    exact p.2.2 x⟩

omit [FiniteDimensional ℝ W] in
/-- `(φ ∘ g)(V) = φ(V)` for an isometry `g` of `V`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem imagePoint_precomp (g : V ≃ₗᵢ[ℝ] V) (p : OrthogonalComplementBundle V W) :
    (precomp g (OnePoint.some p : OrthogonalEmbeddingSpace V W)).map imagePoint =
      OnePoint.some (imagePoint p) := by
  refine congrArg OnePoint.some (Subtype.ext (Prod.ext (Subtype.ext (Submodule.ext fun y => ?_))
    rfl))
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨g x, hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨g.symm x, ?_⟩
    change p.1.1 (g (g.symm x)) = y
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hx

/-- The map `O(V, W)/O(V) → Th(γ_m(W)^⊥)`, `[φ, w] ↦ (φ(V), w)`, `[∞] ↦ ∞`, `m = dim V`: the
identification of the level `F_{O(m),ν_m}(ℝ^{m+n}) = O(ℝᵐ, ℝ^{m+n})/O(m)` with the Thom space
of the orthogonal complement, over `Gr_m(ℝ^{m+n})`, of the tautological `m`-plane bundle, stated
here for any `V` and `W`. It is a bijection (`toGrassmannComplement_bijective`). This does not
claim that it is a homeomorphism.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def toGrassmannComplement :
    SemifreeLevel W (MonoidHom.id (V ≃ₗᵢ[ℝ] V)) →
      GrassmannComplementThom W (Module.finrank ℝ V) :=
  Quot.lift (OnePoint.map imagePoint) fun x _ ⟨g, hg⟩ => by
    subst hg
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p => exact (imagePoint_precomp g p).symm

omit [FiniteDimensional ℝ W] in
/-- Two points of `ξ(V, W)` with the same image and the same vector differ by an
isometry of `V`: `q = p · g`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem exists_precomp_of_imagePoint_eq {p q : OrthogonalComplementBundle V W}
    (h : imagePoint p = imagePoint q) :
    ∃ g : V ≃ₗᵢ[ℝ] V, (OnePoint.some q : OrthogonalEmbeddingSpace V W) =
      precomp g (OnePoint.some p) := by
  have hr : LinearMap.range (p.1.1 : V →ₗ[ℝ] W) = LinearMap.range (q.1.1 : V →ₗ[ℝ] W) :=
    congrArg (fun z => z.1.1.1) h
  have hw : p.1.2 = q.1.2 := congrArg (fun z => z.1.2) h
  let e := LinearEquiv.ofInjective (p.1.1 : V →ₗ[ℝ] W) (injective_of_mem p)
  have hmem : ∀ v, (q.1.1 : V →ₗ[ℝ] W) v ∈ LinearMap.range (p.1.1 : V →ₗ[ℝ] W) :=
    fun v => hr ▸ LinearMap.mem_range_self _ v
  let gl : V →ₗ[ℝ] V :=
    e.symm.toLinearMap.comp (LinearMap.codRestrict _ (q.1.1 : V →ₗ[ℝ] W) hmem)
  have hpg : ∀ v, p.1.1 (gl v) = q.1.1 v := fun v => by
    have h1 := LinearEquiv.ofInjective_apply (p.1.1 : V →ₗ[ℝ] W) (h := injective_of_mem p)
      (e.symm ⟨q.1.1 v, hmem v⟩)
    rw [LinearEquiv.apply_symm_apply] at h1
    exact h1.symm
  let gi : V →ₗᵢ[ℝ] V := ⟨gl, fun v => by
    rw [← p.2.1 (gl v)]
    change ‖p.1.1 (gl v)‖ = ‖v‖
    rw [hpg]
    exact q.2.1 v⟩
  refine ⟨gi.toLinearIsometryEquiv rfl, congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_))⟩
  · exact ContinuousLinearMap.ext fun v => (hpg v).symm
  · exact hw.symm

/-- `[φ, w] ↦ (φ(V), w)` is a bijection `O(V, W)/O(V) → Th(γ_{dim V}(W)^⊥)`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem toGrassmannComplement_bijective :
    Function.Bijective (toGrassmannComplement (V := V) (W := W)) := by
  constructor
  · rintro ⟨x⟩ ⟨y⟩ hxy
    induction x using OnePoint.rec with
    | infty =>
      induction y using OnePoint.rec with
      | infty => rfl
      | coe q => exact absurd hxy.symm (OnePoint.coe_ne_infty _)
    | coe p =>
      induction y using OnePoint.rec with
      | infty => exact absurd hxy (OnePoint.coe_ne_infty _)
      | coe q =>
        obtain ⟨g, hg⟩ := exists_precomp_of_imagePoint_eq (OnePoint.coe_injective hxy)
        exact Quot.sound ⟨g, hg⟩
  · intro z
    induction z using OnePoint.rec with
    | infty => exact ⟨Quot.mk _ ∞, rfl⟩
    | coe z =>
      obtain ⟨⟨P, w⟩, hw⟩ := z
      have hP : Module.finrank ℝ P.1 = Module.finrank ℝ V := Module.finrank_eq_of_rank_eq P.2
      let e : V ≃ₗᵢ[ℝ] P.1 := (stdOrthonormalBasis ℝ V).repr.trans
        ((stdOrthonormalBasis ℝ P.1).reindex (finCongr hP)).repr.symm
      let φ : V →L[ℝ] W := P.1.subtypeL.comp e.toLinearIsometry.toContinuousLinearMap
      have hφ : ∀ v, φ v = (e v : W) := fun _ => rfl
      let p : OrthogonalComplementBundle V W := ⟨(φ, w), fun v => by
        rw [hφ]
        exact e.norm_map v, fun v => by
        rw [hφ]
        exact Submodule.inner_right_of_mem_orthogonal (e v).2 hw⟩
      refine ⟨Quot.mk _ (OnePoint.some p), congrArg OnePoint.some (Subtype.ext (Prod.ext
        (Subtype.ext (Submodule.ext fun y => ?_)) rfl))⟩
      constructor
      · rintro ⟨x, rfl⟩
        exact (e x).2
      · intro hy
        refine ⟨e.symm ⟨y, hy⟩, ?_⟩
        change ((e (e.symm ⟨y, hy⟩) : P.1) : W) = y
        rw [LinearIsometryEquiv.apply_symm_apply]

end OrthogonalEmbeddingSpace
