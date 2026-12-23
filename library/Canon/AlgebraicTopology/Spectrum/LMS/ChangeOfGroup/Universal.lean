import Canon.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup

universe w u u' v

open CategoryTheory OnePoint Topology

noncomputable section

namespace ComplementaryLemmas

open CoordinateFree

variable {H G₁ G₂ : Type w} [Group H] [Group G₁] [TopologicalSpace G₁] [Group G₂]
  [TopologicalSpace G₂] {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] {𝒰₁ : GUniverse G₁ U}
  {𝒰₂ : GUniverse G₂ U'}

/-- A *homotopy of maps along a path* `γ` of isometries `U → U'`: an `H`-map `I ⋉ X → Y` over `γ`,
that is, `H`-maps `X → Y` along `γ_t` for `t ∈ I`, continuous on the Thom spaces `K^{W-γ(V)} ∧ X_V`
of compact `K ⊆ I`. -/
structure ChangeOfGroupPath (β₁ : H →* G₁) (β₂ : H →* G₂)
    (γ : C(unitInterval, LinearIsometrySpace U U')) (X : GPrespectrum.{w, u, v} 𝒰₁)
    (Y : GPrespectrum.{w, u', v} 𝒰₂) where
  /-- The map at time `t`. -/
  hom : ∀ t, ChangeOfGroupHom β₁ β₂ (γ t).toLinearIsometry X Y
  continuous_thom : ∀ K : Set unitInterval, IsCompact K → ∀ (V : 𝒰₁.indexingSet)
    (W : 𝒰₂.indexingSet) (hK : ∀ t ∈ K, V.1.map (γ t).toLinearIsometry.toLinearMap ≤ W.1),
    Continuous fun q : OnePoint {p : unitInterval × W.1 //
        p.1 ∈ K ∧ (p.2 : U') ∈ (V.1.map (γ p.1).toLinearIsometry.toLinearMap)ᗮ} × X.space V =>
      q.1.elim (Y.base W) fun p => (hom p.1.1).map V W (hK _ p.2.1)
        (q.2, .some ⟨p.1.2, p.1.2.2, p.2.2⟩)

end ComplementaryLemmas

namespace CoordinateFree

variable {G H G₁ G₂ : Type w} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] {𝒰 : GUniverse G U}

/-- The *spectrum-level mapping cone* `Cf = L(E' ∪_f CE)` of a `G`-map `f : E → E'`, `CE = E ∧ I`
(`I` based at `1`): a `G`-spectrum with a `G`-map `i : E' → Cf` and a `G`-null-homotopy
`c : i ∘ f ≃ *` such that every `G`-map `g : E' → Y` with a `G`-null-homotopy `H : g ∘ f ≃ *` is
`(φ ∘ i, φ ∘ c)` for a unique `G`-map `φ : Cf → Y`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 488, prose (Appendix,
between Remark 3.4 and Lemma 3.6).
Catalogue: ht-con-spectrum-level-mapping-cone-and-cylinder-via-l. -/
structure GSpectrum.MappingCone {E E' : GSpectrum.{w, u, v} 𝒰} (f : E ⟶ E') where
  /-- The `G`-spectrum `Cf`. -/
  spectrum : GSpectrum.{w, u, v} 𝒰
  /-- The inclusion `i : E' → Cf`. -/
  inl : E' ⟶ spectrum
  /-- The map `CE → Cf`, a `G`-null-homotopy of `i ∘ f`. -/
  cone : {H : Prespectrum.Homotopy (f ≫ inl).hom.toHom (Prespectrum.constHom _ _) //
    H.IsGHomotopy (X := E.obj)}
  universal : ∀ (Y : GSpectrum.{w, u, v} 𝒰) (g : E' ⟶ Y)
    (H : Prespectrum.Homotopy (f ≫ g).hom.toHom (Prespectrum.constHom _ _)),
    H.IsGHomotopy (X := E.obj) → ∃! φ : spectrum ⟶ Y,
      inl ≫ φ = g ∧ ∀ V t x, φ.hom.toHom.map V (cone.1.map V (t, x)) = H.map V (t, x)

/-- The *spectrum-level mapping cylinder* `Mf = L(E' ∪_f (E ∧ I₊))` of a `G`-map `f : E → E'`,
glued at time `0`: a `G`-spectrum with `G`-maps `i : E' → Mf`, `e₁ : E → Mf` and a `G`-homotopy
`c : i ∘ f ≃ e₁` such that every `G`-map `g : E' → Y` with a `G`-homotopy `H : g ∘ f ≃ k` is
`(φ ∘ i, φ ∘ c)` for a unique `G`-map `φ : Mf → Y`.
The end convention (glued at `0`, free end at `1`) is the library's own choice; `t ↦ 1 - t` turns
it into the opposite one. The source works over compact Lie groups; here `G` is any topological
group. Not claimed: `Mf ≅ L(E' ∪_f (E ∧ I₊))` (spectrification `L` is not built here).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 488, prose (Appendix,
between Remark 3.4 and Lemma 3.6).
Catalogue: ht-con-spectrum-level-mapping-cone-and-cylinder-via-l. -/
structure GSpectrum.MappingCylinder {E E' : GSpectrum.{w, u, v} 𝒰} (f : E ⟶ E') where
  /-- The `G`-spectrum `Mf`. -/
  spectrum : GSpectrum.{w, u, v} 𝒰
  /-- The inclusion `i : E' → Mf`. -/
  inl : E' ⟶ spectrum
  /-- The inclusion `e₁ : E → Mf` of the free end. -/
  inr : E ⟶ spectrum
  /-- The map `E ∧ I₊ → Mf`, a `G`-homotopy `i ∘ f ≃ e₁`. -/
  cyl : {H : Prespectrum.Homotopy (f ≫ inl).hom.toHom inr.hom.toHom //
    H.IsGHomotopy (X := E.obj)}
  universal : ∀ (Y : GSpectrum.{w, u, v} 𝒰) (g : E' ⟶ Y) (k : E ⟶ Y)
    (H : Prespectrum.Homotopy (f ≫ g).hom.toHom k.hom.toHom),
    H.IsGHomotopy (X := E.obj) → ∃! φ : spectrum ⟶ Y,
      inl ≫ φ = g ∧ ∀ V t x, φ.hom.toHom.map V (cyl.1.map V (t, x)) = H.map V (t, x)

variable {𝒰₁ : GUniverse G₁ U} {𝒰₂ : GUniverse G₂ U'}

/-- The *left change-of-group functor* on `X` (`α^# = j_*α*`, or `G₊ ∧_H −`): a `G₂`-spectrum
with an `H`-map `X → β₂*(−)` along `j` through which every such map factors uniquely.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §II.8, unnumbered (pp. 102–103).
Catalogue: ht-con-coherent-system-of-universes-and-the-change-of-group-functor. -/
structure ChangeOfGroupLeft (β₁ : H →* G₁) (β₂ : H →* G₂) (j : U →ₗᵢ[ℝ] U')
    (hj : ∀ h u, j (𝒰₁.act (β₁ h) u) = 𝒰₂.act (β₂ h) (j u)) (X : GSpectrum.{w, u, v} 𝒰₁) where
  /-- The `G₂`-spectrum. -/
  spectrum : GSpectrum.{w, u', v} 𝒰₂
  unit : ChangeOfGroupHom β₁ β₂ j X.obj spectrum.obj
  universal : ∀ (Y : GSpectrum.{w, u', v} 𝒰₂) (k : ChangeOfGroupHom β₁ β₂ j X.obj Y.obj),
    ∃! φ : spectrum ⟶ Y, ∀ V W h p, φ.hom.toHom.map W (unit.map V W h p) = k.map V W h p

/-- The *right change-of-group functor* on `Y` (`α_# = F_α[G, j*−)`, or `F_H(G₊, −)`): a
`G₁`-spectrum with an `H`-map `(−) → j*Y` along `j` through which every such map factors uniquely.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §II.8, unnumbered (pp. 102–103).
Catalogue: ht-con-coherent-system-of-universes-and-the-change-of-group-functor. -/
structure ChangeOfGroupRight (β₁ : H →* G₁) (β₂ : H →* G₂) (j : U →ₗᵢ[ℝ] U')
    (hj : ∀ h u, j (𝒰₁.act (β₁ h) u) = 𝒰₂.act (β₂ h) (j u)) (Y : GSpectrum.{w, u', v} 𝒰₂) where
  /-- The `G₁`-spectrum. -/
  spectrum : GSpectrum.{w, u, v} 𝒰₁
  counit : ChangeOfGroupHom β₁ β₂ j spectrum.obj Y.obj
  universal : ∀ (X : GSpectrum.{w, u, v} 𝒰₁) (k : ChangeOfGroupHom β₁ β₂ j X.obj Y.obj),
    ∃! f : X ⟶ spectrum, ∀ V W h p, counit.map V W h (f.hom.toHom.map V p.1, p.2) = k.map V W h p

/-- *Induction* `G₊ ∧_H D` (LMS: `G ⋉_H D`) for `ι : H → G`, `𝒰H = ι*𝒰` (`hU`): left adjoint to
`ι* : GS_U → HS_{ι*U}`, universal among `H`-maps `D → ι*Y`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §VI.1, unnumbered (p. 88).
Catalogue: ht-not-induction-and-coinduction-functors-for-change-of-group. -/
abbrev GSpectrum.Induction (ι : H →* G) {𝒰H : GUniverse H U}
    (hU : ∀ h u, 𝒰H.act h u = 𝒰.act (ι h) u)
    (D : GSpectrum.{w, u, v} 𝒰H) :=
  ChangeOfGroupLeft (MonoidHom.id H) ι (LinearIsometry.id) hU D

/-- *Coinduction* `F_H(G₊, D)` (LMS: `F[H, D)`) for `ι : H → G`, `𝒰H = ι*𝒰` (`hU`): right adjoint
to `ι*`, universal among `H`-maps `ι*X → D`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §VI.1, unnumbered (p. 88).
Catalogue: ht-not-induction-and-coinduction-functors-for-change-of-group. -/
abbrev GSpectrum.Coinduction (ι : H →* G) {𝒰H : GUniverse H U}
    (hU : ∀ h u, 𝒰.act (ι h) u = 𝒰H.act h u) (D : GSpectrum.{w, u, v} 𝒰H) :=
  ChangeOfGroupRight ι (MonoidHom.id H) (LinearIsometry.id) hU D

/-- A *class of inclusions* among the groups `Γ i`: for each `i, k` a set of homomorphisms
`Γ i → Γ k`, each injective, marking those that are inclusions `H ⊆ G` of a subgroup. It is a
datum, not read off `α`: an isomorphism `δ : H → K` onto another group is injective and need not
be an inclusion. For groups realised as subgroups `S ≤ A`, the inclusions are the maps
`Subgroup.inclusion`.
The library's device: the source reads inclusions off the groups. Only injectivity is required;
the empty class and the class of all injective homomorphisms are admitted. The source's
𝒢-spectra are those over the class of actual inclusions.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definition II.8.5 (c).
Catalogue: ht-def-spectrum-coherent-family-of-equivariant-spectra. -/
structure InclusionClass {ι : Type*} (Γ : ι → Type w) [∀ i, Group (Γ i)] where
  /-- The homomorphisms `Γ i → Γ k` that are inclusions. -/
  mem : ∀ i k, Set (Γ i →* Γ k)
  injective : ∀ i k, ∀ α ∈ mem i k, Function.Injective α

/-- A *`𝒢`-spectrum*: `Γ i`-spectra `E_i` on `U_i` and `Γ i`-maps `ζ_α : α^#E_k → E_i` (as maps
along `j_α`) with `ζ_1 = 1`, `ζ_{αδ} = ζ_δ ∘ δ^#ζ_α` in the stable category, and `ζ_α` an
`H`-equivalence for `α` an inclusion, the inclusions being those of the class `𝔦`; nothing is asked
of other injective `α`.
The second law compares maps along `j_{αδ}` and along `j_δ ∘ j_α`, which need not be equal: it asks
for a path of `Γ i`-isometries between the two and a homotopy of maps along this path. All such
paths are homotopic, the space of `Γ i`-isometries into a complete universe being contractible.
The source takes `𝒢` a category of compact Lie groups; here the `Γ i` are any topological groups.
The maps `ζ_α` are maps of spectra and the homotopies are actual ones, while in the stable category
of the source both may start at a CW approximation.
Not claimed: that `j_α` is an isomorphism for an inclusion `α` (the source may so choose it). The
class `𝔦` is free: if empty, (c) asks nothing.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definition II.8.5.
Catalogue: ht-def-spectrum-coherent-family-of-equivariant-spectra. -/
structure CoherentSpectrum {ι : Type*} {Γ : ι → Type w} [∀ i, Group (Γ i)]
    [∀ i, TopologicalSpace (Γ i)] {Ū : ι → Type u} [∀ i, NormedAddCommGroup (Ū i)]
    [∀ i, InnerProductSpace ℝ (Ū i)] (𝔘 : CoherentUniverses Γ Ū) (𝔦 : InclusionClass Γ) where
  /-- The `Γ i`-spectrum `E_i`. -/
  spectrum : ∀ i, GSpectrum.{w, u, v} (𝔘.gUniverse i)
  /-- `ζ_α : α^#E_k → E_i`. -/
  zeta : ∀ i k (α : Γ i →* Γ k), α ∈ 𝔘.hom i k →
    ChangeOfGroupHom α (MonoidHom.id _) (𝔘.iso i k α) (spectrum k).obj (spectrum i).obj
  zeta_id : ∀ i (V W : (𝔘.gUniverse i).indexingSet) h h' x
    (a : ↥(W.1 ⊓ (V.1.map (𝔘.iso i i (MonoidHom.id _)).toLinearMap)ᗮ))
    (b : ↥(W.1 ⊓ V.1ᗮ)), (a : Ū i) = b →
      (zeta i i _ (𝔘.id_mem i)).map V W h (x, .some a) =
        (spectrum i).obj.structureMap V W h' (x, .some b)
  /-- A homotopy from `ζ_{αδ}` to `ζ_δ ∘ δ^#ζ_α` along a path `γ` of `Γ i`-isometries from `j_{αδ}`
  to `j_δ ∘ j_α`. -/
  zeta_comp : ∀ i k l (α : Γ k →* Γ l) (δ : Γ i →* Γ k) hα hδ,
    ∃ (γ : C(unitInterval, LinearIsometrySpace (Ū l) (Ū i)))
      (F : ComplementaryLemmas.ChangeOfGroupPath (α.comp δ) (MonoidHom.id _) γ (spectrum l).obj
        (spectrum i).obj),
      γ 0 = ⟨𝔘.iso i l (α.comp δ)⟩ ∧ γ 1 = ⟨(𝔘.iso i k δ).comp (𝔘.iso k l α)⟩ ∧
      (∀ t h u, γ t ((𝔘.gUniverse l).act (α (δ h)) u) = (𝔘.gUniverse i).act h (γ t u)) ∧
      (∀ (V : (𝔘.gUniverse l).indexingSet) (W : (𝔘.gUniverse i).indexingSet) h h' x
        (a : ↥(W.1 ⊓ (V.1.map (γ 0).toLinearIsometry.toLinearMap)ᗮ))
        (b : ↥(W.1 ⊓ (V.1.map (𝔘.iso i l (α.comp δ)).toLinearMap)ᗮ)), (a : Ū i) = b →
        (F.hom 0).map V W h (x, .some a) =
          (zeta i l (α.comp δ) (𝔘.comp_mem i k l α δ hα hδ)).map V W h' (x, .some b)) ∧
      ∀ (V : (𝔘.gUniverse l).indexingSet) (W : (𝔘.gUniverse k).indexingSet)
        (W' : (𝔘.gUniverse i).indexingSet) h h' h'' x
        (a : ↥(W.1 ⊓ (V.1.map (𝔘.iso k l α).toLinearMap)ᗮ))
        (b : ↥(W'.1 ⊓ (W.1.map (𝔘.iso i k δ).toLinearMap)ᗮ))
        (c : ↥(W'.1 ⊓ (V.1.map (γ 1).toLinearIsometry.toLinearMap)ᗮ)),
        (c : Ū i) = 𝔘.iso i k δ a + b →
        (F.hom 1).map V W' h'' (x, .some c) =
          (zeta i k δ hδ).map W W' h' ((zeta k l α hα).map V W h (x, .some a), .some b)
  isEquivalence : ∀ i k (α : Γ i →* Γ k) hα, α ∈ 𝔦.mem i k → (zeta i k α hα).IsEquivalence

end CoordinateFree
