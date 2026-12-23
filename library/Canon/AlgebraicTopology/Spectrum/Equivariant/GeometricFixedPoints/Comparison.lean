import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints.Extended

/-!
# Comparison of the forms of geometric fixed points

The geometric fixed points over a universe as a functor of ∞-categories, and the natural maps that
compare them, for a cyclic group of prime order in the circle, with their lax form and with the
classical geometric fixed points.
-/

universe u

open CategoryTheory CoordinateFree ComplementaryLemmas

noncomputable section

namespace OrthogonalSpectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The geometric fixed points `Φ^H : GSp → (G/H)Sp` of ∞-categories, for a normal subgroup `H` of a
finite group `G`: a map of localizations that the functor `Φ^H_U` of orthogonal spectra, for a
complete universe `U`, induces up to natural equivalence. It exists exactly if `Φ^H_U` keeps
equivalences, as the source shows.

See more: nikolaus-scholze-tc p.43
Catalogue: ht-con-geometric-fixed-points-as-a-functor-of-categories. -/
structure GeometricFixedPointsLocalization {G : Type u} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] (𝒰 : GUniverse G U) (H : Subgroup G) [H.Normal] (L : GenuineSpectra.{u} G)
    (L' : GenuineSpectra.{u} (G ⧸ H)) where
  isComplete : 𝒰.IsComplete
  /-- The functor `Φ^H : GSp → (G/H)Sp`. -/
  toFun : L.obj ⟶ L'.obj
  /-- `toFun` is induced by `Φ^H_U`, up to natural equivalence. -/
  toFun_loc : SSet.NatEquiv (L.loc ≫ toFun) (nerveMap (geometricFixedPoints 𝒰 H) ≫ L'.loc)

variable (𝒰 : GUniverse Circle U) (p : ℕ) [Fact p.Prime]

/-- The transformation.

That it is a stable equivalence of the underlying spectra, for a complete universe, is a theorem of
the source and isn't proved here. -/
def geometricFixedPointsComparison :
    cyclicGeometricFixedPoints 𝒰 p ⟶ laxGeometricFixedPoints 𝒰 p :=
  circleHom _ _ (hocolimShiftMap _ _ singleFamily (singleRep 𝒰 (cyclicToCircle p).range))

/-- The first of the two natural maps `Φ^{C_p} ⟶ Φ̃^{C_p}_{U,lax} ⟵ Φ^{C_p}_{U,lax}` of functors
`C_pSp^O ⥤ TSp^O` that compare the classical geometric fixed points, the functor
`(Φ^{C_p} X)ₙ = X(ℝⁿ ⊗ ρ)^{C_p}` with the trivial action of the circle, with their lax form over a
universe `U` of the circle: the inclusion of the term of the family without members.

The source has one map `Φ^{C_p} ⟶ Φ^{C_p}_{U,lax}`, on level `n` the inclusion of the term of `n`
copies of `ρ/ℝ`. But these inclusions agree with the structure maps and with the action of `O(n)`
only up to homotopy, and so are no map of orthogonal spectra. The two maps here follow Lemma II.2.11
of the source, which compares `Φ^{C_p}` and `Φ^{C_p}_U` in this way. That both are stable
equivalences of the underlying spectra, for a complete universe, is not shown here.

See more: nikolaus-scholze-tc p.95
Catalogue: ht-con-lax-symmetric-monoidal-comparison-transformation-from-classi. -/
def classicalGeometricFixedPointsComparison :
    fixedPointFunctor.{u} (pruferLevel p 1) ⋙ trivialCircle ⟶
      extendedGeometricFixedPoints 𝒰 p where
  app X := ⟨
    { hom := zeroTerm (cyclicToCircle p) (familyRep 𝒰 _) (emptyFamily _) X
      comm z := (Category.id_comp _).trans
        (zeroTerm_ρ (cyclicToCircle p) (familyRep 𝒰 _) (emptyFamily _) X z).symm }⟩
  naturality _ _ f := ObjectProperty.hom_ext _ <| Action.hom_ext _ _ <|
    zeroTerm_naturality (cyclicToCircle p) (familyRep 𝒰 _) (emptyFamily _) f

/-- The second of the two natural maps `Φ^{C_p} ⟶ Φ̃^{C_p}_{U,lax} ⟵ Φ^{C_p}_{U,lax}` that compare
the classical geometric fixed points with their lax form: the map of homotopy colimits of the maps
`X(ℝⁿ ⊕ ⊕ᵢ Vᵢ)^{C_p} → X((ℝⁿ ⊗ ρ) ⊕ ⊕ᵢ Vᵢ)^{C_p}` of the diagonal `ℝⁿ → ℝⁿ ⊗ ρ`.

See more: nikolaus-scholze-tc p.95
Catalogue: ht-con-lax-symmetric-monoidal-comparison-transformation-from-classi. -/
def laxGeometricFixedPointsComparison :
    laxGeometricFixedPoints 𝒰 p ⟶ extendedGeometricFixedPoints 𝒰 p :=
  circleHom _ _ (hocolimShiftChange _ (fixedToGeometric _) _)

end OrthogonalSpectrum
