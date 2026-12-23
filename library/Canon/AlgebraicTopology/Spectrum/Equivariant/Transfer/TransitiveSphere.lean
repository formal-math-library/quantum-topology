import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer.TransitiveSphere.Spectra

/-!
# The morphisms of a representation that is transitive on the unit sphere

A faithful representation `V` of `G`, transitive on the unit sphere, presents the sphere as `G/H`.
This gives morphisms between the semifree orthogonal spectra of `V` and of the representation of
`H` on the orthogonal complement of a unit vector.
-/

open ComplementaryLemmas OrthogonalEmbeddingSpace
open scoped OnePoint

noncomputable section

namespace OrthogonalSpectrum

/-- The morphisms of a representation `V` of `G` that is faithful and transitive on the unit sphere,
for a unit vector `v` with stabilizer `H` and orthogonal complement `L`:
* the based map `r : S^V → O(L, V)/H = F_{H,L}(V)`, `g t v ↦ g ((t² - 1)/t · v, incl)·H`;
* `T : Σ^∞_+ L_{G,V} ⟶ F_{H,L}`, the adjoint of `r`;
* `i : F_{H,L} ⟶ sh F_{G,V}`, the adjoint of the point `ψ⁻¹·G` of `O(V, L ⊕ ℝ)/G`, for the isometry
  `ψ : L ⊕ ℝ ≅ V`, `(x, t) ↦ x + t v`;
* `a : F_{G,V} ⟶ Σ^∞_+ L_{G,V}`, the adjoint of the point `0 ∧ Id·G` of `S^V ∧ (L(V, V)/G)₊`.

These conditions determine the four maps.

See more: standard textbooks
See more: schwede-global-homotopy-theory p.442
Convention: `G` may be any topological group (in the source a compact Lie group), `L` is the orthogonal complement, not identified with the tangent space of `G/H`, and the spectra are coordinate-free: they have a value at every finite-dimensional inner product space. -/
structure TransitiveSphereMorphisms {G : Type} [Group G] [TopologicalSpace G]
    (V : GInnerProductSpace.{0, 0} G) (v : Metric.sphere (0 : V) 1) where
  /-- `G` acts faithfully on `V`. -/
  faithful : Function.Injective V.act
  /-- `G` acts transitively on the unit sphere of `V`. -/
  transitive : ∀ w : V, ‖w‖ = 1 → ∃ g, V.act g v = w
  /-- The map `r : S^V → O(L, V)/H`. -/
  r : C(OnePoint V, SemifreeLevel V (complementRep V v).act)
  /-- `r(g t v) = g ((t² - 1)/t · v, incl)·H`. As `r` is continuous, it sends `0` and `∞` to the
  base point. -/
  r_smul : ∀ g (t : ℝ), 0 < t →
    r (V.act g (t • (v : V)) : V) = Quot.mk _ (OnePoint.some (radialPoint v g ((t ^ 2 - 1) / t)))
  /-- The morphism `T : Σ^∞_+ L_{G,V} ⟶ F_{H,L}`. -/
  T : embeddingSuspension (V := ⟨V⟩) V.act ⟶
    semifreeLevelSpectrum (V := ⟨complement V v⟩) (complementRep V v).act
  /-- `T` is adjoint to `r`. -/
  T_suspensionPoint : ∀ w, T.f ⟨V⟩ (suspensionPoint V.act w) = r w
  /-- The morphism `i : F_{H,L} ⟶ sh F_{G,V}`. -/
  i : semifreeLevelSpectrum (V := ⟨complement V v⟩) (complementRep V v).act ⟶
    shift ⟨ℝ⟩ (semifreeLevelSpectrum (V := ⟨V⟩) V.act)
  /-- `i` is adjoint to the `H`-fixed point `ψ⁻¹·G`. -/
  i_unit : i.f ⟨complement V v⟩ (SemifreeLevel.unit _) = psiPoint v
  /-- The morphism `a : F_{G,V} ⟶ Σ^∞_+ L_{G,V}`. -/
  a : semifreeLevelSpectrum (V := ⟨V⟩) V.act ⟶ embeddingSuspension (V := ⟨V⟩) V.act
  /-- `a` is adjoint to the `G`-fixed point `0 ∧ Id·G`. -/
  a_unit : a.f ⟨V⟩ (SemifreeLevel.unit V.act) = suspensionPoint V.act (0 : V)

end OrthogonalSpectrum
