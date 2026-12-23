import Canon.AlgebraicTopology.TQFT.Riemannian.Hamiltonian
import Canon.Geometry.Manifold.ChernSimons.Functional

open Set Filter Topology
open scoped Manifold ContDiff MatrixGroups

universe u v

section Projective

variable {X : Type*} [TopologicalSpace X]

/-- A set `A` of coordinate neighbourhoods `(U_α, z_α)` of `X` is a projective atlas if the sources
cover `X` and every transition function `z_α ∘ z_β⁻¹` agrees, near each point of its domain
`z_β(U_α ∩ U_β)`, with a Möbius transformation `z ↦ (az + b)/(cz + d)` of some element of
`SL(2, ℂ)`. The element may differ between components of an overlap; since a transition function
is continuous on its open domain, it never agrees near a point with a Möbius map having its pole
there, so the value `0` of the quotient at the pole plays no role.
See more: Dijkgraaf, A Geometrical Approach to Two-Dimensional Conformal Field Theory, p. 139, prose.
See more: Frenkel, Langlands Correspondence for Loop Groups, §4.1.1, p. 102, prose (unnumbered).
Catalogue: qt-def-projective-structure. -/
def IsProjectiveAtlas (A : Set (OpenPartialHomeomorph X ℂ)) : Prop :=
  (∀ x : X, ∃ e ∈ A, x ∈ e.source) ∧
    ∀ e ∈ A, ∀ e' ∈ A, ∀ w ∈ (e'.symm.trans e).source,
      ∃ g : SL(2, ℂ), (e'.symm.trans e) =ᶠ[𝓝 w] fun z => (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)

variable (X) [ChartedSpace ℂ X]

/-- A projective atlas on the Riemann surface `X`: a projective atlas whose charts are compatible
with the complex structure of `X`, i.e. lie in its maximal holomorphic (analytic) atlas.
See more: Dijkgraaf, A Geometrical Approach to Two-Dimensional Conformal Field Theory, p. 139, prose.
See more: Frenkel, Langlands Correspondence for Loop Groups, §4.1.1, p. 102, prose (unnumbered).
Catalogue: qt-def-projective-structure. -/
structure ProjectiveAtlas where
  /-- The coordinate neighbourhoods of the covering. -/
  charts : Set (OpenPartialHomeomorph X ℂ)
  /-- Every chart is a holomorphic chart of `X`. -/
  subset_maximalAtlas : charts ⊆ IsManifold.maximalAtlas 𝓘(ℂ) ω X
  /-- The charts cover `X` and have Möbius transition functions. -/
  isProjectiveAtlas : IsProjectiveAtlas charts

variable {X}

/-- Two projective atlases are equivalent if their union is again a projective atlas.
See more: Dijkgraaf, A Geometrical Approach to Two-Dimensional Conformal Field Theory, p. 139, prose.
See more: Frenkel, Langlands Correspondence for Loop Groups, §4.1.1, p. 102, prose (unnumbered).
Catalogue: qt-def-projective-structure. -/
def ProjectiveAtlas.Equivalent (A B : ProjectiveAtlas X) : Prop :=
  IsProjectiveAtlas (A.charts ∪ B.charts)

variable (X) in
/-- A projective structure on the Riemann surface `X`: a class of projective atlases under
`ProjectiveAtlas.Equivalent` (the quotient is by the relation itself, `Quot`).
See more: Dijkgraaf, A Geometrical Approach to Two-Dimensional Conformal Field Theory, p. 139, prose.
See more: Frenkel, Langlands Correspondence for Loop Groups, §4.1.1, p. 102, prose (unnumbered).
Catalogue: qt-def-projective-structure. -/
def ProjectiveStructure : Type _ :=
  Quot (ProjectiveAtlas.Equivalent (X := X))

/-- The projective structure of a projective atlas: its class.
See more: Dijkgraaf, A Geometrical Approach to Two-Dimensional Conformal Field Theory, p. 139, prose.
See more: Frenkel, Langlands Correspondence for Loop Groups, §4.1.1, p. 102, prose (unnumbered).
Catalogue: qt-def-projective-structure. -/
def ProjectiveAtlas.projectiveStructure (A : ProjectiveAtlas X) : ProjectiveStructure X :=
  Quot.mk _ A

end Projective

/-- A topological action for strings in `M`: for every worldsheet `Σ` (a compact Hausdorff
oriented smooth surface, possibly with boundary) and map `X : Σ → M`, a value `I(X) ∈ ℝ/ℤ`, which
does not change when `X` is deformed with its values on `∂Σ` fixed, is additive over oriented
disjoint unions `Σ'' = i(Σ) ⊔ i'(Σ')`, and (ii) vanishes when `Σ` is closed, is the oriented
boundary of a compact Hausdorff oriented 3-manifold `Y` (induced orientation, outward normal first)
and `X` extends to `X̂ : Y → M`. So on a closed worldsheet `I(X)` depends only on the homotopy class
of `X`; on a worldsheet with boundary it may also depend on the boundary values, as the integral of
the pull-back of a closed 2-form does.
See more: Dijkgraaf–Witten, Topological gauge theories and group cohomology, p. 55, prose.
Catalogue: qt-def-topological-action-for-string-worldsheets-mapping-into-a-man. -/
structure WorldsheetTopologicalAction (M : Type v) [TopologicalSpace M] where
  /-- The value `I(X)` of a map `X` from the oriented worldsheet `(S, o)`. -/
  toFun (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : HQFT.ManifoldOrientation (𝓡∂ 2) S) : C(S, M) → AddCircle (1 : ℝ)
  /-- `I(X)` depends only on the homotopy class of `X` relative to the boundary. -/
  homotopic (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : HQFT.ManifoldOrientation (𝓡∂ 2) S) (X X' : C(S, M)) :
    X.HomotopicRel X' ((𝓡∂ 2).boundary S) → toFun S o X = toFun S o X'
  /-- Additivity: `I(Σ ⊔ Σ') = I(Σ) + I(Σ')` for `Σ''` the oriented disjoint union of the images
  of orientation preserving open embeddings `i`, `i'`. -/
  add (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : HQFT.ManifoldOrientation (𝓡∂ 2) S)
    (S' : Type u) [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
    (o' : HQFT.ManifoldOrientation (𝓡∂ 2) S')
    (S'' : Type u) [TopologicalSpace S''] [T2Space S''] [CompactSpace S'']
    [ChartedSpace (EuclideanHalfSpace 2) S''] [IsManifold (𝓡∂ 2) ∞ S'']
    (o'' : HQFT.ManifoldOrientation (𝓡∂ 2) S'')
    (i : C(S, S'')) (i' : C(S', S'')) (X'' : C(S'', M)) :
    IsOpenEmbedding i → IsOpenEmbedding i' → o.IsPreserving o'' i → o'.IsPreserving o'' i' →
      IsCompl (range i) (range i') →
        toFun S'' o'' X'' = toFun S o (X''.comp i) + toFun S' o' (X''.comp i')
  /-- Axiom (ii): `I(X) = 0` when `Σ` is closed, `j` identifies it with `∂Y` carrying the induced
  orientation, and `X = X̂ ∘ j`. -/
  eq_zero (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : HQFT.ManifoldOrientation (𝓡∂ 2) S) (X : C(S, M))
    (Y : Type u) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    (oY : HQFT.ManifoldOrientation (𝓡∂ 3) Y) (j : C(S, Y))
    (Xhat : C(Y, M)) : (𝓡∂ 2).boundary S = ∅ → IsEmbedding j → range j = (𝓡∂ 3).boundary Y →
      ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ j →
      (∀ x, 0 < (((oY.sign (j x) * o.sign x : ℤˣ) : ℤ) : ℝ) *
        HQFT.boundaryOrientationDet (n := 2) (mfderiv (𝓡∂ 2) (𝓡∂ 3) j x)) →
      Xhat.comp j = X → toFun S o X = 0

/-- (i) Two topological actions are equivalent if their difference depends only on the oriented
boundary data `(∂Σ, X|∂Σ)`, across worldsheets: whenever oriented worldsheets `(S₁, o₁)` and
`(S₂, o₂)` share a common collar, i.e. an oriented surface `C` with orientation preserving open
embeddings `c₁ : C → S₁`, `c₂ : C → S₂` carrying `∂C` onto `∂S₁` and onto `∂S₂`, and the maps agree
along it on the boundary (`X₁ ∘ c₁ = X₂ ∘ c₂` on `∂C`), the difference `I - I'` takes the same value
on `(S₁, o₁, X₁)` and on `(S₂, o₂, X₂)`. The difference is thus a functional of the boundary states
alone, which the source absorbs into their wave functions; in particular it vanishes on closed
worldsheets (take the empty collar and `S₂ = ∅`).
See more: Dijkgraaf–Witten, Topological gauge theories and group cohomology, p. 55, prose.
Catalogue: qt-def-topological-action-for-string-worldsheets-mapping-into-a-man. -/
def WorldsheetTopologicalAction.Equiv {M : Type v} [TopologicalSpace M]
    (I I' : WorldsheetTopologicalAction.{u} M) : Prop :=
  ∀ (S₁ : Type u) [TopologicalSpace S₁] [T2Space S₁] [CompactSpace S₁]
    [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁]
    (o₁ : HQFT.ManifoldOrientation (𝓡∂ 2) S₁) (X₁ : C(S₁, M))
    (S₂ : Type u) [TopologicalSpace S₂] [T2Space S₂] [CompactSpace S₂]
    [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂]
    (o₂ : HQFT.ManifoldOrientation (𝓡∂ 2) S₂) (X₂ : C(S₂, M))
    (C : Type u) [TopologicalSpace C] [ChartedSpace (EuclideanHalfSpace 2) C]
    [IsManifold (𝓡∂ 2) ∞ C] (oC : HQFT.ManifoldOrientation (𝓡∂ 2) C)
    (c₁ : C(C, S₁)) (c₂ : C(C, S₂)),
    IsOpenEmbedding c₁ → IsOpenEmbedding c₂ → oC.IsPreserving o₁ c₁ → oC.IsPreserving o₂ c₂ →
      c₁ '' (𝓡∂ 2).boundary C = (𝓡∂ 2).boundary S₁ →
      c₂ '' (𝓡∂ 2).boundary C = (𝓡∂ 2).boundary S₂ →
      (∀ b ∈ (𝓡∂ 2).boundary C, X₁ (c₁ b) = X₂ (c₂ b)) →
        I.toFun S₁ o₁ X₁ - I'.toFun S₁ o₁ X₁ = I.toFun S₂ o₂ X₂ - I'.toFun S₂ o₂ X₂
