/-
Closed surfaces with a filling, and bordisms between them with a bounding 4-manifold.
-/
import Canon.Bordism.CornerMorphism
import Canon.Bordism.Empty
import Canon.Bordism.Ends
import Canon.Bordism.Higher.ColouredBoundary
import Canon.HigherCat.ClosedCellsGamma
import Canon.HigherCat.HoCat
import Canon.Manifold.Signature
import Canon.Topology.ClassifyingReduction
import Canon.Topology.RotationGroup

/-!
# Filled surfaces and filled cobordisms

A filling of a closed surface is a compact 3-manifold that it bounds.  A bordism between two
surfaces with fillings, together with the fillings, may bound a 4-manifold.  Surfaces with a
filling and bordisms with such a 4-manifold form the category on which a boundary condition for a
4-dimensional field theory gives a 3-dimensional one.

They are taken among the bordisms with coloured boundary of `HigherBord.PBordStrBdryGamma`, oriented
by a structure for the inclusion of `SO(4)` in `O(4)`.  A filling with its boundary coloured is a
closed 3-morphism there, and a bounding 4-manifold with coloured boundary is a morphism between two
of them.

## Main definitions

* `FurtherNotions.filledBord E`: the category of filled cobordisms, given by the closed 3-morphisms of
  the bordisms with coloured boundary and the 4-dimensional bordisms between them.
* `FurtherNotions.positiveFrames hφ c s t`: the oriented manifold of an object or an arrow `c` of these,
  cut at two heights, as a set of frames.
* `FurtherNotions.FilledSurface hφ`: the category of surfaces with a filling.
* `FurtherNotions.FilledCobordism f`: a 3-dimensional bordism between filled surfaces with a bounding
  4-manifold, whose class is the morphism `f`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open Bundle Module BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

/-- The space `ℝ^∞ × ℝ⁴` that contains the 4-dimensional bordisms. -/
abbrev Ambient : Type := (ℕ → ℝ) × (Fin 4 → ℝ)

/-- A point or vector of `ℝ^r × ℝ⁴` as one of `ℝ^∞ × ℝ⁴`, filled up with zeros. -/
def extend {r : ℕ} (x : (Fin r → ℝ) × (Fin 4 → ℝ)) : Ambient := (extendZero r x.1, x.2)

/-- The map `j` embeds the 3-manifold `N` with the orientation `o` as the part in `A` of an oriented
4-manifold in `ℝ^∞ × ℝ⁴`, which is given by the set `F` of its positive frames.  The orientation is
that of a boundary, for the side on which the coordinate `f` increases: some positive basis of `N`,
after a vector along which `f` decreases, is a positive frame.  In particular `j` is an
immersion. -/
def IsFace (F : Set (Ambient × (Fin 4 → Ambient))) (A : Set Ambient) (f : Ambient → ℝ) {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) {r : ℕ} (j : N → (Fin r → ℝ) × (Fin 4 → ℝ)) : Prop :=
  ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) ∞ j ∧ Function.Injective j ∧
    (Set.range fun x => extend (j x)) = A ∩ Prod.fst '' F ∧
    ∀ x, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) x))
      (ν : Ambient), b.orientation = o.toFun x ∧ f ν < 0 ∧
      (extend (j x), Fin.cons ν fun i => extend
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x
          (b (Fin.cast finrank_euclideanSpace_fin.symm i)))) ∈ F

/-- The map `j` identifies the compact oriented 4-manifold `W` with corners with an oriented
4-manifold in `ℝ^∞ × ℝ⁴`, which is given by the set `F` of its positive frames. -/
def IsWhole (F : Set (Ambient × (Fin 4 → Ambient))) (W : Bordism.CornerPiece) {r : ℕ}
    (j : W.carrier → (Fin r → ℝ) × (Fin 4 → ℝ)) : Prop :=
  CompactSpace W.carrier ∧ ContMDiff W.modelWithCorners 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) ∞ j ∧
    Function.Injective j ∧ (Set.range fun x => extend (j x)) = Prod.fst '' F ∧
    ∀ x, ∃ (b : Basis (Fin (finrank ℝ W.vectorSpace)) ℝ (TangentSpace W.modelWithCorners x))
      (h : finrank ℝ W.vectorSpace = 4), b.orientation = W.orientation.toFun x ∧
      (extend (j x), fun i => extend
        (mfderiv W.modelWithCorners 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x
          (b (Fin.cast h.symm i)))) ∈ F

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]

variable (E) in
/-- The symmetric monoidal **category of filled cobordisms**.  An object is a closed surface with a
compact 3-manifold that fills it: this 3-manifold, with the surface as its coloured boundary.  An
arrow is a bordism between two of the surfaces with a 4-manifold that it bounds together with the
two fillings: this 4-manifold, with the bordism as its coloured boundary.  These are the closed
3-morphisms among the bordisms with coloured boundary, and the bordisms between them: every surface
with a filling is an object and every object is one (`FurtherNotions.exists_filledSurface`,
`FurtherNotions.exists_filledSurface_cell_eq`), and so for the arrows between different heights
(`Supplements.exists_filledCobordism_of_pair`, `FurtherNotions.exists_filledCobordism_cell_eq`).
Every arrow is a composite of such arrows and isomorphisms
(`FurtherNotions.FilledSurface.induction_on_filledCobordism`).  Arrows that meet at an object glue in
exactly one way (`FurtherNotions.isPullback_filledBord`). Over `⟨m⟩` there are `m` of them side by side.

See more: haioun-wrt-boundary-crane-yetter p.36
Convention: a surface `Σ` with a filling `H` is `H` with `Σ = ∂H` coloured, and a cobordism `M` with a bounding `W` is `W` with `M` coloured; all have an `(X, E)`-structure; an (∞,1)-category, in which the source's morphisms are the classes of arrows. -/
def filledBord : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 :=
  closedCellsGamma 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}

/-- The **oriented manifold** of an object or an arrow `c` of `filledBord E`, as the set of its
points with their positive orthonormal frames.  Its points are those of the bordism under `c`, in
`ℝ^∞ × ℝ⁴`, whose last coordinate lies between two heights: the first divides the first interval of
`c` in the ratio `s` to `1 - s`, the second divides the last interval in the ratio `t` to `1 - t`.
The classifying pair `hφ` of `SO(4)` in `O(4)` singles out the positive frames of the vector bundle
`E`, and the positive frames of the bordism are those that its structure carries to them.  For an
object and `s = t = 1 / 2` they are those of a compact oriented 3-manifold, a slice
(`FurtherNotions.exists_isFace_positiveFrames`), and for an arrow those of a compact oriented 4-manifold
with corners (`FurtherNotions.exists_cornerManifold`).  The set determines the oriented manifold up to a
diffeomorphism that keeps the orientation and commutes with the embeddings
(`FurtherNotions.IsFace.exists_diffeomorph` for a slice, `FurtherNotions.IsWhole.exists_diffeomorph` for an
arrow).

See more: calaque-scheimbauer-infinity-n-cobordisms p.67
See more: calaque-scheimbauer-infinity-n-cobordisms p.69
Convention: the source's `F` cuts an object at `s = t = 1/2` and an arrow at `s = 1/3`, `t = 2/3`, here any `s` and `t`; an oriented manifold in `ℝ^∞ × ℝ⁴` is given by its points with their positive orthonormal frames, and not up to isomorphism; on a slice one vector of a frame leaves the slice. -/
def positiveFrames (_ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
      Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)
    {K : Fin 1 → SimplexCategory} (c : (((filledBord E).obj (1 : ℕ)).obj (op K)) _⦋0⦌) (s t : ℝ) :
    Set (Ambient × (Fin 4 → Ambient)) :=
  let p := (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
    K).app (op ⦋0⦌) c
  let height := fun i (t : ℝ) => (1 - t) * (p.1.1 3).a i (ExtSimplex.vertex 0) +
    t * (p.1.1 3).b i (ExtSimplex.vertex 0)
  {w | w.1.2 3 ∈ Set.Icc (height 0 s) (height (Fin.last _) t) ∧
    ∃ q : P, ∀ i, (((w.1.1, w.1.2, ExtSimplex.vertex 0), w.2 i),
      (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ p.1.2 0}

/-- A **filled surface**: a closed oriented surface with a filling, a compact oriented 3-manifold of
which it is the boundary.  The filling comes with its place among the bordisms with coloured
boundary: it is the slice of a closed 3-morphism there, with the surface as its coloured boundary.
Every filling has a place (`FurtherNotions.exists_filledSurface`), and the place does not matter: two
filled surfaces whose fillings are diffeomorphic, with their orientations, are isomorphic
(`FurtherNotions.FilledSurface.nonempty_iso_of_preserves`).

See more: haioun-wrt-boundary-crane-yetter p.36
Convention: an object `(Σ, H)` of the source with a place of the filling `H` in the model of the bordisms, which every `H` has; `H` is oriented as the incoming face of the 4-manifolds that start at it, outward normal first. -/
structure FilledSurface (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ) where
  /-- The surface. -/
  surface : ClosedOrientedManifold 2
  /-- The filling. -/
  filling : BordismB (ClosedOrientedManifold.empty 2) surface
  /-- The filling with its boundary coloured, as a closed 3-morphism. -/
  cell : ((filledBord E).obj (1 : ℕ)).Obj
  /-- The number of coordinates outside those of the bordism. -/
  dim : ℕ
  /-- The identification of the filling with the slice of the bordism. -/
  embedding : filling.carrier → (Fin dim → ℝ) × (Fin 4 → ℝ)
  /-- The slice of the bordism is the filling. -/
  isFace : IsFace (positiveFrames hφ cell (1 / 2) (1 / 2)) Set.univ (fun v => v.2 3)
    filling.orientation embedding

variable {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
  Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}

/-- The category of filled surfaces.  A morphism is the class of a 4-dimensional bordism with
coloured boundary from one filling to the other, and composition is gluing. -/
instance : Category (FilledSurface hφ) where
  Hom N₀ N₁ := (hoCat.mk N₀.cell : hoCat ((filledBord E).obj (1 : ℕ))) ⟶ hoCat.mk N₁.cell
  id N := 𝟙 (hoCat.mk N.cell : hoCat ((filledBord E).obj (1 : ℕ)))
  comp f g := CategoryStruct.comp (obj := hoCat ((filledBord E).obj (1 : ℕ))) f g

/-- A **filled cobordism**: a 3-dimensional bordism `M` between two filled surfaces with a bounding
4-manifold, a compact oriented manifold `W` with corners whose boundary consists of `M` and the two
fillings.  Composition is gluing: two filled cobordisms that meet at a filled surface have a union,
whose class is the composite of theirs
(`FurtherNotions.FilledCobordism.exists_positiveFrames_eq_union`).  Every such pair `(M, W)` gives one,
`Supplements.exists_filledCobordism_of_pair`, and every arrow between fillings at different
heights gives one, `FurtherNotions.exists_filledCobordism_cell_eq`.  With the isomorphisms they generate
the category of filled surfaces, `FurtherNotions.FilledSurface.induction_on_filledCobordism`.  With `M`
coloured `W` is a bordism between the fillings, and its class is the morphism `f`.

See more: haioun-wrt-boundary-crane-yetter p.36
Convention: `∂W = H₀ ∪ M ∪ −H₁` for the fillings `H₀`, `H₁`, outward normal first, where the source leaves the sign open; `W` lies in the model between `H₀` and `H₁`, so that a cylinder goes from a filled surface to a copy behind it; the signature, a field, is determined by `W`. -/
structure FilledCobordism {N₀ N₁ : FilledSurface hφ} (f : N₀ ⟶ N₁) where
  /-- The bordism between the two surfaces. -/
  bordism : BordismB N₀.surface N₁.surface
  /-- The bounding 4-manifold. -/
  bounding : Bordism.CornerPiece
  /-- The signature of the bounding 4-manifold. -/
  signature : ℤ
  /-- The bounding 4-manifold has this signature. -/
  isSignature : Manifold.IsSignature 1 bounding.manifold.orientation signature
  /-- The bounding 4-manifold with the bordism as its coloured boundary, as a morphism between
  closed 3-morphisms. -/
  cell : (((filledBord E).obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌
  /-- It starts at the first filling. -/
  source : edgeSource ((filledBord E).obj (1 : ℕ)).zeroSlice cell =
    ((filledBord E).obj (1 : ℕ)).objZero N₀.cell
  /-- It ends at the second filling. -/
  target : edgeTarget ((filledBord E).obj (1 : ℕ)).zeroSlice cell =
    ((filledBord E).obj (1 : ℕ)).objZero N₁.cell
  /-- Its class is the morphism. -/
  homOfEdge_eq : hoCat.homOfEdge cell source target = f
  /-- The number of coordinates outside those of the 4-manifold. -/
  dim : ℕ
  /-- The identification of the bounding 4-manifold with the part between the two fillings. -/
  boundingEmbedding : bounding.carrier → (Fin dim → ℝ) × (Fin 4 → ℝ)
  /-- The part between the two fillings is the bounding 4-manifold. -/
  isWhole : IsWhole (positiveFrames hφ cell (1 / 2) (1 / 2)) bounding boundingEmbedding
  /-- The identification of the bordism with the coloured boundary of this part. -/
  embedding : bordism.carrier → (Fin dim → ℝ) × (Fin 4 → ℝ)
  /-- The coloured boundary of this part is the bordism. -/
  isFace : IsFace (positiveFrames hφ cell (1 / 2) (1 / 2)) {y | y.1 0 = 0} (fun v => v.1 0)
    bordism.orientation embedding
  /-- The incoming end of the bordism is the boundary of the first filling. -/
  embedding_inEnd : ∀ x, extend (embedding (bordism.inEnd x)) =
    extend (N₀.embedding (N₀.filling.outEnd x))
  /-- The outgoing end of the bordism is the boundary of the second filling. -/
  embedding_outEnd : ∀ x, extend (embedding (bordism.outEnd x)) =
    extend (N₁.embedding (N₁.filling.outEnd x))

end FurtherNotions
