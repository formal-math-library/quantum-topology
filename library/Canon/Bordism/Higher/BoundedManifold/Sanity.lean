import Canon.Bordism.Higher.BoundedManifold
import Canon.Bordism.Higher.ClosedManifold.Sanity
import Canon.Bordism.Higher.ColouredBoundary.Sanity
import Canon.HigherCat.ClosedValue
import Canon.Lemmas.Bordism.Higher.ColouredBoundaryCell
import Canon.Lemmas.Bordism.Higher.HalfCircleArc
import Canon.Lemmas.Bordism.Higher.ShiftEmbedding
import Canon.Lemmas.Bordism.Higher.EmbeddingUnique
import Canon.Lemmas.Bordism.Higher.StructureOrientation
import Canon.Lemmas.HigherCat.ClosedValue

/-!
# Tests for compact oriented manifolds with boundary as bordisms with coloured boundary

The manifold of a bordism with coloured boundary that is a compact manifold `W` is compact and
lies in the closed half-space; its coloured boundary is the image of the boundary of `W`, so
that it is empty exactly when `W` has no boundary; and all its faces, the source and the target
in each of the `n` directions, are empty.  The empty bordism is the empty manifold, and only a
bordism with no points is.  The orientation is determined by the embedding, frames that differ
by a reflection are no classifying pair, and the abstract manifold enters up to diffeomorphisms
that preserve the orientations.

An `SO(n)`-structure is an orientation: whatever classifying pair is taken, every smooth embedding
of a compact manifold onto the manifold of a bordism with coloured boundary, with the boundary on
the hyperplane, is that of exactly one orientation, the one in which the bases that the structure
sends to frames of the pair are positive.

A manifold without boundary is a bordism off the hyperplane: a closed oriented manifold
(`PBordStrGamma.IsClosedOrientedManifold`) is, as a bordism with empty coloured boundary, the
same manifold, and a manifold that is an included structured bordism has no boundary and is
that closed oriented manifold.  So the framed circle, moved off the hyperplane, is the unit
circle with its counterclockwise orientation.

A compact oriented 4-manifold with coloured boundary is a closed 4-morphism, closed on the
nose: it has unit faces (`HigherCat.closedCells.HasUnitFaces`), so that it is the cell under
the closed cell of dimension 4 on it, and a field theory on the bordisms with coloured boundary
has a value at it in the 4-fold loops at the unit of its target
(`HigherCat.symmMonoidalFun.IsLoopValue`), a scalar.

A manifold with boundary: the half of the framed circle of radius `1/8` in the half-space
`v ≥ 0`, whose coloured boundary consists of its two points on the hyperplane, is the unit
interval with its standard orientation, embedded by `s ↦ (sin (π s) / 8, 1/2 - cos (π s) / 8)`;
with the same embedding it is not the interval with the reversed orientation.  The half circle
is not the unit circle, which has no boundary, and not the empty manifold; the circle off the
hyperplane is not the unit interval, which has a boundary.  The two frames of the line
together are no classifying pair: for them the half circle is not the unit interval.
-/

namespace HigherBord

namespace BoundedManifoldSanity

open CategoryTheory Opposite Bundle Module
open scoped Manifold ContDiff Simplicial

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌}
  {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W] [CompactSpace W]
  {o : Manifold.Orientation (𝓡∂ n) W}

section Embedding

variable {P : Type} {φ : P → OrthonormalFrameB n E}

/-! ### Embeddings: compactness, the boundary and the faces -/

omit [T2Space W] [SecondCountableTopology W] in
/-- The manifold of a bordism with coloured boundary in which a compact manifold is embedded is
compact. -/
theorem isCompact_support_of_isEmbedding {r : ℕ} {j : W → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j) :
    IsCompact (GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0)) := by
  obtain ⟨hj, -, -, hrange, -⟩ := h
  rw [hrange]
  refine isCompact_range ?_
  have h1 : Continuous fun w => (j w).1 := continuous_fst.comp hj.continuous
  have h2 : Continuous fun w => (j w).2 := continuous_snd.comp hj.continuous
  exact ((ClosedManifoldSanity.continuous_extendZero r).comp h1).prodMk
    (h2.prodMk continuous_const)

omit [T2Space W] [SecondCountableTopology W] [CompactSpace W] in
/-- Only a bordism with no points has an empty manifold embedded in it, and only an empty
manifold is embedded in a bordism with no points. -/
theorem nonempty_iff_of_isEmbedding {r : ℕ} {j : W → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j) :
    Nonempty W ↔ (p.1.2 0).Nonempty := by
  obtain ⟨-, -, -, hrange, -⟩ := h
  constructor
  · rintro ⟨w⟩
    have hw : Total.toInf ((j w).1, (j w).2, ExtSimplex.vertex 0) ∈
        GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) := hrange ▸ Set.mem_range_self w
    obtain ⟨z, hz, -⟩ := hw
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    have hz' : z.1.1 ∈ GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) := ⟨z, hz, rfl⟩
    rw [hrange] at hz'
    obtain ⟨w, -⟩ := hz'
    exact ⟨w⟩

omit [T2Space W] [SecondCountableTopology W] [CompactSpace W] in
/-- An embedded manifold lies in the closed half-space: the first coordinate in `ℝ^∞` of every
point of the image is not negative. -/
theorem zero_le_of_isEmbedding {r : ℕ} {j : W → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j) (w : W) :
    0 ≤ extendZero r (j w).1 0 := by
  obtain ⟨-, -, -, hrange, -⟩ := h
  have hw : Total.toInf ((j w).1, (j w).2, ExtSimplex.vertex 0) ∈
      GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) := hrange ▸ Set.mem_range_self w
  obtain ⟨z, hz, hzw⟩ := hw
  have h0 := ColouredBoundarySanity.zero_le_of_mem p 0 hz
  have h1 : z.1.1.1 0 = extendZero r (j w).1 0 := congrArg (fun y : TotalInf n 0 => y.1 0) hzw
  rwa [h1] at h0

omit [T2Space W] [SecondCountableTopology W] [CompactSpace W] in
/-- The coloured boundary is the boundary: the part on the hyperplane of the manifold of a
bordism in which `W` is embedded is the image of the boundary of `W`. -/
theorem support_colouredBoundary_of_isEmbedding {r : ℕ} {j : W → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j) :
    GraphInf.support (EuclideanSpace ℝ (Fin n)) E (StableBdryTuple.colouredBoundary p 0) =
      (fun w => Total.toInf ((j w).1, (j w).2, ExtSimplex.vertex 0)) '' (𝓡∂ n).boundary W := by
  obtain ⟨-, -, -, hrange, hbd, -⟩ := h
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
    have hz' : z.1.1 ∈ GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) := ⟨z, hz, rfl⟩
    rw [hrange] at hz'
    obtain ⟨w, hw⟩ := hz'
    refine ⟨w, (hbd w).2 ?_, hw⟩
    have h1 : extendZero r (j w).1 0 = z.1.1.1 0 := congrArg (fun y : TotalInf n 0 => y.1 0) hw
    rw [h1]
    exact hz0
  · rintro ⟨w, hw, rfl⟩
    have hw' : Total.toInf ((j w).1, (j w).2, ExtSimplex.vertex 0) ∈
        GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) := hrange ▸ Set.mem_range_self w
    obtain ⟨z, hz, hzw⟩ := hw'
    refine ⟨z, ⟨hz, ?_⟩, hzw⟩
    have h1 : z.1.1.1 0 = extendZero r (j w).1 0 := congrArg (fun y : TotalInf n 0 => y.1 0) hzw
    show z.1.1.1 0 = 0
    rw [h1]
    exact (hbd w).1 hw

omit [T2Space W] [SecondCountableTopology W] [CompactSpace W] in
/-- The coloured boundary of a bordism in which `W` is embedded is empty exactly when `W` has
no boundary points. -/
theorem colouredBoundary_eq_empty_iff_of_isEmbedding {r : ℕ}
    {j : W → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j) :
    StableBdryTuple.colouredBoundary p 0 = ∅ ↔ (𝓡∂ n).boundary W = ∅ := by
  have key := support_colouredBoundary_of_isEmbedding h
  constructor
  · intro h0
    rw [h0] at key
    have h1 : GraphInf.support (EuclideanSpace ℝ (Fin n)) E
        (∅ : Set (GraphInf (EuclideanSpace ℝ (Fin n)) E n 0)) = ∅ := Set.image_empty _
    rw [h1] at key
    exact Set.image_eq_empty.1 key.symm
  · intro h0
    rw [h0, Set.image_empty] at key
    exact Set.image_eq_empty.1 key

omit [T2Space W] [SecondCountableTopology W] [CompactSpace W] in
/-- All faces of a bordism in which a manifold is embedded between the intervals are empty:
when the intervals are selected along maps one of which is constant, so that in one direction
only the first or only the second interval is kept, nothing of the bordism remains. -/
theorem reindex_eq_empty_of_isEmbedding {r : ℕ} {j : W → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j) {k' : Fin n → ℕ}
    (g : ∀ i : Fin n, Fin (k' i + 1) →o Fin (1 + 1)) (i : Fin n) (c : Fin (1 + 1))
    (hg : ∀ a, g i a = c) :
    (StableBdryTuple.reindex g
      (p : StableBdryTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 1) 0)).1.2 0 = ∅ := by
  obtain ⟨-, -, -, hrange, -, hgap, -⟩ := h
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hz, hbox⟩
  have hz' : z.1.1 ∈ GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) := ⟨z, hz, rfl⟩
  rw [hrange] at hz'
  obtain ⟨w, hw⟩ := hz'
  have hbox' := hbox i
  rw [← hw] at hbox'
  have h1 : (p.1.1 i).a c (ExtSimplex.vertex 0) < (j w).2 i := by
    have h : (p.1.1 i).a (g i 0) (ExtSimplex.vertex 0) < (j w).2 i := hbox'.1
    rwa [hg] at h
  have h2 : (j w).2 i < (p.1.1 i).b c (ExtSimplex.vertex 0) := by
    have h : (j w).2 i < (p.1.1 i).b (g i (Fin.last (k' i))) (ExtSimplex.vertex 0) := hbox'.2
    rwa [hg] at h
  have h3 := hgap w i
  have hc : c = 0 ∨ c = 1 := by
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hc with rfl | rfl
  · exact absurd h2 (not_lt.2 h3.1.le)
  · exact absurd h1 (not_lt.2 h3.2.le)

/-! ### Embeddings: the orientation -/

omit [T2Space W] [SecondCountableTopology W] [CompactSpace W] in
/-- The orientation is determined by the embedding: when any two frames of `φ` over one point of
`X` differ by a rotation, a map that embeds `W` as the bordism `p` for two orientations of `W`
does so for one orientation only. -/
theorem orientation_eq_of_isEmbedding
    (hφ : ∀ q q', (φ q).proj = (φ q').proj → ∃ g : Matrix.orthogonalGroup (Fin n) ℝ,
      (g : Matrix (Fin n) (Fin n) ℝ).det = 1 ∧ φ q' = g • φ q)
    {o' : Manifold.Orientation (𝓡∂ n) W} {r : ℕ} {j : W → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j)
    (h' : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o' j) : o = o' := by
  obtain ⟨-, -, -, -, -, -, hor⟩ := h
  obtain ⟨-, -, -, -, -, -, hor'⟩ := h'
  obtain ⟨q₀, -, hG⟩ := ColouredBoundarySanity.exists_eq_inter p
  obtain ⟨r₀, σ, hσ⟩ := PBordStrGamma.exists_strSimplex_graphInf_eq q₀
  refine Manifold.Orientation.ext fun w => ?_
  obtain ⟨b, q, hb, hfr⟩ := hor w
  obtain ⟨b', q', hb', hfr'⟩ := hor' w
  rw [← hb, ← hb']
  have hmap : b.map (LinearEquiv.refl ℝ (TangentSpace (𝓡∂ n) w)) = b :=
    DFunLike.ext _ _ fun i => by simp
  rw [← hmap]
  refine σ.orientation_map_eq_of_mem_graphInf hφ b b' (LinearEquiv.refl ℝ _)
    ((extendZeroProd r n).comp
      (show TangentSpace (𝓡∂ n) w →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ) from
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j w).toLinearMap))
    (y := Total.toInf ((j w).1, (j w).2, ExtSimplex.vertex 0)) (q := q) (q' := q')
    (fun i => ?_) (fun i => ?_)
  · rw [hσ]
    have h1 := hfr i
    rw [hG 0] at h1
    exact h1.1
  · rw [hσ]
    have h1 := hfr' i
    rw [hG 0] at h1
    exact h1.1

end Embedding

section Oriented

variable {Q : Type} [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle n E).TotalSpace}

/-! ### The classifying pair -/

/-- Frames that differ by a reflection are not those of a classifying pair of the rotation
group: if two of the frames `φ` over one point differ by an orthogonal matrix of determinant
`-1`, no bordism with coloured boundary is a compact oriented manifold for `pr` and `φ`. -/
theorem not_isOrientedManifold_of_reflection {q q' : Q}
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (hg : (g : Matrix (Fin n) (Fin n) ℝ).det = -1)
    (hq : φ q' = g • φ q) :
    ¬ PBordStrBdryGamma.IsOrientedManifold pr φ p W o := by
  rintro ⟨hφ, -⟩
  obtain ⟨h, hh, e⟩ := ClosedManifoldSanity.exists_rotate_eq hφ q q' (by rw [hq]; rfl)
  have hgh : h = g := OrthonormalFrameB.smul_left_injective (φ q) (e.symm.trans hq)
  rw [hgh, hg] at hh
  norm_num at hh

/-! ### Compactness, the boundary and the faces -/

/-- The manifold of a bordism with coloured boundary that is a compact manifold is compact. -/
theorem isCompact_support (h : PBordStrBdryGamma.IsOrientedManifold pr φ p W o) :
    IsCompact (GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0)) := by
  obtain ⟨-, r, j, hj⟩ := h
  exact isCompact_support_of_isEmbedding hj

/-- Only a bordism with no points is an empty manifold, and only an empty manifold is a bordism
with no points. -/
theorem nonempty_iff (h : PBordStrBdryGamma.IsOrientedManifold pr φ p W o) :
    Nonempty W ↔ (p.1.2 0).Nonempty := by
  obtain ⟨-, r, j, hj⟩ := h
  exact nonempty_iff_of_isEmbedding hj

/-- The coloured boundary of a bordism that is the manifold `W` is empty exactly when `W` has
no boundary. -/
theorem colouredBoundary_eq_empty_iff (h : PBordStrBdryGamma.IsOrientedManifold pr φ p W o) :
    StableBdryTuple.colouredBoundary p 0 = ∅ ↔ (𝓡∂ n).boundary W = ∅ := by
  obtain ⟨-, r, j, hj⟩ := h
  exact colouredBoundary_eq_empty_iff_of_isEmbedding hj

/-- A bordism that is a manifold with a boundary point has a point on the hyperplane. -/
theorem colouredBoundary_nonempty (h : PBordStrBdryGamma.IsOrientedManifold pr φ p W o) {w : W}
    (hw : (𝓡∂ n).IsBoundaryPoint w) : (StableBdryTuple.colouredBoundary p 0).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro h0
  have h1 := (colouredBoundary_eq_empty_iff h).1 h0
  have hw' : w ∈ (𝓡∂ n).boundary W := hw
  rw [h1] at hw'
  exact hw'

/-- All faces of a bordism that is a compact manifold with its whole boundary coloured are
empty: when the intervals are selected along maps one of which is constant, so that in one
direction only the first or only the second interval is kept, nothing of the bordism remains. -/
theorem reindex_eq_empty (h : PBordStrBdryGamma.IsOrientedManifold pr φ p W o)
    {k' : Fin n → ℕ} (g : ∀ i : Fin n, Fin (k' i + 1) →o Fin (1 + 1)) (i : Fin n)
    (c : Fin (1 + 1)) (hg : ∀ a, g i a = c) :
    (StableBdryTuple.reindex g
      (p : StableBdryTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 1) 0)).1.2 0 = ∅ := by
  obtain ⟨-, r, j, hj⟩ := h
  exact reindex_eq_empty_of_isEmbedding hj g i c hg

/-! ### The empty manifold -/

/-- A bordism with no points is the manifold with no points, whatever its orientation is taken
to be, for every classifying pair of the rotation group. -/
theorem isOrientedManifold_of_isEmpty [IsEmpty W]
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (hp : p.1.2 0 = ∅) : PBordStrBdryGamma.IsOrientedManifold pr φ p W o := by
  refine ⟨hφ, 0, fun w => isEmptyElim w, fun w => isEmptyElim w, fun w => isEmptyElim w,
    fun w => isEmptyElim w, ?_, fun w => isEmptyElim w, fun w => isEmptyElim w,
    fun w => isEmptyElim w⟩
  rw [hp, Set.range_eq_empty]
  exact Set.image_empty _

/-- A manifold with a point is not a bordism with no points. -/
theorem not_isOrientedManifold_of_eq_empty [Nonempty W] (hp : p.1.2 0 = ∅) :
    ¬ PBordStrBdryGamma.IsOrientedManifold pr φ p W o := fun h => by
  have h1 := (nonempty_iff h).1 inferInstance
  rw [hp] at h1
  exact Set.not_nonempty_empty h1

/-! ### The orientation is the one that the structure determines -/

omit [T2Space W] [SecondCountableTopology W] [CompactSpace W] in
/-- The `SO(n)`-structure determines the orientation: for a classifying pair of the rotation
group and a map `j` that embeds `W` with the orientation `o` as the bordism `p`, every basis of
a tangent space of `W` that the structure of `p` sends to a frame of the pair is positive for
`o`. -/
theorem orientation_eq_of_mem_graph
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {r : ℕ} {j : W → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j) (w : W)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡∂ n) w)) (q : Q)
    (hfr : ∀ i, ((Total.toInf ((j w).1, (j w).2, ExtSimplex.vertex 0),
          (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j w (b i)).1,
            (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j w (b i)).2)),
          (⟨OrthonormalFrameB.proj (φ q),
              OrthonormalFrameB.basis (φ q) (Fin.cast finrank_euclideanSpace_fin i)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 0) :
    b.orientation = o.toFun w := by
  obtain ⟨-, -, -, -, -, -, hor⟩ := h
  obtain ⟨q₀, -, hG⟩ := ColouredBoundarySanity.exists_eq_inter p
  obtain ⟨r₀, σ, hσ⟩ := PBordStrGamma.exists_strSimplex_graphInf_eq q₀
  obtain ⟨b₀, q', hb₀, hfr₀⟩ := hor w
  rw [← hb₀]
  have hmap : b.map (LinearEquiv.refl ℝ (TangentSpace (𝓡∂ n) w)) = b :=
    DFunLike.ext _ _ fun i => by simp
  rw [← hmap]
  refine σ.orientation_map_eq_of_mem_graphInf (ClosedManifoldSanity.exists_rotate_eq hφ) b b₀
    (LinearEquiv.refl ℝ _)
    ((extendZeroProd r n).comp
      (show TangentSpace (𝓡∂ n) w →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ) from
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j w).toLinearMap))
    (y := Total.toInf ((j w).1, (j w).2, ExtSimplex.vertex 0)) (q := q) (q' := q')
    (fun i => ?_) (fun i => ?_)
  · rw [hσ]
    have h1 := hfr i
    rw [hG 0] at h1
    exact h1.1
  · rw [hσ]
    have h1 := hfr₀ i
    rw [hG 0] at h1
    exact h1.1

omit [T2Space W] [SecondCountableTopology W] [CompactSpace W] in
/-- The `SO(n)`-structure of a bordism is an orientation of its manifold: when `j` satisfies
every condition on an embedding that does not mention the orientation, there is exactly one
orientation of `W` for which it is an embedding. -/
theorem existsUnique_orientation_isEmbedding
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {r : ℕ} {j : W → (Fin r → ℝ) × (Fin n → ℝ)}
    (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) (hinj : Function.Injective j)
    (hd : ∀ w, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j w))
    (hrange : GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) =
      Set.range (fun w => Total.toInf ((j w).1, (j w).2, ExtSimplex.vertex 0)))
    (hbd : ∀ w, (𝓡∂ n).IsBoundaryPoint w ↔ extendZero r (j w).1 0 = 0)
    (hgap : ∀ w i, (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (j w).2 i ∧
      (j w).2 i < (p.1.1 i).a 1 (ExtSimplex.vertex 0)) :
    ∃! o : Manifold.Orientation (𝓡∂ n) W,
      PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j := by
  obtain ⟨q₀, -, hG⟩ := ColouredBoundarySanity.exists_eq_inter p
  obtain ⟨r₀, σ, hσ⟩ := PBordStrGamma.exists_strSimplex_graphInf_eq q₀
  -- the points of `W` lie in the half-space and on the manifold of the simplex
  have hpt : ∀ w, 0 ≤ extendZero r (j w).1 0 ∧ ∃ x : σ.M,
      x.1.toInf = Total.toInf ((j w).1, (j w).2, ExtSimplex.vertex 0) := by
    intro w
    obtain ⟨z, hz, hzw⟩ : Total.toInf ((j w).1, (j w).2, ExtSimplex.vertex 0) ∈
        GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) := by
      rw [hrange]
      exact Set.mem_range_self w
    rw [hG 0] at hz
    obtain ⟨x, hx⟩ := σ.exists_toInf_eq_of_mem_graphInf (hσ ▸ hz.1)
    refine ⟨?_, x, hx.trans hzw⟩
    have h : z.1.1.1 0 = extendZero r (j w).1 0 := congrFun (congrArg Prod.fst hzw) 0
    rw [← h]
    exact hz.2
  -- the same embedding, in the space of the simplex
  have hpad : ∀ w, Total.toInf ((padProd r r₀ n (j w)).1, (padProd r r₀ n (j w)).2,
      (ExtSimplex.vertex 0 : ExtSimplex 0)) =
        Total.toInf ((j w).1, (j w).2, ExtSimplex.vertex 0) ∧
      ((padProd r r₀ n (j w)).1, (padProd r r₀ n (j w)).2, ExtSimplex.vertex 0) ∈ σ.M := by
    intro w
    obtain ⟨x, hx⟩ := (hpt w).2
    have hxw : x.1 = (x.1.1, x.1.2.1, ExtSimplex.vertex 0) :=
      Prod.ext rfl (Prod.ext rfl (ExtSimplex.eq_vertex_zero _))
    have hu : (x.1.1, x.1.2.1) = padProd r r₀ n (j w) :=
      eq_padProd_of_toInf_eq (s := ExtSimplex.vertex 0) (hxw ▸ hx)
    rw [← hu]
    exact ⟨hxw ▸ hx, hxw ▸ x.2⟩
  have hjd : ∀ w, MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j w :=
    hj.mdifferentiable (by simp)
  have hJ : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r₀ → ℝ) × (Fin n → ℝ)) ∞ (padProd r r₀ n ∘ j) :=
    (padProd r r₀ n).contMDiff.comp hj
  have hback : padProd r₀ r n ∘ (padProd r r₀ n ∘ j) = j := funext fun w =>
    (eq_padProd_of_toInf_eq (hpad w).1.symm).symm
  have hD : ∀ w v, padProd r₀ r n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r₀ → ℝ) × (Fin n → ℝ))
      (padProd r r₀ n ∘ j) w v) =
        mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j w v := fun w v => by
    rw [← mfderiv_padProd_comp r ((hJ.mdifferentiable (by simp)) w), hback]
  have hvec : ∀ w v, extendZero r₀ (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r₀ → ℝ) × (Fin n → ℝ))
      (padProd r r₀ n ∘ j) w v).1 =
        extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j w v).1 := by
    intro w v
    rcases le_total r r₀ with hr | hr
    · rw [mfderiv_padProd_comp r₀ (hjd w)]
      exact extendZero_padCLM hr _
    · rw [← hD w v]
      exact (extendZero_padCLM hr _).symm
  obtain ⟨o, ho⟩ := σ.exists_orientation_of_forall_mem hφ hJ
    (fun w a b hab => hd w (by rw [← hD, ← hD, hab])) fun w => (hpad w).2
  have hemb : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j := by
    refine ⟨hj, hinj, hd, hrange, hbd, hgap, fun w => ?_⟩
    obtain ⟨b, q, hb, hfr⟩ := ho w
    refine ⟨b, q, hb, fun i => ?_⟩
    rw [hG 0, ← hσ]
    refine ⟨?_, (hpt w).1⟩
    have h := hfr i
    simp only [Function.comp_apply] at h
    rw [hvec, (hpad w).1] at h
    rw [mfderiv_padProd_comp r₀ (hjd w)] at h
    exact h
  exact ⟨o, hemb, fun o' ho' =>
    orientation_eq_of_isEmbedding (ClosedManifoldSanity.exists_rotate_eq hφ) ho' hemb⟩

/-! ### Invariance under diffeomorphisms -/

/-- The abstract manifold enters only up to diffeomorphisms that preserve the orientations. -/
theorem isOrientedManifold_of_preserves {W' : Type} [TopologicalSpace W'] [T2Space W']
    [SecondCountableTopology W'] [ChartedSpace (EuclideanHalfSpace n) W']
    [IsManifold (𝓡∂ n) ∞ W'] [CompactSpace W']
    {o' : Manifold.Orientation (𝓡∂ n) W'} (Φ : W' ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ W) (hΦ : o'.Preserves o Φ)
    (h : PBordStrBdryGamma.IsOrientedManifold pr φ p W o) :
    PBordStrBdryGamma.IsOrientedManifold pr φ p W' o' := by
  obtain ⟨hφ, r, j, hj, hinj, hd, hrange, hbd, hgap, hor⟩ := h
  have hcomp : ∀ w', mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (j ∘ Φ) w' =
      (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (Φ w')).comp
        (mfderiv (𝓡∂ n) (𝓡∂ n) Φ w') := fun w' =>
    mfderiv_comp w' ((hj.mdifferentiable (by simp)) (Φ w'))
      ((Φ.contMDiff.mdifferentiable (by simp)) w')
  refine ⟨hφ, r, j ∘ Φ, hj.comp Φ.contMDiff, hinj.comp Φ.injective, fun w' => ?_, ?_,
    fun w' => ?_, fun w' i => hgap (Φ w') i, fun w' => ?_⟩
  · rw [hcomp]
    obtain ⟨A, hA, -⟩ := hΦ w'
    intro v w hvw
    refine A.injective ?_
    rw [hA, hA]
    exact hd (Φ w') hvw
  · rw [hrange]
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨Φ.symm w, by simp⟩
    · rintro ⟨w', rfl⟩
      exact ⟨Φ w', rfl⟩
  · exact ((Φ.isLocalDiffeomorph w').isBoundaryPoint_iff (by simp)).trans (hbd (Φ w'))
  · obtain ⟨b, q, hb, hfr⟩ := hor (Φ w')
    obtain ⟨A, hA, hAo⟩ := hΦ w'
    refine ⟨b.map A.symm, q, ?_, fun i => ?_⟩
    · have hc : finCongr A.finrank_eq = Equiv.refl _ := Equiv.ext fun i => Fin.ext rfl
      rw [hc] at hAo
      have hAo' : Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A (o'.toFun w') =
          o.toFun (Φ w') := by
        rw [← hAo]
        exact (DFunLike.congr_fun (Orientation.reindex_refl (R := ℝ)
          (M := TangentSpace (𝓡∂ n) (Φ w'))
          (ι := Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) _).symm
      rw [Basis.orientation_map, hb, ← hAo', ← Orientation.map_symm]
      exact Equiv.symm_apply_apply _ _
    · have hv : mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (j ∘ Φ) w' (b.map A.symm i) =
          mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (Φ w') (b i) := by
        rw [hcomp, ContinuousLinearMap.comp_apply, ← hA]
        simp
      rw [hv]
      exact hfr i

end Oriented

/-! ### Manifolds without boundary: the bordisms off the hyperplane -/

section Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] {oM : Manifold.Orientation (𝓡∂ n) M}
  {q : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌}

/-- An embedding of a manifold without boundary points as a structured bordism gives, with the
coordinate `1` put in front, an embedding as the included bordism, a bordism with empty
coloured boundary. -/
theorem isEmbedding_inclusion {P : Type} {φ : P → OrthonormalFrameB n E} {r : ℕ}
    {j : M → (Fin r → ℝ) × (Fin n → ℝ)} (hM : ∀ m : M, ¬ (𝓡∂ n).IsBoundaryPoint m)
    (h : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ q oM j) :
    PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ
      ((((PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin n)) E n n).app (1 : ℕ)).app
        (op fun _ : Fin n => SimplexCategory.mk 1)).app (op ⦋0⦌) q) oM (consProd 1 r n ∘ j) := by
  obtain ⟨hj, hinj, hd, hrange, hgap, hor⟩ := h
  have hjd : ∀ m, MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m := fun m =>
    (hj m).mdifferentiableAt (by simp)
  refine ⟨contMDiff_consProd_comp 1 hj, (consProd_injective 1 r n).comp hinj,
    fun m v w hvw => ?_, ?_, fun m => ?_, fun m i => hgap m i, fun m => ?_⟩
  · rw [mfderiv_consProd_comp 1 (hjd m), mfderiv_consProd_comp 1 (hjd m)] at hvw
    exact hd m (consCLM_injective r n hvw)
  · rw [ColouredBoundarySanity.support_inclusion q 0, hrange, ← Set.range_comp]
    congr 1
    funext m
    exact (toInf_consProd 1 r n (j m) _).symm
  · refine iff_of_false (hM m) ?_
    show ¬ extendZero (r + 1) (Fin.cons 1 (j m).1) 0 = 0
    rw [extendZero_cons, shiftInf_zero]
    exact one_ne_zero
  · obtain ⟨b, q', hb, hfr⟩ := hor m
    refine ⟨b, q', hb, fun i => ⟨_, hfr i, ?_⟩⟩
    rw [mfderiv_consProd_comp 1 (hjd m)]
    exact Prod.ext (Prod.ext (toInf_consProd 1 r n (j m) _).symm
      (extendZeroProd_consCLM r n _).symm) rfl

/-- An embedding of a manifold as an included structured bordism gives, with the first
coordinate forgotten, an embedding as the structured bordism, and the manifold has no boundary
points: the included bordism lies off the hyperplane. -/
theorem isEmbedding_of_inclusion {P : Type} {φ : P → OrthonormalFrameB n E} {r : ℕ}
    {J : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ
      ((((PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin n)) E n n).app (1 : ℕ)).app
        (op fun _ : Fin n => SimplexCategory.mk 1)).app (op ⦋0⦌) q) oM J) :
    PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ q oM (tailCLM r n ∘ J) ∧
      ∀ m : M, ¬ (𝓡∂ n).IsBoundaryPoint m := by
  obtain ⟨hJ, hinj, hd, hrange, hbd, hgap, hor⟩ := h
  have hJd : ∀ m, MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) J m := fun m =>
    (hJ m).mdifferentiableAt (by simp)
  -- the first coordinate of the image is `1`
  have h1 : ∀ m, extendZero r (J m).1 0 = 1 := fun m => by
    have hm : Total.toInf ((J m).1, (J m).2, ExtSimplex.vertex 0) ∈
        GraphInf.support (EuclideanSpace ℝ (Fin n)) E
          (((((PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin n)) E n n).app (1 : ℕ)).app
            (op fun _ : Fin n => SimplexCategory.mk 1)).app (op ⦋0⦌) q).1.2 0) :=
      hrange ▸ Set.mem_range_self m
    obtain ⟨z, hz, hzm⟩ := hm
    have h2 : z.1.1.1 0 = extendZero r (J m).1 0 := congrArg (fun y : TotalInf n 0 => y.1 0) hzm
    rw [← h2]
    exact ColouredBoundarySanity.eq_one_of_mem_inclusion q 0 hz
  have hto : ∀ m, Total.toInf ((J m).1, (J m).2, (ExtSimplex.vertex 0 : ExtSimplex 0)) =
      (shiftInf 1 (Total.toInf ((tailCLM r n (J m)).1, (tailCLM r n (J m)).2,
        (ExtSimplex.vertex 0 : ExtSimplex 0))).1,
        (Total.toInf ((tailCLM r n (J m)).1, (tailCLM r n (J m)).2,
          (ExtSimplex.vertex 0 : ExtSimplex 0))).2) := fun m =>
    Prod.ext (by rw [← h1 m]; exact (shiftInf_extendZero_tailCLM r n (J m)).symm) rfl
  -- the first coordinate of the differential is `0`
  have h0 : ∀ m (v : TangentSpace (𝓡∂ n) m),
      extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) J m v).1 0 = 0 := by
    intro m v
    have hc : headCLM r n ∘ J = fun _ => (1 : ℝ) := funext fun m => by
      rw [Function.comp_apply, headCLM_apply, h1 m]
    have h2 := mfderiv_clm_comp (headCLM r n) (hJd m) v
    rw [hc, mfderiv_const] at h2
    have h3 : headCLM r n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) J m v) = 0 :=
      h2.symm
    exact (headCLM_apply r n _).symm.trans h3
  have hshift : Function.Injective fun y : TotalInf n 0 => (shiftInf 1 y.1, y.2) := by
    intro y y' hyy'
    have h2 : (shiftInf 1 y.1, y.2) = (shiftInf 1 y'.1, y'.2) := hyy'
    exact Prod.ext (shiftInf_injective 1 (Prod.mk.inj h2).1) (Prod.mk.inj h2).2
  refine ⟨⟨(tailCLM r n).contMDiff.comp hJ,
    fun m m' hmm' => hinj (eq_of_tailCLM_eq (by rw [h1, h1]) hmm'),
    fun m v w hvw => hd m (eq_of_tailCLM_eq (by rw [h0, h0]) (by
      rw [← mfderiv_clm_comp _ (hJd m), ← mfderiv_clm_comp _ (hJd m)]
      exact hvw)), ?_, fun m i => hgap m i, fun m => ?_⟩, fun m hm => ?_⟩
  · have hs := ColouredBoundarySanity.support_inclusion q 0
    rw [hrange] at hs
    refine (Set.image_injective.2 hshift) ?_
    rw [← hs, ← Set.range_comp]
    congr 1
    funext m
    exact hto m
  · obtain ⟨b, q', hb, hfr⟩ := hor m
    refine ⟨b, q', hb, fun i => ?_⟩
    obtain ⟨z, hz, hzeq⟩ := hfr i
    have hz' : z = ((Total.toInf ((tailCLM r n (J m)).1, (tailCLM r n (J m)).2,
          (ExtSimplex.vertex 0 : ExtSimplex 0)),
        (extendZero r (tailCLM r n
            (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) J m (b i))).1,
          (tailCLM r n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) J m (b i))).2)),
        (⟨(φ q').proj, (φ q').basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin n)) E)) := by
      refine GraphInf.shift_injective 1 (hzeq.trans ?_)
      refine Prod.ext (Prod.ext (hto m) (Prod.ext ?_ rfl)) rfl
      show extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) J m (b i)).1 =
        shiftInf 0 (extendZero r (tailCLM r n
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) J m (b i))).1)
      rw [← h0 m (b i)]
      exact (shiftInf_extendZero_tailCLM r n _).symm
    rw [mfderiv_clm_comp _ (hJd m)]
    exact hz' ▸ hz
  · have h2 := (hbd m).1 hm
    rw [h1 m] at h2
    exact one_ne_zero h2

variable {Q : Type} [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle n E).TotalSpace}
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]

/-- A manifold that is an included structured bordism has no boundary. -/
theorem boundary_eq_empty_of_isOrientedManifold_inclusion
    (h : PBordStrBdryGamma.IsOrientedManifold pr φ
      ((((PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin n)) E n n).app (1 : ℕ)).app
        (op fun _ : Fin n => SimplexCategory.mk 1)).app (op ⦋0⦌) q) M oM) :
    (𝓡∂ n).boundary M = ∅ := by
  obtain ⟨-, r, J, hJ⟩ := h
  exact Set.eq_empty_of_forall_notMem fun m hm => (isEmbedding_of_inclusion hJ).2 m hm

/-- **A closed manifold is a manifold with empty boundary.**  For a manifold without boundary,
the included bordism, a structured bordism moved off the hyperplane, is the manifold as a
bordism with coloured boundary exactly when the structured bordism is the manifold as a closed
oriented manifold. -/
theorem isOrientedManifold_inclusion_iff [BoundarylessManifold (𝓡∂ n) M] :
    PBordStrBdryGamma.IsOrientedManifold pr φ
        ((((PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin n)) E n n).app (1 : ℕ)).app
          (op fun _ : Fin n => SimplexCategory.mk 1)).app (op ⦋0⦌) q) M oM ↔
      PBordStrGamma.IsClosedOrientedManifold pr φ q M oM := by
  constructor
  · rintro ⟨hφ, r, J, hJ⟩
    exact ⟨hφ, r, tailCLM r n ∘ J, (isEmbedding_of_inclusion hJ).1⟩
  · rintro ⟨hφ, r, j, hj⟩
    exact ⟨hφ, r + 1, consProd 1 r n ∘ j, isEmbedding_inclusion (fun m hm =>
      ((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint m).1 hm
        BoundarylessManifold.isInteriorPoint) hj⟩

end Closed

/-! ### Closed cells -/

section ClosedCell

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 4) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle 4 E).TotalSpace}
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌}
  {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W]
  {o : Manifold.Orientation (𝓡∂ 4) W}

/-- A compact oriented 4-manifold with its whole boundary coloured is a closed 4-morphism of
the bordisms with coloured boundary, an endomorphism of the iterated identities of the empty
bordism, and it is closed on the nose: all its faces being empty, the vertex `p` has unit
faces, the faces of the image of the cell of the unit part under it, the empty bordism over
its intervals. -/
theorem hasUnitFaces (h : PBordStrBdryGamma.IsOrientedManifold pr φ p W o) :
    HigherCat.closedCells.HasUnitFaces 4 (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (HigherCat.zeroIndex 0)
      ((((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).map
        (eqToHom (HigherCat.NUpleSimplicialSpace.loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p) :=
  PBordStrBdryGamma.haveSameFaces_map_map_of_faces_eq_empty _ E 4 p (fun _ ψ i hψ =>
    reindex_eq_empty h (fun i => (ψ i).toOrderHom) i ((ψ i).toOrderHom 0) fun a => hψ a 0)
    (HigherCat.SegalGamma.zeroHom (1 : ℕ))

/-- So the manifold is the cell under a closed cell of dimension 4 of the bordisms with
coloured boundary: under the closed cell on it, with constant paths. -/
theorem toCell_ofCell (h : PBordStrBdryGamma.IsOrientedManifold pr φ p W o) :
    (HigherCat.closedCells.toCell 4 (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
        (HigherCat.zeroIndex 0)).app (op ⦋0⦌)
        (HigherCat.closedCells.ofCell 4 (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
          (HigherCat.zeroIndex 0) _ (hasUnitFaces h)) =
      (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).map
        (eqToHom (HigherCat.NUpleSimplicialSpace.loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p :=
  HigherCat.closedCells.toCell_ofCell 4 _ _ _ (hasUnitFaces h)

/-- A field theory on the bordisms with coloured boundary has a value at a compact oriented
4-manifold with its whole boundary coloured, a scalar.  Let the target `A` have Kan complexes
as levels and weakly contractible levels of its unit part `A⟨0⟩`, and let `e` be an object of
the unit part.  Then some 4-fold loop at the image of `e` is the value, in the sense of
`HigherCat.symmMonoidalFun.IsLoopValue`, of the field theory `Z` at the manifold `p`. -/
theorem exists_isLoopValue {A : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} 4}
    (Z : (HigherCat.symmMonoidalFun
      (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) A).Obj)
    (kA : ∀ (m : HigherCat.SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, HigherCat.IsWeakEquivalence
      (SemiCartesianMonoidalCategory.toUnit ((A.obj (0 : ℕ)).obj M)))
    (e : (A.obj (0 : ℕ)).Obj) (h : PBordStrBdryGamma.IsOrientedManifold pr φ p W o) :
    ∃ ℓ : (HigherCat.NUpleSimplicialSpace.iteratedLooping 4 (A.obj (1 : ℕ))
        (HigherCat.gammaBase A e (1 : ℕ))).Obj,
      HigherCat.symmMonoidalFun.IsLoopValue 4 (n := 0) Z
        ((((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).map
          (eqToHom (HigherCat.NUpleSimplicialSpace.loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p)
        e ℓ :=
  HigherCat.symmMonoidalFun.exists_isLoopValue (k := 4) Z _ kA cA e (hasUnitFaces h)

end ClosedCell

/-! ### Example: the circle off the hyperplane -/

/-- A closed manifold as a bordism with coloured boundary: the framed circle, moved off the
hyperplane by the inclusion of the structured bordisms, is the unit circle of the complex plane
with its counterclockwise orientation, for the point with the standard frame of the line. -/
theorem isOrientedManifold_inclusion_circle :
    PBordStrBdryGamma.IsOrientedManifold (fun _ : PUnit => PUnit.unit)
      (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ))
      ((((PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).app (1 : ℕ)).app
          (op fun _ : Fin 1 => SimplexCategory.mk 1)).app (op ⦋0⦌) PBordStrGamma.circle)
      (Manifold.OverHalfSpace 1 Circle)
      (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation) :=
  isOrientedManifold_inclusion_iff.2 ClosedManifoldSanity.isClosedOrientedManifold_circle

/-- Non-example. The circle off the hyperplane is not the unit interval, with any orientation:
the interval has a boundary, and the included circle has no coloured boundary. -/
theorem not_isOrientedManifold_inclusion_circle_icc
    (o : Manifold.Orientation (𝓡∂ 1) (Set.Icc (0 : ℝ) 1)) :
    ¬ PBordStrBdryGamma.IsOrientedManifold (fun _ : PUnit => PUnit.unit)
      (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ))
      ((((PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).app (1 : ℕ)).app
          (op fun _ : Fin 1 => SimplexCategory.mk 1)).app (op ⦋0⦌) PBordStrGamma.circle)
      (Set.Icc (0 : ℝ) 1) o := fun h => by
  have h1 := boundary_eq_empty_of_isOrientedManifold_inclusion h
  rw [boundary_Icc] at h1
  exact (Set.insert_nonempty _ _).ne_empty h1

/-! ### Example: the half circle -/

/-- The map `s ↦ (sin (π s) / 8, 1/2 - cos (π s) / 8)` embeds the unit interval, with its
standard orientation, as the half of the framed circle in the half-space `v ≥ 0`: the two ends
of the interval go to the two points of the circle on the hyperplane, and the framing of the
circle sends the positive tangent vector `1/π` of the interval to the vector of the standard
frame of the line. -/
theorem isEmbedding_arcEmbedding :
    PBordStrBdryGamma.IsOrientedManifold.IsEmbedding
      (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ))
      PBordStrBdryGamma.halfCircle (Manifold.Orientation.icc 0 1) arcEmbedding := by
  refine ⟨contMDiff_arcEmbedding, injective_arcEmbedding, injective_mfderiv_arcEmbedding, ?_,
    isBoundaryPoint_iff_arcEmbedding, fun z i => ?_, fun z => ?_⟩
  · rw [PBordStrBdryGamma.support_halfCircle, ← range_arcEmbedding, ← Set.range_comp]
    rfl
  · rw [Fin.fin_one_eq_zero i]
    have h1 := Real.neg_one_le_cos (Real.pi * (z : ℝ))
    have h2 := Real.cos_le_one (Real.pi * (z : ℝ))
    constructor
    · show (1 / 4 : ℝ) < 1 / 2 - Real.cos (Real.pi * z) / 8
      linarith
    · show 1 / 2 - Real.cos (Real.pi * z) / 8 < (3 / 4 : ℝ)
      linarith
  · obtain ⟨b, hb, h⟩ := exists_basis_mem_graph_halfCircle z
    exact ⟨b, PUnit.unit, hb, h⟩

/-- **A manifold with boundary**: the half of the framed circle of radius `1/8` about
`(0, 1/2)` in the half-space `v ≥ 0`, with the intervals `[0, 1/4] ≤ [3/4, 1]` and the framing
by the counterclockwise unit tangent vector, is the unit interval with its standard
orientation, embedded by `s ↦ (sin (π s) / 8, 1/2 - cos (π s) / 8)`.  The classifying pair is
the point with the standard frame of the line. -/
theorem isOrientedManifold_halfCircle :
    PBordStrBdryGamma.IsOrientedManifold (fun _ : PUnit => PUnit.unit)
      (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ))
      PBordStrBdryGamma.halfCircle (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) :=
  ⟨ClosedManifoldSanity.isClassifyingReduction_line _, 1, arcEmbedding, isEmbedding_arcEmbedding⟩

/-- A manifold with boundary, in explicit terms: some framed one-dimensional bordism with
coloured boundary whose manifold is the part with `v ≥ 0` of the circle of radius `1/8` about
the point `(0, 1/2)` of the plane, and whose coloured boundary consists of the two points of
that circle on the hyperplane `v = 0`, at the heights `3/8` and `5/8`, is the unit interval
with its standard orientation, for the point with the standard frame of the line. -/
theorem exists_isOrientedManifold_halfCircle :
    ∃ p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).obj (1 : ℕ)).obj
        (op fun _ : Fin 1 => SimplexCategory.mk 1)) _⦋0⦌,
      GraphInf.support (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) (p.1.2 0) =
        Total.toInf '' {x | x ∈ circleSet ∧ 0 ≤ x.1 0} ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
          (StableBdryTuple.colouredBoundary p 0) =
        {(planePoint 0 (3 / 8)).toInf, (planePoint 0 (5 / 8)).toInf} ∧
      PBordStrBdryGamma.IsOrientedManifold (fun _ : PUnit => PUnit.unit)
        (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
          (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
          (EuclideanSpace.basisFun (Fin 1) ℝ))
        p (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) := by
  refine ⟨PBordStrBdryGamma.halfCircle, PBordStrBdryGamma.support_halfCircle, ?_,
    isOrientedManifold_halfCircle⟩
  rw [support_colouredBoundary_of_isEmbedding isEmbedding_arcEmbedding, boundary_Icc,
    Set.image_pair]
  have h0 : arcEmbedding ⊥ = ((fun _ => 0), (fun _ => 3 / 8)) := by
    show arcMap 0 = _
    refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)
    · show Real.sin (Real.pi * 0) / 8 = 0
      rw [mul_zero, Real.sin_zero, zero_div]
    · show 1 / 2 - Real.cos (Real.pi * 0) / 8 = 3 / 8
      rw [mul_zero, Real.cos_zero]
      norm_num
  have h1 : arcEmbedding ⊤ = ((fun _ => 0), (fun _ => 5 / 8)) := by
    show arcMap 1 = _
    refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)
    · show Real.sin (Real.pi * 1) / 8 = 0
      rw [mul_one, Real.sin_pi, zero_div]
    · show 1 / 2 - Real.cos (Real.pi * 1) / 8 = 5 / 8
      rw [mul_one, Real.cos_pi]
      norm_num
  rw [h0, h1]
  rfl

/-- The orientation matters: the same map does not embed the unit interval with the reversed
orientation as the half circle, whose framing runs from the lower to the upper end. -/
theorem not_isEmbedding_arcEmbedding_neg :
    ¬ PBordStrBdryGamma.IsOrientedManifold.IsEmbedding
      (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ))
      PBordStrBdryGamma.halfCircle (-Manifold.Orientation.icc 0 1) arcEmbedding := by
  intro h
  have h1 := orientation_eq_of_isEmbedding exists_rotate_eq_standardFrame
    isEmbedding_arcEmbedding h
  have h2 := congrArg (fun o => o.toFun (⊥ : Set.Icc (0 : ℝ) 1)) h1
  exact Module.Ray.ne_neg_self _ h2

/-- The two frames of the line together are no classifying pair of the rotation group: for
the two frames `e` and `-e`, which differ by a reflection, the half circle is not the unit
interval with its standard orientation, although the embedding satisfies all the conditions on
an embedding for these frames. -/
theorem not_isOrientedManifold_halfCircle_allFrames :
    ¬ PBordStrBdryGamma.IsOrientedManifold
      (fun _ : Matrix.orthogonalGroup (Fin 1) ℝ => PUnit.unit)
      (fun g : Matrix.orthogonalGroup (Fin 1) ℝ => (Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ)).rotate g)
      PBordStrBdryGamma.halfCircle (Set.Icc (0 : ℝ) 1) (Manifold.Orientation.icc 0 1) := by
  obtain ⟨g, hg⟩ := ClosedManifoldSanity.exists_det_eq_neg_one (n := 1)
  refine not_isOrientedManifold_of_reflection (q := 1) (q' := g) g⁻¹
    ((Matrix.det_transpose _).trans hg) ?_
  show OrthonormalFrameB.rotate g _ = g⁻¹ • OrthonormalFrameB.rotate 1 _
  rw [OrthonormalFrameB.one_rotate]
  exact OrthonormalFrameB.rotate_eq_smul g _

/-- Non-example. A manifold without boundary is no bordism with a point on the hyperplane. -/
theorem not_isOrientedManifold_of_boundaryless {n : ℕ} [NeZero n] {X Q : Type}
    [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q]
    {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    {pr : Q → X} {φ : Q → (orthonormalFrameBundle n E).TotalSpace}
    {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌}
    {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W] [CompactSpace W]
    [BoundarylessManifold (𝓡∂ n) W] {o : Manifold.Orientation (𝓡∂ n) W}
    (hp : (StableBdryTuple.colouredBoundary p 0).Nonempty) :
    ¬ PBordStrBdryGamma.IsOrientedManifold pr φ p W o := fun h => by
  rw [Set.nonempty_iff_ne_empty] at hp
  exact hp ((colouredBoundary_eq_empty_iff h).2
    (ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ n) (M := W)))

/-- The half circle has a point on the hyperplane: its lowest point. -/
theorem colouredBoundary_halfCircle_nonempty :
    (StableBdryTuple.colouredBoundary PBordStrBdryGamma.halfCircle 0).Nonempty := by
  have h0 : (0 : ℝ) ^ 2 + (3 / 8 - 1 / 2) ^ 2 = 1 / 64 := by norm_num
  have hx : ((planePoint 0 (3 / 8)).toInf).1 0 = 0 :=
    extendZero_one_zero (planePoint 0 (3 / 8)).1
  exact ⟨_, ⟨StrSimplex.zero_mem_graphInf_circle h0, hx.ge⟩, hx⟩

/-- Non-example. The half circle is not the unit circle, with any orientation: the circle has
no boundary, and the half circle has two points on the hyperplane. -/
theorem not_isOrientedManifold_halfCircle_circle
    (o : Manifold.Orientation (𝓡∂ 1) (Manifold.OverHalfSpace 1 Circle)) :
    ¬ PBordStrBdryGamma.IsOrientedManifold (fun _ : PUnit => PUnit.unit)
      (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ))
      PBordStrBdryGamma.halfCircle (Manifold.OverHalfSpace 1 Circle) o :=
  not_isOrientedManifold_of_boundaryless colouredBoundary_halfCircle_nonempty

/-- Non-example. No empty manifold is embedded as the half circle, by any map. -/
theorem not_isEmbedding_halfCircle_of_isEmpty (W : Type) [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 1) W] [IsManifold (𝓡∂ 1) ∞ W] [IsEmpty W]
    (o : Manifold.Orientation (𝓡∂ 1) W) (r : ℕ) (j : W → (Fin r → ℝ) × (Fin 1 → ℝ)) :
    ¬ PBordStrBdryGamma.IsOrientedManifold.IsEmbedding
      (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ))
      PBordStrBdryGamma.halfCircle o j := fun h => by
  obtain ⟨z, hz⟩ := colouredBoundary_halfCircle_nonempty
  exact (not_nonempty_iff.2 ‹IsEmpty W›) ((nonempty_iff_of_isEmbedding h).2 ⟨z, hz.1⟩)

end BoundedManifoldSanity

end HigherBord
