import Canon.Lemmas.Topology.OrthonormalFrameRotate
import Canon.Lemmas.Topology.PrincipalBundle
import Canon.Bordism.Higher.ClosedManifold
import Canon.Bordism.Higher.FrameRestriction
import Canon.Bordism.Higher.FramedPoint
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Tests for closed oriented manifolds as top-dimensional structured bordisms

The pair `(X, E)` of a closed oriented manifold is a classifying pair of the rotation group, so
that the frames over one point of `X` differ by rotations and never by a reflection.  The
manifold of a bordism that is a closed manifold is compact, and all its faces, the source and
the target in each of the `n` directions, are empty.  The empty bordism is the empty manifold,
and only a bordism with no points is; a cube, which fills the whole box spanned by its
intervals, is no closed manifold.  The abstract manifold enters up to diffeomorphisms that
preserve the orientations, and no further: the orientation is determined by the embedding, and
two closed oriented manifolds that are the same bordism are diffeomorphic as oriented manifolds.
The classifying pair enters through the orientation that its frames give to `E`: a second pair
over the same `(X, E)` whose frames are rotations of the first gives the same closed oriented
manifolds, and one whose frames are reflections of the first gives the manifolds with the
reversed orientations.  Frames closed under the whole orthogonal group orient nothing: an
embedding then carries every orientation.  A framing gives an orientation in every dimension:
a framed bordism that is an embedded manifold, with the structure that any frame of a
classifying pair makes of its framing, is that manifold with the orientation of the framing.

A closed manifold with a point: for the line the rotation group is trivial and the point, with
one frame, is a classifying pair; the framed circle of radius `1/8` in the plane is the unit
circle with its counterclockwise orientation for the standard frame of the line, with the same
embedding it is not the unit circle with its clockwise orientation, and for the opposite frame
it is the unit circle with its clockwise orientation; over every classifying pair of the
rotation group of the line, the framed circle with the structure of any frame of the pair is
the unit circle with its counterclockwise orientation.  The two frames of the line together are
no classifying pair, and neither is the point with one frame of the plane, whose structures are
the framings: no bordism is a closed oriented manifold for them.
-/

namespace HigherBord

namespace ClosedManifoldSanity

open CategoryTheory Opposite Bundle Module
open scoped Manifold ContDiff Simplicial

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌}
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] {o : Manifold.Orientation (𝓡∂ n) M}

/-- The empty bordism over given intervals, a vertex of the level `(1, …, 1)`: its single entry
has no points. -/
def emptyBordism (I : ∀ _ : Fin n, IntSimplex 1 0) :
    (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌ :=
  ⟨(I, fun _ => ∅), ⟨0, fun _ => by
    obtain ⟨τ, hI, hG⟩ := StrSimplex.exists_iUnion_graphInf (ι := Empty) (r := 0) (n := n)
      (F := EuclideanSpace ℝ (Fin n)) (E := E) I (fun β => β.elim) (fun β => β.elim)
      (fun β => β.elim)
    exact ⟨τ, hI, by simpa using hG⟩⟩, Subsingleton.pairwise⟩

section Embedding

variable {P : Type} {φ : P → OrthonormalFrameB n E}

/-! ### Embeddings: compactness and the faces -/

/-- Extending vectors of `ℝ^r` by zero is continuous. -/
theorem continuous_extendZero (r : ℕ) : Continuous (extendZero r) := by
  refine continuous_pi fun i => ?_
  unfold extendZero
  by_cases h : i < r
  · simp only [h, dite_true]
    exact continuous_apply _
  · simp only [h, dite_false]
    exact continuous_const

omit [T2Space M] [SecondCountableTopology M] [BoundarylessManifold (𝓡∂ n) M] in
/-- The manifold of a bordism in which a compact manifold is embedded is compact. -/
theorem isCompact_support_of_isEmbedding {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p o j) :
    IsCompact (GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0)) := by
  obtain ⟨hj, -, -, hrange, -⟩ := h
  rw [hrange]
  refine isCompact_range ?_
  have h1 : Continuous fun m => (j m).1 := continuous_fst.comp hj.continuous
  have h2 : Continuous fun m => (j m).2 := continuous_snd.comp hj.continuous
  exact ((continuous_extendZero r).comp h1).prodMk (h2.prodMk continuous_const)

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- Only a bordism with no points has an empty manifold embedded in it, and only an empty
manifold is embedded in a bordism with no points. -/
theorem nonempty_iff_of_isEmbedding {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p o j) :
    Nonempty M ↔ (p.1.2 0).Nonempty := by
  obtain ⟨-, -, -, hrange, -⟩ := h
  constructor
  · rintro ⟨m⟩
    have hm : Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0) ∈
        GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) := hrange ▸ Set.mem_range_self m
    obtain ⟨z, hz, -⟩ := hm
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    have hz' : z.1.1 ∈ GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) := ⟨z, hz, rfl⟩
    rw [hrange] at hz'
    obtain ⟨m, -⟩ := hz'
    exact ⟨m⟩

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- All faces of a bordism in which a manifold is embedded between the intervals are empty:
when the intervals are selected along maps one of which is constant, so that in one direction
only the first or only the second interval is kept, nothing of the bordism remains. -/
theorem reindex_eq_empty_of_isEmbedding {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p o j) {k' : Fin n → ℕ}
    (g : ∀ i : Fin n, Fin (k' i + 1) →o Fin (1 + 1)) (i : Fin n) (c : Fin (1 + 1))
    (hg : ∀ a, g i a = c) :
    (StableStrTuple.reindex g
      (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 1) 0)).1.2 0 = ∅ := by
  obtain ⟨-, -, -, hrange, hgap, -⟩ := h
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hz, hbox⟩
  have hz' : z.1.1 ∈ GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) := ⟨z, hz, rfl⟩
  rw [hrange] at hz'
  obtain ⟨m, hm⟩ := hz'
  have hbox' := hbox i
  rw [← hm] at hbox'
  have h1 : (p.1.1 i).a c (ExtSimplex.vertex 0) < (j m).2 i := by
    have h : (p.1.1 i).a (g i 0) (ExtSimplex.vertex 0) < (j m).2 i := hbox'.1
    rwa [hg] at h
  have h2 : (j m).2 i < (p.1.1 i).b c (ExtSimplex.vertex 0) := by
    have h : (j m).2 i < (p.1.1 i).b (g i (Fin.last (k' i))) (ExtSimplex.vertex 0) := hbox'.2
    rwa [hg] at h
  have h3 := hgap m i
  have hc : c = 0 ∨ c = 1 := by
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hc with rfl | rfl
  · exact absurd h2 (not_lt.2 h3.1.le)
  · exact absurd h1 (not_lt.2 h3.2.le)

/-! ### Embeddings: a cube is not closed -/

section Cube

/-- The cube spanned by given intervals, with the constant structure of a frame `b` over a point
`x`, as a vertex of the level `(1, …, 1)`: the `n`-fold identity of the point, whose manifold is
the whole box. -/
noncomputable def cube (I : ∀ _ : Fin n, IntSimplex 1 0) (x : X)
    (b : OrthonormalBasis (Fin n) ℝ (E x)) :
    (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌ :=
  ⟨(I, fun _ => (StrSimplex.box I x ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans
      b.repr.symm.toLinearEquiv)).graphInf), ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- No manifold is embedded between the intervals of a cube: the cube has points over the
first interval. -/
theorem not_isEmbedding_cube (I : ∀ _ : Fin n, IntSimplex 1 0) (x : X)
    (b : OrthonormalBasis (Fin n) ℝ (E x)) {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)} :
    ¬ PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ (cube I x b) o j := by
  rintro ⟨-, -, -, hrange, hgap, -⟩
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  let t : Fin n → ℝ := fun i => ((I i).a 0 s + (I i).b 0 s) / 2
  have hbox : (t, s) ∈ boxFamily I := fun i =>
    ⟨by have := (I i).lt 0 s; show (I i).a 0 s < ((I i).a 0 s + (I i).b 0 s) / 2; linarith,
      by
        have h1 := (I i).lt 0 s
        have h2 := (I i).b_mono 0 (Fin.last 1) (Fin.zero_le _) s
        show ((I i).a 0 s + (I i).b 0 s) / 2 < (I i).b (Fin.last 1) s
        linarith⟩
  have hmem : Total.toInf ((0 : Fin 0 → ℝ), t, s) ∈
      GraphInf.support (EuclideanSpace ℝ (Fin n)) E ((cube I x b).1.2 0) := by
    refine ⟨_, ⟨⟨(((0 : Fin 0 → ℝ), t, s), 0), hbox, Submodule.zero_mem _⟩, rfl⟩, rfl⟩
  rw [hrange] at hmem
  obtain ⟨m, hm⟩ := hmem
  have ht : (j m).2 = t := congrArg (fun y : TotalInf n 0 => y.2.1) hm
  have h0 := (hgap m 0).1
  rw [ht] at h0
  have h1 := (I 0).lt 0 s
  have h0' : (I 0).b 0 s < ((I 0).a 0 s + (I 0).b 0 s) / 2 := h0
  linarith

end Cube

/-! ### Embeddings: the frames -/

omit [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- Changing the frame by an orthogonal matrix.  If the structure of `p` sends a basis `b` of
the tangent space at a point to a frame, then it sends the basis `b' i = ∑ i', g i i' • b i'` to
the frame moved by the orthogonal matrix `g`; the new basis has the orientation of `b` when `g`
is a rotation and the opposite one when `g` is a reflection. -/
theorem exists_basis_rotate (g : Matrix.orthogonalGroup (Fin n) ℝ) {r : ℕ}
    {j : M → (Fin r → ℝ) × (Fin n → ℝ)} {m : M}
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡∂ n) m)) (q : P)
    (hfr : ∀ i, ((Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0),
          (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i)).1,
            (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i)).2)),
          (⟨(φ q).proj, (φ q).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 0) :
    ∃ b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡∂ n) m),
      ((g : Matrix (Fin n) (Fin n) ℝ).det = 1 → b'.orientation = b.orientation) ∧
      ((g : Matrix (Fin n) (Fin n) ℝ).det = -1 → b'.orientation = -b.orientation) ∧
      ∀ i, ((Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0),
          (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b' i)).1,
            (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b' i)).2)),
          (⟨(g • φ q).proj,
              (g • φ q).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 0 := by
  classical
  let c : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) ≃ Fin n :=
    finCongr finrank_euclideanSpace_fin
  let A : Matrix (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ :=
    ((g : Matrix (Fin n) (Fin n) ℝ).submatrix c c).transpose
  have hdet : A.det = (g : Matrix (Fin n) (Fin n) ℝ).det := by
    rw [Matrix.det_transpose, Matrix.det_submatrix_equiv_self]
  have hunit : IsUnit A.det := by
    rw [hdet]
    exact Matrix.UnitaryGroup.det_isUnit g
  let f : TangentSpace (𝓡∂ n) m ≃ₗ[ℝ] TangentSpace (𝓡∂ n) m := Matrix.toLinearEquiv b A hunit
  have hf : ∀ i, f (b i) = ∑ i', (g : Matrix (Fin n) (Fin n) ℝ) (c i) (c i') • b i' := fun i => by
    show Matrix.toLin b b A (b i) = _
    rw [Matrix.toLin_self]
    rfl
  have hdetf : LinearMap.det (f : TangentSpace (𝓡∂ n) m →ₗ[ℝ] TangentSpace (𝓡∂ n) m) =
      (g : Matrix (Fin n) (Fin n) ℝ).det := by
    show LinearMap.det (Matrix.toLin b b A) = _
    rw [LinearMap.det_toLin, hdet]
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) =
      finrank ℝ (TangentSpace (𝓡∂ n) m) := (finrank_eq_card_basis b).symm
  have hfin : FiniteDimensional ℝ (TangentSpace (𝓡∂ n) m) := Module.Finite.of_basis b
  refine ⟨b.map f, fun h1 => ?_, fun h1 => ?_, fun i => ?_⟩
  · rw [Basis.orientation_map]
    exact (Orientation.map_eq_iff_det_pos _ f hcard).2 (by rw [hdetf, h1]; exact one_pos)
  · rw [Basis.orientation_map]
    exact (Orientation.map_eq_neg_iff_det_neg _ f hcard).2 (by rw [hdetf, h1]; norm_num)
  · have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := ⟨c.symm 0⟩
    have key := StableStrTuple.sum_smul_mem_graph
      (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 1) 0) 0 hfr
      (fun i' => (g : Matrix (Fin n) (Fin n) ℝ) (c i) (c i'))
    let D : TangentSpace (𝓡∂ n) m →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
      mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m
    let L : TangentSpace (𝓡∂ n) m →ₗ[ℝ] (ℕ → ℝ) × (Fin n → ℝ) :=
      (extendZeroProd r n).comp D.toLinearMap
    have h1 : L (b.map f i) = ∑ i', (g : Matrix (Fin n) (Fin n) ℝ) (c i) (c i') • L (b i') := by
      rw [Basis.map_apply, hf, map_sum]
      simp only [map_smul]
    have h2 : rotateBasis g (φ q).basis (Fin.cast finrank_euclideanSpace_fin i) =
        ∑ i', (g : Matrix (Fin n) (Fin n) ℝ) (c i) (c i') •
          (φ q).basis (Fin.cast finrank_euclideanSpace_fin i') :=
      (rotateBasis_apply g (φ q).basis (c i)).trans
        (Equiv.sum_comp c fun a => (g : Matrix (Fin n) (Fin n) ℝ) (c i) a • (φ q).basis a).symm
    show ((Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0), L (b.map f i)),
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (φ q).proj
        (rotateBasis g (φ q).basis (Fin.cast finrank_euclideanSpace_fin i))) ∈ p.1.2 0
    rw [h1, h2]
    exact key

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- More frames, a weaker condition on an embedding: if every frame of `φ` is a frame of `φ'`,
a map that embeds `M` with the orientation `o` for the frames `φ` does so for `φ'`. -/
theorem isEmbedding_mono {P' : Type} {φ' : P' → OrthonormalFrameB n E}
    (hφ : ∀ q, ∃ q', φ' q' = φ q) {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p o j) :
    PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ' p o j := by
  obtain ⟨hj, hinj, hd, hrange, hgap, hor⟩ := h
  refine ⟨hj, hinj, hd, hrange, hgap, fun m => ?_⟩
  obtain ⟨b, q, hb, hfr⟩ := hor m
  obtain ⟨q', hq'⟩ := hφ q
  exact ⟨b, q', hb, fun i => by rw [hq']; exact hfr i⟩

/-- An orthogonal matrix of determinant `-1`: the reflection in the first coordinate. -/
theorem exists_det_eq_neg_one :
    ∃ g : Matrix.orthogonalGroup (Fin n) ℝ, (g : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  classical
  refine ⟨⟨Matrix.diagonal (Function.update 1 0 (-1)), ?_⟩, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : i = 0
    · subst hi
      simp
    · simp [Function.update_of_ne hi]
  · show (Matrix.diagonal (Function.update 1 0 (-1)) : Matrix (Fin n) (Fin n) ℝ).det = -1
    rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- No orientation of `E`, no orientation of `M`.  When the frames `φ` are closed under the
orthogonal group, for instance when they are all the orthonormal frames of `E`, a map that
embeds `M` with one orientation embeds it with every orientation: the conditions on the
embedding do not see the orientation, which is why the frames have to differ by rotations. -/
theorem isEmbedding_of_forall_rotate
    (hφ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) (q : P), ∃ q', φ q' = g • φ q)
    {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p o j)
    (o' : Manifold.Orientation (𝓡∂ n) M) :
    PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p o' j := by
  obtain ⟨hj, hinj, hd, hrange, hgap, hor⟩ := h
  refine ⟨hj, hinj, hd, hrange, hgap, fun m => ?_⟩
  obtain ⟨b, q, hb, hfr⟩ := hor m
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) =
      finrank ℝ (TangentSpace (𝓡∂ n) m) := (finrank_eq_card_basis b).symm
  have hfin : FiniteDimensional ℝ (TangentSpace (𝓡∂ n) m) := Module.Finite.of_basis b
  rcases Orientation.eq_or_eq_neg (o'.toFun m) (o.toFun m) hcard with h1 | h1
  · exact ⟨b, q, hb.trans h1.symm, hfr⟩
  · obtain ⟨g, hg⟩ := exists_det_eq_neg_one (n := n)
    obtain ⟨b', -, hb', hfr'⟩ := exists_basis_rotate g b q hfr
    obtain ⟨q', hq'⟩ := hφ g q
    refine ⟨b', q', ?_, ?_⟩
    · rw [hb' hg, hb, h1]
    · rw [hq']
      exact hfr'

/-! ### Embeddings: the orientation -/

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- The orientation is determined by the embedding: when any two frames of `φ` over one point of
`X` differ by a rotation, a map that embeds `M` as the bordism `p` for two orientations of `M`
does so for one orientation only. -/
theorem orientation_eq_of_isEmbedding
    (hφ : ∀ q q', (φ q).proj = (φ q').proj → ∃ g : Matrix.orthogonalGroup (Fin n) ℝ,
      (g : Matrix (Fin n) (Fin n) ℝ).det = 1 ∧ φ q' = g • φ q)
    {o' : Manifold.Orientation (𝓡∂ n) M} {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p o j)
    (h' : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p o' j) : o = o' := by
  obtain ⟨-, -, -, -, -, hor⟩ := h
  obtain ⟨-, -, -, -, -, hor'⟩ := h'
  obtain ⟨r₀, σ, hσ⟩ := PBordStrGamma.exists_strSimplex_graphInf_eq p
  refine Manifold.Orientation.ext fun m => ?_
  obtain ⟨b, q, hb, hfr⟩ := hor m
  obtain ⟨b', q', hb', hfr'⟩ := hor' m
  rw [← hb, ← hb']
  have hmap : b.map (LinearEquiv.refl ℝ (TangentSpace (𝓡∂ n) m)) = b :=
    DFunLike.ext _ _ fun i => by simp
  rw [← hmap]
  refine σ.orientation_map_eq_of_mem_graphInf hφ b b' (LinearEquiv.refl ℝ _)
    ((extendZeroProd r n).comp
      (show TangentSpace (𝓡∂ n) m →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ) from
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m).toLinearMap))
    (y := Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0)) (q := q) (q' := q')
    (fun i => ?_) (fun i => ?_)
  · rw [hσ]
    exact hfr i
  · rw [hσ]
    exact hfr' i

end Embedding

section Oriented

variable {Q : Type} [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle n E).TotalSpace}

/-! ### The classifying pair -/

omit [NeZero n] in
/-- The frames of a classifying pair of the rotation group over one point of `X` differ by
rotations, so that they orient the fibre of `E` there: two points of the principal bundle over
one point of `X` differ by a rotation, and the map to the frames is equivariant. -/
theorem exists_rotate_eq
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (q q' : Q) (hq : OrthonormalFrameB.proj (φ q) = OrthonormalFrameB.proj (φ q')) :
    ∃ g : Matrix.orthogonalGroup (Fin n) ℝ, (g : Matrix (Fin n) (Fin n) ℝ).det = 1 ∧
      φ q' = g • φ q := by
  have hpr : pr q = pr q' := by
    rw [← hφ.2.2.2.1 q, ← hφ.2.2.2.1 q']
    exact hq
  obtain ⟨g, hg⟩ := hφ.1.exists_smul_eq hpr
  refine ⟨g.1, MonoidHom.mem_ker.1 g.2, ?_⟩
  rw [← hg, hφ.2.2.2.2 g q]
  rfl

/-- Frames that differ by a reflection are not those of a classifying pair of the rotation
group: if two of the frames `φ` over one point differ by an orthogonal matrix of determinant
`-1`, no bordism is a closed oriented manifold for `pr` and `φ`. -/
theorem not_isClosedOrientedManifold_of_reflection {q q' : Q}
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (hg : (g : Matrix (Fin n) (Fin n) ℝ).det = -1)
    (hq : φ q' = g • φ q) :
    ¬ PBordStrGamma.IsClosedOrientedManifold pr φ p M o := by
  rintro ⟨hφ, -⟩
  obtain ⟨h, hh, e⟩ := exists_rotate_eq hφ q q' (by rw [hq]; rfl)
  have hgh : h = g := OrthonormalFrameB.smul_left_injective (φ q) (e.symm.trans hq)
  rw [hgh, hg] at hh
  norm_num at hh

/-! ### Compactness and the faces -/

/-- The manifold of a bordism that is a closed manifold is compact. -/
theorem isCompact_support (h : PBordStrGamma.IsClosedOrientedManifold pr φ p M o) :
    IsCompact (GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0)) := by
  obtain ⟨-, r, j, hj⟩ := h
  exact isCompact_support_of_isEmbedding hj

/-- Only a bordism with no points is an empty manifold, and only an empty manifold is a bordism
with no points. -/
theorem nonempty_iff (h : PBordStrGamma.IsClosedOrientedManifold pr φ p M o) :
    Nonempty M ↔ (p.1.2 0).Nonempty := by
  obtain ⟨-, r, j, hj⟩ := h
  exact nonempty_iff_of_isEmbedding hj

/-- All faces of a bordism that is a closed manifold are empty: when the intervals are selected
along maps one of which is constant, so that in one direction only the first or only the second
interval is kept, nothing of the bordism remains. -/
theorem reindex_eq_empty (h : PBordStrGamma.IsClosedOrientedManifold pr φ p M o)
    {k' : Fin n → ℕ} (g : ∀ i : Fin n, Fin (k' i + 1) →o Fin (1 + 1)) (i : Fin n)
    (c : Fin (1 + 1)) (hg : ∀ a, g i a = c) :
    (StableStrTuple.reindex g
      (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 1) 0)).1.2 0 = ∅ := by
  obtain ⟨-, r, j, hj⟩ := h
  exact reindex_eq_empty_of_isEmbedding hj g i c hg

/-! ### The empty manifold -/

/-- A bordism with no points is the closed manifold with no points, whatever its orientation
is taken to be, for every classifying pair of the rotation group. -/
theorem isClosedOrientedManifold_of_isEmpty [IsEmpty M]
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (hp : p.1.2 0 = ∅) : PBordStrGamma.IsClosedOrientedManifold pr φ p M o := by
  refine ⟨hφ, 0, fun m => isEmptyElim m, fun m => isEmptyElim m, fun m => isEmptyElim m,
    fun m => isEmptyElim m, ?_, fun m => isEmptyElim m, fun m => isEmptyElim m⟩
  rw [hp, Set.range_eq_empty]
  exact Set.image_empty _

/-- The empty bordism over any intervals is the empty manifold, for every classifying pair of
the rotation group. -/
theorem isClosedOrientedManifold_emptyBordism [IsEmpty M]
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (I : ∀ _ : Fin n, IntSimplex 1 0) :
    PBordStrGamma.IsClosedOrientedManifold pr φ (emptyBordism (E := E) I) M o :=
  isClosedOrientedManifold_of_isEmpty hφ rfl

/-- A manifold with a point is not the empty bordism. -/
theorem not_isClosedOrientedManifold_emptyBordism [Nonempty M]
    (I : ∀ _ : Fin n, IntSimplex 1 0) :
    ¬ PBordStrGamma.IsClosedOrientedManifold pr φ (emptyBordism (E := E) I) M o := fun h =>
  Set.not_nonempty_empty ((nonempty_iff h).1 inferInstance)

/-! ### A cube is not closed -/

/-- A cube is no closed manifold: it has points over the first interval, where the source of a
closed manifold is empty. -/
theorem not_isClosedOrientedManifold_cube (I : ∀ _ : Fin n, IntSimplex 1 0) (x : X)
    (b : OrthonormalBasis (Fin n) ℝ (E x)) :
    ¬ PBordStrGamma.IsClosedOrientedManifold pr φ (cube I x b) M o := by
  rintro ⟨-, r, j, hj⟩
  exact not_isEmbedding_cube I x b hj

/-! ### Invariance under diffeomorphisms -/

/-- The abstract manifold enters only up to diffeomorphisms that preserve the orientations. -/
theorem isClosedOrientedManifold_of_preserves {M' : Type} [TopologicalSpace M'] [T2Space M']
    [SecondCountableTopology M'] [ChartedSpace (EuclideanHalfSpace n) M']
    [IsManifold (𝓡∂ n) ∞ M'] [CompactSpace M'] [BoundarylessManifold (𝓡∂ n) M']
    {o' : Manifold.Orientation (𝓡∂ n) M'} (Φ : M' ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ M) (hΦ : o'.Preserves o Φ)
    (h : PBordStrGamma.IsClosedOrientedManifold pr φ p M o) :
    PBordStrGamma.IsClosedOrientedManifold pr φ p M' o' := by
  obtain ⟨hφ, r, j, hj, hinj, hd, hrange, hgap, hor⟩ := h
  have hcomp : ∀ m', mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (j ∘ Φ) m' =
      (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (Φ m')).comp
        (mfderiv (𝓡∂ n) (𝓡∂ n) Φ m') := fun m' =>
    mfderiv_comp m' ((hj.mdifferentiable (by simp)) (Φ m'))
      ((Φ.contMDiff.mdifferentiable (by simp)) m')
  refine ⟨hφ, r, j ∘ Φ, hj.comp Φ.contMDiff, hinj.comp Φ.injective, fun m' => ?_, ?_,
    fun m' i => hgap (Φ m') i, fun m' => ?_⟩
  · rw [hcomp]
    obtain ⟨A, hA, -⟩ := hΦ m'
    intro v w hvw
    refine A.injective ?_
    rw [hA, hA]
    exact hd (Φ m') hvw
  · rw [hrange]
    ext y
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨Φ.symm m, by simp⟩
    · rintro ⟨m', rfl⟩
      exact ⟨Φ m', rfl⟩
  · obtain ⟨b, q, hb, hfr⟩ := hor (Φ m')
    obtain ⟨A, hA, hAo⟩ := hΦ m'
    refine ⟨b.map A.symm, q, ?_, fun i => ?_⟩
    · have hc : finCongr A.finrank_eq = Equiv.refl _ := Equiv.ext fun i => Fin.ext rfl
      rw [hc] at hAo
      have hAo' : Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A (o'.toFun m') =
          o.toFun (Φ m') := by
        rw [← hAo]
        exact (DFunLike.congr_fun (Orientation.reindex_refl (R := ℝ)
          (M := TangentSpace (𝓡∂ n) (Φ m'))
          (ι := Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) _).symm
      rw [Basis.orientation_map, hb, ← hAo', ← Orientation.map_symm]
      exact Equiv.symm_apply_apply _ _
    · have hv : mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (j ∘ Φ) m' (b.map A.symm i) =
          mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (Φ m') (b i) := by
        rw [hcomp, ContinuousLinearMap.comp_apply, ← hA]
        simp
      rw [hv]
      exact hfr i

/-! ### The classifying pair enters through the orientation of the bundle -/

/-- Only the orientation that the frames give to `E` matters.  Let `pr'` and `φ'` make `(X, E)`
a classifying pair of the rotation group as well, every frame of `φ` being a frame of `φ'`
moved by a rotation.  Then a bordism that is the closed manifold `M` with the orientation `o`
for `pr` and `φ` is so for `pr'` and `φ'`. -/
theorem isClosedOrientedManifold_of_rotate {Q' : Type} [TopologicalSpace Q']
    [MulAction (Matrix.rotationGroup n) Q']
    {pr' : Q' → X} {φ' : Q' → (orthonormalFrameBundle n E).TotalSpace}
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr' φ')
    (hrel : ∀ q, ∃ (q' : Q') (g : Matrix.orthogonalGroup (Fin n) ℝ),
      (g : Matrix (Fin n) (Fin n) ℝ).det = 1 ∧ φ' q' = g • φ q)
    (h : PBordStrGamma.IsClosedOrientedManifold pr φ p M o) :
    PBordStrGamma.IsClosedOrientedManifold pr' φ' p M o := by
  obtain ⟨-, r, j, hj, hinj, hd, hrange, hgap, hor⟩ := h
  refine ⟨hφ', r, j, hj, hinj, hd, hrange, hgap, fun m => ?_⟩
  obtain ⟨b, q, hb, hfr⟩ := hor m
  obtain ⟨q', g, hg, hq'⟩ := hrel q
  obtain ⟨b', hb', -, hfr'⟩ := exists_basis_rotate g b q hfr
  exact ⟨b', q', (hb' hg).trans hb, fun i => by rw [hq']; exact hfr' i⟩

/-- Reflecting the frames reverses the orientation.  Let `pr'` and `φ'` make `(X, E)` a
classifying pair of the rotation group as well, every frame of `φ` being a frame of `φ'` moved
by an orthogonal matrix of determinant `-1`.  Then a bordism that is the closed manifold `M`
with the orientation `o` for `pr` and `φ` is `M` with the reversed orientation `-o` for `pr'`
and `φ'`. -/
theorem isClosedOrientedManifold_neg_of_reflection {Q' : Type} [TopologicalSpace Q']
    [MulAction (Matrix.rotationGroup n) Q']
    {pr' : Q' → X} {φ' : Q' → (orthonormalFrameBundle n E).TotalSpace}
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr' φ')
    (hrel : ∀ q, ∃ (q' : Q') (g : Matrix.orthogonalGroup (Fin n) ℝ),
      (g : Matrix (Fin n) (Fin n) ℝ).det = -1 ∧ φ' q' = g • φ q)
    (h : PBordStrGamma.IsClosedOrientedManifold pr φ p M o) :
    PBordStrGamma.IsClosedOrientedManifold pr' φ' p M (-o) := by
  obtain ⟨-, r, j, hj, hinj, hd, hrange, hgap, hor⟩ := h
  refine ⟨hφ', r, j, hj, hinj, hd, hrange, hgap, fun m => ?_⟩
  obtain ⟨b, q, hb, hfr⟩ := hor m
  obtain ⟨q', g, hg, hq'⟩ := hrel q
  obtain ⟨b', -, hb', hfr'⟩ := exists_basis_rotate g b q hfr
  exact ⟨b', q', by rw [hb' hg, hb]; rfl, fun i => by rw [hq']; exact hfr' i⟩

/-! ### The orientation is the one that the structure determines -/

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- The `SO(n)`-structure determines the orientation: for a classifying pair of the rotation
group and a map `j` that embeds `M` with the orientation `o` as the bordism `p`, every basis of
a tangent space of `M` that the structure of `p` sends to a frame of the pair is positive for
`o`. -/
theorem orientation_eq_of_mem_graph
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p o j) (m : M)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡∂ n) m)) (q : Q)
    (hfr : ∀ i, ((Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0),
          (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i)).1,
            (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i)).2)),
          (⟨OrthonormalFrameB.proj (φ q),
              OrthonormalFrameB.basis (φ q) (Fin.cast finrank_euclideanSpace_fin i)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 0) :
    b.orientation = o.toFun m := by
  obtain ⟨-, -, -, -, -, hor⟩ := h
  obtain ⟨r₀, σ, hσ⟩ := PBordStrGamma.exists_strSimplex_graphInf_eq p
  obtain ⟨b₀, q₀, hb₀, hfr₀⟩ := hor m
  rw [← hb₀]
  have hmap : b.map (LinearEquiv.refl ℝ (TangentSpace (𝓡∂ n) m)) = b :=
    DFunLike.ext _ _ fun i => by simp
  rw [← hmap]
  refine σ.orientation_map_eq_of_mem_graphInf (exists_rotate_eq hφ) b b₀ (LinearEquiv.refl ℝ _)
    ((extendZeroProd r n).comp
      (show TangentSpace (𝓡∂ n) m →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ) from
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m).toLinearMap))
    (y := Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0)) (q := q) (q' := q₀)
    (fun i => ?_) (fun i => ?_)
  · rw [hσ]
    exact hfr i
  · rw [hσ]
    exact hfr₀ i

/-- The closed oriented manifold of a bordism is well defined: two closed oriented manifolds
that are the same bordism are diffeomorphic by a diffeomorphism that preserves the
orientations. -/
theorem diffeomorphic_of_isClosedOrientedManifold {M' : Type} [TopologicalSpace M'] [T2Space M']
    [SecondCountableTopology M'] [ChartedSpace (EuclideanHalfSpace n) M']
    [IsManifold (𝓡∂ n) ∞ M'] [CompactSpace M'] [BoundarylessManifold (𝓡∂ n) M']
    {o' : Manifold.Orientation (𝓡∂ n) M'}
    (h : PBordStrGamma.IsClosedOrientedManifold pr φ p M o)
    (h' : PBordStrGamma.IsClosedOrientedManifold pr φ p M' o') : o.Diffeomorphic o' := by
  obtain ⟨hφ, r, j, hj, hinj, hd, hrange, -, hor⟩ := h
  obtain ⟨-, r', j', hj', hinj', hd', hrange', -, hor'⟩ := h'
  obtain ⟨r₀, σ, hσ⟩ := PBordStrGamma.exists_strSimplex_graphInf_eq p
  have hr : r ≤ max r r' := le_max_left r r'
  have hr' : r' ≤ max r r' := le_max_right r r'
  have hjd : ∀ m, MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m := fun m =>
    (hj m).mdifferentiableAt (by simp)
  have hjd' : ∀ m, MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' m := fun m =>
    (hj' m).mdifferentiableAt (by simp)
  -- both embeddings, in the same space
  have hJ : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin (max r r') → ℝ) × (Fin n → ℝ)) ∞
      (padProd r (max r r') n ∘ j) := (padProd r (max r r') n).contMDiff.comp hj
  have hJ' : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin (max r r') → ℝ) × (Fin n → ℝ)) ∞
      (padProd r' (max r r') n ∘ j') := (padProd r' (max r r') n).contMDiff.comp hj'
  have hJinj : Function.Injective (padProd r (max r r') n ∘ j) := (padProd_injective hr n).comp hinj
  have hJ'inj : Function.Injective (padProd r' (max r r') n ∘ j') :=
    (padProd_injective hr' n).comp hinj'
  have hJd : ∀ m, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin (max r r') → ℝ) × (Fin n → ℝ))
      (padProd r (max r r') n ∘ j) m) := fun m v w hvw => hd m (padProd_injective hr n (by
    rw [← mfderiv_padProd_comp _ (hjd m), ← mfderiv_padProd_comp _ (hjd m)]
    exact hvw))
  have hJ'd : ∀ m, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin (max r r') → ℝ) × (Fin n → ℝ))
      (padProd r' (max r r') n ∘ j') m) := fun m v w hvw => hd' m (padProd_injective hr' n (by
    rw [← mfderiv_padProd_comp _ (hjd' m), ← mfderiv_padProd_comp _ (hjd' m)]
    exact hvw))
  -- the two images are the same set
  have hpt : ∀ m m', Total.toInf ((j m).1, (j m).2, (ExtSimplex.vertex 0 : ExtSimplex 0)) =
      Total.toInf ((j' m').1, (j' m').2, (ExtSimplex.vertex 0 : ExtSimplex 0)) →
      padProd r' (max r r') n (j' m') = padProd r (max r r') n (j m) := by
    intro m m' hm
    rw [← toInf_padProd hr n (j m), ← toInf_padProd hr' n (j' m')] at hm
    have h2 := Total.toInf_injective hm
    have h3 := congrArg Prod.fst h2
    have h4 := congrArg (fun x => x.2.1) h2
    have h5 : padProd r (max r r') n (j m) = padProd r' (max r r') n (j' m') :=
      Prod.ext (show (padProd r (max r r') n (j m)).1 = (padProd r' (max r r') n (j' m')).1 from h3)
        (show (padProd r (max r r') n (j m)).2 = (padProd r' (max r r') n (j' m')).2 from h4)
    exact h5.symm
  have hex : ∀ m, ∃ m', (padProd r' (max r r') n ∘ j') m' = (padProd r (max r r') n ∘ j) m := by
    intro m
    have hm : Total.toInf ((j m).1, (j m).2, (ExtSimplex.vertex 0 : ExtSimplex 0)) ∈
        Set.range (fun m' =>
          Total.toInf ((j' m').1, (j' m').2, (ExtSimplex.vertex 0 : ExtSimplex 0))) := by
      rw [← hrange', hrange]
      exact Set.mem_range_self m
    obtain ⟨m', hm'⟩ := hm
    exact ⟨m', hpt m m' hm'.symm⟩
  have hex' : ∀ m', ∃ m, (padProd r (max r r') n ∘ j) m = (padProd r' (max r r') n ∘ j') m' := by
    intro m'
    have hm : Total.toInf ((j' m').1, (j' m').2, (ExtSimplex.vertex 0 : ExtSimplex 0)) ∈
        Set.range (fun m =>
          Total.toInf ((j m).1, (j m).2, (ExtSimplex.vertex 0 : ExtSimplex 0))) := by
      rw [← hrange, hrange']
      exact Set.mem_range_self m'
    obtain ⟨m, hm⟩ := hm
    exact ⟨m, (hpt m m' hm).symm⟩
  choose Φ hΦ using hex
  choose Ψ hΨ using hex'
  have hΨΦ : ∀ m, Ψ (Φ m) = m := fun m => hJinj (by rw [hΨ, hΦ])
  have hΦΨ : ∀ m', Φ (Ψ m') = m' := fun m' => hJ'inj (by rw [hΦ, hΨ])
  have hΦs : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ Φ := contMDiff_of_comp_eq hJ' hJ'inj hJ'd hJ hΦ
  have hΨs : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ Ψ := contMDiff_of_comp_eq hJ hJinj hJd hJ' hΨ
  let D : M ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ M' := ⟨⟨Φ, Ψ, hΨΦ, hΦΨ⟩, hΦs, hΨs⟩
  refine ⟨D, ?_⟩
  rw [Manifold.Orientation.preserves_iff]
  intro m
  refine ⟨(D.mfderivToContinuousLinearEquiv (by simp) m).toLinearEquiv, fun v => rfl, ?_⟩
  obtain ⟨b, q, hb, hfr⟩ := hor m
  obtain ⟨b', q', hb', hfr'⟩ := hor' (Φ m)
  -- the differentials of the two embeddings correspond under the differential of `Φ`
  have hΛ : ∀ v : TangentSpace (𝓡∂ n) m,
      extendZeroProd r n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m v) =
        extendZeroProd r' n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' (Φ m)
          (mfderiv (𝓡∂ n) (𝓡∂ n) Φ m v)) := by
    intro v
    have hcomp : padProd r (max r r') n ∘ j = (padProd r' (max r r') n ∘ j') ∘ Φ :=
      funext fun m => (hΦ m).symm
    have h1 := mfderiv_padProd_comp (max r r') (hjd m) v
    rw [hcomp, mfderiv_comp m ((hJ' (Φ m)).mdifferentiableAt (by simp))
      ((hΦs m).mdifferentiableAt (by simp))] at h1
    have h2 := mfderiv_padProd_comp (max r r') (hjd' (Φ m)) (mfderiv (𝓡∂ n) (𝓡∂ n) Φ m v)
    have h3 : padProd r (max r r') n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m v) =
        padProd r' (max r r') n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' (Φ m)
          (mfderiv (𝓡∂ n) (𝓡∂ n) Φ m v)) := h1.symm.trans h2
    exact (extendZeroProd_padProd hr n _).symm.trans
      ((congrArg (extendZeroProd (max r r') n) h3).trans (extendZeroProd_padProd hr' n _))
  have hy : Total.toInf ((j m).1, (j m).2, (ExtSimplex.vertex 0 : ExtSimplex 0)) =
      Total.toInf ((j' (Φ m)).1, (j' (Φ m)).2, (ExtSimplex.vertex 0 : ExtSimplex 0)) := by
    rw [← toInf_padProd hr n (j m), ← toInf_padProd hr' n (j' (Φ m))]
    have h := hΦ m
    change padProd r' (max r r') n (j' (Φ m)) = padProd r (max r r') n (j m) at h
    rw [h]
  change Orientation.map _ (D.mfderivToContinuousLinearEquiv (by simp) m).toLinearEquiv
    (o.toFun m) = o'.toFun (Φ m)
  rw [← hb, ← hb', ← Basis.orientation_map]
  refine σ.orientation_map_eq_of_mem_graphInf (exists_rotate_eq hφ) b b'
    (D.mfderivToContinuousLinearEquiv (by simp) m).toLinearEquiv
    ((extendZeroProd r' n).comp
      (show TangentSpace (𝓡∂ n) (Φ m) →ₗ[ℝ] (Fin r' → ℝ) × (Fin n → ℝ) from
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' (Φ m)).toLinearMap))
    (y := Total.toInf ((j' (Φ m)).1, (j' (Φ m)).2, (ExtSimplex.vertex 0 : ExtSimplex 0)))
    (q := q) (q' := q') (fun i => ?_) (fun i => ?_)
  · rw [hσ]
    have h := hfr i
    rw [hy] at h
    have h3 := hΛ (b i)
    have h4 : (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i)).1,
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i)).2) =
        extendZeroProd r' n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' (Φ m)
          (mfderiv (𝓡∂ n) (𝓡∂ n) Φ m (b i))) := h3
    rw [h4] at h
    exact h
  · rw [hσ]
    exact hfr' i

/-- A bordism is a closed oriented manifold and also the same manifold with the reversed
orientation only if the manifold has an orientation-reversing diffeomorphism.  The circle has
one, the reflection in a line, but a manifold without one, such as the complex projective
plane, is not its own reverse. -/
theorem exists_reverses_of_neg
    (h : PBordStrGamma.IsClosedOrientedManifold pr φ p M o)
    (h' : PBordStrGamma.IsClosedOrientedManifold pr φ p M (-o)) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ M, o.Reverses o Φ :=
  diffeomorphic_of_isClosedOrientedManifold h h'

/-! ### The structure that a frame makes of a framing -/

/-- The oriented manifold under a framed one, in every dimension.  Let a framed bordism `p₁` be
the manifold `M` with the orientation `o`, embedded by `j`, for the standard frame of `ℝ^n`:
its framing sends some positive basis of every tangent space to the standard basis.  Then for a
classifying pair `(pr, φ)` of the rotation group and every point `q` of its principal bundle,
the same bordism with the `(X, E)`-structure that the frame `φ q` makes of its framing
(`PBordFrGamma.frame`) is the closed oriented manifold `M` with the orientation `o`. -/
theorem isClosedOrientedManifold_frame
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {p₁ : (((PBordFrGamma n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌}
    {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding
      (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) PUnit.unit
        (EuclideanSpace.basisFun (Fin n) ℝ)) p₁ o j) (q : Q) :
    PBordStrGamma.IsClosedOrientedManifold pr φ
      ((PBordFrGamma.frame E (1 : ℕ) (op fun _ : Fin n => SimplexCategory.mk 1)).app (op ⦋0⦌)
        (p₁, ContinuousMap.const _ (φ q))) M o := by
  obtain ⟨hj, hinj, hd, hrange, hgap, hfr⟩ := h
  refine ⟨hφ, r, j, hj, hinj, hd, (GraphInf.support_image_post _ _).trans hrange, hgap,
    fun m => ?_⟩
  obtain ⟨b, _, hb, hmem⟩ := hfr m
  refine ⟨b, q, hb, fun i => ⟨_, hmem i, Prod.ext rfl ?_⟩⟩
  change TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (φ q).proj
    ((φ q).basis.repr.symm (EuclideanSpace.basisFun (Fin n) ℝ
      (Fin.cast finrank_euclideanSpace_fin i))) = _
  rw [EuclideanSpace.basisFun_apply, OrthonormalBasis.repr_symm_single]

end Oriented

/-! ### The circle -/

/-- The framed circle `PBordStrGamma.circle` lies in the plane: its manifold is the circle of
radius `1/8` about the point `(0, 1/2)` of `ℝ × ℝ`, in the first coordinate of `ℝ^∞`. -/
theorem support_circle :
    GraphInf.support (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
        (PBordStrGamma.circle.1.2 0) =
      (fun q : ℝ × ℝ => Total.toInf ((fun _ : Fin 1 => q.1), (fun _ : Fin 1 => q.2),
        ExtSimplex.vertex 0)) '' {q | q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 64} := by
  rw [PBordStrGamma.support_circle]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(x.1 0, x.2.1 0), hx, ?_⟩
    have hx' : (((fun _ : Fin 1 => x.1 0), (fun _ : Fin 1 => x.2.1 0), ExtSimplex.vertex 0) :
        Total 1 1 0) = x :=
      Prod.ext (funext fun i => by rw [Fin.fin_one_eq_zero i])
        (Prod.ext (funext fun i => by rw [Fin.fin_one_eq_zero i])
          (ExtSimplex.eq_vertex_zero _).symm)
    exact congrArg Total.toInf hx'
  · rintro ⟨q, h, rfl⟩
    exact ⟨_, h, rfl⟩

/-- The intervals of the framed circle `PBordStrGamma.circle` are `[0, 1/4] ≤ [3/4, 1]`. -/
theorem intervals_circle (i : Fin 1) (s : ExtSimplex 0) :
    (PBordStrGamma.circle.1.1 i).a 0 s = 0 ∧ (PBordStrGamma.circle.1.1 i).b 0 s = 1 / 4 ∧
      (PBordStrGamma.circle.1.1 i).a 1 s = 3 / 4 ∧ (PBordStrGamma.circle.1.1 i).b 1 s = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The map `z ↦ (re z / 8, 1/2 + im z / 8)` embeds the unit circle of the complex plane, with
its counterclockwise orientation, as the framed circle of radius `1/8` about `(0, 1/2)`, with
the intervals `[0, 1/4] ≤ [3/4, 1]` and the framing by its counterclockwise unit tangent vector.
The frames are the standard frame of the line. -/
theorem isEmbedding_circleEmbedding :
    PBordStrGamma.IsClosedOrientedManifold.IsEmbedding
      (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ))
      PBordStrGamma.circle
      (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation) circleEmbedding := by
  refine ⟨contMDiff_circleEmbedding, injective_circleEmbedding,
    injective_mfderiv_circleEmbedding, ?_, fun m i => ?_, fun m => ?_⟩
  · rw [PBordStrGamma.support_circle, ← range_circleEmbedding, ← Set.range_comp]
    rfl
  · obtain ⟨h1, h2⟩ := circleSet_height (circleEmbedding_mem m)
    rw [Fin.fin_one_eq_zero i]
    have h1' : 3 / 8 ≤ (circleEmbedding m).2 0 := h1
    have h2' : (circleEmbedding m).2 0 ≤ 5 / 8 := h2
    constructor
    · show (1 / 4 : ℝ) < (circleEmbedding m).2 0
      linarith
    · show (circleEmbedding m).2 0 < (3 / 4 : ℝ)
      linarith
  · obtain ⟨b, hb, h⟩ := exists_basis_mem_graph_circle m
    exact ⟨b, PUnit.unit, hb, h⟩

/-- The rotation group of the line is trivial: an orthogonal matrix of size one with
determinant `1` is the identity. -/
theorem subsingleton_rotationGroup_one :
    Subsingleton (Matrix.rotationGroup 1) := by
  have key : ∀ a : Matrix.rotationGroup 1,
      ((a : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    intro a
    have ha : ((a : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).det = 1 :=
      MonoidHom.mem_ker.1 a.2
    rw [Matrix.det_fin_one] at ha
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, ha, Matrix.one_apply_eq]
  exact ⟨fun g h => Subtype.ext (Subtype.ext ((key g).trans (key h).symm))⟩

/-- For the line the point is a classifying space of the rotation group, which is trivial: the
point over itself, with any one frame `f` of the trivial line bundle, is a classifying pair of
the inclusion of `SO(1)` in `O(1)`. -/
theorem isClassifyingReduction_line
    (f : OrthonormalFrameB 1 (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))) :
    IsClassifyingReduction (Matrix.rotationGroup.inclusion 1 :
        Matrix.rotationGroup 1 →* Matrix.orthogonalGroup (Fin 1) ℝ)
      (fun _ : PUnit => PUnit.unit)
      (fun _ : PUnit => (f : (orthonormalFrameBundle 1
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))).TotalSpace)) := by
  have hG := subsingleton_rotationGroup_one
  refine ⟨?_, ⟨⟨PUnit.unit⟩, fun k q => ?_⟩, continuous_const, fun _ => Subsingleton.elim _ _,
    fun g q => ?_⟩
  · let e : PUnit ≃ₜ PUnit × Matrix.rotationGroup 1 :=
      { toFun := fun _ => (PUnit.unit, 1)
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => Subsingleton.elim _ _
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
    exact IsPrincipalBundle.of_homeomorph e (fun _ _ => Subsingleton.elim _ _)
  · have : Subsingleton (GenLoop (Fin k) PUnit q) :=
      ⟨fun a b => GenLoop.ext a b (fun _ => Subsingleton.elim _ _)⟩
    exact inferInstanceAs (Subsingleton (Quotient (GenLoop.Homotopic.setoid (Fin k) q)))
  · rw [Subsingleton.elim g 1, map_one]
    exact (one_smul _ _).symm

/-- A closed manifold with a point: the framed circle of radius `1/8` about `(0, 1/2)`, with the
intervals `[0, 1/4] ≤ [3/4, 1]` and the framing by its counterclockwise unit tangent vector, is
the unit circle of the complex plane with its counterclockwise orientation, embedded by
`z ↦ (re z / 8, 1/2 + im z / 8)`.  The classifying pair is the point with the standard frame of
the line. -/
theorem isClosedOrientedManifold_circle :
    PBordStrGamma.IsClosedOrientedManifold (fun _ : PUnit => PUnit.unit)
      (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ))
      PBordStrGamma.circle (Manifold.OverHalfSpace 1 Circle)
      (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation) :=
  ⟨isClassifyingReduction_line _, 1, circleEmbedding, isEmbedding_circleEmbedding⟩

/-- The circle over every classifying pair: for a classifying pair `(pr, φ)` of the rotation
group of the line and a point `q` of its principal bundle, the framed circle with the
`(X, E)`-structure that the frame `φ q` makes of its framing is the unit circle of the complex
plane with its counterclockwise orientation. -/
theorem isClosedOrientedManifold_frame_circle {X Q : Type} [TopologicalSpace X]
    [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 1) Q] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 1)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) E]
    {pr : Q → X} {φ : Q → (orthonormalFrameBundle 1 E).TotalSpace}
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 1 :
      Matrix.rotationGroup 1 →* Matrix.orthogonalGroup (Fin 1) ℝ) pr φ) (q : Q) :
    PBordStrGamma.IsClosedOrientedManifold pr φ
      ((PBordFrGamma.frame E (1 : ℕ) (op fun _ : Fin 1 => SimplexCategory.mk 1)).app (op ⦋0⦌)
        (PBordStrGamma.circle, ContinuousMap.const _ (φ q)))
      (Manifold.OverHalfSpace 1 Circle)
      (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation) :=
  isClosedOrientedManifold_frame hφ isEmbedding_circleEmbedding q

/-- The orientation matters: the same map does not embed the unit circle with its clockwise
orientation as the framed circle, whose framing is counterclockwise. -/
theorem not_isEmbedding_circleEmbedding_neg :
    ¬ PBordStrGamma.IsClosedOrientedManifold.IsEmbedding
      (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ))
      PBordStrGamma.circle
      (-Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation) circleEmbedding := by
  intro h
  have h1 := orientation_eq_of_isEmbedding exists_rotate_eq_standardFrame
    isEmbedding_circleEmbedding h
  have h2 := congrArg (fun o => o.toFun (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1)) h1
  exact Module.Ray.ne_neg_self _ h2

/-- The two frames of the line together: with the same map the unit circle satisfies every
condition on an embedding as the framed circle for the frames `e` and `-e`, all the orthonormal
frames of the line. -/
theorem isEmbedding_circleEmbedding_allFrames :
    PBordStrGamma.IsClosedOrientedManifold.IsEmbedding
      (fun g : Matrix.orthogonalGroup (Fin 1) ℝ => (Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ)).rotate g)
      PBordStrGamma.circle
      (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation) circleEmbedding := by
  have h : ∀ q : PUnit, ∃ g : Matrix.orthogonalGroup (Fin 1) ℝ,
      (Bundle.OrthonormalFrameB.mk (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
        PUnit.unit (EuclideanSpace.basisFun (Fin 1) ℝ)).rotate g =
      (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ)) q :=
    fun _ => ⟨1, OrthonormalFrameB.one_rotate _⟩
  exact isEmbedding_mono h isEmbedding_circleEmbedding

/-- The two frames of the line together are no classifying pair of the rotation group: for
the two frames `e` and `-e`, which differ by a reflection, the framed circle is not the unit
circle with its counterclockwise orientation, although the embedding satisfies all the
conditions on an embedding. -/
theorem not_isClosedOrientedManifold_circle_allFrames :
    ¬ PBordStrGamma.IsClosedOrientedManifold
      (fun _ : Matrix.orthogonalGroup (Fin 1) ℝ => PUnit.unit)
      (fun g : Matrix.orthogonalGroup (Fin 1) ℝ => (Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ)).rotate g)
      PBordStrGamma.circle (Manifold.OverHalfSpace 1 Circle)
      (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation) := by
  obtain ⟨g, hg⟩ := exists_det_eq_neg_one (n := 1)
  refine not_isClosedOrientedManifold_of_reflection (q := 1) (q' := g) g⁻¹
    ((Matrix.det_transpose _).trans hg) ?_
  show OrthonormalFrameB.rotate g _ = g⁻¹ • OrthonormalFrameB.rotate 1 _
  rw [OrthonormalFrameB.one_rotate]
  exact OrthonormalFrameB.rotate_eq_smul g _

/-- The framed circle is the unit circle with its counterclockwise orientation and nothing
else: a closed oriented manifold is the framed circle exactly when some diffeomorphism onto the
unit circle carries its orientation to the counterclockwise one. -/
theorem isClosedOrientedManifold_circle_iff {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 1) M] [IsManifold (𝓡∂ 1) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 1) M] {o : Manifold.Orientation (𝓡∂ 1) M} :
    PBordStrGamma.IsClosedOrientedManifold (fun _ : PUnit => PUnit.unit)
      (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ))
      PBordStrGamma.circle M o ↔
      o.Diffeomorphic (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation) := by
  constructor
  · intro h
    exact diffeomorphic_of_isClosedOrientedManifold h isClosedOrientedManifold_circle
  · rintro ⟨Φ, hΦ⟩
    exact isClosedOrientedManifold_of_preserves Φ hΦ isClosedOrientedManifold_circle

/-- A closed manifold with a point, in explicit terms: some framed one-dimensional bordism
whose manifold is the circle of radius `1/8` about the point `(0, 1/2)` of the plane, and whose
two intervals are separated by the gap from `1/4` to `3/4`, is the unit circle of the complex
plane with its counterclockwise orientation, for the point with the standard frame of the
line. -/
theorem exists_isClosedOrientedManifold_circle :
    ∃ p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).obj (1 : ℕ)).obj
        (op fun _ : Fin 1 => SimplexCategory.mk 1)) _⦋0⦌,
      GraphInf.support (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) (p.1.2 0) =
        (fun q : ℝ × ℝ => Total.toInf ((fun _ : Fin 1 => q.1), (fun _ : Fin 1 => q.2),
          ExtSimplex.vertex 0)) '' {q | q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 64} ∧
      (p.1.1 0).b 0 (ExtSimplex.vertex 0) = 1 / 4 ∧
      (p.1.1 0).a 1 (ExtSimplex.vertex 0) = 3 / 4 ∧
      PBordStrGamma.IsClosedOrientedManifold (fun _ : PUnit => PUnit.unit)
        (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
          (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
          (EuclideanSpace.basisFun (Fin 1) ℝ))
        p (Manifold.OverHalfSpace 1 Circle)
        (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation) :=
  ⟨PBordStrGamma.circle, support_circle, rfl, rfl, isClosedOrientedManifold_circle⟩

/-- The opposite frame gives the opposite orientation: for the point with the frame `-e` of the
line, the standard frame moved by a reflection `g`, the framed circle is the unit circle with
its clockwise orientation. -/
theorem isClosedOrientedManifold_circle_reflection (g : Matrix.orthogonalGroup (Fin 1) ℝ)
    (hg : (g : Matrix (Fin 1) (Fin 1) ℝ).det = -1) :
    PBordStrGamma.IsClosedOrientedManifold (fun _ : PUnit => PUnit.unit)
      (fun _ : PUnit => (Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ)).rotate g)
      PBordStrGamma.circle (Manifold.OverHalfSpace 1 Circle)
      (-Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation) :=
  isClosedOrientedManifold_neg_of_reflection (isClassifyingReduction_line _)
    (fun _ => ⟨PUnit.unit, g⁻¹, (Matrix.det_transpose _).trans hg,
      OrthonormalFrameB.rotate_eq_smul g _⟩) isClosedOrientedManifold_circle

/-! ### A framing is no orientation in dimension two -/

/-- The point with one frame of the plane, the classifying pair of the trivial group, whose
structures are the framings, is no classifying pair of the rotation group of the plane: the
rotation by a half turn fixes the point, and the group of a principal bundle acts freely.  So
no framed bordism of dimension two is a closed oriented manifold for it, while in dimension
one, where the rotation group is trivial, the framed circle is one. -/
theorem not_isClosedOrientedManifold_plane_frame
    (f : OrthonormalFrameB 2 (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))))
    {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 2 2).obj (1 : ℕ)).obj
      (op fun _ : Fin 2 => SimplexCategory.mk 1)) _⦋0⦌}
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 2) M] {o : Manifold.Orientation (𝓡∂ 2) M} :
    ¬ PBordStrGamma.IsClosedOrientedManifold (fun _ : PUnit => PUnit.unit)
      (fun _ : PUnit => (f : (orthonormalFrameBundle 2
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))).TotalSpace)) p M o := by
  rintro ⟨hφ, -⟩
  have hdet : ((-1 : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    show (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 1
    rw [Matrix.det_neg, Matrix.det_one]
    norm_num
  let g : Matrix.rotationGroup 2 := ⟨-1, MonoidHom.mem_ker.2 hdet⟩
  have hg : g = 1 := hφ.1.eq_one_of_smul_eq (p := PUnit.unit) rfl
  have h00 : ((g : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by
    rw [hg]
    rfl
  have h00' : ((g : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -1 := by
    show (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 = -1
    simp
  linarith

end ClosedManifoldSanity

end HigherBord
