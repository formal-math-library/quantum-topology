import Canon.Bordism.Higher.ClosedFramedManifold
import Canon.Bordism.Higher.BordFrGamma.Sanity
import Canon.Bordism.Higher.ClosedManifold.Sanity
import Canon.HigherCat.NFoldLooping.Sanity
import Canon.Manifold.Framing.Sanity
import Canon.Lemmas.Bordism.Higher.CircleFraming
import Canon.Lemmas.Bordism.Higher.CircleLoop
import Canon.Bordism.Higher.ClosedFramedManifold.Witnesses.FramedLoopCategory
import Canon.Bordism.Higher.ClosedFramedManifold.Witnesses.OneFoldArrows
import Canon.Lemmas.Bordism.Higher.FramedMappingFamily
import Canon.Lemmas.Bordism.Higher.LoopImage
import Canon.Lemmas.Bordism.Higher.LoopSliding
import Canon.Lemmas.Bordism.Higher.LoopWinding
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# Tests for closed framed manifolds as top-dimensional framed bordisms

A vertex of a level other than `(1, …, 1)` is no closed framed manifold.  The framing of a
closed framed manifold is a framing in the sense of `Manifold.IsFraming`, for one orientation,
and forgetting it leaves an embedding of the manifold with that orientation: the bordism, with
the structure that a frame of a classifying pair of the rotation group makes of its framing, is
the closed oriented manifold with that orientation, in dimension one already as it stands; so
the manifold of the bordism is compact and all its faces are empty.  The empty bordism is the
empty manifold, and only a bordism with no points is; a framed cube is no closed framed
manifold.  The abstract manifold enters up to diffeomorphisms, along which the framing is
pulled back.

A closed framed manifold with a point: the framed circle of radius `1/8` in the plane is the
unit circle with the framing by the velocity of its counterclockwise rotation.  The framing
matters: among the non-zero multiples of that framing, only the framing and its opposite can
make the unit circle this bordism.  With twice the framing, an embedding would run around the
circle at half speed and not close up; with half the framing, it would wind around twice and
not be injective.  A multiple of the framing by a function without zeros can make the unit
circle this bordism only if the function is smooth, since the embedding and the framing of the
bordism are.  In every dimension each closed manifold with a continuous framing, such as
the torus or the three-sphere with a trivialisation of its tangent bundle, is some vertex of
the level `(1, …, 1)`, and a family of isomorphisms is carried by some vertex exactly when it is
continuous.

Loops: a loop of the framed bordism category is a closed framed manifold when it lies in the
component of the image of a loop of the framed bordisms whose cell is this manifold; under a map
that exhibits no framed bordism category, such as the identity of the bordisms, no loop is one.
In every framed bordism category, at the image of every empty tuple, every closed manifold with
a continuous framing is some loop, and the loops that are it form exactly one component, so the
notion does not see paths.  A map between two framed bordism categories under the bordisms
carries it forwards and backwards, and every category maps in this way to a completion of one
fixed replacement.  Up to paths it still sees the manifold: in the looped bordisms themselves
the identity loop is not the circle, since a family with empty boundary has points over every
parameter or over none; and in every category of framed one-bordisms no loop is both an empty and
a non-empty manifold, so the circle stays apart from the identity loop there.  It is wider than
being an image: under the constant map to the last vertex of an interval some loop is the empty
manifold up to paths and is the image of no loop.

Of images of loops under any map: such a loop lies over a vertex that is this manifold, its cell
is the image of such a vertex, it is every diffeomorphic manifold with the pulled back framing,
and under a composite map the loops that are a manifold are the images of those for the first
map.  When the framed bordisms themselves are looped, a loop is the image of a loop over a
manifold exactly when its cell is the manifold.  In dimension one the framed circle, with the
path that slides its last interval back to its first, is a loop at the empty bordism; it is the
unit circle with its counterclockwise framing and neither an empty manifold nor the circle with
twice its framing, and the identity loop is exactly the empty manifolds.  The paths of a loop
matter: under the constant map to the nerve of the monoid of natural numbers there is a loop
with the cell of the image of the circle that is the image of no loop over the circle.
-/

namespace HigherBord

namespace ClosedFramedManifoldSanity

open CategoryTheory Opposite Bundle Module HigherCat
open scoped Manifold ContDiff Simplicial

universe w

variable {n : ℕ} [NeZero n] {K : Fin n → SimplexCategory}
  {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
  {p₁ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌}
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}

/-! ### The level -/

/-- A closed framed manifold is a vertex of the level `(1, …, 1)`. -/
theorem level_eq (h : PBordFrGamma.IsClosedFramedManifold p M F) :
    K = fun _ => SimplexCategory.mk 1 :=
  funext fun i => SimplexCategory.ext (h.1 i)

/-- A vertex of a level other than `(1, …, 1)` is no closed framed manifold, whatever the
manifold and its framing. -/
theorem not_isClosedFramedManifold_of_len_ne {i : Fin n} (hi : (K i).len ≠ 1) :
    ¬ PBordFrGamma.IsClosedFramedManifold p M F := fun h => hi (h.1 i)

/-- No vertex of the level `(0, …, 0)`, where the objects of the bordism category and their
degenerate images live, is a closed framed manifold. -/
theorem not_isClosedFramedManifold_level_zero
    (p₀ : (((PBordFrGamma n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 0)) _⦋0⦌) :
    ¬ PBordFrGamma.IsClosedFramedManifold p₀ M F :=
  not_isClosedFramedManifold_of_len_ne (i := 0) (by simp)

/-- No vertex of the level `(2, …, 2)`, of pairs of composable bordisms in every direction, is
a closed framed manifold. -/
theorem not_isClosedFramedManifold_level_two
    (p₂ : (((PBordFrGamma n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 2)) _⦋0⦌) :
    ¬ PBordFrGamma.IsClosedFramedManifold p₂ M F :=
  not_isClosedFramedManifold_of_len_ne (i := 0) (by simp)

/-! ### The orientation of a framing -/

/-- The framing of a closed framed manifold is a framing, in the sense of
`Manifold.IsFraming`, for exactly one orientation: the one for which the images of the standard
basis vectors of `ℝ^n` form a positive basis of every tangent space. -/
theorem existsUnique_isFraming (h : PBordFrGamma.IsClosedFramedManifold p M F) :
    ∃! o : Manifold.Orientation (𝓡∂ n) M, Manifold.IsFraming o F := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let b : ∀ x : M, Basis (Fin n) ℝ (TangentSpace (𝓡∂ n) x) := fun x =>
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (F x)
  have hb : ∀ i, Continuous fun x : M => (⟨x, b x i⟩ : TangentBundle (𝓡∂ n) M) := fun i => by
    have h1 : ∀ x : M, b x i = F x (EuclideanSpace.basisFun (Fin n) ℝ i) := fun x => by
      simp [b]
    simp only [h1]
    exact h.2.1.comp (Continuous.prodMk_left (EuclideanSpace.basisFun (Fin n) ℝ i))
  refine ⟨⟨fun x => ((b x).reindex (finCongr hn.symm)).orientation,
    Manifold.Orientation.eventually_map_frame_orientation hn b hb⟩,
    ⟨h.2.1, fun x => Manifold.orientation_map_euclidean_eq x (F x)⟩, fun o ho => ?_⟩
  have h2 : o.toFun = fun x => ((b x).reindex (finCongr hn.symm)).orientation := funext fun x =>
    (ho.2 x).symm.trans (Manifold.orientation_map_euclidean_eq x (F x))
  cases o
  cases h2
  rfl

/-- Forgetting the framing: an embedding of a closed framed manifold, a vertex of the level
`(1, …, 1)`, embeds it with the orientation of its framing, for the standard frame of `ℝ^n`. -/
theorem exists_isEmbedding (h : PBordFrGamma.IsClosedFramedManifold p₁ M F)
    {o : Manifold.Orientation (𝓡∂ n) M} (ho : Manifold.IsFraming o F) :
    ∃ (r : ℕ) (j : M → (Fin r → ℝ) × (Fin n → ℝ)),
      PBordStrGamma.IsClosedOrientedManifold.IsEmbedding
        (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
          (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) PUnit.unit
          (EuclideanSpace.basisFun (Fin n) ℝ)) p₁ o j := by
  obtain ⟨-, hF, r, j, hj, hinj, hd, hrange, hgap, hfr⟩ := h
  refine ⟨r, j, hj, hinj, hd, hrange, hgap, fun m =>
    ⟨((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (F m)).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm), PUnit.unit,
      ((ho.2 m).symm.trans (Manifold.orientation_map_euclidean_eq m (F m))).symm, fun i => ?_⟩⟩
  have hb : (((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (F m)).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)) i =
      F m (EuclideanSpace.basisFun (Fin n) ℝ (Fin.cast finrank_euclideanSpace_fin i)) := by
    rw [Basis.reindex_apply, Basis.map_apply]
    rfl
  rw [hb]
  exact hfr m _

/-- In dimension one a framing is an orientation: the rotation group `SO(1)` is trivial, the
point with the standard frame of the line is a classifying pair of it, and a closed framed
manifold of dimension one is the closed oriented manifold with the orientation of its
framing. -/
theorem isClosedOrientedManifold_of_dim_one
    {p₁ : (((PBordFrGamma 1 1).obj (1 : ℕ)).obj
      (op fun _ : Fin 1 => SimplexCategory.mk 1)) _⦋0⦌}
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 1) M] [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 1) M]
    {F : (x : M) → EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentSpace (𝓡∂ 1) x}
    (h : PBordFrGamma.IsClosedFramedManifold p₁ M F)
    {o : Manifold.Orientation (𝓡∂ 1) M} (ho : Manifold.IsFraming o F) :
    PBordStrGamma.IsClosedOrientedManifold (fun _ : PUnit => PUnit.unit)
      (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ)) p₁ M o :=
  ⟨ClosedManifoldSanity.isClassifyingReduction_line _, exists_isEmbedding h ho⟩

/-- In every dimension a framing gives an orientation: for a classifying pair `(pr, φ)` of the
rotation group and a point `q` of its principal bundle, a closed framed manifold with the
`(X, E)`-structure that the frame `φ q` makes of its framing is the closed oriented manifold
with the orientation of its framing. -/
theorem isClosedOrientedManifold_frame {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
    [MulAction (Matrix.rotationGroup n) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    {pr : Q → X} {φ : Q → (orthonormalFrameBundle n E).TotalSpace}
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (h : PBordFrGamma.IsClosedFramedManifold p₁ M F)
    {o : Manifold.Orientation (𝓡∂ n) M} (ho : Manifold.IsFraming o F) (q : Q) :
    PBordStrGamma.IsClosedOrientedManifold pr φ
      ((PBordFrGamma.frame E (1 : ℕ) (op fun _ : Fin n => SimplexCategory.mk 1)).app (op ⦋0⦌)
        (p₁, ContinuousMap.const _ (φ q))) M o := by
  obtain ⟨r, j, hj⟩ := exists_isEmbedding h ho
  exact ClosedManifoldSanity.isClosedOrientedManifold_frame hφ hj q

/-! ### Compactness and the faces -/

/-- The manifold of a bordism that is a closed framed manifold is compact. -/
theorem isCompact_support (h : PBordFrGamma.IsClosedFramedManifold p M F) :
    IsCompact (GraphInf.support (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (p.1.2 0)) := by
  obtain rfl := level_eq h
  obtain ⟨o, ho, -⟩ := existsUnique_isFraming h
  obtain ⟨r, j, hj⟩ := exists_isEmbedding h ho
  exact ClosedManifoldSanity.isCompact_support_of_isEmbedding hj

/-- Only a bordism with no points is an empty manifold, and only an empty manifold is a bordism
with no points. -/
theorem nonempty_iff (h : PBordFrGamma.IsClosedFramedManifold p M F) :
    Nonempty M ↔ (p.1.2 0).Nonempty := by
  obtain rfl := level_eq h
  obtain ⟨o, ho, -⟩ := existsUnique_isFraming h
  obtain ⟨r, j, hj⟩ := exists_isEmbedding h ho
  exact ClosedManifoldSanity.nonempty_iff_of_isEmbedding hj

/-- All faces of a bordism that is a closed framed manifold are empty: when the intervals are
selected along maps one of which is constant, so that in one direction only the first or only
the second interval is kept, nothing of the bordism remains. -/
theorem reindex_eq_empty (h : PBordFrGamma.IsClosedFramedManifold p₁ M F) {k' : Fin n → ℕ}
    (g : ∀ i : Fin n, Fin (k' i + 1) →o Fin (1 + 1)) (i : Fin n) (c : Fin (1 + 1))
    (hg : ∀ a, g i a = c) :
    (StableStrTuple.reindex g
      (p₁ : StableStrTuple (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n 1 (fun _ => 1) 0)).1.2 0 = ∅ := by
  obtain ⟨o, ho, -⟩ := existsUnique_isFraming h
  obtain ⟨r, j, hj⟩ := exists_isEmbedding h ho
  exact ClosedManifoldSanity.reindex_eq_empty_of_isEmbedding hj g i c hg

/-! ### The empty manifold and the cube -/

/-- A bordism with no points, at the level `(1, …, 1)`, is the closed framed manifold with no
points. -/
theorem isClosedFramedManifold_of_isEmpty [IsEmpty M] (hp : p₁.1.2 0 = ∅) :
    PBordFrGamma.IsClosedFramedManifold p₁ M F := by
  refine ⟨fun _ => rfl, continuous_of_discreteTopology, 0, fun m => isEmptyElim m,
    fun m => isEmptyElim m,
    fun m => isEmptyElim m, fun m => isEmptyElim m, ?_, fun m => isEmptyElim m,
    fun m => isEmptyElim m⟩
  rw [hp, Set.range_eq_empty]
  exact Set.image_empty _

/-- The empty bordism over any intervals is the empty framed manifold. -/
theorem isClosedFramedManifold_emptyBordism [IsEmpty M] (I : ∀ _ : Fin n, IntSimplex 1 0) :
    PBordFrGamma.IsClosedFramedManifold (ClosedManifoldSanity.emptyBordism I) M F :=
  isClosedFramedManifold_of_isEmpty rfl

/-- A manifold with a point is not the empty bordism, whatever its framing. -/
theorem not_isClosedFramedManifold_emptyBordism [Nonempty M]
    (I : ∀ _ : Fin n, IntSimplex 1 0) :
    ¬ PBordFrGamma.IsClosedFramedManifold (ClosedManifoldSanity.emptyBordism I) M F := fun h =>
  Set.not_nonempty_empty ((nonempty_iff h).1 inferInstance)

/-- A framed cube, which fills the whole box spanned by its intervals, is no closed framed
manifold: it has points over the first interval. -/
theorem not_isClosedFramedManifold_cube (I : ∀ _ : Fin n, IntSimplex 1 0)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    ¬ PBordFrGamma.IsClosedFramedManifold (n := n)
      (ClosedManifoldSanity.cube (n := n) (X := PUnit)
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) I PUnit.unit b) M F := fun h => by
  obtain ⟨o, ho, -⟩ := existsUnique_isFraming h
  obtain ⟨r, j, hj⟩ := exists_isEmbedding h ho
  exact ClosedManifoldSanity.not_isEmbedding_cube (X := PUnit)
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (M := M) (o := o)
    (φ := fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) PUnit.unit
        (EuclideanSpace.basisFun (Fin n) ℝ)) I PUnit.unit b hj

/-! ### Invariance under diffeomorphisms -/

/-- The abstract manifold enters only up to diffeomorphisms, along which the framing is pulled
back: if `p` is `M` with the framing `F`, then it is `M'` with the framing
`x ↦ (dΦ_x)⁻¹ ∘ F (Φ x)`, for every diffeomorphism `Φ` from `M'` to `M`. -/
theorem isClosedFramedManifold_of_diffeomorph {M' : Type} [TopologicalSpace M'] [T2Space M']
    [SecondCountableTopology M'] [ChartedSpace (EuclideanHalfSpace n) M']
    [IsManifold (𝓡∂ n) ∞ M'] [CompactSpace M'] [BoundarylessManifold (𝓡∂ n) M']
    (Φ : M' ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ M) (h : PBordFrGamma.IsClosedFramedManifold p M F) :
    PBordFrGamma.IsClosedFramedManifold p M' fun x =>
      (F (Φ x)).trans (Φ.mfderivToContinuousLinearEquiv (by simp) x).symm.toLinearEquiv := by
  obtain ⟨hK, hF, r, j, hj, hinj, hd, hrange, hgap, hfr⟩ := h
  have hcomp : ∀ m', mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (j ∘ Φ) m' =
      (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (Φ m')).comp
        (mfderiv (𝓡∂ n) (𝓡∂ n) Φ m') := fun m' =>
    mfderiv_comp m' ((hj.mdifferentiable (by simp)) (Φ m'))
      ((Φ.contMDiff.mdifferentiable (by simp)) m')
  refine ⟨hK, ?_, r, j ∘ Φ, hj.comp Φ.contMDiff, hinj.comp Φ.injective, fun m' => ?_, ?_,
    fun m' i => hgap (Φ m') i, fun m' v => ?_⟩
  · have h1 : Continuous fun q : M' × EuclideanSpace ℝ (Fin n) =>
        tangentMap (𝓡∂ n) (𝓡∂ n) Φ.symm
          (⟨Φ q.1, F (Φ q.1) q.2⟩ : TangentBundle (𝓡∂ n) M) :=
      (Φ.symm.contMDiff.continuous_tangentMap (by simp)).comp
        (hF.comp ((Φ.continuous.comp continuous_fst).prodMk continuous_snd))
    refine h1.congr fun q => ?_
    exact Manifold.tangentBundle_mk_eq (𝓡∂ n) (Φ.symm_apply_apply q.1)
      (mfderivToContinuousLinearEquiv_symm_apply Φ q.1 (F (Φ q.1) q.2)).symm
  · rw [hcomp]
    intro v w hvw
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) m').injective (hd (Φ m') hvw)
  · rw [hrange]
    ext y
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨Φ.symm m, by simp⟩
    · rintro ⟨m', rfl⟩
      exact ⟨Φ m', rfl⟩
  · have hv : mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (j ∘ Φ) m'
        (((F (Φ m')).trans
          (Φ.mfderivToContinuousLinearEquiv (by simp) m').symm.toLinearEquiv) v) =
        mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (Φ m') (F (Φ m') v) := by
      rw [hcomp, ContinuousLinearMap.comp_apply]
      exact congrArg _ ((Φ.mfderivToContinuousLinearEquiv (by simp) m').apply_symm_apply _)
    rw [hv]
    exact hfr (Φ m') v

/-! ### Every closed framed manifold -/

/-- In every dimension a family of isomorphisms onto the tangent spaces of a closed manifold is
the framing of some vertex of the level `(1, …, 1)` exactly when it is continuous: every closed
framed manifold is a morphism from the empty bordism to itself in every direction. -/
theorem exists_isClosedFramedManifold_iff_continuous (hK : ∀ i, (K i).len = 1) :
    (∃ v : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌,
        PBordFrGamma.IsClosedFramedManifold v M F) ↔
      Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
        (⟨q.1, F q.1 q.2⟩ : TangentBundle (𝓡∂ n) M) :=
  ⟨fun ⟨_, h⟩ => h.2.1, fun hF => PBordFrGamma.exists_isClosedFramedManifold hK hF⟩

/-! ### The framed circle -/

/-- A closed framed manifold with a point: the framed circle of radius `1/8` about `(0, 1/2)`,
with the intervals `[0, 1/4] ≤ [3/4, 1]` and the framing by its counterclockwise unit tangent
vector, is the unit circle of the complex plane with the framing by the velocity of its
counterclockwise rotation, embedded by `z ↦ (re z / 8, 1/2 + im z / 8)`. -/
theorem isClosedFramedManifold_circle :
    PBordFrGamma.IsClosedFramedManifold PBordStrGamma.circle (Manifold.OverHalfSpace 1 Circle)
      circleTangentFraming := by
  refine ⟨fun _ => rfl, continuous_circleTangentFraming, 1, circleEmbedding,
    contMDiff_circleEmbedding, injective_circleEmbedding, injective_mfderiv_circleEmbedding, ?_,
    fun m i => ?_, fun m v => mem_graph_circle_circleTangentFraming m v⟩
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

/-! ### The framing matters -/

/-- An embedding of the unit circle as the framed circle of radius `1/8`, in coordinates.  When
`f` times the counterclockwise framing, for a function `f` without zeros, makes the unit circle
the framed circle, the place of the image of `exp (i t)` relative to the centre is a pair
`(a t, b t)` of smooth functions of `t`: it lies on the circle, runs around it `1/f` times as fast
as the standard embedding, and determines `exp (i t)`. -/
theorem exists_coordinates_of_isClosedFramedManifold_circle
    {f : Manifold.OverHalfSpace 1 Circle → ℝ} (hf : ∀ y, f y ≠ 0)
    (h : PBordFrGamma.IsClosedFramedManifold PBordStrGamma.circle
      (Manifold.OverHalfSpace 1 Circle)
      fun y => (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) (f y) (hf y)).trans
        (circleTangentFraming y)) :
    ∃ a b : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
      (∀ t, a t ^ 2 + b t ^ 2 = 1 / 64 ∧ a t * deriv b t - b t * deriv a t =
        (f (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ (Circle.exp t)))⁻¹ / 64) ∧
      ∀ s t, a s = a t ∧ b s = b t ↔ Circle.exp s = Circle.exp t := by
  obtain ⟨-, -, r, j, hj, hinj, -, hrange, -, hfr⟩ := h
  -- the curve `t ↦ j (exp (i t))` and its two coordinates in the plane
  let γ : ℝ → Manifold.OverHalfSpace 1 Circle := fun t =>
    Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ (Circle.exp t)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ γ :=
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).contMDiff.comp contMDiff_circleExp
  let g : ℝ → (Fin r → ℝ) × (Fin 1 → ℝ) := fun t => j (γ t)
  have hg : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.1 (hj.comp hγ)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hvel : ∀ t, deriv g t = mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) j (γ t)
      (circleTangentFraming (γ t) (EuclideanSpace.single 0 1)) := fun t => by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) γ t := hγ.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) j (γ t) :=
      hj.mdifferentiableAt (by simp)
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) g t =
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) j (γ t)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) γ t) := mfderiv_comp t h2 h1
    have h4 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) γ t =
        (mfderiv (𝓡 1) (𝓡∂ 1) (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞)
          (Circle.exp t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) :=
      mfderiv_comp t ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).contMDiff.mdifferentiableAt
        (by simp)) (Manifold.mdifferentiableAt_circleExp t)
    have h5 : (circleTangentFraming (γ t) (EuclideanSpace.single 0 1) : EuclideanSpace ℝ (Fin 1)) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) γ t (1 : ℝ) := by
      rw [circleTangentFraming_apply, h4]
      have h6 : (Surface.circleTangent (Circle.exp t) : EuclideanSpace ℝ (Fin 1)) =
          mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ) := by
        rw [Surface.circleTangent_exp, one_smul]
        rfl
      rw [show (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 by simp, one_smul]
      exact congrArg (mfderiv (𝓡 1) (𝓡∂ 1) (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞)
        (Circle.exp t)) h6
    rw [h5, ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, h3]
    rfl
  obtain ⟨La, hLa⟩ : ∃ La : ((Fin r → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ,
      ∀ w, La w = extendZero r w.1 0 := by
    by_cases hr : 0 < r
    · exact ⟨(ContinuousLinearMap.proj (⟨0, hr⟩ : Fin r)).comp (ContinuousLinearMap.fst ℝ _ _),
        fun w => by simp [extendZero, hr]⟩
    · exact ⟨0, fun w => by simp [extendZero, hr]⟩
  let Lb : ((Fin r → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)
  let a : ℝ → ℝ := fun t => La (g t)
  let b : ℝ → ℝ := fun t => Lb (g t) - 1 / 2
  have ha : ∀ t, deriv a t = La (deriv g t) := fun t =>
    (La.hasFDerivAt.comp_hasDerivAt t (hgd t).hasDerivAt).deriv
  have hb : ∀ t, deriv b t = Lb (deriv g t) := fun t =>
    ((Lb.hasFDerivAt.comp_hasDerivAt t (hgd t).hasDerivAt).sub_const (1 / 2)).deriv
  -- the image of `j` lies in a plane: a point of it is known by its two coordinates
  have hplane : ∀ x₁ x₂ : Manifold.OverHalfSpace 1 Circle, La (j x₁) = La (j x₂) →
      Lb (j x₁) = Lb (j x₂) → j x₁ = j x₂ := by
    have hmem : ∀ x : Manifold.OverHalfSpace 1 Circle, ∃ y ∈ circleSet,
        Total.toInf y = Total.toInf (((j x).1, (j x).2, ExtSimplex.vertex 0) : Total r 1 0) :=
      fun x => by
        have h1 : Total.toInf (((j x).1, (j x).2, ExtSimplex.vertex 0) : Total r 1 0) ∈
            GraphInf.support (EuclideanSpace ℝ (Fin 1))
              (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) (PBordStrGamma.circle.1.2 0) :=
          hrange ▸ Set.mem_range_self x
        rw [PBordStrGamma.support_circle] at h1
        exact h1
    intro x₁ x₂ h1 h2
    obtain ⟨y₁, -, e₁⟩ := hmem x₁
    obtain ⟨y₂, -, e₂⟩ := hmem x₂
    have f₁ : extendZero 1 y₁.1 = extendZero r (j x₁).1 := congrArg Prod.fst e₁
    have f₂ : extendZero 1 y₂.1 = extendZero r (j x₂).1 := congrArg Prod.fst e₂
    have hy : y₁.1 = y₂.1 := funext fun i => by
      rw [Fin.fin_one_eq_zero i]
      have k₁ : y₁.1 0 = La (j x₁) := (congrFun f₁ 0).trans (hLa _).symm
      have k₂ : y₂.1 0 = La (j x₂) := (congrFun f₂ 0).trans (hLa _).symm
      rw [k₁, k₂, h1]
    have hfst : (j x₁).1 = (j x₂).1 :=
      extendZero_injective r (f₁.symm.trans ((congrArg (extendZero 1) hy).trans f₂))
    have hsnd : (j x₁).2 = (j x₂).2 := funext fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact h2
    exact Prod.ext hfst hsnd
  refine ⟨a, b, La.contDiff.comp hg, (Lb.contDiff.comp hg).sub contDiff_const, fun t => ?_,
    fun s t => ⟨fun hst => ?_, fun hst => ?_⟩⟩
  · -- the equations of the graph along the curve
    have hfr' : ((Total.toInf (((j (γ t)).1, (j (γ t)).2, ExtSimplex.vertex 0) : Total r 1 0),
        (extendZero r (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) j (γ t)
            (circleTangentFraming (γ t)
              (f (γ t) • (f (γ t))⁻¹ • EuclideanSpace.single 0 1))).1,
          (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) j (γ t)
            (circleTangentFraming (γ t)
              (f (γ t) • (f (γ t))⁻¹ • EuclideanSpace.single 0 1))).2)),
        (⟨PUnit.unit, (f (γ t))⁻¹ • EuclideanSpace.single 0 1⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ∈ PBordStrGamma.circle.1.2 0 :=
      hfr (γ t) _
    obtain ⟨h3, h4⟩ := eq_of_mem_graph_circle hfr'
    rw [smul_smul, mul_inv_cancel₀ (hf _), one_smul, ← hvel t] at h4
    have h5 : ((f (γ t))⁻¹ • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) 0 =
        (f (γ t))⁻¹ := by
      simp
    rw [h5, ← hLa, ← hLa] at h4
    rw [← hLa] at h3
    have h4' : (f (γ t))⁻¹ =
        64 * (a t * (deriv g t).2 0 - ((g t).2 0 - 1 / 2) * La (deriv g t)) := h4
    refine ⟨h3, ?_⟩
    rw [ha, hb]
    show a t * (deriv g t).2 0 - ((g t).2 0 - 1 / 2) * La (deriv g t) = (f (γ t))⁻¹ / 64
    linarith
  · exact (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).injective
      (hinj (hplane _ _ hst.1 (sub_left_injective hst.2)))
  · have hst' : g s = g t :=
      congrArg (fun z => j (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ z)) hst
    exact ⟨congrArg La hst', congrArg (fun w => Lb w - 1 / 2) hst'⟩

/-- The framing of a closed framed manifold is as smooth as that of the bordism: `f` times the
counterclockwise framing, for a function `f` without zeros, makes the unit circle the framed
circle of radius `1/8` only if `f` is a smooth function of the angle.  A continuous framing of
the circle is the framing of some bordism, but of this one only if it is smooth. -/
theorem contDiff_of_isClosedFramedManifold_circle
    {f : Manifold.OverHalfSpace 1 Circle → ℝ} (hf : ∀ y, f y ≠ 0)
    (h : PBordFrGamma.IsClosedFramedManifold PBordStrGamma.circle
      (Manifold.OverHalfSpace 1 Circle)
      fun y => (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) (f y) (hf y)).trans
        (circleTangentFraming y)) :
    ContDiff ℝ ∞ fun t : ℝ =>
      f (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ (Circle.exp t)) := by
  obtain ⟨a, b, ha, hb, hab, -⟩ := exists_coordinates_of_isClosedFramedManifold_circle hf h
  have h1 : ContDiff ℝ ∞ fun t => 64 * (a t * deriv b t - b t * deriv a t) :=
    contDiff_const.mul ((ha.mul (contDiff_infty_iff_deriv.1 hb).2).sub
      (hb.mul (contDiff_infty_iff_deriv.1 ha).2))
  have h2 : ∀ t, 64 * (a t * deriv b t - b t * deriv a t) =
      (f (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ (Circle.exp t)))⁻¹ := fun t => by
    rw [(hab t).2]
    ring
  have h3 : (fun t : ℝ => f (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ (Circle.exp t))) =
      fun t => (64 * (a t * deriv b t - b t * deriv a t))⁻¹ := funext fun t => by rw [h2, inv_inv]
  rw [h3]
  exact h1.inv fun t => by
    rw [h2]
    exact inv_ne_zero (hf _)

/-- Among the non-zero multiples of the counterclockwise framing of the unit circle, only the
framing itself and its opposite can make it the framed circle of radius `1/8`.  An embedding
of the unit circle onto that circle which carries `c` times the framing to the framing of the
bordism, which is by the unit tangent vector, runs around it `1/c` times as fast as the standard
embedding: it closes up only if `1/c` is an integer, and it is injective only if `c` is one. -/
theorem eq_one_or_eq_neg_one_of_isClosedFramedManifold_circle {c : ℝ} (hc : c ≠ 0)
    (h : PBordFrGamma.IsClosedFramedManifold PBordStrGamma.circle
      (Manifold.OverHalfSpace 1 Circle)
      fun y => (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) c hc).trans
        (circleTangentFraming y)) :
    c = 1 ∨ c = -1 := by
  obtain ⟨a, b, ha', hb', hgraph, hexp⟩ :=
    exists_coordinates_of_isClosedFramedManifold_circle (fun _ => hc) h
  have ha : ∀ t, HasDerivAt a (deriv a t) t := fun t =>
    (ha'.differentiable (by simp) t).hasDerivAt
  have hb : ∀ t, HasDerivAt b (deriv b t) t := fun t =>
    (hb'.differentiable (by simp) t).hasDerivAt
  -- the velocity is a quarter turn of the position, at speed `1/c`
  have hode : ∀ t, deriv a t = -(c⁻¹ * b t) ∧ deriv b t = c⁻¹ * a t := fun t => by
    obtain ⟨h1, h3⟩ := hgraph t
    have hconst : HasDerivAt (fun s => a s ^ 2 + b s ^ 2) 0 t := by
      have hfun : (fun s => a s ^ 2 + b s ^ 2) = fun _ => (1 / 64 : ℝ) :=
        funext fun s => (hgraph s).1
      rw [hfun]
      exact hasDerivAt_const t _
    have h2' := (((ha t).pow 2).add ((hb t).pow 2)).unique hconst
    have h2 : a t * deriv a t + b t * deriv b t = 0 := by
      norm_num at h2'
      linarith
    constructor
    · linear_combination (-64 * deriv a t) * h1 + (64 * a t) * h2 + (-64 * b t) * h3
    · linear_combination (-64 * deriv b t) * h1 + (64 * b t) * h2 + (64 * a t) * h3
  -- two first integrals
  have hcos : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.cos (c⁻¹ * s))
      (-Real.sin (c⁻¹ * t) * c⁻¹) t := fun t => by
    have h := ((hasDerivAt_id t).const_mul c⁻¹).cos
    simpa using h
  have hsin : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.sin (c⁻¹ * s))
      (Real.cos (c⁻¹ * t) * c⁻¹) t := fun t => by
    have h := ((hasDerivAt_id t).const_mul c⁻¹).sin
    simpa using h
  have hP : ∀ t, HasDerivAt
      (fun s => a s * Real.cos (c⁻¹ * s) + b s * Real.sin (c⁻¹ * s)) 0 t := fun t => by
    have h := ((ha t).mul (hcos t)).add ((hb t).mul (hsin t))
    refine h.congr_deriv ?_
    rw [(hode t).1, (hode t).2]
    ring
  have hQ : ∀ t, HasDerivAt
      (fun s => -(a s * Real.sin (c⁻¹ * s)) + b s * Real.cos (c⁻¹ * s)) 0 t := fun t => by
    have h := (((ha t).mul (hsin t)).neg).add ((hb t).mul (hcos t))
    refine h.congr_deriv ?_
    rw [(hode t).1, (hode t).2]
    ring
  have hPc : ∀ t, a t * Real.cos (c⁻¹ * t) + b t * Real.sin (c⁻¹ * t) = a 0 := fun t => by
    have h := is_const_of_deriv_eq_zero (fun t => (hP t).differentiableAt)
      (fun t => (hP t).deriv) t 0
    simpa using h
  have hQc : ∀ t, -(a t * Real.sin (c⁻¹ * t)) + b t * Real.cos (c⁻¹ * t) = b 0 := fun t => by
    have h := is_const_of_deriv_eq_zero (fun t => (hQ t).differentiableAt)
      (fun t => (hQ t).deriv) t 0
    simpa using h
  have h0 := (hgraph 0).1
  -- the curve closes up after `2π`, so `1/c` is an integer
  obtain ⟨ha2, hb2⟩ := (hexp (2 * Real.pi) 0).2 (by rw [Circle.exp_two_pi, Circle.exp_zero])
  have e1 := hPc (2 * Real.pi)
  have e2 := hQc (2 * Real.pi)
  rw [ha2, hb2] at e1 e2
  have hC : Real.cos (c⁻¹ * (2 * Real.pi)) = 1 := by
    have h1 : (Real.cos (c⁻¹ * (2 * Real.pi)) - 1) * (1 / 64) = 0 := by
      linear_combination (a 0) * e1 + (b 0) * e2 -
        (Real.cos (c⁻¹ * (2 * Real.pi)) - 1) * h0
    have h2 : Real.cos (c⁻¹ * (2 * Real.pi)) - 1 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · norm_num at h
    linarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hC
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hn' : (n : ℝ) = c⁻¹ := mul_right_cancel₀ hpi hn
  -- after the time `2π c` the curve is back at its starting point, so `c` is an integer
  have hturn : c⁻¹ * (c * (2 * Real.pi)) = 2 * Real.pi := by
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have e3 := hPc (c * (2 * Real.pi))
  have e4 := hQc (c * (2 * Real.pi))
  rw [hturn, Real.cos_two_pi, Real.sin_two_pi] at e3 e4
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1
    (((hexp (c * (2 * Real.pi)) 0).1 ⟨by linarith, by linarith⟩).trans Circle.exp_zero)
  have hm' : c = (m : ℝ) := mul_right_cancel₀ hpi hm
  have hmn : m * n = 1 := by
    have h : ((m * n : ℤ) : ℝ) = 1 := by
      push_cast
      rw [← hm', hn', mul_inv_cancel₀ hc]
    exact_mod_cast h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn with h | h
  · left
    rw [hm', h]
    norm_num
  · right
    rw [hm', h]
    norm_num

/-- The framing matters: the unit circle with twice its counterclockwise framing is not the
framed circle of radius `1/8`.  An embedding carrying the doubled framing to the framing of the
bordism would run around the circle at half speed, and would not close up. -/
theorem not_isClosedFramedManifold_circle_two :
    ¬ PBordFrGamma.IsClosedFramedManifold PBordStrGamma.circle (Manifold.OverHalfSpace 1 Circle)
      fun y => (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) (2 : ℝ) two_ne_zero).trans
        (circleTangentFraming y) := fun h => by
  rcases eq_one_or_eq_neg_one_of_isClosedFramedManifold_circle two_ne_zero h with h | h <;>
    norm_num at h

/-- The embedding must be injective: the unit circle with half its counterclockwise framing is
not the framed circle of radius `1/8`.  A map carrying the halved framing to the framing of the
bordism would wind twice around the circle. -/
theorem not_isClosedFramedManifold_circle_half :
    ¬ PBordFrGamma.IsClosedFramedManifold PBordStrGamma.circle (Manifold.OverHalfSpace 1 Circle)
      fun y => (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) (1 / 2 : ℝ)
        one_half_pos.ne').trans (circleTangentFraming y) := fun h => by
  rcases eq_one_or_eq_neg_one_of_isClosedFramedManifold_circle one_half_pos.ne' h with h | h <;>
    norm_num at h

/-! ### Loops -/

/-- A closed framed manifold stays one when the vertex is carried along an equality of levels:
the notion does not depend on how the level `(1, …, 1)` is written. -/
theorem isClosedFramedManifold_map_eqToHom {K' : Fin n → SimplexCategory} (h : K = K')
    (p' : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K')) _⦋0⦌) :
    PBordFrGamma.IsClosedFramedManifold
        ((((PBordFrGamma n n).obj (1 : ℕ)).map (eqToHom h).op).app (op ⦋0⦌) p') M F ↔
      PBordFrGamma.IsClosedFramedManifold p' M F := by
  subst h
  have h1 : (((PBordFrGamma n n).obj (1 : ℕ)).map (eqToHom (rfl : K = K)).op).app (op ⦋0⦌) p' =
      p' := by
    rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    rfl
  rw [h1]

section Loop

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} {k : frGammaLift.{w} n ⟶ B}
  {b : (B.obj (0 : ℕ)).Obj}
  {γ : ((nFoldLoopGamma n (B ⋙ NUpleSimplicialSpace.extensionFunctor n) b).obj (1 : ℕ)).Obj}

/-- A loop that is a closed framed manifold lies over a vertex of the framed bordisms that is
this closed framed manifold. -/
theorem exists_isClosedFramedManifold (h : PBordFrGamma.IsLoopImage k γ M F) :
    ∃ (K : Fin n → SimplexCategory)
      (v : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌),
      PBordFrGamma.IsClosedFramedManifold v M F :=
  let ⟨_, _, _, hv, _⟩ := h
  ⟨_, _, hv⟩

/-- When the framed bordisms themselves are looped, a loop is a closed framed manifold exactly
when the vertex of the framed bordisms that is its cell is this manifold. -/
theorem isLoopImage_id_iff {b : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj}
    (γ : ((nFoldLoopGamma n (frGammaLift.{w} n ⋙ NUpleSimplicialSpace.extensionFunctor n)
      b).obj (1 : ℕ)).Obj) :
    PBordFrGamma.IsLoopImage (𝟙 (frGammaLift.{w} n)) γ M F ↔
      PBordFrGamma.IsClosedFramedManifold
        (ULift.down ((NUpleSimplicialSpace.iteratedLooping.toCell n _ _ (fun _ => ⦋0⦌)).app
          (op ⦋0⦌) γ)) M F := by
  have hid : ∀ e : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj,
      nFoldLoopGammaMap n (Functor.whiskerRight (𝟙 (frGammaLift.{w} n))
        (NUpleSimplicialSpace.extensionFunctor n)) (e := e) rfl = 𝟙 _ := fun e => by
    have key : ∀ (Z : frGammaLift.{w} n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
        frGammaLift.{w} n ⋙ NUpleSimplicialSpace.extensionFunctor n) (_ : Z = 𝟙 _)
        (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + 1) => ⦋0⦌)).app (op ⦋0⦌) e = e),
        nFoldLoopGammaMap n Z h = 𝟙 _ := by
      intro Z hZ h
      subst hZ
      exact HigherCat.NFoldLoopingSanity.nFoldLoopGammaMap_id n
        (frGammaLift.{w} n ⋙ NUpleSimplicialSpace.extensionFunctor n) e
    exact key _ (Functor.whiskerRight_id' _) rfl
  constructor
  · rintro ⟨e, h, γ₀, hv, he⟩
    have hb : e = b := h
    subst hb
    have he' : γ₀ = γ := (congrArg (fun t => NUpleSimplicialSpace.objMap (t.app (1 : ℕ)) γ₀)
      (hid e)).symm.trans he
    rw [← he']
    exact hv
  · intro h
    exact ⟨b, rfl, γ, h, congrArg (fun t => NUpleSimplicialSpace.objMap (t.app (1 : ℕ)) γ) (hid b)⟩

/-- The cell of a loop that is a closed framed manifold is the image of a vertex of the framed
bordisms that is this manifold: the map of loopings covers the given map on the cells. -/
theorem exists_toCell_eq_of_isLoopImage (h : PBordFrGamma.IsLoopImage k γ M F) :
    ∃ v, PBordFrGamma.IsClosedFramedManifold v M F ∧
      (NUpleSimplicialSpace.iteratedLooping.toCell n _ _ (fun _ => ⦋0⦌)).app (op ⦋0⦌) γ =
        ((k.app (1 : ℕ)).app (op _)).app (op ⦋0⦌) (ULift.up v) := by
  obtain ⟨e, h, γ₀, hv, he⟩ := h
  refine ⟨_, hv, ?_⟩
  subst he
  exact congrArg (fun t => t.app (op ⦋0⦌) γ₀)
    (HigherCat.NFoldLoopingSanity.toCell_naturality n
      ((Functor.whiskerRight (Functor.whiskerRight k (NUpleSimplicialSpace.extensionFunctor n))
        (renumberFunctor n)).app (1 : ℕ))
      (objMap_app_gammaBase_of_eq (Functor.whiskerRight
        (Functor.whiskerRight k (NUpleSimplicialSpace.extensionFunctor n)) (renumberFunctor n))
        h (1 : ℕ)) (fun _ => ⦋0⦌))

omit [NeZero n] in
/-- The map of loopings that a composite map induces is the composite of the maps of loopings
that the two maps induce. -/
theorem nFoldLoopGammaMap_whiskerRight_comp {B' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (f : B ⟶ B') {e : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj} {b' : (B'.obj (0 : ℕ)).Obj}
    (he : ((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e = b)
    (hb : ((f.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) b = b')
    (he' : (((k ≫ f).app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e = b') :
    nFoldLoopGammaMap n
        (Functor.whiskerRight (k ≫ f) (NUpleSimplicialSpace.extensionFunctor n)) he' =
      nFoldLoopGammaMap n (Functor.whiskerRight k (NUpleSimplicialSpace.extensionFunctor n))
          he ≫
        nFoldLoopGammaMap n (Functor.whiskerRight f (NUpleSimplicialSpace.extensionFunctor n))
          hb := by
  have key : ∀ (Z : frGammaLift.{w} n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      B' ⋙ NUpleSimplicialSpace.extensionFunctor n)
      (_ : Z = Functor.whiskerRight k (NUpleSimplicialSpace.extensionFunctor n) ≫
        Functor.whiskerRight f (NUpleSimplicialSpace.extensionFunctor n))
      (h'' : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + 1) => ⦋0⦌)).app (op ⦋0⦌) e = b'),
      nFoldLoopGammaMap n Z h'' =
        nFoldLoopGammaMap n (Functor.whiskerRight k (NUpleSimplicialSpace.extensionFunctor n))
            he ≫
          nFoldLoopGammaMap n (Functor.whiskerRight f (NUpleSimplicialSpace.extensionFunctor n))
            hb := by
    intro Z hZ h''
    subst hZ
    exact HigherCat.NFoldLoopingSanity.nFoldLoopGammaMap_comp _ _ he hb h''
  exact key _ (Functor.whiskerRight_comp _ _ _) he'

/-- Closed framed manifolds are carried along maps of `Γ`-objects under the framed bordisms:
the image of a loop that is `M` under the map of loopings induced by `f` is `M`, for the
composite map from the framed bordisms. -/
theorem isLoopImage_map {B' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (f : B ⟶ B')
    {b' : (B'.obj (0 : ℕ)).Obj}
    (hb : ((f.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) b = b')
    (h : PBordFrGamma.IsLoopImage k γ M F) :
    PBordFrGamma.IsLoopImage (k ≫ f)
      (NUpleSimplicialSpace.objMap ((nFoldLoopGammaMap n
        (Functor.whiskerRight f (NUpleSimplicialSpace.extensionFunctor n)) hb).app (1 : ℕ)) γ)
      M F := by
  obtain ⟨e, he, γ₀, hv, hγ⟩ := h
  subst hγ
  have he' : (((k ≫ f).app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e = b' := by
    rw [← hb, ← he]
    rfl
  exact ⟨e, he', γ₀, hv, congrArg (fun t => NUpleSimplicialSpace.objMap (t.app (1 : ℕ)) γ₀)
    (nFoldLoopGammaMap_whiskerRight_comp f he hb he')⟩

/-- The source's case is a composite map: a replacement `k` of the framed bordisms followed by
a completion `f`.  Under a composite map the loops that are `M` are exactly the images, under
the map of loopings induced by the second map, of the loops that are `M` under the first
map. -/
theorem isLoopImage_comp_iff {B' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (f : B ⟶ B')
    {b' : (B'.obj (0 : ℕ)).Obj}
    (γ' : ((nFoldLoopGamma n (B' ⋙ NUpleSimplicialSpace.extensionFunctor n) b').obj
      (1 : ℕ)).Obj) :
    PBordFrGamma.IsLoopImage (k ≫ f) γ' M F ↔
      ∃ (b : (B.obj (0 : ℕ)).Obj)
        (hb : ((f.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) b = b')
        (γ : ((nFoldLoopGamma n (B ⋙ NUpleSimplicialSpace.extensionFunctor n) b).obj
          (1 : ℕ)).Obj),
        PBordFrGamma.IsLoopImage k γ M F ∧
          NUpleSimplicialSpace.objMap ((nFoldLoopGammaMap n
            (Functor.whiskerRight f (NUpleSimplicialSpace.extensionFunctor n)) hb).app (1 : ℕ))
            γ = γ' := by
  constructor
  · rintro ⟨e, he', γ₀, hv, hγ⟩
    refine ⟨_, he', _, ⟨e, rfl, γ₀, hv, rfl⟩, ?_⟩
    rw [← hγ]
    exact (congrArg (fun t => NUpleSimplicialSpace.objMap (t.app (1 : ℕ)) γ₀)
      (nFoldLoopGammaMap_whiskerRight_comp f rfl he' he')).symm
  · rintro ⟨b, hb, γ, h, rfl⟩
    exact isLoopImage_map f hb h

/-- A loop that is a closed framed manifold is also every diffeomorphic manifold, with the
framing pulled back. -/
theorem isLoopImage_of_diffeomorph {M' : Type} [TopologicalSpace M'] [T2Space M']
    [SecondCountableTopology M'] [ChartedSpace (EuclideanHalfSpace n) M']
    [IsManifold (𝓡∂ n) ∞ M'] [CompactSpace M'] [BoundarylessManifold (𝓡∂ n) M']
    (Φ : M' ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ M) (h : PBordFrGamma.IsLoopImage k γ M F) :
    PBordFrGamma.IsLoopImage k γ M' fun x =>
      (F (Φ x)).trans (Φ.mfderivToContinuousLinearEquiv (by simp) x).symm.toLinearEquiv :=
  let ⟨e, he, γ₀, hv, hγ⟩ := h
  ⟨e, he, γ₀, isClosedFramedManifold_of_diffeomorph Φ hv, hγ⟩

end Loop

/-! ### The framed circle as a loop -/

section CircleLoop

variable {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanHalfSpace 1) N] [IsManifold (𝓡∂ 1) ∞ N] [CompactSpace N]
  [BoundarylessManifold (𝓡∂ 1) N]
  {G : (x : N) → EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentSpace (𝓡∂ 1) x}

/-- When the framed one-dimensional bordisms themselves are looped, the loop over the framed
circle is exactly the framed manifolds that the framed circle is. -/
theorem isLoopImage_id_framedCircleLoop_iff :
    PBordFrGamma.IsLoopImage (𝟙 (frGammaLift.{w} 1)) (framedCircleLoop (𝟙 _)) N G ↔
      PBordFrGamma.IsClosedFramedManifold PBordStrGamma.circle N G := by
  rw [isLoopImage_id_iff, toCell_framedCircleLoop]
  exact isClosedFramedManifold_map_eqToHom _ _

/-- When the framed bordisms themselves are looped, the identity loop at the empty bordism is
exactly the empty manifolds. -/
theorem isLoopImage_id_framedEmptyLoop_iff :
    PBordFrGamma.IsLoopImage (𝟙 (frGammaLift.{w} 1)) (framedEmptyLoop (𝟙 _)) N G ↔
      IsEmpty N := by
  rw [isLoopImage_id_iff, toCell_framedEmptyLoop]
  constructor
  · intro h
    have h' := (isClosedFramedManifold_map_eqToHom _ _).1 h
    by_contra hne
    rw [not_isEmpty_iff] at hne
    exact Set.not_nonempty_empty ((nonempty_iff h').1 hne)
  · intro h
    exact (isClosedFramedManifold_map_eqToHom _ _).2 (isClosedFramedManifold_of_isEmpty rfl)

/-- A loop that is a closed framed manifold with a point, with nothing assumed: the loop of the
framed one-dimensional bordisms over the framed circle, at the empty bordism, is the unit circle
with its counterclockwise framing. -/
theorem isLoopImage_framedCircleLoop :
    PBordFrGamma.IsLoopImage (𝟙 (frGammaLift.{w} 1)) (framedCircleLoop (𝟙 _))
      (Manifold.OverHalfSpace 1 Circle) circleTangentFraming :=
  isLoopImage_id_framedCircleLoop_iff.2 isClosedFramedManifold_circle

/-- Under every `Γ`-object under the framed one-dimensional bordisms, so in every completion of
a replacement of them, the image of the loop over the framed circle is the unit circle with its
counterclockwise framing. -/
theorem isLoopImage_framedLoopImage_framedCircleLoop
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1} (k : frGammaLift.{w} 1 ⟶ B) :
    PBordFrGamma.IsLoopImage k (framedLoopImage k (framedCircleLoop (𝟙 _)))
      (Manifold.OverHalfSpace 1 Circle) circleTangentFraming :=
  ⟨framedCircleLoopBase (𝟙 (frGammaLift.{w} 1)), rfl, framedCircleLoop (𝟙 _),
    (isLoopImage_id_iff _).1 isLoopImage_framedCircleLoop, rfl⟩

/-- Under every `Γ`-object under the framed one-dimensional bordisms, the image of the identity
loop at the empty bordism is every empty manifold. -/
theorem isLoopImage_framedLoopImage_framedEmptyLoop [IsEmpty N]
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1} (k : frGammaLift.{w} 1 ⟶ B) :
    PBordFrGamma.IsLoopImage k (framedLoopImage k (framedEmptyLoop (𝟙 _))) N G :=
  ⟨framedCircleLoopBase (𝟙 (frGammaLift.{w} 1)), rfl, framedEmptyLoop (𝟙 _),
    (isLoopImage_id_iff _).1 (isLoopImage_id_framedEmptyLoop_iff.2 inferInstance),
    rfl⟩

/-- The identity loop at the empty bordism is not the circle, neither as the image of a loop nor
as a closed framed loop. -/
theorem not_isLoopImage_framedEmptyLoop_circle :
    ¬ PBordFrGamma.IsLoopImage (𝟙 (frGammaLift.{w} 1)) (framedEmptyLoop (𝟙 _))
        (Manifold.OverHalfSpace 1 Circle) circleTangentFraming ∧
      ¬ PBordFrGamma.IsClosedFramedLoop (𝟙 (frGammaLift.{w} 1)) (framedEmptyLoop (𝟙 _))
        (Manifold.OverHalfSpace 1 Circle) circleTangentFraming := by
  have key : ¬ PBordFrGamma.IsLoopImage (𝟙 (frGammaLift.{w} 1)) (framedEmptyLoop (𝟙 _))
      (Manifold.OverHalfSpace 1 Circle) circleTangentFraming := fun h =>
    (isLoopImage_id_framedEmptyLoop_iff.1 h).false
      (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1)
  exact ⟨key, fun h => BordFrGammaSanity.not_id 0 h.1⟩

/-- The loop over the framed circle is no empty manifold. -/
theorem not_isLoopImage_framedCircleLoop_of_isEmpty [IsEmpty N] :
    ¬ PBordFrGamma.IsLoopImage (𝟙 (frGammaLift.{w} 1)) (framedCircleLoop (𝟙 _)) N G :=
  fun h => by
    have h1 := isLoopImage_id_framedCircleLoop_iff.1 h
    have h2 : (PBordStrGamma.circle.1.2 0).Nonempty :=
      (nonempty_iff isClosedFramedManifold_circle).1
        ⟨Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1⟩
    exact (IsEmpty.false : N → False) ((nonempty_iff h1).2 h2).some

/-- The identity loop at the empty bordism is no framed manifold that the framed circle is. -/
theorem not_isLoopImage_framedEmptyLoop_of_isClosedFramedManifold_circle
    (h : PBordFrGamma.IsClosedFramedManifold PBordStrGamma.circle N G) :
    ¬ PBordFrGamma.IsLoopImage (𝟙 (frGammaLift.{w} 1)) (framedEmptyLoop (𝟙 _)) N G :=
  fun hl => by
    have hE : IsEmpty N := isLoopImage_id_framedEmptyLoop_iff.1 hl
    have h2 : (PBordStrGamma.circle.1.2 0).Nonempty :=
      (nonempty_iff isClosedFramedManifold_circle).1
        ⟨Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1⟩
    exact (IsEmpty.false : N → False) ((nonempty_iff h).2 h2).some

/-- The framing matters for loops: the loop over the framed circle is not the unit circle with
twice its counterclockwise framing, neither as the image of a loop nor as a closed framed
loop. -/
theorem not_isLoopImage_framedCircleLoop_two :
    ¬ PBordFrGamma.IsLoopImage (𝟙 (frGammaLift.{w} 1)) (framedCircleLoop (𝟙 _))
        (Manifold.OverHalfSpace 1 Circle)
        (fun y => (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) (2 : ℝ)
          two_ne_zero).trans (circleTangentFraming y)) ∧
      ¬ PBordFrGamma.IsClosedFramedLoop (𝟙 (frGammaLift.{w} 1)) (framedCircleLoop (𝟙 _))
        (Manifold.OverHalfSpace 1 Circle)
        (fun y => (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) (2 : ℝ)
          two_ne_zero).trans (circleTangentFraming y)) := by
  have key : ¬ PBordFrGamma.IsLoopImage (𝟙 (frGammaLift.{w} 1)) (framedCircleLoop (𝟙 _))
      (Manifold.OverHalfSpace 1 Circle)
      (fun y => (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) (2 : ℝ)
        two_ne_zero).trans (circleTangentFraming y)) := fun h =>
    not_isClosedFramedManifold_circle_two (isLoopImage_id_framedCircleLoop_iff.1 h)
  exact ⟨key, fun h => BordFrGammaSanity.not_id 0 h.1⟩

/-- The paths of a loop matter.  There are a `Γ`-object `B` under the framed one-dimensional
bordisms, with a map `k`, and a loop `γ'` of `B` at the image of the empty bordism such that the
cell under `γ'` is the cell under the image of the loop over the framed circle; that image is
the unit circle with its counterclockwise framing, and `γ'` is not.  Here `B` is constant at
the nerve of the monoid of natural numbers, in which every cell is the one vertex, and the
second path of `γ'` runs along an edge that is not degenerate, while the paths of the image of
a loop of the framed bordisms are constant. -/
theorem exists_toCell_eq_and_isLoopImage_and_not_isLoopImage :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1) (k : frGammaLift.{w} 1 ⟶ B)
      (γ' : ((nFoldLoopGamma 1 (B ⋙ NUpleSimplicialSpace.extensionFunctor 1)
        (((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
          (framedCircleLoopBase (𝟙 (frGammaLift.{w} 1))))).obj (1 : ℕ)).Obj),
      (NUpleSimplicialSpace.iteratedLooping.toCell 1 _ _ (fun _ => ⦋0⦌)).app (op ⦋0⦌) γ' =
          (NUpleSimplicialSpace.iteratedLooping.toCell 1 _ _ (fun _ => ⦋0⦌)).app (op ⦋0⦌)
            (framedLoopImage k (framedCircleLoop (𝟙 (frGammaLift.{w} 1)))) ∧
        PBordFrGamma.IsLoopImage k
          (framedLoopImage k (framedCircleLoop (𝟙 (frGammaLift.{w} 1))))
          (Manifold.OverHalfSpace 1 Circle) circleTangentFraming ∧
        ¬ PBordFrGamma.IsLoopImage k γ' (Manifold.OverHalfSpace 1 Circle)
          circleTangentFraming := by
  obtain ⟨B, k, γ', h1, h2⟩ := HigherBord.exists_toCell_eq_and_not_isLoopImage.{w}
  exact ⟨B, k, γ', h1, isLoopImage_framedLoopImage_framedCircleLoop k, h2⟩

end CircleLoop

/-! ### In the framed bordism category -/

section Category

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} {k : frGammaLift.{w} n ⟶ B}
  {b : (B.obj (0 : ℕ)).Obj}
  {γ : ((nFoldLoopGamma n (B ⋙ NUpleSimplicialSpace.extensionFunctor n) b).obj (1 : ℕ)).Obj}

/-- In a framed bordism category the image of a loop of the framed bordisms over a closed framed
manifold is this manifold. -/
theorem isClosedFramedLoop_of_isLoopImage (hk : IsFramedBordismCategory k)
    (h : PBordFrGamma.IsLoopImage k γ M F) : PBordFrGamma.IsClosedFramedLoop k γ M F :=
  ⟨hk, γ, h, rfl⟩

/-- A closed framed manifold in the bordism category is a loop in a complete `n`-fold Segal
space, over a vertex of the bordisms that is this manifold. -/
theorem isCompleteNFoldSegal_and_exists_of_isClosedFramedLoop
    (h : PBordFrGamma.IsClosedFramedLoop k γ M F) :
    IsCompleteNFoldSegal (B.obj (1 : ℕ)) ∧ ∃ (K : Fin n → SimplexCategory)
      (v : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌),
      PBordFrGamma.IsClosedFramedManifold v M F :=
  let ⟨_, h₂, _⟩ := h.2
  ⟨BordFrGammaSanity.isCompleteNFoldSegal_obj h.1 _, exists_isClosedFramedManifold h₂⟩

/-- A closed framed manifold in the bordism category is also every diffeomorphic manifold, with
the framing pulled back. -/
theorem isClosedFramedLoop_of_diffeomorph {M' : Type} [TopologicalSpace M'] [T2Space M']
    [SecondCountableTopology M'] [ChartedSpace (EuclideanHalfSpace n) M']
    [IsManifold (𝓡∂ n) ∞ M'] [CompactSpace M'] [BoundarylessManifold (𝓡∂ n) M']
    (Φ : M' ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ M) (h : PBordFrGamma.IsClosedFramedLoop k γ M F) :
    PBordFrGamma.IsClosedFramedLoop k γ M' fun x =>
      (F (Φ x)).trans (Φ.mfderivToContinuousLinearEquiv (by simp) x).symm.toLinearEquiv :=
  let ⟨γ', h', e⟩ := h.2
  ⟨h.1, γ', isLoopImage_of_diffeomorph Φ h', e⟩

omit [NeZero n] in
/-- The framed bordisms themselves are not the framed bordism category, so under their identity
map no loop is a closed framed manifold. -/
theorem not_isClosedFramedLoop_id {m : ℕ} {b : ((frGammaLift.{w} (m + 1)).obj (0 : ℕ)).Obj}
    (γ : ((nFoldLoopGamma (m + 1) (frGammaLift.{w} (m + 1) ⋙
      NUpleSimplicialSpace.extensionFunctor (m + 1)) b).obj (1 : ℕ)).Obj)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ (m + 1)) M]
    (F : (x : M) → EuclideanSpace ℝ (Fin (m + 1)) ≃ₗ[ℝ] TangentSpace (𝓡∂ (m + 1)) x) :
    ¬ PBordFrGamma.IsClosedFramedLoop (𝟙 (frGammaLift.{w} (m + 1))) γ M F :=
  fun h => BordFrGammaSanity.not_id m h.1

end Category

/-! ### Loops up to paths -/

section Paths

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} {k : frGammaLift.{w} n ⟶ B}
  {b : (B.obj (0 : ℕ)).Obj}
  {γ γ' : ((nFoldLoopGamma n (B ⋙ NUpleSimplicialSpace.extensionFunctor n) b).obj (1 : ℕ)).Obj}

/-- Two loops in one component are the same closed framed manifolds. -/
theorem isClosedFramedLoop_congr (e : SSet.π₀.mk γ = SSet.π₀.mk γ') :
    PBordFrGamma.IsClosedFramedLoop k γ M F ↔ PBordFrGamma.IsClosedFramedLoop k γ' M F :=
  ⟨fun ⟨hk, δ, hδ, e'⟩ => ⟨hk, δ, hδ, e.symm.trans e'⟩,
    fun ⟨hk, δ, hδ, e'⟩ => ⟨hk, δ, hδ, e.trans e'⟩⟩

/-- In a framed bordism category the loops at one object that are one closed framed manifold
form one component of the looping: a closed framed manifold is one `n`-morphism up to paths. -/
theorem π₀_mk_eq_of_isClosedFramedLoop (h : PBordFrGamma.IsClosedFramedLoop k γ M F)
    (h' : PBordFrGamma.IsClosedFramedLoop k γ' M F) : SSet.π₀.mk γ = SSet.π₀.mk γ' := by
  obtain ⟨hk, δ, hδ, e⟩ := h
  obtain ⟨-, δ', hδ', e'⟩ := h'
  exact e.trans ((π₀_mk_eq_of_isLoopImage k
    (fun m K => (BordFrGammaSanity.isCompleteNFoldSegal_obj hk m).2.1 K.unop)
    (hk.isWeakEquivalence_toUnit_obj_zero _) hδ hδ').trans e'.symm)

/-- The loops that are a closed framed manifold are a component: once `γ` is the manifold,
another loop is it exactly when it lies in the component of `γ`. -/
theorem isClosedFramedLoop_iff_π₀_mk_eq (h : PBordFrGamma.IsClosedFramedLoop k γ M F) :
    PBordFrGamma.IsClosedFramedLoop k γ' M F ↔ SSet.π₀.mk γ = SSet.π₀.mk γ' :=
  ⟨π₀_mk_eq_of_isClosedFramedLoop h, fun e => (isClosedFramedLoop_congr e).1 h⟩

/-- In every framed bordism category and at the image of every empty tuple, every closed
manifold with a continuous framing is some loop. -/
theorem exists_isClosedFramedLoop (hk : IsFramedBordismCategory k)
    (hF : Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1, F q.1 q.2⟩ : TangentBundle (𝓡∂ n) M))
    (e : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj) :
    ∃ γ, PBordFrGamma.IsClosedFramedLoop k
      (b := ((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e) γ M F :=
  let ⟨γ₀, h⟩ := exists_loop_isClosedFramedManifold hF e
  ⟨_, hk, _, ⟨e, rfl, γ₀, h, rfl⟩, rfl⟩

/-- Closed framed manifolds up to paths are carried along maps of `Γ`-objects under the framed
bordisms. -/
theorem isLoopUpToPaths_map {B' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (g : B ⟶ B')
    {b' : (B'.obj (0 : ℕ)).Obj}
    (hb : ((g.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) b = b')
    (h : PBordFrGamma.IsLoopUpToPaths k γ M F) :
    PBordFrGamma.IsLoopUpToPaths (k ≫ g)
      (NUpleSimplicialSpace.objMap ((nFoldLoopGammaMap n
        (Functor.whiskerRight g (NUpleSimplicialSpace.extensionFunctor n)) hb).app (1 : ℕ)) γ)
      M F :=
  let ⟨_, hδ, e⟩ := h
  ⟨_, isLoopImage_map g hb hδ, congrArg (SSet.mapπ₀ (((nFoldLoopGammaMap n
    (Functor.whiskerRight g (NUpleSimplicialSpace.extensionFunctor n)) hb).app (1 : ℕ)).app
      (op fun _ => ⦋0⦌))) e⟩

/-- The choice of the framed bordism category does not matter: a map `g` between two of them
under the framed bordisms takes a loop at the image of an empty tuple to a closed framed
manifold exactly when the loop is that manifold. -/
theorem isClosedFramedLoop_map_iff {B' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} {g : B ⟶ B'}
    (hk : IsFramedBordismCategory k) (hk' : IsFramedBordismCategory (k ≫ g))
    {e : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj}
    (he : ((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e = b)
    {b' : (B'.obj (0 : ℕ)).Obj}
    (hb : ((g.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) b = b') :
    PBordFrGamma.IsClosedFramedLoop (k ≫ g)
      (NUpleSimplicialSpace.objMap ((nFoldLoopGammaMap n
        (Functor.whiskerRight g (NUpleSimplicialSpace.extensionFunctor n)) hb).app (1 : ℕ)) γ)
      M F ↔ PBordFrGamma.IsClosedFramedLoop k γ M F := by
  refine ⟨fun h => ?_, fun h => ⟨hk', isLoopUpToPaths_map g hb h.2⟩⟩
  obtain ⟨-, δ', hδ', -⟩ := id h
  obtain ⟨_, _, -, hF, -⟩ := exists_isClosedFramedManifold hδ'
  subst he
  obtain ⟨δ, hδ⟩ := exists_isClosedFramedLoop hk hF e
  refine (isClosedFramedLoop_iff_π₀_mk_eq hδ).2 (π₀_mk_eq_of_objMap_nFoldLoopGammaMap g
    (fun m K => (BordFrGammaSanity.isCompleteNFoldSegal_obj hk m).2.1 K.unop)
    (fun m K => (BordFrGammaSanity.isCompleteNFoldSegal_obj hk' m).2.1 K.unop)
    (BordFrGammaSanity.isWeakEquivalence_app_of_comp_eq hk hk' rfl) hb ?_)
  exact π₀_mk_eq_of_isClosedFramedLoop ⟨hk', isLoopUpToPaths_map g hb hδ.2⟩ h

/-- All framed bordism categories have the same closed framed loops, up to equivalences: each
maps by a levelwise weak equivalence to a completion of one fixed replacement of the framed
bordisms, and along this map the closed framed loops at the images of empty tuples correspond. -/
theorem exists_replacement_isClosedFramedLoop_iff (n : ℕ) [NeZero n] :
    ∃ (Q : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (j : frGammaLift.{w} n ⟶ Q),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧
        ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (k : frGammaLift.{w} n ⟶ B),
          IsFramedBordismCategory k →
            ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (a : B ⟶ C) (g : Q ⟶ C),
              k ≫ a = j ≫ g ∧ (∀ m, IsCompletion (g.app m)) ∧
                ∀ (e : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj)
                  (γ : ((nFoldLoopGamma n (B ⋙ NUpleSimplicialSpace.extensionFunctor n)
                    (((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e)).obj (1 : ℕ)).Obj)
                  (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
                  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
                  [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]
                  (F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x),
                  PBordFrGamma.IsClosedFramedLoop (k ≫ a)
                    (NUpleSimplicialSpace.objMap ((nFoldLoopGammaMap n (Functor.whiskerRight a
                      (NUpleSimplicialSpace.extensionFunctor n)) rfl).app (1 : ℕ)) γ) M F ↔
                    PBordFrGamma.IsClosedFramedLoop k γ M F := by
  obtain ⟨Q, j, hj, h⟩ := BordFrGammaSanity.exists_replacement_isCompletion.{w} n
  refine ⟨Q, j, hj, fun B k hk => ?_⟩
  obtain ⟨C, a, g, hka, -, hg⟩ := h B k hk
  exact ⟨C, a, g, hka, hg, fun e γ M _ _ _ _ _ _ _ F =>
    isClosedFramedLoop_map_iff hk ⟨Q, j, g, hka.symm, hj, hg⟩ rfl rfl⟩

open extendedFrGamma HigherCat.NUpleSimplicialSpace in
/-- Whether the manifold has a point survives the paths: when the framed bordisms are looped,
two closed framed manifolds that one loop is up to paths are both empty or both non-empty. -/
theorem nonempty_iff_of_isLoopUpToPaths_id {b : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj}
    {γ : ((nFoldLoopGamma n (frGammaLift.{w} n ⋙ NUpleSimplicialSpace.extensionFunctor n)
      b).obj (1 : ℕ)).Obj}
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N] [CompactSpace N]
    [BoundarylessManifold (𝓡∂ n) N]
    {G : (x : N) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
    (h : PBordFrGamma.IsLoopUpToPaths (𝟙 (frGammaLift.{w} n)) γ M F)
    (h' : PBordFrGamma.IsLoopUpToPaths (𝟙 (frGammaLift.{w} n)) γ N G) :
    Nonempty M ↔ Nonempty N := by
  obtain ⟨δ, hδ, e⟩ := h
  obtain ⟨δ', hδ', e'⟩ := h'
  rw [isLoopImage_id_iff] at hδ hδ'
  have hq := hasEmptyBoundary_of_isClosedFramedManifold.{w}
    (M := op (loopIndex n (zeroIndex 1)))
    ((NUpleSimplicialSpace.iteratedLooping.toCell n _ _ (fun _ => ⦋0⦌)).app (op ⦋0⦌) δ) hδ
  have hq' := hasEmptyBoundary_of_isClosedFramedManifold.{w}
    (M := op (loopIndex n (zeroIndex 1)))
    ((NUpleSimplicialSpace.iteratedLooping.toCell n _ _ (fun _ => ⦋0⦌)).app (op ⦋0⦌) δ') hδ'
  exact (nonempty_iff hδ).trans ((nonempty_iff_of_π₀_mk_eq (q := ⟨_, hq⟩) (q' := ⟨_, hq'⟩)
    ((isComponentwiseMono_emptyBoundaryIncl (1 : ℕ) _).injective_mapπ₀
      (congrArg (SSet.mapπ₀ (NUpleSimplicialSpace.iteratedLooping.toCell n
        (((extendedFrGamma.{w} n).obj (1 : ℕ))) (gammaBase (extendedFrGamma.{w} n) b (1 : ℕ))
        (zeroIndex 1))) (e.symm.trans e')))).trans (nonempty_iff hδ').symm)

end Paths

section CircleCategory

/-- A loop counts up to paths, not only as an image: some `Γ`-object under the framed
one-dimensional bordisms has a loop that is every empty manifold up to paths and is the image of
no loop over a closed framed manifold. -/
theorem exists_isLoopUpToPaths_and_not_isLoopImage
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanHalfSpace 1) N] [IsManifold (𝓡∂ 1) ∞ N] [CompactSpace N]
    [BoundarylessManifold (𝓡∂ 1) N] [IsEmpty N]
    (G : (x : N) → EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentSpace (𝓡∂ 1) x) :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1) (k : frGammaLift.{w} 1 ⟶ B)
      (γ' : ((nFoldLoopGamma 1 (B ⋙ NUpleSimplicialSpace.extensionFunctor 1)
        (((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
          (framedCircleLoopBase (𝟙 (frGammaLift.{w} 1))))).obj (1 : ℕ)).Obj),
      PBordFrGamma.IsLoopUpToPaths k γ' N G ∧ ¬ PBordFrGamma.IsLoopImage k γ' N G :=
  let ⟨B, k, γ', h, h'⟩ := exists_π₀_mk_eq_and_not_isLoopImage.{w}
  ⟨B, k, γ', ⟨_, isLoopImage_framedLoopImage_framedEmptyLoop k, h⟩, h' N G⟩

/-- Moving a loop along paths does not turn the empty manifold into the circle: the identity loop
at the empty bordism is not the circle up to paths. -/
theorem not_isLoopUpToPaths_framedEmptyLoop_circle :
    ¬ PBordFrGamma.IsLoopUpToPaths (𝟙 (frGammaLift.{w} 1)) (framedEmptyLoop (𝟙 _))
      (Manifold.OverHalfSpace 1 Circle) circleTangentFraming := by
  intro h
  let t : TopologicalSpace Empty := ⊥
  have : DiscreteTopology Empty := ⟨rfl⟩
  let c : ChartedSpace (EuclideanHalfSpace 1) Empty := ChartedSpace.empty _ _
  have : IsManifold (𝓡∂ 1) ∞ Empty :=
    { compatible := fun {e e'} he _ => absurd he (Set.notMem_empty e) }
  have : BoundarylessManifold (𝓡∂ 1) Empty := ⟨fun x => x.elim⟩
  have h0 : PBordFrGamma.IsLoopUpToPaths (𝟙 (frGammaLift.{w} 1)) (framedEmptyLoop (𝟙 _))
      Empty (fun x => x.elim) :=
    ⟨_, isLoopImage_id_framedEmptyLoop_iff.2 inferInstance, rfl⟩
  exact ((nonempty_iff_of_isLoopUpToPaths_id h0 h).2
    ⟨Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1⟩).some.elim

/-- The loop of the framed bordisms over the framed circle is not a closed framed manifold of
the bordisms themselves, which are no framed bordism category. -/
theorem not_isClosedFramedLoop_id_framedCircleLoop :
    ¬ PBordFrGamma.IsClosedFramedLoop (𝟙 (frGammaLift.{w} 1)) (framedCircleLoop (𝟙 _))
      (Manifold.OverHalfSpace 1 Circle) circleTangentFraming :=
  fun h => BordFrGammaSanity.not_id 0 h.1

/-- In every category of framed one-dimensional bordisms the image of the loop over the framed
circle is the unit circle with its counterclockwise framing, and the image of the identity loop
is every empty manifold. -/
theorem isClosedFramedLoop_circle_and_empty
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanHalfSpace 1) N] [IsManifold (𝓡∂ 1) ∞ N] [CompactSpace N]
    [BoundarylessManifold (𝓡∂ 1) N] [IsEmpty N]
    {G : (x : N) → EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentSpace (𝓡∂ 1) x}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1} {k : frGammaLift.{w} 1 ⟶ B}
    (hk : IsFramedBordismCategory k) :
    PBordFrGamma.IsClosedFramedLoop k (framedLoopImage k (framedCircleLoop (𝟙 _)))
        (Manifold.OverHalfSpace 1 Circle) circleTangentFraming ∧
      PBordFrGamma.IsClosedFramedLoop k (framedLoopImage k (framedEmptyLoop (𝟙 _))) N G :=
  ⟨⟨hk, _, isLoopImage_framedLoopImage_framedCircleLoop k, rfl⟩,
    ⟨hk, _, isLoopImage_framedLoopImage_framedEmptyLoop k, rfl⟩⟩

/-- With nothing assumed, the loop of the framed one-dimensional bordisms over the framed circle
is up to paths the unit circle with its counterclockwise framing. -/
theorem isLoopUpToPaths_framedCircleLoop :
    PBordFrGamma.IsLoopUpToPaths (𝟙 (frGammaLift.{w} 1)) (framedCircleLoop (𝟙 _))
      (Manifold.OverHalfSpace 1 Circle) circleTangentFraming :=
  ⟨_, isLoopImage_framedCircleLoop, rfl⟩

/-- Some loop is the framed circle as soon as a category of framed one-dimensional bordisms
exists, and only then: the examples of the notion need no more than that theorem. -/
theorem exists_isClosedFramedLoop_circle_iff :
    (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1) (k : frGammaLift.{w} 1 ⟶ B)
        (b : (B.obj (0 : ℕ)).Obj)
        (γ : ((nFoldLoopGamma 1 (B ⋙ NUpleSimplicialSpace.extensionFunctor 1) b).obj
          (1 : ℕ)).Obj),
      PBordFrGamma.IsClosedFramedLoop k γ (Manifold.OverHalfSpace 1 Circle)
        circleTangentFraming) ↔
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1) (k : frGammaLift.{w} 1 ⟶ B),
      IsFramedBordismCategory k :=
  ⟨fun ⟨B, k, _, _, h⟩ => ⟨B, k, h.1⟩,
    fun ⟨B, k, hk⟩ => ⟨B, k, _, _, hk, _, isLoopImage_framedLoopImage_framedCircleLoop k, rfl⟩⟩

open scoped Classical in
/-- Under every map, so in every category of framed one-dimensional bordisms, no loop is the
unit circle with the counterclockwise framing reversed at a single point: that family of
isomorphisms is not continuous, so it is no framing. -/
theorem not_isClosedFramedLoop_circle_discontinuous
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1} {k : frGammaLift.{w} 1 ⟶ B}
    {b : (B.obj (0 : ℕ)).Obj}
    (γ : ((nFoldLoopGamma 1 (B ⋙ NUpleSimplicialSpace.extensionFunctor 1) b).obj (1 : ℕ)).Obj)
    (y₀ : Manifold.OverHalfSpace 1 Circle) :
    ¬ PBordFrGamma.IsClosedFramedLoop k γ (Manifold.OverHalfSpace 1 Circle)
      (Function.update circleTangentFraming y₀
        ((LinearEquiv.neg ℝ).trans (circleTangentFraming y₀))) := by
  intro h
  obtain ⟨-, γ', h', -⟩ := h
  obtain ⟨_, _, -, hc, -⟩ := exists_isClosedFramedManifold h'
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  -- the first vector of a family of isomorphisms, seen in the plane through the embedding
  let G : ((y : Manifold.OverHalfSpace 1 Circle) →
      EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentSpace (𝓡∂ 1) y) →
      Manifold.OverHalfSpace 1 Circle → (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    fun F y => mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) circleEmbedding y (F y e)
  have hG : ∀ F : (y : Manifold.OverHalfSpace 1 Circle) →
      EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentSpace (𝓡∂ 1) y,
      (Continuous fun q : Manifold.OverHalfSpace 1 Circle × EuclideanSpace ℝ (Fin 1) =>
        (⟨q.1, F q.1 q.2⟩ : TangentBundle (𝓡∂ 1) (Manifold.OverHalfSpace 1 Circle))) →
      Continuous (G F) := fun F hF =>
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ))).continuous).comp
      ((contMDiff_circleEmbedding.continuous_tangentMap (by simp)).comp
        (hF.comp (Continuous.prodMk_left e)))
  have := (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).toEquiv.surjective.connectedSpace
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).continuous
  have : Nontrivial Circle := ⟨1, Circle.exp Real.pi, fun h => by
    have h1 := congrArg Complex.re (congrArg Subtype.val h)
    norm_num at h1⟩
  have := (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm.toEquiv.nontrivial
  have heq : G (Function.update circleTangentFraming y₀
      ((LinearEquiv.neg ℝ).trans (circleTangentFraming y₀))) = G circleTangentFraming :=
    Continuous.ext_on (dense_compl_singleton y₀) (hG _ hc) (hG _ continuous_circleTangentFraming)
      fun y hy => by simp only [G, Function.update_of_ne (show y ≠ y₀ from hy)]; rfl
  have h0 := congrFun heq y₀
  simp only [G, Function.update_self, LinearEquiv.trans_apply, LinearEquiv.neg_apply, map_neg]
    at h0
  have h2 : ∀ v : (Fin 1 → ℝ) × (Fin 1 → ℝ), -v = v → v = 0 := fun v hv =>
    Prod.ext (funext fun i => by
        have h3 := congrFun (congrArg Prod.fst hv) i
        simp only [Prod.fst_neg, Pi.neg_apply] at h3
        simpa using (by linarith : v.1 i = 0))
      (funext fun i => by
        have h3 := congrFun (congrArg Prod.snd hv) i
        simp only [Prod.snd_neg, Pi.neg_apply] at h3
        simpa using (by linarith : v.2 i = 0))
  have h4 : e = 0 := (circleTangentFraming y₀).map_eq_zero_iff.1
    ((map_eq_zero_iff _ (injective_mfderiv_circleEmbedding y₀)).1 (h2 _ h0))
  simp [e] at h4

end CircleCategory

section CategoryNonempty

open extendedFrGamma HigherCat.NUpleSimplicialSpace

variable {M N : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 1) M] [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 1) M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanHalfSpace 1) N] [IsManifold (𝓡∂ 1) ∞ N] [CompactSpace N]
  [BoundarylessManifold (𝓡∂ 1) N]
  {F : (x : M) → EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentSpace (𝓡∂ 1) x}
  {G : (x : N) → EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentSpace (𝓡∂ 1) x}

/-- The cells of two loops of the framed one-bordisms whose images lie in one component in a
category of framed one-bordisms lie in one component: the completion changes no arrows. -/
theorem π₀_mk_toCell_eq {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1}
    {k : frGammaLift.{w} 1 ⟶ B} (hk : IsFramedBordismCategory k)
    {x : ((frGammaLift.{w} 1).obj (1 : ℕ)).Obj} {y : (B.obj (1 : ℕ)).Obj}
    (h : objMap (k.app (1 : ℕ)) x = y)
    (γ₀ γ₁ : ((oneFoldExtension ((frGammaLift.{w} 1).obj (1 : ℕ))).homSpace x x).Obj)
    (e : SSet.π₀.mk (objMap (homSpaceMapOfEq (oneFoldExtensionMap (k.app (1 : ℕ)))
          (y' := (y : (oneFoldExtension (B.obj (1 : ℕ))).Obj)) h h) γ₀) =
        SSet.π₀.mk (objMap (homSpaceMapOfEq (oneFoldExtensionMap (k.app (1 : ℕ)))
          (y' := (y : (oneFoldExtension (B.obj (1 : ℕ))).Obj)) h h) γ₁)) :
    SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) γ₀) =
      SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) γ₁) := by
  subst h
  have e0 := ((SSet.mapπ₀_mk _ _).symm.trans
    (congrArg (SSet.mapπ₀ (oneFoldArrows (B.obj (1 : ℕ)) _ _)) e)).trans (SSet.mapπ₀_mk _ _)
  have hn := oneFoldArrows_naturality (k.app (1 : ℕ)) (x := x) rfl
  have e1 : SSet.π₀.mk (objMap (homSpaceMap (k.app (1 : ℕ)) x x)
        ((oneFoldArrows _ x x).app (op ⦋0⦌) γ₀)) =
      SSet.π₀.mk (objMap (homSpaceMap (k.app (1 : ℕ)) x x)
        ((oneFoldArrows _ x x).app (op ⦋0⦌) γ₁)) :=
    ((congrArg SSet.π₀.mk (congrArg (fun f => f.app (op ⦋0⦌) γ₀) hn)).symm.trans e0).trans
      (congrArg SSet.π₀.mk (congrArg (fun f => f.app (op ⦋0⦌) γ₁) hn))
  obtain ⟨P, j, c, rfl, hj, hc⟩ := hk
  have hnat : ∀ a, objMap (homSpaceMap ((j ≫ c).app (1 : ℕ)) x x) a =
      objMap (homSpaceMap (c.app (1 : ℕ)) _ _) (objMap (homSpaceMap (j.app (1 : ℕ)) x x) a) :=
    fun a => congrArg (fun f => objMap f a)
      (homSpaceMap_comp (j.app (1 : ℕ)) (c.app (1 : ℕ)) x x)
  rw [hnat, hnat] at e1
  have e2 := ((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀ (arrowProj _ _))
    (((hc (1 : ℕ)).2.2.2 _ _).bijective_mapπ₀.1
      ((SSet.mapπ₀_mk _ _).trans (e1.trans (SSet.mapπ₀_mk _ _).symm))))).trans (SSet.mapπ₀_mk _ _)
  have hv : ∀ a, arrowVertex (objMap (homSpaceMap (j.app (1 : ℕ)) x x) a) =
      ((j.app (1 : ℕ)).app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌)
        (arrowVertex a) := fun a => by
    refine congrArg (fun ψ => ψ.app (op ⦋0⦌) a)
      (?_ : (homSpaceMap (j.app (1 : ℕ)) x x).app (op (zeroIndex 0)) ≫ arrowProj _ _ =
        arrowProj _ _ ≫ _)
    dsimp only [homSpaceMap, hoPullbackFunctor.map, arrowProj]
    exact hoPullback.map_fst _ _ _ _ _
  have e3 := (hj (1 : ℕ) _).bijective_mapπ₀.1 ((SSet.mapπ₀_mk _ _).trans
    ((((congrArg SSet.π₀.mk (hv _)).symm.trans e2).trans
      (congrArg SSet.π₀.mk (hv _))).trans (SSet.mapπ₀_mk _ _).symm))
  let X := (frGammaLift.{w} 1).obj (1 : ℕ)
  let ψ : oneFoldLevel ⦋1⦌ ⟶ (consFunctor 0).obj (⦋1⦌, zeroIndex 0) :=
    fun i => Fin.cases (motive := fun i => oneFoldLevel ⦋1⦌ i ⟶
        (consFunctor 0).obj (⦋1⦌, zeroIndex 0) i) (𝟙 ⦋1⦌) (fun i => i.elim0) i
  have hψ : X.map (oneFoldCons ⦋1⦌).op ≫ X.map ψ.op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, show ψ ≫ oneFoldCons ⦋1⦌ = 𝟙 _ from
      funext (Fin.cases (Category.id_comp (𝟙 ⦋1⦌)) fun i => i.elim0), op_id, X.map_id]
  have hb : ∀ γ, (X.map ψ.op).app (op ⦋0⦌) (arrowVertex ((oneFoldArrows X x x).app (op ⦋0⦌) γ)) =
      (hoPullback.fst _ _).app (op ⦋0⦌) γ := fun γ =>
    (congrArg (fun f => (X.map ψ.op).app (op ⦋0⦌) (f.app (op ⦋0⦌) γ))
      (oneFoldArrows_fst X x x)).trans
        (congrArg (fun f => f.app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) γ)) hψ)
  exact ((congrArg SSet.π₀.mk (hb γ₀)).symm.trans
    (((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀ (X.map ψ.op)) e3)).trans
      (SSet.mapπ₀_mk _ _))).trans (congrArg SSet.π₀.mk (hb γ₁))

/-- The completion keeps the manifolds apart: in every category of framed one-bordisms no loop is
both an empty and a non-empty closed framed manifold.  So the circle is no empty manifold. -/
theorem nonempty_iff_of_isClosedFramedLoop {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1}
    {k : frGammaLift.{w} 1 ⟶ B} {b : (B.obj (0 : ℕ)).Obj}
    {γ : ((nFoldLoopGamma 1 (B ⋙ NUpleSimplicialSpace.extensionFunctor 1) b).obj (1 : ℕ)).Obj}
    (h : PBordFrGamma.IsClosedFramedLoop k γ M F) (h' : PBordFrGamma.IsClosedFramedLoop k γ N G) :
    Nonempty M ↔ Nonempty N := by
  obtain ⟨δ', ⟨e', he', γ', hv', hδ'⟩, -⟩ := h'.2
  obtain ⟨hk, δ, ⟨e, he, γ₀, hv, hδ⟩, eq⟩ := h
  obtain ⟨γ₁, hv₁⟩ := exists_loop_isClosedFramedManifold hv'.2.1 e
  have hl : PBordFrGamma.IsClosedFramedLoop k
      (objMap ((nFoldLoopGammaMap 1
        (Functor.whiskerRight k (NUpleSimplicialSpace.extensionFunctor 1)) he).app (1 : ℕ)) γ₁)
      N G :=
    ⟨hk, _, ⟨e, he, γ₁, hv₁, rfl⟩, rfl⟩
  have hπ := π₀_mk_toCell_eq hk
    (x := gammaBase ((frGammaLift.{w} 1 ⋙ NUpleSimplicialSpace.extensionFunctor 1) ⋙
      renumberFunctor 1) e (1 : ℕ))
    (y := gammaBase ((B ⋙ NUpleSimplicialSpace.extensionFunctor 1) ⋙ renumberFunctor 1) b (1 : ℕ))
    (objMap_app_gammaBase_of_eq (Functor.whiskerRight
      (Functor.whiskerRight k (NUpleSimplicialSpace.extensionFunctor 1)) (renumberFunctor 1))
      he (1 : ℕ)) γ₀ γ₁
    (((congrArg SSet.π₀.mk hδ).trans eq.symm).trans (π₀_mk_eq_of_isClosedFramedLoop h' hl))
  have hq := hasEmptyBoundary_of_isClosedFramedManifold.{w}
    (M := op (loopIndex 1 (zeroIndex 1)))
    ((NUpleSimplicialSpace.iteratedLooping.toCell 1 _ _ (fun _ => ⦋0⦌)).app (op ⦋0⦌) γ₀) hv
  have hq' := hasEmptyBoundary_of_isClosedFramedManifold.{w}
    (M := op (loopIndex 1 (zeroIndex 1)))
    ((NUpleSimplicialSpace.iteratedLooping.toCell 1 _ _ (fun _ => ⦋0⦌)).app (op ⦋0⦌) γ₁) hv₁
  exact (nonempty_iff hv).trans ((nonempty_iff_of_π₀_mk_eq (q := ⟨_, hq⟩) (q' := ⟨_, hq'⟩)
    ((isComponentwiseMono_emptyBoundaryIncl (1 : ℕ) _).injective_mapπ₀ hπ)).trans
      (nonempty_iff hv₁).symm)

/-- In every category of framed one-bordisms the image of the loop over the framed circle is no
empty manifold, and the image of the identity loop is not the circle. -/
theorem not_isClosedFramedLoop_circle_and_empty [IsEmpty N]
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1} {k : frGammaLift.{w} 1 ⟶ B}
    (hk : IsFramedBordismCategory k) :
    ¬ PBordFrGamma.IsClosedFramedLoop k (framedLoopImage k (framedCircleLoop (𝟙 _))) N G ∧
      ¬ PBordFrGamma.IsClosedFramedLoop k (framedLoopImage k (framedEmptyLoop (𝟙 _)))
        (Manifold.OverHalfSpace 1 Circle) circleTangentFraming := by
  have h := isClosedFramedLoop_circle_and_empty (N := N) (G := G) hk
  have hne : Nonempty (Manifold.OverHalfSpace 1 Circle) :=
    ⟨Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1⟩
  exact ⟨fun h' => IsEmpty.false ((nonempty_iff_of_isClosedFramedLoop h.1 h').1 hne).some,
    fun h' => IsEmpty.false ((nonempty_iff_of_isClosedFramedLoop h.2 h').2 hne).some⟩

end CategoryNonempty

end ClosedFramedManifoldSanity

end HigherBord
