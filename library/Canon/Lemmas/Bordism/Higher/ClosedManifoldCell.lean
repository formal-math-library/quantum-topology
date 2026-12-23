/-
A structured bordism all of whose faces are empty is a closed cell of the bordism category.
-/
import Canon.Bordism.Higher.ClosedManifold
import Canon.Lemmas.Bordism.Higher.CircleLoop
import Canon.Lemmas.HigherCat.ClosedCellsStrict

/-!
# Bordisms with empty faces are closed cells

In the `Γ`-object of bordisms with an `(X, E)`-structure, the value at `⟨0⟩` consists of the
empty tuples, which carry their intervals only, and the morphism `⟨0⟩ ⟶ ⟨1⟩` of `Γ` sends an
empty tuple to the empty bordism over its intervals. A bordism with no points is the empty
bordism over its intervals. So a bordism `p` of multi-index `(1, …, 1, K)`, with `k` entries
`1`, whose faces in the first `k` directions have no points has there the faces of the empty
bordism over its intervals: `p`, with the faces of the empty tuple and constant paths, is a
closed cell of dimension `k` (`HigherCat.closedCells`), and the cell under it is `p`. A closed
manifold, a bordism in as many directions as its dimension that lies strictly between its
intervals in each of them, is such a bordism: a closed oriented 4-manifold is the cell under a
closed cell of dimension 4 of the bordisms with an orientation.
-/

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace Bundle

namespace HigherBord

variable {X : Type} (F : Type) (E : X → Type) [TopologicalSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

variable {F E} in
/-- A structured bordism with no points is the empty bordism over its intervals. -/
theorem StableStrTuple.eq_empty_of_eq_empty {n d l : ℕ} {k : Fin d → ℕ}
    (p : StableStrTuple F E n d 1 k l) (h : p.1.2 0 = ∅) :
    p = StableStrTuple.empty F E n 1 p.1.1 :=
  Subtype.ext (Prod.ext rfl (funext fun β => by
    obtain rfl : β = 0 := Subsingleton.elim _ _
    exact h))

/-- A structured bordism `p` of multi-index `(1, …, 1, K)`, with `k` entries `1`, whose faces in
the first `k` directions have no points has there the faces of the image of the empty tuple
over its intervals: every structure map that is constant at one of the first `k` places sends
`p` to a bordism with no points, and then to the image of that empty tuple under the same
structure map. -/
theorem PBordStrGamma.haveSameFaces_empty (n k : ℕ) {m : ℕ} (K : Fin m → SimplexCategory)
    (p : (((PBordStrGamma F E n (m + k)).obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (hp : ∀ (L : Fin (m + k) → SimplexCategory) (φ : L ⟶ loopIndex k K) (i : Fin (m + k)),
      (i : ℕ) < k → (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        ((((PBordStrGamma F E n (m + k)).obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) p).1.2 0 = ∅) :
    HaveSameFaces k ((PBordStrGamma F E n (m + k)).obj (1 : ℕ)) K p
      ((((PBordStrGamma F E n (m + k)).map (SegalGamma.unitHom (1 : ℕ))).app
        (op (loopIndex k K))).app (op ⦋0⦌) (StableStrTuple.empty F E n 0 p.1.1)) := by
  intro L φ i hi hφ
  refine (StableStrTuple.eq_empty_of_eq_empty _ (hp L φ i hi hφ)).trans (Eq.symm ?_)
  refine (congrArg (StableStrTuple.reindex fun i => (φ i).toOrderHom)
    (StableStrTuple.empty_gamma n p.1.1 _)).trans ?_
  exact StableStrTuple.empty_reindex n 1 p.1.1 _

variable {F E} in
/-- A map of pointed sets to the one-point set sends a tuple of structured bordisms to the empty
tuple over its intervals. -/
theorem StableStrTuple.gamma_eq_empty {n d m l : ℕ} {k : Fin d → ℕ}
    (f : Fin (m + 1) → Fin (0 + 1)) (p : StableStrTuple F E n d m k l) :
    p.gamma f = StableStrTuple.empty F E n 0 p.1.1 :=
  Subtype.ext (Prod.ext rfl (funext fun j => j.elim0))

/-- A structured bordism `p` of multi-index `(1, …, 1, K)`, with `k` entries `1`, whose faces in
the first `k` directions have no points has there the faces of its own unit cell: the image, under
the morphism `⟨0⟩ ⟶ ⟨1⟩` of `Γ`, of the image of `p` under a morphism `r : ⟨1⟩ ⟶ ⟨0⟩` of `Γ`,
which is the empty tuple over the intervals of `p`. -/
theorem PBordStrGamma.haveSameFaces_map_map (n k : ℕ) {m : ℕ} (K : Fin m → SimplexCategory)
    (p : (((PBordStrGamma F E n (m + k)).obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (hp : ∀ (L : Fin (m + k) → SimplexCategory) (φ : L ⟶ loopIndex k K) (i : Fin (m + k)),
      (i : ℕ) < k → (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        ((((PBordStrGamma F E n (m + k)).obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) p).1.2 0 = ∅)
    (r : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ)) :
    HaveSameFaces k ((PBordStrGamma F E n (m + k)).obj (1 : ℕ)) K p
      ((((PBordStrGamma F E n (m + k)).map (SegalGamma.unitHom (1 : ℕ))).app
        (op (loopIndex k K))).app (op ⦋0⦌)
          ((((PBordStrGamma F E n (m + k)).map r).app (op (loopIndex k K))).app (op ⦋0⦌) p)) := by
  have e : (((PBordStrGamma F E n (m + k)).map r).app (op (loopIndex k K))).app (op ⦋0⦌) p =
      StableStrTuple.empty F E n 0 p.1.1 := StableStrTuple.gamma_eq_empty _ p
  rw [e]
  exact PBordStrGamma.haveSameFaces_empty F E n k K p hp

/-- The faces of a 4-dimensional bordism all of whose faces are empty, in the form of the
multi-index `(1, 1, 1, 1)`. Let `p` be a vertex of the level `(1, 1, 1, 1)` of the value at `⟨1⟩`
of the `Γ`-object of structured bordisms with four simplicial directions, such that every
structure map that is constant in one direction sends `p` to a bordism with no points. Then
`p`, carried to the multi-index obtained by putting four entries `⦋1⦌` in front of the empty
multi-index, has the faces of its unit cell: of the image of the empty tuple that a morphism
`r : ⟨1⟩ ⟶ ⟨0⟩` of `Γ` makes of it. -/
theorem PBordStrGamma.haveSameFaces_map_map_of_faces_eq_empty (n : ℕ)
    (p : (((PBordStrGamma F E n 4).obj (1 : ℕ)).obj
      (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
    (hp : ∀ (L : Fin 4 → SimplexCategory) (φ : L ⟶ fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))
      (i : Fin 4), (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        ((((PBordStrGamma F E n 4).obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) p).1.2 0 = ∅)
    (r : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ)) :
    HaveSameFaces 4 ((PBordStrGamma F E n 4).obj (1 : ℕ)) (zeroIndex 0)
      ((((PBordStrGamma F E n 4).obj (1 : ℕ)).map
        (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p)
      ((((PBordStrGamma F E n 4).map (SegalGamma.unitHom (1 : ℕ))).app
        (op (loopIndex 4 (zeroIndex 0)))).app (op ⦋0⦌)
          ((((PBordStrGamma F E n 4).map r).app (op (loopIndex 4 (zeroIndex 0)))).app (op ⦋0⦌)
            ((((PBordStrGamma F E n 4).obj (1 : ℕ)).map
              (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p))) :=
  PBordStrGamma.haveSameFaces_map_map F E n 4 (zeroIndex 0)
    ((((PBordStrGamma F E n 4).obj (1 : ℕ)).map
      (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p) (fun L φ i _ hφ => by
    have h := hp L (φ ≫ eqToHom (loopIndex_zeroIndex 4)) i fun a b =>
      congrArg (eqToHom (loopIndex_zeroIndex 4) i).toOrderHom (hφ a b)
    rw [op_comp, Functor.map_comp] at h
    exact h) r

/-- A 4-dimensional bordism all of whose faces are empty is a closed cell of dimension 4. Let
`p` be a vertex of the level `(1, 1, 1, 1)` of the value at `⟨1⟩` of the `Γ`-object of
structured bordisms with four simplicial directions, such that every structure map that is
constant in one direction sends `p` to a bordism with no points. Then some closed cell of
dimension 4 of the `Γ`-object has `p` as the cell under it: `p` itself, with the faces of the
empty tuple over its intervals on its faces and constant paths. The multi-index `(1, 1, 1, 1)`
is the one obtained by putting four entries `⦋1⦌` in front of the empty multi-index, and `p` is
carried along that equality. -/
theorem PBordStrGamma.exists_toCell_app_eq_of_faces_eq_empty (n : ℕ)
    (p : (((PBordStrGamma F E n 4).obj (1 : ℕ)).obj
      (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
    (hp : ∀ (L : Fin 4 → SimplexCategory) (φ : L ⟶ fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))
      (i : Fin 4), (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        ((((PBordStrGamma F E n 4).obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) p).1.2 0 = ∅) :
    ∃ c : ((closedCells 4 (PBordStrGamma F E n 4)).obj (op (zeroIndex 0))) _⦋0⦌,
      (closedCells.toCell 4 (PBordStrGamma F E n 4) (zeroIndex 0)).app (op ⦋0⦌) c =
        (((PBordStrGamma F E n 4).obj (1 : ℕ)).map
          (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p := by
  have hs := PBordStrGamma.haveSameFaces_empty F E n 4 (zeroIndex 0)
    ((((PBordStrGamma F E n 4).obj (1 : ℕ)).map
      (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p) fun L φ i _ hφ => by
    have h := hp L (φ ≫ eqToHom (loopIndex_zeroIndex 4)) i fun a b =>
      congrArg (eqToHom (loopIndex_zeroIndex 4) i).toOrderHom (hφ a b)
    rw [op_comp, Functor.map_comp] at h
    exact h
  exact ⟨closedCells.ofParallel 4 (PBordStrGamma F E n 4) (zeroIndex 0) _ _ hs,
    closedCells.toCell_ofParallel 4 (PBordStrGamma F E n 4) (zeroIndex 0) _ _ hs⟩

section ClosedManifold

open scoped Manifold ContDiff

/-- All faces of a bordism in which a manifold is embedded between the intervals have no points:
when the intervals are selected along maps one of which is constant, so that in one direction
only the first or only the second interval is kept, nothing of the bordism remains. -/
theorem PBordStrGamma.IsClosedOrientedManifold.IsEmbedding.reindex_eq_empty {n : ℕ} [NeZero n]
    {X P : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    {φ : P → OrthonormalFrameB n E}
    {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] {o : Manifold.Orientation (𝓡∂ n) M} {r : ℕ}
    {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p o j) {k' : Fin n → ℕ}
    (g : ∀ i : Fin n, Fin (k' i + 1) →o Fin (1 + 1)) (i : Fin n)
    (hg : ∀ a b, g i a = g i b) :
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
  have h1 : (p.1.1 i).a (g i 0) (ExtSimplex.vertex 0) < (j m).2 i := hbox'.1
  have h2 : (j m).2 i < (p.1.1 i).b (g i 0) (ExtSimplex.vertex 0) := by
    have h : (j m).2 i < (p.1.1 i).b (g i (Fin.last (k' i))) (ExtSimplex.vertex 0) := hbox'.2
    rwa [hg (Fin.last (k' i)) 0] at h
  have h3 := hgap m i
  have hc : g i 0 = 0 ∨ g i 0 = 1 := by
    generalize g i 0 = c
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hc with hc | hc
  · rw [hc] at h2
    exact absurd h2 (not_lt.2 h3.1.le)
  · rw [hc] at h1
    exact absurd h1 (not_lt.2 h3.2.le)

/-- A closed oriented 4-manifold is a closed cell of dimension 4 of the bordisms with an
orientation. Let the vertex `p` of the level `(1, 1, 1, 1)` of the value at `⟨1⟩` of the
`Γ`-object of structured bordisms be a closed oriented 4-manifold `M`, for a classifying pair
of the rotation group. Then some closed cell of dimension 4 of the `Γ`-object has `p` as the
cell under it, `p` being carried to the multi-index obtained by putting four entries `⦋1⦌` in
front of the empty multi-index: all faces of `p` are empty, since `M` lies strictly between the
intervals of `p` in every direction. -/
theorem PBordStrGamma.IsClosedOrientedManifold.exists_toCell_app_eq {X Q : Type}
    [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 4) Q]
    {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E]
    {pr : Q → X} {φ : Q → (orthonormalFrameBundle 4 E).TotalSpace}
    {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌}
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 4) M] {o : Manifold.Orientation (𝓡∂ 4) M}
    (h : PBordStrGamma.IsClosedOrientedManifold pr φ p M o) :
    ∃ c : (closedCells 4 (PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)).Obj,
      (closedCells.toCell 4 (PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
          (zeroIndex 0)).app (op ⦋0⦌) c =
        (((PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).map
          (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p := by
  obtain ⟨-, r, j, hj⟩ := h
  exact PBordStrGamma.exists_toCell_app_eq_of_faces_eq_empty _ E 4 p fun _ ψ i hψ =>
    hj.reindex_eq_empty (fun i => (ψ i).toOrderHom) i hψ

/-- A closed oriented 4-manifold has the faces of its unit cell. Let the vertex `p` of the
level `(1, 1, 1, 1)` of the value at `⟨1⟩` of the `Γ`-object of structured bordisms be a closed
oriented 4-manifold `M`, for a classifying pair of the rotation group, and let `r : ⟨1⟩ ⟶ ⟨0⟩`
be a morphism of `Γ`. Then `p`, carried to the multi-index obtained by putting four entries
`⦋1⦌` in front of the empty multi-index, has in all four directions the faces of the image,
under the morphism `⟨0⟩ ⟶ ⟨1⟩`, of its image under `r`: the empty bordism over the intervals of
`p`. -/
theorem PBordStrGamma.IsClosedOrientedManifold.haveSameFaces {X Q : Type}
    [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 4) Q]
    {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E]
    {pr : Q → X} {φ : Q → (orthonormalFrameBundle 4 E).TotalSpace}
    {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌}
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 4) M] {o : Manifold.Orientation (𝓡∂ 4) M}
    (h : PBordStrGamma.IsClosedOrientedManifold pr φ p M o)
    (r : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ)) :
    HaveSameFaces 4 ((PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)) (zeroIndex 0)
      ((((PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).map
        (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p)
      ((((PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).map (SegalGamma.unitHom (1 : ℕ))).app
        (op (loopIndex 4 (zeroIndex 0)))).app (op ⦋0⦌)
          ((((PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).map r).app
            (op (loopIndex 4 (zeroIndex 0)))).app (op ⦋0⦌)
              ((((PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).map
                (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p))) := by
  obtain ⟨-, _, j, hj⟩ := h
  exact PBordStrGamma.haveSameFaces_map_map_of_faces_eq_empty _ E 4 p (fun _ ψ i hψ =>
    hj.reindex_eq_empty (fun i => (ψ i).toOrderHom) i hψ) r

end ClosedManifold

end HigherBord
