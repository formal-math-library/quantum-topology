import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Hamiltonian
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Unitary
import Canon.AlgebraicTopology.Operad.LittleCubes
import Canon.Topology.PiecewiseLinear.OrientedTriangulation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup


universe u v

open Module Filter Set CategoryTheory MonoidalCategory
open scoped InnerProductSpace

noncomputable section

def PreAbstractSimplicialComplex.dualGraph {ι : Type*} (K : PreAbstractSimplicialComplex ι) :
    SimpleGraph {t : Finset ι // t ∈ K.faces ∧ t.card = 3} where
  Adj s t := s ≠ t ∧ ∃ e : Finset ι, e.card = 2 ∧ e ⊆ s.1 ∧ e ⊆ t.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ he => ⟨he.1, he.2.2, he.2.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def PreAbstractSimplicialComplex.star {ι : Type*} [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) : PreAbstractSimplicialComplex ι where
  faces := {t | t ∈ K.faces ∧ σ ∪ t ∈ K.faces}
  isRelLowerSet_faces := fun _ ht => ⟨(K.isRelLowerSet_faces ht.1).1, fun _ hut hu =>
    ⟨(K.isRelLowerSet_faces ht.1).2 hut hu, (K.isRelLowerSet_faces ht.2).2
      (Finset.union_subset_union_right hut) (hu.mono Finset.subset_union_right)⟩⟩

def PreAbstractSimplicialComplex.dualGraphHom {ι κ : Type*} (f : ι ↪ κ)
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (h : ∀ s ∈ K.faces, s.map f ∈ L.faces) : K.dualGraph →g L.dualGraph where
  toFun t := ⟨t.1.map f, h _ t.2.1, (Finset.card_map f).trans t.2.2⟩
  map_rel' := fun ⟨hne, e, he, h₁, h₂⟩ =>
    ⟨fun heq => hne (Subtype.ext (Finset.map_injective f (congrArg Subtype.val heq))), e.map f,
      (Finset.card_map f).trans he, Finset.map_subset_map.2 h₁, Finset.map_subset_map.2 h₂⟩

/-- The closed star of the simplex `σ` in `K`, enlarged `r` times: `starBall K σ 0` is the closed
star, and `starBall K σ (r + 1)` consists of the faces of the simplices of `K` that have a vertex in
`starBall K σ r`. -/
def ComplementaryLemmas.starBall {ι : Type*} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    (σ : Finset ι) : ℕ → PreAbstractSimplicialComplex ι
  | 0 => K.star σ
  | r + 1 =>
    { faces := {t | t ∈ K.faces ∧
        ∃ s ∈ K.faces, t ⊆ s ∧ ∃ v ∈ s, {v} ∈ (ComplementaryLemmas.starBall K σ r).faces}
      isRelLowerSet_faces := fun _ ht => ⟨(K.isRelLowerSet_faces ht.1).1, fun _ hut hu =>
        ⟨(K.isRelLowerSet_faces ht.1).2 hut hu, ht.2.imp fun _ hs =>
          ⟨hs.1, hut.trans hs.2.1, hs.2.2⟩⟩⟩ }

theorem ComplementaryLemmas.starBall_faces_subset {ι : Type*} [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    ∀ r, (ComplementaryLemmas.starBall K σ r).faces ⊆ K.faces
  | 0 => fun _ ht => ht.1
  | _ + 1 => fun _ ht => ht.1

/-- A uniform scheme for local qubit Hamiltonians, the same for all surfaces and triangulations. The
qubits of a complex `L` are the edges of its dual graph: the pairs of triangles of `L` with a common
edge. To a complex `L` and a set `σ` of its vertices the scheme assigns an operator `rule L σ` on
the qubits of `L`, which does not depend on the labels of the vertices. The term of a simplex `σ` in
a triangulation `K` is the operator of the complex `starBall K σ range`, the closed star of `σ`
enlarged `range` times, and has to be Hermitian. If no `range` is given it is `0`, and the term acts
on the qubits in the closed star.

The source also bounds the number of qubits on which a term acts by an integer `k`, the same for all
the triangulations considered. That bound is not part of this structure. -/
structure QubitLocalRule where
  range : ℕ := 0
  rule : ∀ {n : ℕ} (L : PreAbstractSimplicialComplex (Fin n)), Finset (Fin n) →
    Matrix (L.dualGraph.edgeSet → Fin 2) (L.dualGraph.edgeSet → Fin 2) ℂ
  rule_map : ∀ {n m : ℕ} (e : Fin n ↪ Fin m) (L : PreAbstractSimplicialComplex (Fin n))
    (L' : PreAbstractSimplicialComplex (Fin m)) (h : L'.faces = Finset.map e '' L.faces)
    (σ : Finset (Fin n)),
    rule L' (σ.map e) = (rule L σ).submatrix
      (· ∘ (PreAbstractSimplicialComplex.dualGraphHom e fun s hs => h ▸ ⟨s, hs, rfl⟩).mapEdgeSet)
      (· ∘ (PreAbstractSimplicialComplex.dualGraphHom e fun s hs => h ▸ ⟨s, hs, rfl⟩).mapEdgeSet)
  rule_isHermitian : ∀ {n : ℕ} (L : PreAbstractSimplicialComplex (Fin n)) (σ : Finset (Fin n)),
    (rule (ComplementaryLemmas.starBall L σ range) σ).IsHermitian

open scoped Classical in
/-- The Hamiltonian of a uniform local scheme `R` on the complex `K`: the sum of one term for each
simplex `σ` of `K`, namely the operator `R.rule` of `σ` in the complex `starBall K σ R.range`,
acting as the identity on the qubits of `K` outside it.

On a surface the closed star of a simplex never contains all three qubits around a triangle. The
complex `starBall K σ 1` of the triangle `σ` does, so schemes of range `1` include the toric
code. -/
def QubitLocalRule.hamiltonian (R : QubitLocalRule) {n : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n)) :
    Matrix (K.dualGraph.edgeSet → Fin 2) (K.dualGraph.edgeSet → Fin 2) ℂ :=
  ∑ᶠ σ ∈ K.faces,
    let j := (PreAbstractSimplicialComplex.dualGraphHom (Function.Embedding.refl _)
      (K := ComplementaryLemmas.starBall K σ R.range) (L := K) fun s hs => by
        rw [Finset.map_refl]; exact ComplementaryLemmas.starBall_faces_subset K σ _ hs).mapEdgeSet
    Matrix.of fun c c' => if ∀ e ∉ Set.range j, c e = c' e
      then R.rule (ComplementaryLemmas.starBall K σ R.range) σ (c ∘ j) (c' ∘ j) else 0

def QubitLocalRule.system (R : QubitLocalRule) {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    [Fintype K.dualGraph.edgeSet] [DecidableEq K.dualGraph.edgeSet] :
    ManyBodyQuantumSystem (K.dualGraph.edgeSet → Fin 2)
      (EuclideanSpace ℂ (K.dualGraph.edgeSet → Fin 2)) :=
  ⟨EuclideanSpace.basisFun _ ℂ, R.hamiltonian K, by
    unfold QubitLocalRule.hamiltonian
    refine finsum_mem_induction _ Matrix.isHermitian_zero (fun _ _ => Matrix.IsHermitian.add)
      fun σ _ => ?_
    show Matrix.IsHermitian (Matrix.of _)
    ext c c'
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply]
    split_ifs with h₁ h₂ h₂
    · exact (R.rule_isHermitian K σ).apply _ _
    · exact absurd (fun e he => (h₁ e he).symm) h₂
    · exact absurd (fun e he => (h₂ e he).symm) h₁
    · exact star_zero _⟩

structure LabelledTriangulation (M : Type*) [TopologicalSpace M] (n : ℕ) extends Triangulation M
    where
  label : Fin n ≃ complex.vertices

open scoped Classical in
def LabelledTriangulation.scheme {M : Type*} [TopologicalSpace M] {n : ℕ}
    (Δ : LabelledTriangulation M n) : PreAbstractSimplicialComplex (Fin n) where
  faces := {s | s.image (fun i => (Δ.label i : EuclideanSpace ℝ (Fin Δ.N))) ∈ Δ.complex.faces}
  isRelLowerSet_faces := fun _ hs =>
    ⟨Finset.image_nonempty.1 (Δ.complex.isRelLowerSet_faces hs).1, fun _ hts ht =>
      Δ.complex.down_closed hs (Finset.image_subset_image hts) (ht.image _)⟩

open scoped Classical in
def LabelledTriangulation.cell {M : Type*} [TopologicalSpace M] {n : ℕ}
    (Δ : LabelledTriangulation M n) (s : Finset (Fin n)) : Set M :=
  Δ.homeo '' {x | (x : EuclideanSpace ℝ (Fin Δ.N)) ∈
    convexHull ℝ (↑(s.image fun i => (Δ.label i : EuclideanSpace ℝ (Fin Δ.N))))}

def LabelledTriangulation.IsFlip {M : Type*} [TopologicalSpace M] {n : ℕ}
    (Δ Δ' : LabelledTriangulation M n) : Prop :=
  Δ.scheme.IsPachnerMove 2 2 Δ'.scheme ∧
    ∀ s ∈ Δ.scheme.faces, s ∈ Δ'.scheme.faces → Δ.cell s = Δ'.cell s

def LabelledTriangulation.IsInflation {M : Type*} [TopologicalSpace M] {n : ℕ}
    (Δ : LabelledTriangulation M n) (Δ' : LabelledTriangulation M (n + 1)) : Prop :=
  (Δ.scheme.map Fin.castSucc).IsPachnerMove 2 1 Δ'.scheme ∧ ∀ s ∈ Δ.scheme.faces,
    s.map Fin.castSuccEmb ∈ Δ'.scheme.faces → Δ.cell s = Δ'.cell (s.map Fin.castSuccEmb)

open scoped Classical in
def PreAbstractSimplicialComplex.IsIdentityOffMove {ι ι' : Type*} (j : ι → ι')
    (K : PreAbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι')
    [Fintype K.dualGraph.edgeSet] [Fintype L.dualGraph.edgeSet] [DecidableEq K.dualGraph.edgeSet]
    [DecidableEq L.dualGraph.edgeSet] (O : EuclideanSpace ℂ (K.dualGraph.edgeSet → Fin 2) →ₗ[ℂ]
      EuclideanSpace ℂ (L.dualGraph.edgeSet → Fin 2)) : Prop :=
  let c : K.dualGraph.edgeSet → L.dualGraph.edgeSet → Prop :=
    fun e e' => Sym2.map (fun t => t.1.image j) e.1 = Sym2.map Subtype.val e'.1
  ∃ A : Matrix ({e' // ∀ e, ¬ c e e'} → Fin 2) ({e // ∀ e', ¬ c e e'} → Fin 2) ℂ, ∀ σ τ,
    O (EuclideanSpace.single τ 1) σ =
      if ∀ e e', c e e' → σ e' = τ e then A (fun e' => σ e'.1) (fun e => τ e.1) else 0

inductive PreAbstractSimplicialComplex.FlipPath {ι : Type u} [DecidableEq ι] :
    PreAbstractSimplicialComplex ι → PreAbstractSimplicialComplex ι → Type u
  | nil (K : PreAbstractSimplicialComplex ι) : FlipPath K K
  | cons {K L M : PreAbstractSimplicialComplex ι} :
      PreAbstractSimplicialComplex.IsPachnerMove 2 2 K L → FlipPath L M → FlipPath K M

def PreAbstractSimplicialComplex.FlipPath.fMoveComposite {ι : Type u} [DecidableEq ι]
    {G : PreAbstractSimplicialComplex ι → Type v} [∀ K, NormedAddCommGroup (G K)]
    [∀ K, InnerProductSpace ℂ (G K)]
    (F : ∀ {K L : PreAbstractSimplicialComplex ι}, IsPachnerMove 2 2 K L → G K ≃ₗᵢ[ℂ] G L) :
    ∀ {K L : PreAbstractSimplicialComplex ι}, FlipPath K L → (G K ≃ₗᵢ[ℂ] G L)
  | _, _, .nil K => LinearIsometryEquiv.refl ℂ (G K)
  | _, _, .cons h p => (F h).trans (fMoveComposite F p)

def PreAbstractSimplicialComplex.dualGraphRelabel {ι ι' : Type*}
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι'}
    [Fintype K.dualGraph.edgeSet] [Fintype L.dualGraph.edgeSet] [DecidableEq K.dualGraph.edgeSet]
    [DecidableEq L.dualGraph.edgeSet] (e : K.dualGraph ≃g L.dualGraph) :
    EuclideanSpace ℂ (L.dualGraph.edgeSet → Fin 2) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (K.dualGraph.edgeSet → Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e.mapEdgeSet.symm (Equiv.refl _))

def PreAbstractSimplicialComplex.FlipPath.loopUnitary {ι : Type u} [DecidableEq ι]
    {G : PreAbstractSimplicialComplex ι → Type v} [∀ K, NormedAddCommGroup (G K)]
    [∀ K, InnerProductSpace ℂ (G K)]
    (F : ∀ {K L : PreAbstractSimplicialComplex ι}, IsPachnerMove 2 2 K L → G K ≃ₗᵢ[ℂ] G L)
    {K L : PreAbstractSimplicialComplex ι} (p : FlipPath K L) (R : G L ≃ₗᵢ[ℂ] G K) :
    G K ≃ₗᵢ[ℂ] G K :=
  (p.fMoveComposite F).trans R

inductive LabelledTriangulation.FlipPath {M : Type u} [TopologicalSpace M] {n : ℕ} :
    LabelledTriangulation M n → LabelledTriangulation M n → Type u
  | nil (Δ : LabelledTriangulation M n) : FlipPath Δ Δ
  | cons {Δ Δ₁ Δ₂ : LabelledTriangulation M n} : Δ.IsFlip Δ₁ → FlipPath Δ₁ Δ₂ → FlipPath Δ Δ₂

def LabelledTriangulation.FlipPath.schemePath {M : Type u} [TopologicalSpace M] {n : ℕ} :
    ∀ {Δ Δ' : LabelledTriangulation M n}, FlipPath Δ Δ' →
      PreAbstractSimplicialComplex.FlipPath Δ.scheme Δ'.scheme
  | _, _, .nil Δ => .nil Δ.scheme
  | _, _, .cons h p => .cons h.1 p.schemePath

def LabelledTriangulation.FlipPath.Realizes {M : Type u} [TopologicalSpace M] {n : ℕ}
    {Δ Δ' : LabelledTriangulation M n} (_ : FlipPath Δ Δ') (ψ : Equiv.Perm (Fin n))
    (e : Δ.scheme.dualGraph ≃g Δ'.scheme.dualGraph) (φ : M ≃ₜ M) : Prop :=
  (∀ s ∈ Δ.scheme.faces, s.map ψ.toEmbedding ∈ Δ'.scheme.faces ∧
    φ '' Δ.cell s = Δ'.cell (s.map ψ.toEmbedding)) ∧
  ∀ t, ((e t : Finset (Fin n))) = (t : Finset (Fin n)).map ψ.toEmbedding

structure ParticleStatistics (X : Type u) [TopologicalSpace X] (V : ℕ → Type v)
    [∀ n, NormedAddCommGroup (V n)] [∀ n, InnerProductSpace ℂ (V n)] [∀ n, CompleteSpace (V n)]
    where
  basepoint : ∀ n, UnorderedConfigurationSpace (Fin n) X
  rep : ∀ n, FundamentalGroup _ (basepoint n) →* (V n ≃ₗᵢ[ℂ] V n)

def ParticleStatistics.IsNonAbelian {V : ℕ → Type v} [∀ n, NormedAddCommGroup (V n)]
    [∀ n, InnerProductSpace ℂ (V n)] [∀ n, CompleteSpace (V n)]
    (S : ParticleStatistics (Fin 2 → ℝ) V) : Prop :=
  ∃ n, ¬ ∀ g h, Commute (S.rep n g) (S.rep n h)

end
