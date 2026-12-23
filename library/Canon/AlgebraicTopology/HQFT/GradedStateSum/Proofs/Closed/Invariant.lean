/-
The value of a filling over empty bases is the state sum invariant of the closed manifold.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Closed.Invariance
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.GaugeValue
import Canon.Lemmas.HQFT.StateSum.Closed.EdgeHolonomy
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.SignatureNeg

/-!
# The closed state sum invariant

A filling of a cobordism with empty bases is an oriented triangulation of a closed manifold with
paths at its vertices.  Its value is the state sum with the degrees of these paths, for every
gauge of them, hence that of every triangulation with holonomies.

* `HQFT.StateSum.Filling.isGradedStateSum_value`: the value is the state sum invariant.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open StateSum (gaugeDeg)
open scoped Manifold ContDiff

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{u} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁} [IsEmpty W.xBase₀.M] [IsEmpty W.xBase₁.M]
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ) (F : Filling W m₀ m₁)

/-- The complex of a triangulation has all the numbers as vertices. -/
theorem ncard_vertices {M : Type u} [TopologicalSpace M] (T : TriangulationB M) :
    T.complex.toPreAbstractSimplicialComplex.vertices.ncard = T.numVertices := by
  rw [show T.complex.toPreAbstractSimplicialComplex.vertices = Set.univ from
    Set.eq_univ_of_forall T.singleton_mem, Set.ncard_univ, Nat.card_fin]

/-- The edge path and the singular simplex of an edge give the same condition on holonomies. -/
theorem hasEdgeHolonomy_iff {M : Type u} [TopologicalSpace M] {T : TriangulationB M} {g : C(M, X)}
    {α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G} :
    HasEdgeHolonomy T g φ α ↔ IsEdgeHolonomy T g φ α := by
  simp only [HasEdgeHolonomy, IsEdgeHolonomy, toSingular_edge]

variable (W) in
/-- A cobordism with empty bases has no boundary. -/
theorem boundary_eq_empty : (𝓡∂ 3).boundary W.W = ∅ := by
  have h₀ : IsEmpty W.base₀.M := ‹IsEmpty W.xBase₀.M›
  have h₁ : IsEmpty W.base₁.M := ‹IsEmpty W.xBase₁.M›
  rw [← W.range_union, Set.range_eq_empty, Set.range_eq_empty, Set.union_empty]

variable (W) in
/-- A cobordism with empty bases is boundaryless. -/
theorem boundarylessManifold : BoundarylessManifold (𝓡∂ 3) W.W :=
  ModelWithCorners.Boundaryless.of_boundary_eq_empty (boundary_eq_empty W)

namespace Filling

/-- Over empty bases the signs of a filling orient its triangulation. -/
theorem exists_orientation : ∃ oT : F.T.Orientation 3, oT.sign = F.sign := by
  classical
  have hz : AlgebraicTopology.singularChainBoundary W.W 3 (F.T.signedChain F.sign) = 0 := by
    have h : AlgebraicTopology.singularChainBoundary W.W 3 (F.T.signedChain F.sign) ∈
        AlgebraicTopology.singularChainsIn W.W ((𝓡∂ 3).boundary W.W) 2 := F.isFundamentalCycle.2.1
    refine AlgebraicTopology.eq_zero_of_mem_singularChainsIn_of_disjoint ?_ h h
    rw [boundary_eq_empty W]
    exact Set.empty_disjoint _
  refine ⟨⟨F.sign, fun t ht => ?_⟩, rfl⟩
  rw [finsum_eq_sum_of_fintype]
  by_cases h3 : t.card = 3
  · rw [TriangulationB.singularChainBoundary_signedChain] at hz
    have h := DFunLike.congr_fun hz
      (TriangulationB.Simplex.toSSet (⟨t, ht, h3⟩ : F.T.Simplex 2))
    rwa [Finsupp.finsetSum_apply, Finset.sum_eq_single (⟨t, ht, h3⟩ : F.T.Simplex 2)
      (fun u _ hu => Finsupp.single_eq_of_ne fun e =>
        hu (TriangulationB.Simplex.injective_toSSet e).symm)
      (fun h => absurd (Finset.mem_univ _) h), Finsupp.single_eq_same] at h
  · refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => if_neg fun e => h3 ?_
    rw [← e]
    exact (Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s.1 s.2.2 i)).trans
      (congrArg (· - 1) s.2.2)

/-- Over empty bases the complex of a filling is a singular manifold. -/
theorem isSingularManifold : F.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold := by
  classical
  have := Function.isEmpty m₀.T.vertex
  have := Function.isEmpty m₁.T.vertex
  have hbase : ∀ t, t ∉ (F.baseComplex.map some).faces := by
    rintro _ ⟨s, hs, rfl⟩
    rcases F.mem_baseComplex.1 hs with ⟨u, hu, -⟩ | ⟨u, hu, -⟩ <;>
      exact isEmptyElim (TriangulationB.nonempty_of_mem _ u hu).choose
  have h := F.isSingularManifold_coneCompletion (f := some) (Option.some_injective _) (g := none)
    fun i => Option.some_ne_none i
  have heq : (F.T.complex.toPreAbstractSimplicialComplex.map some).coneCompletion
      (F.baseComplex.map some) none = F.T.complex.toPreAbstractSimplicialComplex.map some :=
    PreAbstractSimplicialComplex.ext (Set.ext fun t => ⟨fun ht => ht.resolve_right fun h =>
      h.2.elim (hbase _) fun h => hbase _ h.2.choose_spec, Or.inl⟩)
  rw [heq] at h
  exact IsSingularManifold.of_map (Option.some_injective _).injOn h

variable (hγ : γ.IsGFusion k)
  (hdim : ∀ (n : ℕ) (I : Fin n → C), γ.IsRepresentativeSimples k 1 I →
    ∑ i, _root_.StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 ≠ 0)
include hγ hdim

/-- Over empty bases every gauge of the degrees of a filling has its value as sum. -/
theorem degreeSum_gaugeDeg_eq_value (c₁ : m₁.Col φ R) (c₀ : m₀.Col φ R)
    (l : Fin F.T.numVertices → G) :
    R.degreeSum F.T.complex.toPreAbstractSimplicialComplex
        (F.T.signedOrderings fun s => -F.sign s) (gaugeDeg l (F.deg φ)) =
      F.value φ R c₁ c₀ := by
  classical
  have := Function.isEmpty m₀.T.vertex
  have := Function.isEmpty m₁.T.vertex
  have h0 : m₀.T.numVertices = 0 := Nat.eq_zero_of_not_pos fun h => isEmptyElim (⟨0, h⟩ : Fin _)
  have hsum : ∀ h, F.degSum φ R c₀ c₁ h = _root_.StateSum.positionalSum R.gp R.gn ∅
      (R.degreeWeight h) (fun _ _ _ _ => 1) F.T.complex.toPreAbstractSimplicialComplex
      (F.T.signedOrderings fun s => -F.sign s) := fun h => by
    have hde : (fun a b => F.edgeWeightAt φ R c₀ c₁ a b (h a b)) = R.degreeWeight h := by
      funext a b j
      rw [edgeWeightAt, Function.extend_apply' _ _ _ fun ⟨e, _⟩ => isEmptyElim e.1.1,
        Function.extend_apply' _ _ _ fun ⟨e, _⟩ => isEmptyElim e.1.1]
      rfl
    have hwt : F.triangleWeight φ R c₀ c₁ = fun _ _ _ _ => 1 := by
      funext a b c
      rw [triangleWeight, Function.extend_apply' _ _ _ fun ⟨t, _⟩ => isEmptyElim t.1.1,
        Function.extend_apply' _ _ _ fun ⟨t, _⟩ => isEmptyElim t.1.1]
    rw [degSum, hde, hwt]
  rw [Reps.degreeSum, ← hsum, value_eq_degSum, ncard_vertices, h0, Nat.sub_zero]
  refine congrArg _ (F.degSum_gaugeDeg φ R (fun v => isEmptyElim v) (fun v => isEmptyElim v)
    (fun v h₀ h₁ h' hh' _ g => F.degSum_gaugeDeg_update φ R hγ hdim c₀ c₁ h₀ h₁ hh'
      (fun a _ ha _ => ha.elim (fun ⟨v, _⟩ => isEmptyElim v) fun ⟨v, _⟩ => isEmptyElim v) g)
    fun f hf => F.isFlatOn_deg φ hf)

/-- **The value of a filling over empty bases is the state sum invariant.** -/
theorem isGradedStateSum_value (c₁ : m₁.Col φ R) (c₀ : m₀.Col φ R) :
    IsGradedStateSum k γ φ W.orientation.toOrientation W.charMap (F.value φ R c₁ c₀) := by
  classical
  have := boundarylessManifold W
  obtain ⟨oT₀, hoT⟩ := F.exists_orientation
  have hf₀ : Manifold.IsFundamentalCycle W.orientation.toOrientation oT₀.singularChain := by
    rw [← oT₀.signedChain_sign, hoT]
    exact F.isFundamentalCycle
  have hdim' : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0 := R.categoryDim_ne_zero hdim
  intro z'
  constructor
  · rintro ⟨T, oT, g', α, n, S, hS, -, -, hK, hf, hg, hα, rfl⟩
    obtain ⟨path, hpath⟩ := exists_path_edgeDegree φ T hg ((hasEdgeHolonomy_iff φ).1 hα) fun v => by
      obtain ⟨t, ht, hvt, h4⟩ := T.exists_tetrahedron_superset (T.singleton_mem v)
      obtain ⟨w, hwt, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < t.card) v
      exact ⟨w, hwv, T.down_closed t ht _ (Finset.insert_subset
        (hvt (Finset.mem_singleton_self v)) (Finset.singleton_subset_iff.2 hwt))
        (Finset.insert_nonempty _ _)⟩
    rw [gradedStateSum_eq_positionalSum R hS T oT hK α (edgeDegree φ T W.charMap path) hpath]
    refine Eq.trans ?_ (R.degreeSum_eq_of_gauge φ hγ hdim' W.orientation.toOrientation oT₀ oT
      F.isSingularManifold hK hf₀ hf W.charMap F.path path (z := F.value φ R c₁ c₀) fun l => by
        rw [hoT]
        exact F.degreeSum_gaugeDeg_eq_value φ R hγ hdim c₁ c₀ l)
    rw [Reps.degreeSum, ncard_vertices]
    rfl
  · rintro rfl
    obtain ⟨g', hg, hα⟩ := exists_isEdgeHolonomy φ F.T W.charMap F.path
    refine ⟨F.T, oT₀, g', _, R.n, R.S, R.isRepresentative, hγ, hdim', F.isSingularManifold, hf₀,
      hg, (hasEdgeHolonomy_iff φ).2 hα, ?_⟩
    refine Eq.trans ?_ (gradedStateSum_eq_positionalSum R R.isRepresentative F.T oT₀
      F.isSingularManifold _ (F.deg φ) fun e => (inv_inv _).symm).symm
    rw [F.value_eq_of_isEmpty R φ c₁ c₀, hoT]

end Filling

end HQFT.StateSum

end
