/-
The scalar of a field theory at a closed oriented manifold does not depend on the vertex.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Vertices
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Scalar.Product
import Canon.Lemmas.Bordism.Higher.ClosedManifoldCell
import Canon.Lemmas.FusionFieldTheory.ClosedValue.CellPath
import Canon.TensorCat.TC.ScalarValue

/-!
# Values at the vertices of one closed oriented manifold

The edge between two vertices that are one closed oriented manifold lies strictly between its
intervals at every time, so all its points have empty faces: it is a path of closed cells. A
field theory therefore has the same loops and the same scalars as values at the two vertices.

## Main results

* `FusionFieldTheory.isScalarValue_iff_of_isClosedOrientedManifold`: the scalars agree.
-/

open CategoryTheory Opposite Simplicial Bundle Set HigherBord HigherCat TensorCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

omit [NeZero n] in
/-- A family of bordisms lying strictly between its two intervals has no points over one of them
alone. -/
theorem reindex_eq_empty_of_between {r l : ℕ} {M : Type}
    (γ : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 1) l)
    {J : (Fin l → ℝ) → M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hγ : GraphInf.support (EuclideanSpace ℝ (Fin n)) E (γ.1.2 0) =
      range (fun q => (familyPoint J q).toInf))
    (hbtw : ∀ t m i, (γ.1.1 i).b 0 (timePoint t) < (J t m).2 i ∧
      (J t m).2 i < (γ.1.1 i).a (Fin.last 1) (timePoint t))
    {k' : Fin n → ℕ} (g : ∀ i : Fin n, Fin (k' i + 1) →o Fin (1 + 1)) (i : Fin n)
    (hg : ∀ a b, g i a = g i b) : (γ.reindex g).1.2 0 = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro z ⟨hz, hbox⟩
  obtain ⟨q, hq⟩ := hγ.le ⟨z, hz, rfl⟩
  have h := hbox i
  rw [show z.1.1 = (familyPoint J q).toInf from hq.symm] at h
  have h1 : (γ.1.1 i).a (g i 0) (timePoint q.1) < (J q.1 q.2).2 i := h.1
  have h2 : (J q.1 q.2).2 i < (γ.1.1 i).b (g i 0) (timePoint q.1) := by
    have h' : (J q.1 q.2).2 i < (γ.1.1 i).b (g i (Fin.last (k' i))) (timePoint q.1) := h.2
    rwa [hg (Fin.last (k' i)) 0] at h'
  obtain ⟨h3, h4⟩ := hbtw q.1 q.2 i
  generalize g i 0 = c at h1 h2
  fin_cases c
  · exact absurd h2 (not_lt.2 h3.le)
  · exact absurd h1 (not_lt.2 h4.le)

section Three

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}
  {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)
  (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj)
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M]
  {o : Manifold.Orientation (𝓡∂ 3) M}

include hP in
/-- **The scalar of a closed oriented manifold.** A field theory has the same scalars as values
at two vertices that are one closed oriented manifold. -/
theorem isScalarValue_iff_of_isClosedOrientedManifold
    {p p' : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌}
    (hp : PBordStrGamma.IsClosedOrientedManifold pr φ p M o)
    (hp' : PBordStrGamma.IsClosedOrientedManifold pr φ p' M o) (z : k) :
    P.IsScalarValue Z p z ↔ P.IsScalarValue Z p' z := by
  obtain ⟨hφ, r, j, hj⟩ := hp
  obtain ⟨-, r', j', hj'⟩ := hp'
  obtain ⟨γ, R, J, h0, h1, -, -, hγ, -, -, hbtw⟩ := exists_edge_of_isEmbedding hφ hj hj'
  let F := PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3
  let ι := ((F.obj (1 : ℕ)).map (eqToHom (loopIndex_zeroIndex 3)).op)
  let γ' : Δ[1] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0))) :=
    SSet.yonedaEquiv.symm (ι.app (op ⦋1⦌) γ)
  -- the ends
  have hend : ∀ (b : Fin 2) {u : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj
      (1 : ℕ)).obj (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌},
      γ.spatial (fun _ : Fin (0 + 1) => b) = u →
        intervalVertex b ≫ γ' = SSet.const (ι.app (op ⦋0⦌) u) := by
    intro b u hu
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, ← hu]
    refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
    exact (ConcreteCategory.congr_hom (ι.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op) γ).symm
  -- the faces
  have hι : ∀ {l : ℕ} (L : Fin (0 + 3) → SimplexCategory) (ψ : L ⟶ loopIndex 3 (zeroIndex 0))
      (u : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋l⦌),
      ((F.obj (1 : ℕ)).map ψ.op).app (op ⦋l⦌) (ι.app (op ⦋l⦌) u) =
        ((F.obj (1 : ℕ)).map (ψ ≫ eqToHom (loopIndex_zeroIndex 3)).op).app (op ⦋l⦌) u := by
    intro l L ψ u
    rw [op_comp, Functor.map_comp]
    rfl
  have hunit : ∀ (L : Fin (0 + 3) → SimplexCategory) (ψ : L ⟶ loopIndex 3 (zeroIndex 0))
      (i : Fin (0 + 3)), (i : ℕ) < 3 → (∀ a b, (ψ i).toOrderHom a = (ψ i).toOrderHom b) →
        γ' ≫ (F.obj (1 : ℕ)).map ψ.op =
          ((γ' ≫ (F.map (SegalGamma.zeroHom (1 : ℕ))).app (op (loopIndex 3 (zeroIndex 0)))) ≫
            (F.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex 3 (zeroIndex 0)))) ≫
            (F.obj (1 : ℕ)).map ψ.op := by
    intro L ψ i _ hψ
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, γ', Equiv.apply_symm_apply]
    refine (StableStrTuple.eq_empty_of_eq_empty _ ?_).trans (Eq.symm ?_)
    · refine (congrArg (fun t => t.1.2 0) (hι L ψ γ)).trans ?_
      exact reindex_eq_empty_of_between γ hγ hbtw
        (fun i => ((ψ ≫ eqToHom (loopIndex_zeroIndex 3)) i).toOrderHom) i
        fun a b => congrArg ((eqToHom (loopIndex_zeroIndex 3)) i).toOrderHom (hψ a b)
    · refine (congrArg (fun t => StableStrTuple.reindex (fun i => (ψ i).toOrderHom)
        (StableStrTuple.gamma _ t)) (StableStrTuple.gamma_eq_empty _ _)).trans ?_
      refine (congrArg (StableStrTuple.reindex fun i => (ψ i).toOrderHom)
        (StableStrTuple.empty_gamma 3 _ _)).trans ?_
      exact StableStrTuple.empty_reindex 3 1 _ _
  have hfaces : ∀ {u : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj
      (1 : ℕ)).obj (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌} {s : ℕ}
      {i : M → (Fin s → ℝ) × (Fin 3 → ℝ)},
      PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ u o i →
        closedCells.HasUnitFaces 3 F (zeroIndex 0) (ι.app (op ⦋0⦌) u) := by
    intro u s i hu
    refine PBordStrGamma.haveSameFaces_map_map (EuclideanSpace ℝ (Fin 3)) E 3 3 (m := 0)
      (zeroIndex 0) _ (fun L ψ a _ hψ => ?_) _
    refine (congrArg (fun t => t.1.2 0) (hι L ψ u)).trans ?_
    exact hu.reindex_eq_empty (fun i => ((ψ ≫ eqToHom (loopIndex_zeroIndex 3)) i).toOrderHom) a
      fun x y => congrArg ((eqToHom (loopIndex_zeroIndex 3)) a).toOrderHom (hψ x y)
  rw [isScalarValue_iff_scalarLoop P hP, isScalarValue_iff_scalarLoop P hP]
  exact isLoopValue_iff_of_path (k := 3) Z γ' hunit (hfaces hj) (hfaces hj')
    (hend 0 h0) (hend 1 h1) _

end Three

end FusionFieldTheory
