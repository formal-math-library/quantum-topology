import Canon.Lemmas.ComplementaryLemmas.QuadrantProduct
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Prod

/-!
# Orientations of manifolds with charts in a quadrant

The tangent spaces of a manifold with charts in the quadrant of dimension `n` are the space `ℝⁿ`,
so an orientation of the manifold is a family of orientations of `ℝⁿ`,
`ComplementaryLemmas.quadrantOrientation`.  A product of two such manifolds has the product orientation,
first factor first (`ComplementaryLemmas.QuadrantProduct.orientation`).

## Main results

* `ComplementaryLemmas.QuadrantProduct.quadrantOrientation_eq_iff`: the orientation of a product is the
  standard one where both or none of the factors have the standard orientation.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module

noncomputable section

namespace ComplementaryLemmas

section ModelChange

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential of the identity, from a manifold to the same manifold with charts in another
model, is the differential of the change of models. -/
theorem mfderiv_modelChange_equiv {ψ : OpenPartialHomeomorph H H'}
    {h : ∀ x : M, chartAt H x x ∈ ψ.source} {x : M}
    (hd : MDifferentiableAt I I' (ModelChange.equiv ψ M h) x) :
    mfderiv I I' (ModelChange.equiv ψ M h) x =
      fderivWithin ℝ (I' ∘ ψ ∘ I.symm) (range I) (I (chartAt H x x)) := by
  have hx : I (chartAt H x x) = extChartAt I x x := rfl
  have key : ∀ y ∈ (extChartAt I x).target,
      writtenInExtChartAt I I' x (ModelChange.equiv ψ M h) y = (I' ∘ ψ ∘ I.symm) y := by
    intro y hy
    have h1 : extChartAt I x ((extChartAt I x).symm y) = y := (extChartAt I x).right_inv hy
    change I' (ψ (chartAt H x ((extChartAt I x).symm y))) = I' (ψ (I.symm y))
    rw [← I.left_inv (chartAt H x ((extChartAt I x).symm y))]
    exact congrArg (fun z => I' (ψ (I.symm z))) h1
  refine hd.mfderiv.trans (Filter.EventuallyEq.fderivWithin_eq ?_ ?_)
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with y hy
    exact key y hy
  · exact key _ (mem_extChartAt_target x)

end ModelChange

/-- Renaming the indices of an orientation commutes with linear equivalences. -/
theorem map_reindex {V W ι ι' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (f : ι ≃ ι') (o : _root_.Orientation ℝ V ι) :
    _root_.Orientation.map ι' e (_root_.Orientation.reindex ℝ V f o) =
      _root_.Orientation.reindex ℝ W f (_root_.Orientation.map ι e o) := by
  induction o using Module.Ray.ind with
  | h v hv => rfl

/-- The standard basis of `ℝⁿ`, indexed by its dimension. -/
def finrankBasis (n : ℕ) : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
    (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)

/-- An orientation of `ℝⁿ` is the standard one, whether or not its indices are renamed. -/
theorem reindex_eq_standard_iff {n : ℕ}
    {o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))} :
    _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n)) (finCongr finrank_euclideanSpace_fin) o
      = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation ↔
      o = (finrankBasis n).orientation := by
  rw [finrankBasis, Basis.orientation_reindex, ← Equiv.eq_symm_apply, Orientation.reindex_symm]
  rfl

/-- An orientation of `ℝⁿ` followed by one of `ℝᵐ` is the standard one when both or none of them
is. -/
theorem reindex_prod_eq_standard_iff {m n : ℕ}
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin m))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))))
    (o' : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))))
      (A : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] EuclideanSpace ℝ
      (Fin (m + n)))
    (hA : ∀ v w, A (v, w) = WithLp.toLp 2 (Fin.append v.ofLp w.ofLp)) :
    _root_.Orientation.congr A (o.prod o') = (finrankBasis (m + n)).orientation ↔
      (o = (finrankBasis m).orientation ↔ o' = (finrankBasis n).orientation) := by
  have h0 : _root_.Orientation.congr A
      ((finrankBasis m).orientation.prod (finrankBasis n).orientation) =
        (finrankBasis (m + n)).orientation := by
    rw [Orientation.prod_basis_orientation, Orientation.congr_basis_orientation]
    congr 1
    apply Basis.eq_of_apply_eq
    intro k
    obtain ⟨k, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + n)).symm).surjective
      k
    rw [Basis.reindex_apply, Basis.map_apply, Basis.reindex_apply, finrankBasis, finrankBasis,
      finrankBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · have h : (Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n))).symm ((finCongr A.finrank_eq).symm
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + n)).symm (Fin.castAdd n i))) =
          Sum.inl (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)).symm i) := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        simp [Orientation.finSumFinrankEquiv]
      rw [h, Basis.prod_apply]
      simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, hA, Basis.reindex_apply,
        Equiv.symm_apply_apply]
      ext l
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · simp [Pi.single_apply]
      · have : Fin.natAdd m l ≠ Fin.castAdd n i := fun h => by
          have := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at this
          omega
        simp [this]
    · have h : (Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n))).symm ((finCongr A.finrank_eq).symm
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + n)).symm (Fin.natAdd m j))) =
          Sum.inr (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm j) := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        simp [Orientation.finSumFinrankEquiv]
      rw [h, Basis.prod_apply]
      simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, hA, Basis.reindex_apply,
        Equiv.symm_apply_apply]
      ext l
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · have : Fin.castAdd n l ≠ Fin.natAdd m j := fun h => by
          have := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at this
          omega
        simp [this]
      · simp [Pi.single_apply]
  have hne : ∀ k, (finrankBasis k).orientation ≠ -(finrankBasis k).orientation := fun k =>
    Module.Ray.ne_neg_self _
  rcases (finrankBasis m).orientation_eq_or_eq_neg o with rfl | rfl <;>
    rcases (finrankBasis n).orientation_eq_or_eq_neg o' with rfl | rfl
  · simp [h0]
  · simp [h0, Orientation.prod_neg_right, Orientation.congr_neg, (hne _).symm]
  · simp [h0, Orientation.prod_neg_left, Orientation.congr_neg, (hne _).symm]
  · simp [h0, Orientation.prod_neg_neg, (hne _).symm]

section Basic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]
  [IsManifold (modelWithCornersEuclideanQuadrant n) 1 M]

/-- The orientation of `ℝⁿ` that an orientation of a manifold with charts in the quadrant of
dimension `n` gives at a point. -/
def quadrantOrientation (o : Manifold.Orientation (modelWithCornersEuclideanQuadrant n) M) (x : M) :
    _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) :=
  _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n)) (finCongr finrank_euclideanSpace_fin)
    (o.toFun x)

/-- A locally constant family of orientations of `ℝⁿ` is an orientation of the manifold. -/
def orientationOfQuadrant (w : M → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n))
    (h : ∀ p, ∀ᶠ y in 𝓝 p, ∀ e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n), ⇑e =
      tangentCoordChange (modelWithCornersEuclideanQuadrant n) y p y →
      _root_.Orientation.map (Fin n) e (w y) = w p) : Manifold.Orientation
        (modelWithCornersEuclideanQuadrant n) M where
  toFun x := _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n))
    (finCongr finrank_euclideanSpace_fin.symm) (w x)
  locally_const p := by
    filter_upwards [h p, (chartAt (EuclideanQuadrant n) p).open_source.mem_nhds
      (mem_chart_source _ p)] with y hy hp
    have hs : y ∈ (extChartAt (modelWithCornersEuclideanQuadrant n) p).source := by rwa
      [extChartAt_source]
    have hy' : y ∈ (extChartAt (modelWithCornersEuclideanQuadrant n) y).source :=
      mem_extChartAt_source y
    let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := LinearEquiv.ofLinearMap
      (tangentCoordChange (modelWithCornersEuclideanQuadrant n) y p y).toLinearMap
      (tangentCoordChange (modelWithCornersEuclideanQuadrant n) p y y).toLinearMap
      (LinearMap.ext fun v => (tangentCoordChange_comp ⟨⟨hs, hy'⟩, hs⟩).trans
        (tangentCoordChange_self hs))
      (LinearMap.ext fun v => (tangentCoordChange_comp ⟨⟨hy', hs⟩, hy'⟩).trans
        (tangentCoordChange_self hy'))
    exact ⟨e, fun _ => rfl, (map_reindex e _ _).trans (congrArg _ (hy e rfl))⟩

/-- The family of orientations of `ℝⁿ` of the orientation that it defines. -/
@[simp]
theorem quadrantOrientation_orientationOfQuadrant
    (w : M → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n))
    (h : ∀ p, ∀ᶠ y in 𝓝 p, ∀ e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n), ⇑e =
      tangentCoordChange (modelWithCornersEuclideanQuadrant n) y p y →
      _root_.Orientation.map (Fin n) e (w y) = w p) (x : M) :
    quadrantOrientation (orientationOfQuadrant w h) x = w x := by
  refine (Equiv.eq_symm_apply _).1 ?_
  rw [Orientation.reindex_symm]
  rfl

end Basic

namespace QuadrantProduct

variable {m n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanQuadrant m) M] [ChartedSpace (EuclideanQuadrant n) N]
  [IsManifold (modelWithCornersEuclideanQuadrant m) 1 M]
    [IsManifold (modelWithCornersEuclideanQuadrant n) 1 N]

/-- The product orientation, first factor first. -/
def orientation (o : Manifold.Orientation (modelWithCornersEuclideanQuadrant m) M)
    (o' : Manifold.Orientation (modelWithCornersEuclideanQuadrant n) N) :
    Manifold.Orientation (modelWithCornersEuclideanQuadrant (m + n)) (QuadrantProduct m n M N) :=
  ModelChange.orientation (contMDiffOn_quadrantProdHomeomorph m n 1 _)
    (contMDiffOn_quadrantProdHomeomorph_symm m n 1 _) (o.prod o')

/-- The differential of the identity from the usual product puts the coordinates of the first
factor first. -/
theorem mfderiv_equiv (x : M) (y : N) (v : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n))
    :
    mfderiv ((modelWithCornersEuclideanQuadrant m).prod (modelWithCornersEuclideanQuadrant n))
      (modelWithCornersEuclideanQuadrant (m + n)) (ModelChange.equiv _ (M × N)
      (chartAt_mem_source_quadrantProdHomeomorph m n (M × N))) (x, y) (v, w) =
        WithLp.toLp 2 (Fin.append v.ofLp w.ofLp) := by
  let L : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin (m + n))
    := LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)
      map_add' := fun p q => by
        ext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      map_smul' := fun r p => by
        ext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp }
  have hd : MDifferentiableAt ((modelWithCornersEuclideanQuadrant m).prod
    (modelWithCornersEuclideanQuadrant n)) (modelWithCornersEuclideanQuadrant (m + n))
    (ModelChange.equiv _ (M × N)
      (chartAt_mem_source_quadrantProdHomeomorph m n (M × N))) (x, y) :=
    (diffeomorph m n M N 1).mdifferentiable one_ne_zero (x, y)
  have heq : EqOn (modelWithCornersEuclideanQuadrant (m + n) ∘
    (quadrantProdHomeomorph m n).toOpenPartialHomeomorph ∘
      ((modelWithCornersEuclideanQuadrant m).prod (modelWithCornersEuclideanQuadrant n)).symm) L
        (range ((modelWithCornersEuclideanQuadrant m).prod (modelWithCornersEuclideanQuadrant n)))
        := by
    rintro _ ⟨z, rfl⟩
    have hz := ((modelWithCornersEuclideanQuadrant m).prod
      (modelWithCornersEuclideanQuadrant n)).left_inv z
    exact congrArg (fun z => (quadrantProdHomeomorph m n z).val) hz
  rw [mfderiv_modelChange_equiv hd]
  have hmem := mem_range_self (f := (modelWithCornersEuclideanQuadrant m).prod
    (modelWithCornersEuclideanQuadrant n))
    (chartAt (ModelProd (EuclideanQuadrant m) (EuclideanQuadrant n)) (x, y) (x, y))
  have h := (L.hasFDerivWithinAt.congr heq (heq hmem)).fderivWithin
    (((modelWithCornersEuclideanQuadrant m).prod (modelWithCornersEuclideanQuadrant n)).uniqueDiffOn
      _ hmem)
  exact DFunLike.congr_fun h (v, w)

/-- The product orientation is the standard one where both or none of the factors have the
standard orientation. -/
theorem quadrantOrientation_eq_iff (o : Manifold.Orientation (modelWithCornersEuclideanQuadrant m)
    M)
    (o' : Manifold.Orientation (modelWithCornersEuclideanQuadrant n) N) (x : M) (y : N) :
    quadrantOrientation (orientation o o') (mk m n x y) =
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis.orientation ↔
      (quadrantOrientation o x = (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.orientation ↔
        quadrantOrientation o' y = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation) := by
  obtain ⟨A, hA, h⟩ := ModelChange.preserves_equiv (contMDiffOn_quadrantProdHomeomorph m n 1 _)
    (contMDiffOn_quadrantProdHomeomorph_symm m n 1 _) (o.prod o')
    (h := chartAt_mem_source_quadrantProdHomeomorph m n (M × N)) (x, y)
  have h' := reindex_prod_eq_standard_iff (o.toFun x) (o'.toFun y) A
    fun v w => (hA (v, w)).trans (mfderiv_equiv x y v w)
  refine reindex_eq_standard_iff.trans (Iff.trans ?_ (h'.trans
    (iff_congr reindex_eq_standard_iff.symm reindex_eq_standard_iff.symm)))
  exact Eq.congr_left h.symm

end QuadrantProduct

end ComplementaryLemmas
