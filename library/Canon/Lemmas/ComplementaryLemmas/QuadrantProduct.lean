import Canon.Manifold.ModelChange
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Products of manifolds with corners, with charts in one quadrant

The product of two manifolds with charts in the quadrants of dimensions `m` and `n` has its charts
in the product of the two quadrants.  `ComplementaryLemmas.QuadrantProduct` charts it in the quadrant of
dimension `m + n` instead, the coordinates of the first factor first.  It is the type `M × N` with
other charts, and the identity is a diffeomorphism (`Manifold.ModelChange`).

## Main definitions and results

* `ComplementaryLemmas.QuadrantProduct m n M N`, `ComplementaryLemmas.QuadrantProduct.diffeomorph`.
* `ComplementaryLemmas.QuadrantProduct.mk_mem_boundary_iff`: the boundary is `∂M × N ∪ M × ∂N`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace ComplementaryLemmas

/-! ### The product of two quadrants -/

/-- The product of two quadrants is the quadrant of the sum of the dimensions, the coordinates of
the first factor first. -/
def quadrantProdHomeomorph (m n : ℕ) :
    ModelProd (EuclideanQuadrant m) (EuclideanQuadrant n) ≃ₜ EuclideanQuadrant (m + n) where
  toFun p := ⟨WithLp.toLp 2 (Fin.append p.1.val.ofLp p.2.val.ofLp), fun i => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa using p.1.property i
    · simpa using p.2.property j⟩
  invFun x := (⟨WithLp.toLp 2 fun i => x.val (Fin.castAdd n i), fun i => x.property _⟩,
    ⟨WithLp.toLp 2 fun j => x.val (Fin.natAdd m j), fun j => x.property _⟩)
  left_inv p := Prod.ext (Subtype.ext (by ext i; simp)) (Subtype.ext (by ext i; simp))
  right_inv x := Subtype.ext (by
    ext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp)
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_fst)
    · simp only [Fin.append_right]
      exact (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_ <;> fun_prop

/-- The product of two quadrants is smoothly the quadrant. -/
theorem contMDiffOn_quadrantProdHomeomorph (m n : ℕ) (k : WithTop ℕ∞)
    (s : Set (ModelProd (EuclideanQuadrant m) (EuclideanQuadrant n))) :
    ContMDiffOn ((modelWithCornersEuclideanQuadrant m).prod (modelWithCornersEuclideanQuadrant n))
      (modelWithCornersEuclideanQuadrant (m + n)) k (quadrantProdHomeomorph m n) s := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) => WithLp.toLp 2
      (Fin.append p.1.ofLp p.2.ofLp))
    (quadrantProdHomeomorph m n).continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact (contDiff_piLp_apply 2 (i := i)).comp contDiff_fst
  · simp only [Fin.append_right]
    exact (contDiff_piLp_apply 2 (i := j)).comp contDiff_snd

/-- The quadrant is smoothly the product of two quadrants. -/
theorem contMDiffOn_quadrantProdHomeomorph_symm (m n : ℕ) (k : WithTop ℕ∞)
    (s : Set (EuclideanQuadrant (m + n))) :
    ContMDiffOn (modelWithCornersEuclideanQuadrant (m + n))
      ((modelWithCornersEuclideanQuadrant m).prod (modelWithCornersEuclideanQuadrant n)) k
      (quadrantProdHomeomorph m n).symm s := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun y : EuclideanSpace ℝ (Fin (m + n)) =>
      ((WithLp.toLp 2 fun i => y.ofLp (Fin.castAdd n i) : EuclideanSpace ℝ (Fin m)),
      (WithLp.toLp 2 fun j => y.ofLp (Fin.natAdd m j) : EuclideanSpace ℝ (Fin n))))
    (quadrantProdHomeomorph m n).symm.continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  exact ContDiff.contDiffOn (ContDiff.prodMk (contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2)
    (contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2))

/-- The product of two quadrants is defined everywhere, as `Manifold.ModelChange` asks. -/
theorem chartAt_mem_source_quadrantProdHomeomorph (m n : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanQuadrant m) (EuclideanQuadrant n)) P] (x : P) :
    chartAt (ModelProd (EuclideanQuadrant m) (EuclideanQuadrant n)) x x ∈
      (quadrantProdHomeomorph m n).toOpenPartialHomeomorph.source :=
  mem_univ _

/-- The product of two manifolds with charts in quadrants, charted in the quadrant of the sum of
the dimensions, the coordinates of the first factor first. -/
abbrev QuadrantProduct (m n : ℕ) (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanQuadrant m) M] [ChartedSpace (EuclideanQuadrant n) N] : Type _ :=
  ModelChange (quadrantProdHomeomorph m n).toOpenPartialHomeomorph (M × N)
    (chartAt_mem_source_quadrantProdHomeomorph m n (M × N))

namespace QuadrantProduct

variable (m n : ℕ) {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanQuadrant m) M] [ChartedSpace (EuclideanQuadrant n) N]

/-- The point `(x, y)` of the product. -/
def mk (x : M) (y : N) : QuadrantProduct m n M N :=
  ModelChange.equiv _ (M × N) (chartAt_mem_source_quadrantProdHomeomorph m n (M × N)) (x, y)

/-- The first coordinate of a point of the product. -/
def fst (p : QuadrantProduct m n M N) : M :=
  ((ModelChange.equiv _ (M × N) (chartAt_mem_source_quadrantProdHomeomorph m n (M × N))).symm p).1

/-- The second coordinate of a point of the product. -/
def snd (p : QuadrantProduct m n M N) : N :=
  ((ModelChange.equiv _ (M × N) (chartAt_mem_source_quadrantProdHomeomorph m n (M × N))).symm p).2

/-- The first coordinate of `(x, y)`. -/
@[simp]
theorem fst_mk (x : M) (y : N) : fst m n (mk m n x y) = x :=
  rfl

/-- The second coordinate of `(x, y)`. -/
@[simp]
theorem snd_mk (x : M) (y : N) : snd m n (mk m n x y) = y :=
  rfl

/-- A point is the pair of its coordinates. -/
@[simp]
theorem mk_fst_snd (p : QuadrantProduct m n M N) : mk m n (fst m n p) (snd m n p) = p :=
  rfl

/-- The product of two smooth manifolds is smooth. -/
instance isManifold {k : WithTop ℕ∞} [IsManifold (modelWithCornersEuclideanQuadrant m) k M]
    [IsManifold (modelWithCornersEuclideanQuadrant n) k N] :
    IsManifold (modelWithCornersEuclideanQuadrant (m + n)) k (QuadrantProduct m n M N) :=
  ModelChange.isManifold ((modelWithCornersEuclideanQuadrant m).prod
    (modelWithCornersEuclideanQuadrant n)) (modelWithCornersEuclideanQuadrant (m + n))
    (ψ := (quadrantProdHomeomorph m n).toOpenPartialHomeomorph)
    (contMDiffOn_quadrantProdHomeomorph m n k _) (contMDiffOn_quadrantProdHomeomorph_symm m n k _)
    (M × N) _

variable (M N) in
/-- The identity is a diffeomorphism from the product with its usual charts. -/
def diffeomorph (k : WithTop ℕ∞) [IsManifold (modelWithCornersEuclideanQuadrant m) k M]
    [IsManifold (modelWithCornersEuclideanQuadrant n) k N] :
    (M × N) ≃ₘ^k⟮(modelWithCornersEuclideanQuadrant m).prod (modelWithCornersEuclideanQuadrant n),
      modelWithCornersEuclideanQuadrant (m + n)⟯ QuadrantProduct m n M N :=
  ModelChange.diffeomorph ((modelWithCornersEuclideanQuadrant m).prod
    (modelWithCornersEuclideanQuadrant n)) (modelWithCornersEuclideanQuadrant (m + n))
    (ψ := (quadrantProdHomeomorph m n).toOpenPartialHomeomorph)
    (contMDiffOn_quadrantProdHomeomorph m n k _) (contMDiffOn_quadrantProdHomeomorph_symm m n k _)
    (M × N) _

/-- The diffeomorphism is the identity. -/
@[simp]
theorem diffeomorph_apply (k : WithTop ℕ∞) [IsManifold (modelWithCornersEuclideanQuadrant m) k M]
    [IsManifold (modelWithCornersEuclideanQuadrant n) k N]
    (x : M) (y : N) : diffeomorph m n M N k (x, y) = mk m n x y :=
  rfl

/-- The inverse of the diffeomorphism is the identity. -/
@[simp]
theorem diffeomorph_symm_mk (k : WithTop ℕ∞) [IsManifold (modelWithCornersEuclideanQuadrant m) k M]
    [IsManifold (modelWithCornersEuclideanQuadrant n) k N]
    (x : M) (y : N) : (diffeomorph m n M N k).symm (mk m n x y) = (x, y) :=
  rfl

/-- A point of the product is on the boundary when one of its coordinates is: the boundary is
`∂M × N ∪ M × ∂N`. -/
theorem mk_mem_boundary_iff [IsManifold (modelWithCornersEuclideanQuadrant m) 1 M]
    [IsManifold (modelWithCornersEuclideanQuadrant n) 1 N] (x : M) (y : N) :
    mk m n x y ∈ (modelWithCornersEuclideanQuadrant (m + n)).boundary (QuadrantProduct m n M N) ↔
      x ∈ (modelWithCornersEuclideanQuadrant m).boundary M ∨ y ∈
        (modelWithCornersEuclideanQuadrant n).boundary N := by
  rw [ModelChange.boundary_eq (I := (modelWithCornersEuclideanQuadrant m).prod
    (modelWithCornersEuclideanQuadrant n)) (n := 1)
    (ψ := (quadrantProdHomeomorph m n).toOpenPartialHomeomorph)
    (contMDiffOn_quadrantProdHomeomorph m n 1 _) (contMDiffOn_quadrantProdHomeomorph_symm m n 1 _)
    one_ne_zero (M × N), mk, (ModelChange.equiv _ _ _).injective.mem_set_image,
    ModelWithCorners.boundary_prod]
  exact ⟨fun h => h.symm.imp (fun h => h.1) fun h => h.2,
    fun h => h.symm.imp (fun h => ⟨mem_univ _, h⟩) fun h => ⟨h, mem_univ _⟩⟩

section Maps

variable {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace P] [ChartedSpace H P] {k : WithTop ℕ∞}
  [IsManifold (modelWithCornersEuclideanQuadrant m) k M]
    [IsManifold (modelWithCornersEuclideanQuadrant n) k N]

/-- A map to the product with smooth coordinates is smooth. -/
theorem contMDiff_mk {f : P → M} {g : P → N} (hf : ContMDiff I (modelWithCornersEuclideanQuadrant m)
    k f)
    (hg : ContMDiff I (modelWithCornersEuclideanQuadrant n) k g) : ContMDiff I
      (modelWithCornersEuclideanQuadrant (m + n)) k fun p => mk m n (f p) (g p) :=
  (diffeomorph m n M N k).contMDiff.comp (hf.prodMk hg)

variable (M N) in
/-- The first coordinate of a point of the product depends smoothly on the point. -/
theorem contMDiff_fst : ContMDiff (modelWithCornersEuclideanQuadrant (m + n))
    (modelWithCornersEuclideanQuadrant m) k (fst m n (M := M) (N := N)) :=
  _root_.contMDiff_fst.comp (diffeomorph m n M N k).symm.contMDiff

variable (M N) in
/-- The second coordinate of a point of the product depends smoothly on the point. -/
theorem contMDiff_snd : ContMDiff (modelWithCornersEuclideanQuadrant (m + n))
    (modelWithCornersEuclideanQuadrant n) k (snd m n (M := M) (N := N)) :=
  _root_.contMDiff_snd.comp (diffeomorph m n M N k).symm.contMDiff

end Maps

end QuadrantProduct

end ComplementaryLemmas
