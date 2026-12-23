import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.AlgebraicTopology.HQFT.XManifold
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Permutation

noncomputable section

namespace Bordism.HQFTBridge

open Set Manifold
open scoped Manifold ContDiff

section General

variable {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {φ : H ≃ₜ H'} {L : E ≃L[ℝ] E'}

/-- If `I' ∘ φ = L ∘ I`, then `I ∘ φ.symm = L.symm ∘ I'`.
General lemma for any two models with corners `I`, `I'` intertwined by a homeomorphism `φ` of
their half spaces and a continuous linear equivalence `L` of their model spaces; it is
used at `φ = rechartHomeomorph n`, `L = rechartCLE n` (both ways).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem intertwine_symm (h : ∀ x, I' (φ x) = L (I x)) (y : H') :
    I (φ.symm y) = L.symm (I' y) :=
  calc I (φ.symm y) = L.symm (L (I (φ.symm y))) := (L.symm_apply_apply _).symm
    _ = L.symm (I' y) := by rw [← h, φ.apply_symm_apply]

/-- If `I' ∘ φ = L ∘ I`, then `range I' = L '' range I`.
General lemma for intertwined models (see `intertwine_symm`); it shows that
the two half spaces correspond under the linear map.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem range_eq_image_of_intertwine (h : ∀ x, I' (φ x) = L (I x)) :
    range I' = L '' range I := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨I (φ.symm a), mem_range_self _, by rw [← h, φ.apply_symm_apply]⟩
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨φ b, h b⟩

/-- If `I' ∘ φ = L ∘ I`, then `φ` is `C^k` from the model space `H` (model `I`) to the model
space `H'` (model `I'`), for every smoothness degree `k`.
General lemma for intertwined models; with `intertwine_symm` it gives both directions of
`rechartDiffeomorph` (the diffeomorphism of the two half spaces).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem contMDiff_of_intertwine (h : ∀ x, I' (φ x) = L (I x)) (k : WithTop ℕ∞) :
    ContMDiff I I' k φ := by
  rw [contMDiff_iff]
  refine ⟨φ.continuous, fun x y => ?_⟩
  refine L.contDiff.contDiffOn.congr fun z hz => ?_
  have hz' : z ∈ range I := by
    rw [extChartAt_target] at hz
    exact hz.1.2
  change I' (φ (I.symm z)) = L z
  rw [h, I.right_inv hz']

/-- The charted space over `H'` obtained from a charted space over `H` by composing every chart
with the homeomorphism `φ : H ≃ₜ H'` (Mathlib's `ChartedSpace.comp` over the one-chart atlas of
`H` by `φ`). It is a `def`, not an instance.
General construction; at `φ = rechartHomeomorph n`, it is `rechartChartedSpace`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
@[reducible] def transferChartedSpace (φ : H ≃ₜ H') (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : ChartedSpace H' M :=
  letI : ChartedSpace H' H := φ.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  ChartedSpace.comp H' H M

/-- If `I' ∘ φ = L ∘ I`, a `C^k` manifold over `I` is a `C^k` manifold over `I'` with the charts
composed with `φ` (`transferChartedSpace`): every transition map of the new atlas is
`L ∘ (a transition map of the old atlas, read in `I`) ∘ L.symm`.
General lemma for intertwined models, any smoothness degree `k`; its instance at the two models
is `isManifold_rechart`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isManifold_transfer (h : ∀ x, I' (φ x) = L (I x)) (k : WithTop ℕ∞) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I k M] :
    (letI := transferChartedSpace φ M; IsManifold I' k M) := by
  let _ := transferChartedSpace φ M
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨f, hf, g, hg, rfl⟩ ⟨f', hf', g', hg', rfl⟩
  obtain rfl : g = φ.toOpenPartialHomeomorph := hg
  obtain rfl : g' = φ.toOpenPartialHomeomorph := hg'
  have hT : f.symm ≫ₕ f' ∈ contDiffGroupoid k I := HasGroupoid.compatible hf hf'
  have hT' : ContDiffOn ℝ k (I ∘ (f.symm ≫ₕ f') ∘ I.symm)
      (I.symm ⁻¹' (f.symm ≫ₕ f').source ∩ range I) := (mem_groupoid_of_pregroupoid.1 hT).1
  have hL := L.contDiff.comp_contDiffOn (hT'.comp L.symm.contDiff.contDiffOn
    (mapsTo_preimage _ _))
  refine (hL.mono ?_).congr ?_
  · rintro y ⟨hy, a, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [mfld_simps] at hy ⊢
      rw [← intertwine_symm h, I.left_inv]
      simpa using hy
    · rw [← intertwine_symm h]
      exact mem_range_self _
  · rintro y ⟨-, a, rfl⟩
    simp only [Function.comp_apply, ← intertwine_symm h, I.left_inv]
    simp only [mfld_simps]
    rw [h]

/-- If `I' ∘ φ = L ∘ I`, the boundary of `M` over `I'` (charts composed with `φ`) is the boundary
of `M` over `I`: a point's image in the model space is moved by `L`, and `L` carries the frontier
of `range I` onto the frontier of `range I'`.
General lemma for intertwined models; its instance at the two models is
`boundary_rechart` (the boundary points correspond).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem boundary_transfer (h : ∀ x, I' (φ x) = L (I x)) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] :
    (letI := transferChartedSpace φ M; I'.boundary M) = I.boundary M := by
  let _ := transferChartedSpace φ M
  ext x
  change extChartAt I' x x ∈ frontier (range I') ↔ extChartAt I x x ∈ frontier (range I)
  have e1 : extChartAt I' x x = L (extChartAt I x x) := h _
  rw [e1, range_eq_image_of_intertwine h, ← L.coe_toHomeomorph, ← Homeomorph.image_frontier]
  exact L.toHomeomorph.injective.mem_set_image

end General

/-- The continuous linear equivalence of the model spaces that moves the half coordinate from
FIRST to LAST: `x ↦ ((x (i + 1))ᵢ, x 0)`, from `EuclideanSpace ℝ (Fin (n + 1))` (the model space
of `𝓡∂ (n + 1)`, HQFT's carrier) to `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)` (the
model space of `(𝓡 n).prod (𝓡∂ 1)`, the Cobordism carrier). Its inverse is
`(y, t) ↦ Fin.cons (t 0) y` (`rechartCLE_symm_apply`).
Every `n : ℕ`; no hypothesis.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def rechartCLE (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (WithLp.toLp 2 fun i => x i.succ, WithLp.toLp 2 fun _ => x 0)
      invFun := fun p => WithLp.toLp 2 (Fin.cons (p.2 0) fun i => p.1 i)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      left_inv := fun x => by
        ext i
        cases i using Fin.cases <;> simp
      right_inv := fun p => by
        ext i
        · simp
        · simp [Fin.fin_one_eq_zero i] }

/-- The formula of `rechartCLE`: the tail coordinates go first, the head coordinate `x 0` (the
half coordinate of `𝓡∂ (n + 1)`) goes last.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem rechartCLE_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rechartCLE n x = (WithLp.toLp 2 fun i => x i.succ, WithLp.toLp 2 fun _ => x 0) :=
  rfl

/-- The formula of the inverse of `rechartCLE`: the last coordinate goes back to the front.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem rechartCLE_symm_apply (n : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :
    (rechartCLE n).symm p = WithLp.toLp 2 (Fin.cons (p.2 0) fun i => p.1 i) :=
  rfl

/-- Round trip on the HQFT side: `rechartCLE⁻¹ ∘ rechartCLE = id`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem rechartCLE_symm_apply_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (rechartCLE n).symm (rechartCLE n x) = x :=
  (rechartCLE n).symm_apply_apply x

/-- Round trip on the Cobordism side: `rechartCLE ∘ rechartCLE⁻¹ = id`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem rechartCLE_apply_symm_apply (n : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :
    rechartCLE n ((rechartCLE n).symm p) = p :=
  (rechartCLE n).apply_symm_apply p

/-- The homeomorphism of the two half spaces induced by `rechartCLE`: from
`EuclideanHalfSpace (n + 1)` (`0 ≤ x 0`, half coordinate first) to
`ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)` (`0 ≤ t 0`, half coordinate last).
The smooth version is `rechartDiffeomorph`. Every `n : ℕ`; no hypothesis.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def rechartHomeomorph (n : ℕ) :
    EuclideanHalfSpace (n + 1) ≃ₜ ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1) where
  toFun x := ((rechartCLE n x.1).1, ⟨(rechartCLE n x.1).2, x.2⟩)
  invFun p := ⟨(rechartCLE n).symm (p.1, p.2.1), p.2.2⟩
  left_inv x := Subtype.ext ((rechartCLE n).symm_apply_apply x.1)
  right_inv p := by
    have h := (rechartCLE n).apply_symm_apply (p.1, p.2.1)
    change (_, _) = (p.1, p.2)
    rw [Prod.mk.injEq]
    exact ⟨congrArg Prod.fst h, Subtype.ext (congrArg Prod.snd h)⟩
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_fst.comp ((rechartCLE n).continuous.comp continuous_subtype_val)
    · exact (continuous_snd.comp
        ((rechartCLE n).continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (rechartCLE n).symm.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- The two models correspond: `(𝓡 n).prod (𝓡∂ 1) ∘ rechartHomeomorph n = rechartCLE n ∘ 𝓡∂ (n+1)`.
The re-charting is a re-charting of the models, not only of the half spaces.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem model_rechartHomeomorph (n : ℕ) (x : EuclideanHalfSpace (n + 1)) :
    ((𝓡 n).prod (𝓡∂ 1)) (rechartHomeomorph n x) = rechartCLE n ((𝓡∂ (n + 1)) x) :=
  rfl

/-- Round trip on the HQFT half space.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem rechartHomeomorph_symm_apply_apply (n : ℕ) (x : EuclideanHalfSpace (n + 1)) :
    (rechartHomeomorph n).symm (rechartHomeomorph n x) = x :=
  (rechartHomeomorph n).symm_apply_apply x

/-- Round trip on the Cobordism half space.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem rechartHomeomorph_apply_symm_apply (n : ℕ)
    (p : ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) :
    rechartHomeomorph n ((rechartHomeomorph n).symm p) = p :=
  (rechartHomeomorph n).apply_symm_apply p

/-- The smooth version of `rechartHomeomorph`: a `C^∞` diffeomorphism from
`EuclideanHalfSpace (n + 1)` with the model `𝓡∂ (n + 1)` to
`ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)` with the model `(𝓡 n).prod (𝓡∂ 1)`
(each half space charted over itself). Smooth both ways because in the model spaces it reads as
`rechartCLE n` and its inverse.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def rechartDiffeomorph (n : ℕ) :
    Diffeomorph (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (EuclideanHalfSpace (n + 1))
      (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) ∞ where
  toEquiv := (rechartHomeomorph n).toEquiv
  contMDiff_toFun := contMDiff_of_intertwine (model_rechartHomeomorph n) ∞
  contMDiff_invFun := contMDiff_of_intertwine
    (I := (𝓡 n).prod (𝓡∂ 1)) (φ := (rechartHomeomorph n).symm) (L := (rechartCLE n).symm)
    (intertwine_symm (model_rechartHomeomorph n)) ∞

/-- The ordered basis of the Cobordism carrier's model space
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)`: the `n` tangent coordinates first
(`i.castSucc ↦ (eᵢ, 0)`), the half coordinate last (`Fin.last n ↦ (0, e₀)`), the order of the
frames in `TangentOrientation.IsBoundaryOrientation` (outward vector at
`Fin.last n`). The standard basis `EuclideanSpace.basisFun` of `EuclideanSpace ℝ (Fin (n + 1))`
is HQFT's order (half coordinate first), as in `HQFT.boundaryOrientationDet`.
It fixes in which bases the determinant of `rechartCLE` is read.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def rechartBasis (n : ℕ) :
    Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :=
  ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis).reindex finSumFinEquiv

/-- The `i`-th tangent vector of `rechartBasis`. The ordered basis, explicitly.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem rechartBasis_castSucc (n : ℕ) (i : Fin n) :
    rechartBasis n i.castSucc = (EuclideanSpace.single i 1, 0) := by
  simp [rechartBasis, finSumFinEquiv_symm_apply_castSucc]

/-- The last vector of `rechartBasis` is the half direction.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem rechartBasis_last (n : ℕ) :
    rechartBasis n (Fin.last n) = (0, EuclideanSpace.single 0 1) := by
  simp [rechartBasis, finSumFinEquiv_symm_last]

/-- `rechartCLE` permutes the bases: the `j`-th standard vector goes to the
`(finRotate (n + 1)).symm j`-th vector of `rechartBasis` (`e₀ ↦` the last vector,
`e_{k+1} ↦` the `k`-th). The permutation is the cyclic one of the `n + 1` coordinates.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem rechartCLE_single (n : ℕ) (j : Fin (n + 1)) :
    rechartCLE n (EuclideanSpace.single j 1) = rechartBasis n ((finRotate (n + 1)).symm j) := by
  cases j using Fin.cases with
  | zero =>
    have : (finRotate (n + 1)).symm 0 = Fin.last n := by
      rw [Equiv.symm_apply_eq, finRotate_last]
    rw [this, rechartBasis_last]
    ext i
    · simp [rechartCLE_apply, Fin.succ_ne_zero]
    · rw [Fin.fin_one_eq_zero i]
      simp [rechartCLE_apply]
  | succ k =>
    have : (finRotate (n + 1)).symm k.succ = k.castSucc := by
      rw [Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]
    rw [this, rechartBasis_castSucc]
    ext i
    · simp [rechartCLE_apply, Fin.succ_inj]
    · simp [rechartCLE_apply, (Fin.succ_ne_zero k).symm]

/-- The matrix of `rechartCLE n` from the standard basis (half coordinate first) to
`rechartBasis n` (half coordinate last) is the permutation matrix of the cyclic permutation
`finRotate (n + 1)`. The re-charting is that cyclic permutation.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem toMatrix_rechartCLE (n : ℕ) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (rechartBasis n)
      (rechartCLE n).toLinearMap = (finRotate (n + 1)).permMatrix ℝ := by
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have hj : (rechartCLE n).toLinearMap (EuclideanSpace.single j 1) =
      rechartBasis n ((finRotate (n + 1)).symm j) := rechartCLE_single n j
  rw [hj, Module.Basis.repr_self]
  simp only [Finsupp.single_apply, PEquiv.toMatrix_apply, Equiv.symm_apply_eq,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some_inj, finRotate_apply]
  by_cases hij : i + 1 = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

/-- THE SIGN: the determinant of `rechartCLE n`, read from the standard basis of HQFT's model
space (half coordinate first) to `rechartBasis n` (half coordinate last), is `(-1) ^ n`, for
every `n`: it is the sign of the `(n + 1)`-cycle `finRotate (n + 1)` (Mathlib's
`sign_finRotate`), not a computation at small `n`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem det_rechartCLE (n : ℕ) :
    (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (rechartBasis n)
      (rechartCLE n).toLinearMap).det = (-1) ^ n := by
  rw [toMatrix_rechartCLE, Matrix.det_permutation, sign_finRotate]
  simp

/-- The same sign as a determinant of a family of vectors: the images under `rechartCLE n` of
the standard basis vectors, read in `rechartBasis n`, have determinant `(-1) ^ n`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem basis_det_rechartCLE (n : ℕ) :
    (rechartBasis n).det (fun j => rechartCLE n (EuclideanSpace.single j 1)) = (-1) ^ n := by
  rw [Module.Basis.det_apply, ← det_rechartCLE n]
  congr 1

/-- Value at `n = 1` (the dimension of the annulus' ends): the sign is `-1`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem det_rechartCLE_one :
    (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (1 + 1)) ℝ).toBasis (rechartBasis 1)
      (rechartCLE 1).toLinearMap).det = -1 := by
  rw [det_rechartCLE]
  norm_num

/-- Value at `n = 2`: the sign is `+1`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem det_rechartCLE_two :
    (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis (rechartBasis 2)
      (rechartCLE 2).toLinearMap).det = 1 := by
  rw [det_rechartCLE]
  norm_num

/-- A charted space over HQFT's half space `EuclideanHalfSpace (n + 1)` becomes one over the
Cobordism carrier's half space `ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)` by
composing every chart with `rechartHomeomorph n`. A `def`, not an instance.
Catalogue: none; auxiliary to qt-def-cobordism. -/
@[reducible] def rechartChartedSpace (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M :=
  transferChartedSpace (rechartHomeomorph n) M

/-- The smooth structure is carried: a `C^k` manifold over `𝓡∂ (n + 1)` is a `C^k` manifold over
`(𝓡 n).prod (𝓡∂ 1)` with the charts of `rechartChartedSpace` (every `k`, `∞` included: the
degree of both carriers).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isManifold_rechart (n : ℕ) (k : WithTop ℕ∞) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) k M] :
    (letI := rechartChartedSpace n M; IsManifold ((𝓡 n).prod (𝓡∂ 1)) k M) :=
  isManifold_transfer (model_rechartHomeomorph n) k M

/-- The boundary points correspond: with the charts of `rechartChartedSpace`, the boundary of
`M` for `(𝓡 n).prod (𝓡∂ 1)` is its boundary for `𝓡∂ (n + 1)`, as a set of points of `M`.
The right-hand sides of both carriers' `range_union` agree.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem boundary_rechart (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] :
    (letI := rechartChartedSpace n M; ((𝓡 n).prod (𝓡∂ 1)).boundary M) =
      (𝓡∂ (n + 1)).boundary M :=
  boundary_transfer (model_rechartHomeomorph n) M

/-- In the model spaces: a point is on the frontier of HQFT's half space (`x 0 = 0`) iff its
image under `rechartCLE n` is on the frontier of the Cobordism carrier's half space.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem rechartCLE_mem_frontier_iff (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rechartCLE n x ∈ frontier (range ((𝓡 n).prod (𝓡∂ 1))) ↔
      x ∈ frontier (range (𝓡∂ (n + 1))) := by
  rw [range_eq_image_of_intertwine (model_rechartHomeomorph n), ← (rechartCLE n).coe_toHomeomorph,
    ← Homeomorph.image_frontier]
  exact (rechartCLE n).toHomeomorph.injective.mem_set_image

/-- The way back: a charted space over the Cobordism carrier's half space
`ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)` becomes one over HQFT's half space
`EuclideanHalfSpace (n + 1)` by composing every chart with `(rechartHomeomorph n).symm`. A `def`,
not an instance.
Catalogue: none; auxiliary to qt-def-cobordism. -/
@[reducible] def rechartChartedSpaceSymm (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M] :
    ChartedSpace (EuclideanHalfSpace (n + 1)) M :=
  transferChartedSpace (rechartHomeomorph n).symm M

/-- The smooth structure carried back: a `C^k` manifold over `(𝓡 n).prod (𝓡∂ 1)` is a `C^k`
manifold over `𝓡∂ (n + 1)` with the charts of `rechartChartedSpaceSymm` (every `k`).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isManifold_rechart_symm (n : ℕ) (k : WithTop ℕ∞) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) k M] :
    (letI := rechartChartedSpaceSymm n M; IsManifold (𝓡∂ (n + 1)) k M) :=
  isManifold_transfer (I := (𝓡 n).prod (𝓡∂ 1)) (L := (rechartCLE n).symm)
    (intertwine_symm (model_rechartHomeomorph n)) k M

/-- The boundary points correspond, the way back: with the charts of `rechartChartedSpaceSymm`,
the boundary of `M` for `𝓡∂ (n + 1)` is its boundary for `(𝓡 n).prod (𝓡∂ 1)`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem boundary_rechart_symm (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M] :
    (letI := rechartChartedSpaceSymm n M; (𝓡∂ (n + 1)).boundary M) =
      ((𝓡 n).prod (𝓡∂ 1)).boundary M :=
  boundary_transfer (I := (𝓡 n).prod (𝓡∂ 1)) (L := (rechartCLE n).symm)
    (intertwine_symm (model_rechartHomeomorph n)) M

universe u

/-- On HQFT's carrier: the ends of an `HQFT.Cobordism` cover exactly the boundary of its total
space for the Cobordism carrier's model `(𝓡 n).prod (𝓡∂ 1)`, with the charts re-charted by
`rechartChartedSpace` (from the field `HQFT.Cobordism.range_union` and `boundary_rechart`).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem range_union_rechart {n : ℕ} (W : HQFT.Cobordism.{u} n) :
    (letI := rechartChartedSpace n W.W
    range W.incl₀ ∪ range W.incl₁ = ((𝓡 n).prod (𝓡∂ 1)).boundary W.W) :=
  W.range_union.trans (boundary_rechart n W.W).symm

/-- On the Cobordism carrier: the ends of a `ClosedOrientedManifold.Cobordism` cover exactly the
boundary of its total space for HQFT's model `𝓡∂ (n + 1)`, with the charts re-charted back by
`rechartChartedSpaceSymm` (from the field `range_union` and `boundary_rechart_symm`).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem range_union_rechart_symm {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (W : ClosedOrientedManifold.Cobordism Y₀ Y₁) :
    (letI := rechartChartedSpaceSymm n W.W
    range W.inclIn ∪ range W.inclOut = (𝓡∂ (n + 1)).boundary W.W) :=
  W.range_union.trans (boundary_rechart_symm n W.W).symm

end Bordism.HQFTBridge
