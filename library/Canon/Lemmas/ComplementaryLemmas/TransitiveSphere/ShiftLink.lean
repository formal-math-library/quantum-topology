import Canon.AlgebraicTopology.Spectrum.Equivariant.Shift
import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer.TransitiveSphere.Spectra
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeBridge

/-!
# The shift of a coordinate-free orthogonal spectrum by the line

The spectrum in coordinates that belongs to the shift by `ℝ` of a coordinate-free orthogonal
spectrum is the shift of its spectrum in coordinates.

## Main definitions

* `ComplementaryLemmas.TransitiveSphere.addCoordinate n`: the isometry `ℝⁿ ⊕ ℝ ≅ ℝⁿ⁺¹`.
* `ComplementaryLemmas.TransitiveSphere.shiftIso X`: the isomorphism of the two shifts.
-/

open CategoryTheory MonoidalCategory CoordinateFreeOrthogonalSpectrum
open OrthogonalSpectrum.ShiftBuild
open scoped OnePoint Matrix

noncomputable section

namespace ComplementaryLemmas.TransitiveSphere

/-- The isometry `ℝⁿ ⊕ ℝ ≅ ℝⁿ⁺¹`, `(x, t) ↦ (x, t)`. -/
def addCoordinate (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun x := WithLp.toLp 2 (blockVec rfl (WithLp.ofLp x.fst) fun _ : Fin 1 => x.snd)
  map_add' x y := PiLp.ext fun j => by
    simp only [blockVec_apply, PiLp.add_apply]
    split_ifs <;> rfl
  map_smul' c x := PiLp.ext fun j => by
    simp only [blockVec_apply, PiLp.smul_apply]
    split_ifs <;> rfl
  invFun y := WithLp.toLp 2 (WithLp.toLp 2 fun i => y i.castSucc, y (Fin.last n))
  left_inv x := by
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
    · simp [blockVec_apply]
    · simp [blockVec_apply]
  right_inv y := PiLp.ext fun j => by
    simp only [blockVec_apply]
    split_ifs with h
    · rfl
    · exact congrArg y (Fin.ext (by simp; omega))
  norm_map' x := by
    have h := sum_blockVec (n := n) (m := 1) rfl (fun a _ => ‖a‖ ^ 2) (WithLp.ofLp x.fst)
      (WithLp.ofLp x.fst) (fun _ => x.snd) fun _ => x.snd
    rw [WithLp.prod_norm_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (by simpa using h)

/-- The coordinates of `(x, t)`. -/
theorem addCoordinate_apply (n : ℕ) (x : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    addCoordinate n x =
      WithLp.toLp 2 (blockVec rfl (WithLp.ofLp x.fst) fun _ : Fin 1 => x.snd) :=
  rfl

/-- The point of `O(ℝⁿ ⊕ ℝ, ℝⁿ⁺¹)` of the isometry `(x, t) ↦ (x, t)`. -/
def addCoordinatePoint (n : ℕ) : OrthogonalEmbeddingSpace
    (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) (EuclideanSpace ℝ (Fin (n + 1))) :=
  LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map
    (show (euclid n ⊗ ⟨ℝ⟩ : LinearIsometryEquivCat.{0}) ⟶ euclid (n + 1) from addCoordinate n)

/-- The point of `O(ℝⁿ⁺¹, ℝⁿ ⊕ ℝ)` of the isometry `(x, t) ↦ (x, t)`. -/
def splitCoordinatePoint (n : ℕ) : OrthogonalEmbeddingSpace
    (EuclideanSpace ℝ (Fin (n + 1))) (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :=
  LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map (show
    euclid (n + 1) ⟶ (euclid n ⊗ ⟨ℝ⟩ : LinearIsometryEquivCat.{0}) from (addCoordinate n).symm)

/-- The two isometries are inverse to each other. -/
theorem addCoordinatePoint_comp (n : ℕ) :
    (addCoordinatePoint n).comp (splitCoordinatePoint n) = OrthogonalEmbeddingSpace.id _ :=
  congrArg OnePoint.some (Subtype.ext (Prod.ext
    (ContinuousLinearMap.ext fun x => (addCoordinate n).symm_apply_apply x)
    ((add_zero _).trans (map_zero (addCoordinate n).symm))))

/-- The two isometries are inverse to each other. -/
theorem splitCoordinatePoint_comp (n : ℕ) :
    (splitCoordinatePoint n).comp (addCoordinatePoint n) = OrthogonalEmbeddingSpace.id _ :=
  congrArg OnePoint.some (Subtype.ext (Prod.ext
    (ContinuousLinearMap.ext fun x => (addCoordinate n).apply_symm_apply x)
    ((add_zero _).trans (map_zero (addCoordinate n)))))

/-- `A ⊕ ℝ` becomes `A ⊕ 1` in coordinates. -/
theorem matrixPt_lpSum_comp (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    ((matrixPt A).lpSum (OrthogonalEmbeddingSpace.id ℝ)).comp (addCoordinatePoint n) =
      (addCoordinatePoint n).comp (matrixPt (blockOrth rfl A 1)) := by
  refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun x => ?_) ?_))
  · change addCoordinate n (WithLp.toLp 2 (orthogonalIsometry n A x.fst, x.snd)) =
      orthogonalIsometry (n + 1) (blockOrth rfl A 1) (addCoordinate n x)
    rw [orthogonalIsometry_apply, orthogonalIsometry_apply, addCoordinate_apply,
      addCoordinate_apply, WithLp.ofLp_toLp,
      mulVec_blockVec rfl A.1 1 (blockOrth rfl A 1).1 rfl, Matrix.one_mulVec]
    rfl
  · change addCoordinate n (WithLp.toLp 2 (0, 0)) + 0 =
      orthogonalIsometry (n + 1) (blockOrth rfl A 1) 0 + 0
    rw [map_zero]
    exact congrArg (· + 0) (map_zero (addCoordinate n))

/-- The coordinate permutation of the shift takes `(x, t, v)` to `(x, v, t)`. -/
theorem permOrth_mulVec_blockVec {n p k : ℕ} (h : n + p = k) (x : Fin n → ℝ) (v : Fin p → ℝ)
    (t : ℝ) :
    (OrthogonalSpectrum.permOrth (shiftPerm h 1)).1 *ᵥ
        blockVec (by omega : n + 1 + p = k + 1) (blockVec rfl x fun _ : Fin 1 => t) v =
      blockVec rfl (blockVec h x v) fun _ : Fin 1 => t := by
  funext j
  have hj := shiftPerm_val h 1 j
  simp only [OrthogonalSpectrum.permOrth, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mulVec,
    Function.comp_apply, blockVec_apply]
  split_ifs at hj ⊢ <;> first | omega | rfl | (congr 1; ext; simp; omega)

/-- The embedding `ℝⁿ ⊆ ℝᵏ` with a complementary vector `v`, plus the line `ℝ`, in coordinates. -/
theorem structurePt_lpSum_comp {n p k : ℕ} (h : n + p = k) (v : OnePoint (Fin p → ℝ)) :
    ((structurePt h v).lpSum (OrthogonalEmbeddingSpace.id ℝ)).comp (addCoordinatePoint k) =
      ((addCoordinatePoint n).comp (structurePt (by omega : n + 1 + p = k + 1) v)).comp
        (matrixPt (OrthogonalSpectrum.permOrth (shiftPerm h 1))) := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v =>
    refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun x => ?_) ?_))
    · change addCoordinate k (WithLp.toLp 2 (inclCLM h x.fst, x.snd)) = orthogonalIsometry (k + 1)
        (OrthogonalSpectrum.permOrth (shiftPerm h 1))
          (inclCLM (by omega : n + 1 + p = k + 1) (addCoordinate n x))
      rw [orthogonalIsometry_apply, inclCLM_apply]
      exact congrArg (WithLp.toLp 2) (permOrth_mulVec_blockVec h _ 0 _).symm
    · change addCoordinate k (WithLp.toLp 2 (WithLp.toLp 2 (blockVec h 0 v), 0)) + 0 =
        orthogonalIsometry (k + 1) (OrthogonalSpectrum.permOrth (shiftPerm h 1))
          (inclCLM (by omega : n + 1 + p = k + 1) 0 + WithLp.toLp 2
            (blockVec (by omega : n + 1 + p = k + 1) 0 v)) + 0
      rw [orthogonalIsometry_apply, map_zero, zero_add]
      refine congrArg (WithLp.toLp 2 · + 0) ((permOrth_mulVec_blockVec h 0 v 0).symm.trans ?_)
      refine congrArg (_ *ᵥ blockVec _ · v) ?_
      funext j
      rw [blockVec_apply]
      split_ifs <;> rfl

variable (X : CoordinateFreeOrthogonalSpectrum.{0})

/-- The map `X(ℝⁿ ⊕ ℝ) → X(ℝⁿ⁺¹)` of the isometry `(x, t) ↦ (x, t)`. -/
def shiftLevel (n : ℕ) (x : X.X (euclid n ⊗ ⟨ℝ⟩)) : X.X (euclid (n + 1)) :=
  X.act (euclid n ⊗ ⟨ℝ⟩) (euclid (n + 1)) x (addCoordinatePoint n)

/-- The map `X(ℝⁿ⁺¹) → X(ℝⁿ ⊕ ℝ)` of the isometry `(x, t) ↦ (x, t)`. -/
def shiftLevelInv (n : ℕ) (x : X.X (euclid (n + 1))) : X.X (euclid n ⊗ ⟨ℝ⟩) :=
  X.act (euclid (n + 1)) (euclid n ⊗ ⟨ℝ⟩) x (splitCoordinatePoint n)

/-- The two maps are inverse to each other. -/
theorem shiftLevelInv_shiftLevel (n : ℕ) (x : X.X (euclid n ⊗ ⟨ℝ⟩)) :
    shiftLevelInv X n (shiftLevel X n x) = x :=
  (X.act_comp _ _ _ x _ _).trans
    ((congrArg (X.act _ _ x) (addCoordinatePoint_comp n)).trans (X.act_id _ x))

/-- The two maps are inverse to each other. -/
theorem shiftLevel_shiftLevelInv (n : ℕ) (x : X.X (euclid (n + 1))) :
    shiftLevel X n (shiftLevelInv X n x) = x :=
  (X.act_comp _ _ _ x _ _).trans
    ((congrArg (X.act _ _ x) (splitCoordinatePoint_comp n)).trans (X.act_id _ x))

/-- The morphism from the shift of a coordinate-free spectrum to the shift in coordinates. -/
def shiftHom : toOrthogonalSpectrum.obj (shift ⟨ℝ⟩ X) ⟶
    (OrthogonalSpectrum.shiftFunctor 1).obj (toOrthogonalSpectrum.obj X) where
  f := shiftLevel X
  continuous_f _ := (X.continuous_act _ _).comp (continuous_id.prodMk continuous_const)
  f_base _ := X.act_base _ _ _
  f_act n A x := (X.act_comp _ _ _ x _ _).trans
    ((congrArg (X.act _ _ x) (matrixPt_lpSum_comp n A)).trans (X.act_comp _ _ _ x _ _).symm)
  f_σ _ _ _ h x v := (X.act_comp _ _ _ x _ _).trans
    ((congrArg (X.act _ _ x) (structurePt_lpSum_comp h v)).trans
      ((X.act_comp _ _ _ x _ _).symm.trans
        (congrArg (X.act _ _ · _) (X.act_comp _ _ _ x _ _).symm)))

/-- The inverse morphism. -/
def shiftInv : (OrthogonalSpectrum.shiftFunctor 1).obj (toOrthogonalSpectrum.obj X) ⟶
    toOrthogonalSpectrum.obj (shift ⟨ℝ⟩ X) where
  f := shiftLevelInv X
  continuous_f _ := (X.continuous_act _ _).comp (continuous_id.prodMk continuous_const)
  f_base _ := X.act_base _ _ _
  f_act n A x := by
    conv_lhs => rw [← shiftLevel_shiftLevelInv X n x]
    exact (congrArg (shiftLevelInv X n) ((shiftHom X).f_act n A _)).symm.trans
      (shiftLevelInv_shiftLevel X n _)
  f_σ n p k h x v := by
    conv_lhs => rw [← shiftLevel_shiftLevelInv X n x]
    exact (congrArg (shiftLevelInv X k) ((shiftHom X).f_σ n p k h _ v)).symm.trans
      (shiftLevelInv_shiftLevel X k _)

/-- The spectrum in coordinates of the shift of `X` by `ℝ` is the shift of the spectrum in
coordinates of `X`. -/
def shiftIso : toOrthogonalSpectrum.obj (shift ⟨ℝ⟩ X) ≅
    (OrthogonalSpectrum.shiftFunctor 1).obj (toOrthogonalSpectrum.obj X) where
  hom := shiftHom X
  inv := shiftInv X
  hom_inv_id := hom_ext' (funext fun n => funext (shiftLevelInv_shiftLevel X n))
  inv_hom_id := hom_ext' (funext fun n => funext (shiftLevel_shiftLevelInv X n))

variable {X} in
/-- The isomorphism is natural in `X`. -/
theorem shiftIso_hom_f_map {Y : CoordinateFreeOrthogonalSpectrum.{0}} (φ : X ⟶ Y) (n : ℕ)
    (x : X.X (euclid n ⊗ ⟨ℝ⟩)) :
    (shiftIso Y).hom.f n (φ.f (euclid n ⊗ ⟨ℝ⟩) x) = φ.f (euclid (n + 1)) ((shiftIso X).hom.f n x) :=
  (φ.f_act _ _ x _).symm

end ComplementaryLemmas.TransitiveSphere
