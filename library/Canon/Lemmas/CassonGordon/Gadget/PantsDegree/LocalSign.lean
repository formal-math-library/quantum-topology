/-
The degree map reverses the orientation where the fibre coordinate is not zero.
-/
import Canon.Lemmas.CassonGordon.Gadget.PantsDegree.Map
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# The sign of the degree map

On the centre the map reads `(x, w) ↦ (x ^ d, w̄ ^ E φ(x))` in the affine chart.  Its
differential is triangular, complex linear in `x` and antilinear in `w`, so where `w ≠ 0` its determinant is
negative.

## Main results

* `CassonGordon.PantsDegree.Degrees.map_centre_eq_chartInv`.
* `CassonGordon.PantsDegree.Degrees.contMDiffAt_map`.
* `CassonGordon.PantsDegree.Degrees.preservesAt_map`: it reverses.
-/

open Set Function Topology Filter Complex Kirby Kirby.ProjectivePlane Manifold
open Knot.CassonGordon.SquareSurface (pairEquiv)
open scoped ComplexConjugate Manifold ContDiff

noncomputable section

namespace CassonGordon.PantsDegree

/-- The two identifications of `ℂ²` with `ℝ⁴` are one. -/
theorem toR4_eq_pairEquiv (q : ℂ × ℂ) : toR4 q = pairEquiv q := by
  rw [toR4_apply, Knot.CassonGordon.SquareSurface.pairEquiv_apply]
  ext i
  fin_cases i <;> simp [Manifold3.coordIsometry, Manifold3.coordLinear]

/-- The determinant of a triangular map of `ℂ × ℂ`. -/
theorem det_triangular (F : ℂ × ℂ →L[ℝ] ℂ × ℂ) (L₁ L₂ : ℂ →L[ℝ] ℂ)
    (h₁ : ∀ p, (F p).1 = L₁ p.1) (h₂ : ∀ q, (F (0, q)).2 = L₂ q) :
    LinearMap.det (F : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) =
      LinearMap.det (L₁ : ℂ →ₗ[ℝ] ℂ) * LinearMap.det (L₂ : ℂ →ₗ[ℝ] ℂ) := by
  let b := basisOneI.prod basisOneI
  have hblock : LinearMap.toMatrix b b (F : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) =
      Matrix.fromBlocks (LinearMap.toMatrix basisOneI basisOneI (L₁ : ℂ →ₗ[ℝ] ℂ)) 0
        (LinearMap.toMatrix b b (F : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)).toBlocks₂₁
        (LinearMap.toMatrix basisOneI basisOneI (L₂ : ℂ →ₗ[ℝ] ℂ)) := by
    ext (i | i) (j | j)
    · simp [b, LinearMap.toMatrix_apply, h₁]
    · simp [b, LinearMap.toMatrix_apply, h₁]
    · simp [Matrix.toBlocks₂₁]
    · simp [b, LinearMap.toMatrix_apply, h₂]
  rw [← LinearMap.det_toMatrix b, hblock, Matrix.det_fromBlocks_zero₁₂, LinearMap.det_toMatrix,
    LinearMap.det_toMatrix]

/-- The determinant of a complex multiplication. -/
theorem det_of_mul (L : ℂ →L[ℝ] ℂ) (c : ℂ) (h : ∀ z, L z = c * z) :
    LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = normSq c := by
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, coe_basisOneI_repr, h, normSq_apply]

/-- The determinant of a conjugate linear multiplication. -/
theorem det_of_mul_conj (L : ℂ →L[ℝ] ℂ) (c : ℂ) (h : ∀ z, L z = c * conj z) :
    LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = -normSq c := by
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, coe_basisOneI_repr, h, normSq_apply]
  ring

namespace Degrees

variable {n : ℕ} {a b : ℤ} {A : ∀ i, PantsArm n a b (PantsCentre.endOf i)} (P : Degrees A)

/-- The map in affine coordinates. -/
def planeMap (q : ℂ × ℂ) : ℂ × ℂ := (q.1 ^ P.basePow, conj q.2 ^ P.fibrePow * P.winding q.1)

/-- The factor over the base is smooth off `0` and `1`. -/
theorem contDiffAt_winding {x : ℂ} (h₀ : x ≠ 0) (h₁ : x ≠ 1) : ContDiffAt ℝ ∞ P.winding x := by
  have hz : ∀ {f : ℂ → ℂ}, ContDiffAt ℝ ∞ f x → f x ≠ 0 → ∀ m : ℤ,
      ContDiffAt ℝ ∞ (fun y => f y ^ m) x := fun {f} hf h0 m => by
    cases m with
    | ofNat k => simpa using hf.pow k
    | negSucc k =>
      simp only [zpow_negSucc]
      exact (hf.pow (k + 1)).inv (pow_ne_zero _ h0)
  have hsub : x - 1 ≠ 0 := sub_ne_zero.2 h₁
  refine ((hz (contDiffAt_dir h₀) (dir_ne_zero h₀) _).mul
    (hz (f := fun y => dir (y - 1))
      (ContDiffAt.comp (g := dir) (f := fun y : ℂ => y - 1) x (contDiffAt_dir hsub)
        (contDiffAt_id.sub contDiffAt_const)) (dir_ne_zero hsub) _)).mul ?_
  exact ofRealCLM.contDiff.contDiffAt.comp x
    (contDiffAt_const.add ((contDiffAt_norm ℝ h₀).pow _))

/-- The factor over the base has no zero. -/
theorem winding_ne_zero {x : ℂ} (h₀ : x ≠ 0) (h₁ : x ≠ 1) : P.winding x ≠ 0 :=
  mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (dir_ne_zero h₀))
    (zpow_ne_zero _ (dir_ne_zero (sub_ne_zero.2 h₁))))
    (ofReal_ne_zero.2 (by positivity))

/-- The map in coordinates is smooth off the two lines. -/
theorem contDiffAt_planeMap {q : ℂ × ℂ} (h₀ : q.1 ≠ 0) (h₁ : q.1 ≠ 1) :
    ContDiffAt ℝ ∞ P.planeMap q :=
  (contDiffAt_fst.pow _).prodMk (((conjCLE.contDiff.contDiffAt.comp q contDiffAt_snd).pow _).mul
    ((P.contDiffAt_winding h₀ h₁).comp q contDiffAt_fst))

/-- **The determinant is negative** where the fibre is not zero. -/
theorem det_fderiv_planeMap_neg {q : ℂ × ℂ} (h₀ : q.1 ≠ 0) (h₁ : q.1 ≠ 1) (hw : q.2 ≠ 0) :
    LinearMap.det (fderiv ℝ P.planeMap q : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) < 0 := by
  set cx : ℂ := P.basePow * q.1 ^ (P.basePow - 1) with hcx
  set cw : ℂ := P.winding q.1 * (P.fibrePow * conj q.2 ^ (P.fibrePow - 1)) with hcw
  have hφ := ((P.contDiffAt_winding h₀ h₁).differentiableAt (by simp)).hasFDerivAt
  have hA : HasFDerivAt (fun p : ℂ × ℂ => p.1 ^ P.basePow) _ q :=
    (((hasDerivAt_pow P.basePow q.1).hasFDerivAt).restrictScalars ℝ).comp q hasFDerivAt_fst
  have hB : HasFDerivAt (fun p : ℂ × ℂ => conj p.2 ^ P.fibrePow) _ q :=
    HasFDerivAt.comp (g := fun z : ℂ => z ^ P.fibrePow) (f := fun p : ℂ × ℂ => conj p.2) q
      (((hasDerivAt_pow P.fibrePow (conj q.2)).hasFDerivAt).restrictScalars ℝ)
      (conjCLE.hasFDerivAt.comp q hasFDerivAt_snd)
  have hF : HasFDerivAt P.planeMap _ q := hA.prodMk (hB.mul (hφ.comp q hasFDerivAt_fst))
  let L₁ : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ cx
  let L₂ : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ cw).comp (conjCLE : ℂ →L[ℝ] ℂ)
  rw [hF.fderiv, det_triangular _ L₁ L₂ (fun p => ?_) (fun z => ?_),
    det_of_mul L₁ cx (fun z => rfl), det_of_mul_conj L₂ cw (fun z => rfl)]
  · have h1 : 0 < normSq cx := normSq_pos.2 (mul_ne_zero
      (Nat.cast_ne_zero.2 P.basePow_pos.ne') (pow_ne_zero _ h₀))
    have h2 : 0 < normSq cw := normSq_pos.2 (mul_ne_zero (P.winding_ne_zero h₀ h₁) (mul_ne_zero
      (Nat.cast_ne_zero.2 P.fibrePow_pos.ne') (pow_ne_zero _ ((map_ne_zero _).2 hw))))
    exact mul_neg_of_pos_of_neg h1 (neg_neg_of_pos h2)
  · simp [L₁, hcx]
    ring
  · simp [L₂, hcw]
    ring

/-- The map in real coordinates. -/
def realMap (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  pairEquiv (P.planeMap (pairEquiv.symm v))

variable [NeZero n] {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [MulAction (rootsOfUnity n ℂ) W]
  (Φ : Gadget (PantsCentre.centre A) W)

/-- The map on the centre in affine coordinates. -/
theorem map_centre_eq_chartInv (x : PantsCentre n a b) :
    P.map Φ (Φ.centre x) = chartInv 0 (P.realMap x.proj) := by
  rw [P.map_centre, proj_of_ne (P.centreVec_ne_zero x), realMap, ← toR4_eq_pairEquiv, chartInv]
  congr 1
  refine Subtype.ext (funext fun k => ?_)
  show P.centreVec x k = vec 0 (toR4.symm (toR4 _)) k
  rw [ContinuousLinearEquiv.symm_apply_apply]
  fin_cases k <;> simp [centreVec, vec, planeMap, PantsCentre.x, PantsCentre.fibre]

/-- The map is smooth on the centre. -/
theorem contMDiffAt_map (x : PantsCentre n a b) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (P.map Φ) (Φ.centre x) := by
  refine ((Φ.isLocalDiffeomorph_centre x).contMDiffAt_comp_iff).1 ?_
  have h : ContDiffAt ℝ ∞ P.realMap x.proj :=
    pairEquiv.contDiff.contDiffAt.comp _
      ((P.contDiffAt_planeMap x.x_ne_zero x.x_ne_one).comp x.proj
        pairEquiv.symm.contDiff.contDiffAt)
  exact ((contMDiff_chartInv 0 _).comp x (h.contMDiffAt.comp x
    (PantsCentre.isLocalDiffeomorph_proj.contMDiff x))).congr_of_eventuallyEq
      (Eventually.of_forall fun y => P.map_centre_eq_chartInv Φ y)

/-- **The map reverses the orientation** where the fibre is not zero. -/
theorem preservesAt_map (x : PantsCentre n a b) (hw : x.fibre ≠ 0) :
    Φ.orientation.PreservesAt (-ProjectivePlane.orientation) (P.map Φ) (Φ.centre x) := by
  have hreal : ContDiffAt ℝ ∞ P.realMap x.proj :=
    pairEquiv.contDiff.contDiffAt.comp _
      ((P.contDiffAt_planeMap x.x_ne_zero x.x_ne_one).comp x.proj
        pairEquiv.symm.contDiff.contDiffAt)
  have hG : (Manifold.Orientation.euclidean 4).PreservesAt
      (-Manifold.Orientation.euclidean 4) P.realMap x.proj := by
    refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
      (D := fderiv ℝ P.realMap x.proj) mfderiv_eq_fderiv ?_
    have hd := ((P.contDiffAt_planeMap x.x_ne_zero x.x_ne_one).differentiableAt
      (by simp)).hasFDerivAt
    have hR : HasFDerivAt P.realMap _ x.proj :=
      pairEquiv.hasFDerivAt.comp x.proj (hd.comp x.proj pairEquiv.symm.hasFDerivAt)
    rw [hR.fderiv]
    show LinearMap.det ((pairEquiv.toLinearEquiv : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
      (fderiv ℝ P.planeMap (pairEquiv.symm x.proj) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) ∘ₗ
        (pairEquiv.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℂ × ℂ)) < 0
    rw [LinearMap.det_conj]
    exact P.det_fderiv_planeMap_neg x.x_ne_zero x.x_ne_one hw
  have hchart : (-Manifold.Orientation.euclidean 4).PreservesAt
      (-ProjectivePlane.orientation) (chartInv 0) (P.realMap x.proj) :=
    Manifold.Orientation.preserves_neg_neg_iff.2 (preservesAt_chartInv 0) _
  refine Manifold.Orientation.PreservesAt.of_comp_right (Φ.preserves_centre x) ?_
    ((P.contMDiffAt_map Φ x).mdifferentiableAt (by simp))
    (Φ.isLocalDiffeomorph_centre.contMDiff.mdifferentiableAt (by simp))
  have hproj : (PantsCentre.orientation (n := n) (a := a) (b := b)).PreservesAt
      (Manifold.Orientation.euclidean 4) PantsCentre.proj x :=
    Manifold.Orientation.preserves_comap _ _ _ _ x
  show (PantsCentre.orientation (n := n) (a := a) (b := b)).PreservesAt _ _ x
  refine ((hchart.comp (f := P.realMap ∘ PantsCentre.proj) (x := x) (hG.comp (f := PantsCentre.proj)
    hproj ?_ ?_) ?_ ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (P.map_centre_eq_chartInv Φ y).symm)
  · exact hreal.contMDiffAt.mdifferentiableAt (by simp)
  · exact (PantsCentre.isLocalDiffeomorph_proj.contMDiff x).mdifferentiableAt (by simp)
  · exact (contMDiff_chartInv 0 _).mdifferentiableAt (by simp)
  · exact (hreal.contMDiffAt.comp x
      (PantsCentre.isLocalDiffeomorph_proj.contMDiff x)).mdifferentiableAt (by simp)

end Degrees

end CassonGordon.PantsDegree

end
