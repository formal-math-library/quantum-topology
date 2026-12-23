/-
The tube around the subspace and the marked cube are equivalent pieces.
-/
import Canon.Lemmas.FactorizationHomology.FramedManifoldUnion
import Canon.Lemmas.FieldTheoryResults.DefectTriple.MarkedDeformation
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Tube.CollarUnions

/-!
# The tube and the marked cube

The tube lies in the cube, and scaling the normal coordinates takes the cube into the tube.  Both
composites are scalings of the normal coordinates, so they are joined to the identities: the tube
and the marked cube are equivalent as pieces with a marked subset.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, §4.3.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.tubeToCube h`, `cubeToTube h`: the two embeddings.
* `FieldTheoryResults.DefectTriple.joined_tubeToCube_comp_cubeToTube`,
  `joined_cubeToTube_comp_tubeToCube`: the composites are joined to the identities.
-/

open CategoryTheory Topology Set FactorizationHomology ChainFactorization
open ChainFactorization.SliceExtension ChainFactorization.Collar
open scoped unitInterval ContDiff

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

/-- The tube lies in the cube. -/
theorem tubeRegion_subset_cube (h : d ≤ n) : tubeRegion h ⊆ Cube n := by
  rintro x ⟨h₁, h₂⟩ i
  by_cases hi : (i : ℕ) < d
  · exact h₁ ⟨i, hi⟩
  · have e : x i * x i ≤ radiusSq d x := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun j => rest d n x j * rest d n x j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i))
      rw [rest_apply, if_neg hi]
    rw [← sq_lt_one_iff_abs_lt_one, sq]
    exact e.trans_lt h₂

variable (d n) in
/-- The scalings of the first coordinate from `(n + 1)⁻¹` to one, keeping the end. -/
def normalShrink (s : I) : RectMap (d + 1) :=
  ⟨(Fin.cons ((s : ℝ) + (1 - (s : ℝ)) * ((n : ℝ) + 1)⁻¹) 1,
    Fin.cons ((1 - (s : ℝ)) * (1 - ((n : ℝ) + 1)⁻¹)) 0), fun j => by
    have hc : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hc' : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      rw [abs_of_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) (sub_nonneg.2 hc'))]
      exact ⟨by nlinarith [s.2.1, s.2.2], by linarith⟩
    | succ j => simp⟩

/-- The end is kept. -/
theorem scale_add_shift_normalShrink (s : I) :
    (normalShrink d n s).scale 0 + (normalShrink d n s).shift 0 = 1 := by
  simp only [normalShrink, RectMap.scale, RectMap.shift, Fin.cons_zero]
  ring

/-- The last scaling is the identity. -/
theorem normalShrink_one : normalShrink d n 1 = RectMap.one := by
  refine RectMap.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    induction j using Fin.cases <;> simp [normalShrink, RectMap.scale, RectMap.shift, RectMap.one]

/-- The scalings form a path. -/
theorem continuous_normalShrink : Continuous (normalShrink d n) := by
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.finCons ?_ continuous_const)
    (Continuous.finCons ?_ continuous_const)) _
  · exact continuous_subtype_val.add
      ((continuous_const.sub continuous_subtype_val).mul continuous_const)
  · exact (continuous_const.sub continuous_subtype_val).mul continuous_const

/-- The first scaling takes the cube into the tube. -/
theorem normalShrink_zero_affine_mem (h : d ≤ n) {x : Fin n → ℝ} (hx : x ∈ Cube n) :
    (extendHalf (normalShrink d n 0)).affine x ∈ tubeRegion h := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [restrict_extendHalf_affine h]
    simpa [normalShrink, RectMap.scale, RectMap.shift, SliceExtension.restrict_apply] using
      hx (Fin.castLE h j)
  · let c : ℝ := ((n : ℝ) + 1)⁻¹
    have hc : c * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
    have hs : (normalShrink d n 0).scale 0 = c := by simp [normalShrink, RectMap.scale, c]
    have e : radiusSq d ((extendHalf (normalShrink d n 0)).affine x) = c * c * radiusSq d x := by
      simp only [radiusSq, normalInner, rest_extendHalf_affine, hs, Finset.mul_sum, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hle : radiusSq d x ≤ n := by
      have e₁ : ∑ _i : Fin n, (1 : ℝ) = n := by simp
      rw [radiusSq, normalInner, ← e₁]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [rest_apply]
      split_ifs
      · simp
      · rw [← sq]
        exact (sq_le_one_iff_abs_le_one _).2 (hx i).le
    have hcpos : 0 < c := by positivity
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hle (mul_pos hcpos hcpos).le]

/-- The scaled points of the cube in the tube. -/
def cubeIntoTubeMap (h : d ≤ n) :
    C((openPart (RectMap.isOpen_cube n)).support, (tube h).support) where
  toFun p := partPoint _ ⟨(extendHalf (normalShrink d n 0)).affine (coord p),
    normalShrink_zero_affine_mem h (coord_mem p)⟩
  continuous_toFun := continuous_partPoint.comp
    (((extendHalf (normalShrink d n 0)).affineHomeomorph.continuous.comp
      continuous_coord).subtype_mk _)

/-- The paths of the scaling of the cube into the tube. -/
def cubeIntoTubePath : C((openPart (RectMap.isOpen_cube n)).support × I, GLn n) :=
  ⟨fun q => (extendHalf (normalShrink d n 0)).twist (q.2 : ℝ), RectMap.continuous_twist.comp
    (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))⟩

/-- The scaling of the cube into the tube is an embedding. -/
def cubeIntoTube (h : d ≤ n) :
    Emb1 (Sum.inr (FramedManifold.cube n) : Piece n) (Sum.inr (tube h)) :=
  ⟨(cubeIntoTubeMap h, cubeIntoTubePath (d := d)),
    isEmb1_openPart (extendHalf (normalShrink d n 0)).affine (fun _ => rfl)
      (fun _ _ hpq => coord_injective
        ((extendHalf (normalShrink d n 0)).affineHomeomorph.injective (congrArg coord hpq)))
      (fun _ => (contDiff_pi.2 fun i => ((contDiff_apply ℝ ℝ i).const_smul
        ((extendHalf (normalShrink d n 0)).scale i)).add contDiff_const).contDiffAt)
      (fun _ => RectMap.twist_zero _) fun _ =>
        ((extendHalf (normalShrink d n 0)).hasFDerivAt_affine _).congr_fderiv
          (ContinuousLinearMap.ext fun v => funext fun i =>
            (RectMap.diagCLM_apply _ _ _).trans ((RectMap.twist_apply_one _ v i).symm.trans rfl))⟩

variable (h : d < n)

/-- A map extended to the cube keeps the marked slice. -/
theorem isAdmissible_ofRect_extendHalf (ρ : RectMap (d + 1)) :
    DefectPiece.IsAdmissible (DefectPiece.cube d n true false) (DefectPiece.cube d n true false)
      (Emb1.ofRect (extendHalf ρ)) :=
  ⟨fun p => and_congr_right fun _ => by
      rw [mem_axis_iff, mem_axis_iff]
      change rest d n ((extendHalf ρ).affine p.2.1) = 0 ↔ _
      rw [rest_extendHalf_affine, smul_eq_zero]
      exact or_iff_right (ρ.scale_pos 0).ne',
    fun _ _ t => twist_mapsTo_axis _ _, fun hf => absurd hf Bool.false_ne_true⟩

/-- The tube included in the cube. -/
def tubeInclusion :
    Emb1 (Sum.inr (tube h.le) : Piece n) (Sum.inr (FramedManifold.cube n)) :=
  Emb1.ofPart (FramedManifold.lin (1 : GLn n)) ((isOpen_tubeRegion h.le).preimage continuous_snd)
    ((RectMap.isOpen_cube n).preimage continuous_snd) (preimage_mono (tubeRegion_subset_cube h.le))

/-- The tube in the marked cube. -/
def tubeToCube : tubePiece h ⟶ DefectPiece.cube d n true false :=
  ⟨(Emb1.manifoldToCube n).comp (tubeInclusion h),
    fun _ => (and_iff_right rfl).trans (mem_axis_iff _),
    fun _ _ _ v hv => by
      change ((1 * 1 : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v ∈ axis d n
      rw [one_mul]
      exact hv,
    fun hf => absurd hf Bool.false_ne_true⟩

/-- The marked cube in the tube. -/
def cubeToTube : DefectPiece.cube d n true false ⟶ tubePiece h :=
  ⟨(cubeIntoTube h.le).comp (Emb1.cubeToManifold n),
    fun p => by
      change rest d n ((extendHalf (normalShrink d n 0)).affine p.2.1) = 0 ↔
        true = true ∧ p.2.1 ∈ axis d n
      rw [rest_extendHalf_affine, smul_eq_zero,
        or_iff_right ((normalShrink d n 0).scale_pos 0).ne', mem_axis_iff, and_iff_right rfl],
    fun _ _ t v hv => by
      change (((extendHalf (normalShrink d n 0)).twist (t : ℝ) * 1 : GLn n) :
        (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v ∈ axis d n
      rw [mul_one]
      exact twist_mapsTo_axis _ _ hv,
    fun hf => absurd hf Bool.false_ne_true⟩

/-- The tube through the cube is scaled. -/
theorem tubeToCube_comp_cubeToTube :
    tubeToCube h ≫ cubeToTube h =
      atomHom h true true
        ⟨normalShrink d n 0, fun _ => ⟨rfl, scale_add_shift_normalShrink 0⟩⟩ := by
  refine Subtype.ext (Emb1.ext (ContinuousMap.ext fun p => coord_injective rfl)
    (ContinuousMap.ext fun q => ?_))
  obtain ⟨p, t⟩ := q
  change (extendHalf (normalShrink d n 0)).twist (t : ℝ) * 1 * (1 * 1) = _
  rw [mul_one, mul_one, mul_one]
  rfl

/-- The cube through the tube is scaled. -/
theorem cubeToTube_comp_tubeToCube :
    cubeToTube h ≫ tubeToCube h =
      ⟨Emb1.ofRect (extendHalf (normalShrink d n 0)), isAdmissible_ofRect_extendHalf _⟩ := by
  refine Subtype.ext (Emb1.ext (ContinuousMap.ext fun p =>
    Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl) (ContinuousMap.ext fun q => ?_))
  obtain ⟨p, t⟩ := q
  change 1 * 1 * ((extendHalf (normalShrink d n 0)).twist (t : ℝ) * 1) = _
  rw [one_mul, one_mul, mul_one]
  rfl

/-- **The tube through the cube is joined to the identity.** -/
theorem joined_tubeToCube_comp_cubeToTube :
    Joined (tubeToCube h ≫ cubeToTube h) (𝟙 (tubePiece h)) :=
  ⟨{ toFun := fun s => atomHom h true true
        ⟨normalShrink d n s, fun _ => ⟨rfl, scale_add_shift_normalShrink s⟩⟩
     continuous_toFun := (continuous_atomHom h true true).comp
      (continuous_normalShrink.subtype_mk _)
     source' := (tubeToCube_comp_cubeToTube h).symm
     target' := atomHom_one h true _ normalShrink_one }⟩

/-- **The cube through the tube is joined to the identity.** -/
theorem joined_cubeToTube_comp_tubeToCube :
    Joined (cubeToTube h ≫ tubeToCube h) (𝟙 (DefectPiece.cube d n true false)) :=
  ⟨{ toFun := fun s =>
        ⟨Emb1.ofRect (extendHalf (normalShrink d n s)), isAdmissible_ofRect_extendHalf _⟩
     continuous_toFun := (Emb1.continuous_ofRect.comp
      (continuous_extendHalf.comp continuous_normalShrink)).subtype_mk _
     source' := (cubeToTube_comp_tubeToCube h).symm
     target' := Subtype.ext <| (congrArg Emb1.ofRect
      ((congrArg extendHalf normalShrink_one).trans extendHalf_one)).trans Emb1.ofRect_one }⟩

end FieldTheoryResults.DefectTriple

end
