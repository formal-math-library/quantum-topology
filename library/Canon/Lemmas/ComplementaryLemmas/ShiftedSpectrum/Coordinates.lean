import Canon.AlgebraicTopology.Spectrum.Equivariant.Shift
import Canon.Lemmas.ComplementaryLemmas.ShiftedSpectrum.Zero

/-!
# The shift of an orthogonal spectrum in coordinates

The shift `sh_m X` of an orthogonal spectrum `X` has the levels `X (n + m)`. An orthonormal basis of
an inner product space `V` with `m` members identifies it with the shift of `X` by `V`, naturally
in `X`.

## Main definitions

* `ComplementaryLemmas.CoordinateShift.shiftIso`: the isomorphism of `sh_m X` with the shift by `V`.
-/

namespace ComplementaryLemmas.CoordinateShift

universe u

open CategoryTheory OnePoint Module OrthogonalSpectrum OrthogonalSpectrum.ShiftBuild
open scoped RealInnerProductSpace

noncomputable section

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ} {v : Fin m → V}

variable (v) in
/-- The standard basis of `ℝⁿ` followed by the family `v`, in `ℝⁿ ⊕ V`. -/
def sumBasis (n : ℕ) : Fin (n + m) → WithLp 2 (EuclideanSpace ℝ (Fin n) × V) :=
  Fin.append (zeroBasis V n) fun j => WithLp.toLp 2 (0, v j)

theorem orthonormal_sumBasis (hv : Orthonormal ℝ v) (n : ℕ) : Orthonormal ℝ (sumBasis v n) := by
  rw [orthonormal_iff_ite]
  have h₁ := orthonormal_iff_ite.1 (orthonormal_zeroBasis V n)
  have h₂ := orthonormal_iff_ite.1 hv
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [sumBasis, Fin.append_left, Fin.append_right]
  · rw [h₁]
    simp
  · rw [zeroBasis, WithLp.prod_inner_apply]
    simp [Fin.ext_iff]
    omega
  · rw [zeroBasis, WithLp.prod_inner_apply]
    simp [Fin.ext_iff]
    omega
  · rw [WithLp.prod_inner_apply]
    simp [h₂]

theorem finrank_sum (h : m = finrank ℝ V) [FiniteDimensional ℝ V] (n : ℕ) :
    n + m = finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)) := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × V)).finrank_eq, finrank_prod,
    finrank_euclideanSpace_fin, h]

theorem rotation_sumBasis {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    isometrySum (rotation A) .id ∘ sumBasis v n =
      fun j => ∑ i, (blockOrth (m := m) rfl A 1).1 i j • sumBasis v n i := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.sum_univ_add]
    simp only [Function.comp_apply, sumBasis, blockOrth, blockSum, Fin.append_left,
      Fin.append_right, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
      finCongr_refl, Equiv.refl_symm, Equiv.refl_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact congrFun (rotation_zeroBasis A) j
  · rw [Fin.sum_univ_add]
    simp only [Function.comp_apply, sumBasis, blockOrth, blockSum, Fin.append_left,
      Fin.append_right, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
      finCongr_refl, Equiv.refl_symm, Equiv.refl_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, OneMemClass.coe_one,
      Matrix.one_apply, ite_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact congrArg (fun w => WithLp.toLp 2 (w, v j)) (map_zero (rotation A))

theorem sum_permOrth_smul {N : ℕ} (π : Equiv.Perm (Fin N)) {W : Type*} [AddCommGroup W]
    [Module ℝ W] (w : Fin N → W) : (fun j => ∑ i, (permOrth π).1 i j • w (π i)) = w := by
  funext j
  rw [Fintype.sum_eq_single (π.symm j) fun i hi => ?_]
  · simp [permOrth, PEquiv.toMatrix_apply]
  · have : π i ≠ j := fun e => hi (by rw [← e, Equiv.symm_apply_apply])
    simp [permOrth, PEquiv.toMatrix_apply, this]

variable [FiniteDimensional ℝ V]

theorem sumBasis_shiftPerm {n p k : ℕ} (h : n + p = k) (i : Fin (k + m)) :
    sumBasis v k i = Fin.append (isometrySum (coordinateInclusion h) .id ∘ sumBasis v n)
      (coordinateFrame V h).b ((shiftPerm h m i).cast (by omega)) := by
  subst h
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have e : (shiftPerm rfl m (Fin.castAdd m (Fin.castAdd p i))).cast (by omega) =
          Fin.castAdd p (Fin.castAdd m i) := Fin.ext (by simp [shiftPerm_val])
      rw [e, sumBasis, Fin.append_left, Fin.append_left, Function.comp_apply, sumBasis,
        Fin.append_left, append_zeroBasis rfl, Function.comp_apply, Fin.cast_eq_self,
        Fin.append_left]
      rfl
    · have e : (shiftPerm rfl m (Fin.castAdd m (Fin.natAdd n i))).cast (by omega) =
          Fin.natAdd (n + m) i := Fin.ext (by simp [shiftPerm_val]; omega)
      rw [e, sumBasis, Fin.append_left, Fin.append_right, append_zeroBasis rfl,
        Function.comp_apply, Fin.cast_eq_self, Fin.append_right]
  · have e : (shiftPerm rfl m (Fin.natAdd (n + p) i)).cast (by omega) =
        Fin.castAdd p (Fin.natAdd n i) := by
      refine Fin.ext ?_
      simp only [Fin.val_cast, shiftPerm_val, Fin.val_natAdd, Fin.val_castAdd]
      split_ifs <;> omega
    rw [e, sumBasis, Fin.append_left, Fin.append_right, Function.comp_apply, sumBasis,
      Fin.append_right]
    exact congrArg (fun w => WithLp.toLp 2 (w, v i)) (map_zero (coordinateInclusion rfl)).symm

/-- The map from `sh_m X` to the shift of `X` by `V` that an orthonormal basis `v` of `V` with `m`
members defines: a point `x` of `X (n + m)` goes to the point `[(e, v), x]` of `X(ℝⁿ ⊕ V)`, for the
standard basis `e` of `ℝⁿ`. -/
def shiftHom (h : m = finrank ℝ V) (hv : Orthonormal ℝ v) (X : OrthogonalSpectrum.{u}) :
    (shiftFunctor m).obj X ⟶ shiftedSpectrum V X where
  f n := spaceAtBasis X (finrank_sum h n) (orthonormal_sumBasis hv n)
  continuous_f _ := continuous_spaceAtBasis X _ _
  f_base _ := spaceAtBasis_base X _ _
  f_act n A x := (spaceAtBasis_act X _ _ (blockOrth rfl A 1)
    ((orthonormal_sumBasis hv n).comp_linearIsometry (isometrySum (rotation A) .id))
    (rotation_sumBasis A) x).trans
      (spaceAtMap_basis X _ (orthonormal_sumBasis hv n) _ _ rfl x).symm
  f_σ n p k e x s := by
    let w := Fin.append (isometrySum (coordinateInclusion e) .id ∘ sumBasis v n)
      (coordinateFrame V e).b ∘ Fin.cast (by omega : k + m = n + m + p)
    have ew : w ∘ shiftPerm e m = sumBasis v k := funext fun i => (sumBasis_shiftPerm e i).symm
    have hw : Orthonormal ℝ w := by
      have := (orthonormal_sumBasis hv k).comp _ (shiftPerm e m).symm.injective
      rwa [← ew, Function.comp_assoc, Equiv.self_comp_symm] at this
    refine (spaceAtBasis_act X _ (orthonormal_sumBasis hv k) _ hw ?_ _).trans
      (spaceAtExtend_basis X (finrank_sum h n) (orthonormal_sumBasis hv n) (coordinateFrame V e)
        (finrank_sum h k) (by omega) hw rfl s x).symm
    rw [← ew]
    exact (sum_permOrth_smul (shiftPerm e m) w).symm

instance isIso_shiftHom (h : m = finrank ℝ V) (hv : Orthonormal ℝ v) (X : OrthogonalSpectrum.{u}) :
    IsIso (shiftHom h hv X) :=
  isIso_of_inverse _ fun n =>
    exists_inverse_spaceAtBasis X (finrank_sum h n) (orthonormal_sumBasis hv n)

/-- The functor `X ↦ (n ↦ X(ℝⁿ ⊕ V))`. -/
def shiftBy (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    OrthogonalSpectrum.{u} ⥤ OrthogonalSpectrum.{u} where
  obj := shiftedSpectrum V
  map := shiftedHom V
  map_id := shiftedHom_id
  map_comp := shiftedHom_comp

/-- An orthonormal basis `v` of `V` with `m` members identifies `sh_m X` with the shift of `X` by
`V`, naturally in `X`. -/
def shiftIso (h : m = finrank ℝ V) (hv : Orthonormal ℝ v) : shiftFunctor.{u} m ≅ shiftBy V :=
  NatIso.ofComponents
    (fun X => (asIso (shiftHom h hv X) : (shiftFunctor m).obj X ≅ shiftedSpectrum V X))
    fun {X _} f => spectrumHom_ext fun n x =>
      (spaceAtHom_basis X (finrank_sum h n) (orthonormal_sumBasis hv n) f x).symm

/-- The shift by `ℝᵐ` is `sh_m`. -/
theorem nonempty_iso_shiftFunctor (m : ℕ) (X : OrthogonalSpectrum.{0}) :
    Nonempty (shiftedSpectrum (EuclideanSpace ℝ (Fin m)) X ≅ (shiftFunctor m).obj X) :=
  ⟨((shiftIso finrank_euclideanSpace_fin.symm EuclideanSpace.orthonormal_single).app X).symm⟩

end

end ComplementaryLemmas.CoordinateShift
