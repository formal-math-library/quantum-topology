import Canon.Analysis.VonNeumannAlgebra.Subfactor.TensorCategory
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace TensorCategoryWidening

open CategoryTheory MonoidalCategory VonNeumannAlgebra
open CategoryTheory.MonoidalCategory.MonoidalLeftAction
open scoped TensorProduct

section General

variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def allOps : VonNeumannAlgebra H where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := by
    have h : ∀ x, x ∈ (⊤ : StarSubalgebra ℂ (H →L[ℂ] H)).carrier := fun x => StarSubalgebra.mem_top
    refine Set.eq_of_subset_of_subset (fun x _ => h x) (fun x _ => ?_)
    exact Set.mem_centralizer_iff.mpr fun m hm => (Set.mem_centralizer_iff.mp hm x (h x)).symm

theorem mem_allOps (x : H →L[ℂ] H) : x ∈ allOps H := StarSubalgebra.mem_top

theorem coe_allOps : (allOps H : Set (H →L[ℂ] H)) = Set.univ :=
  Set.eq_univ_of_forall (mem_allOps H)

noncomputable abbrev scalars : VonNeumannAlgebra H := (allOps H).commutant

omit [CompleteSpace H] in
theorem centralizer_univ_eq_range_algebraMap :
    Set.centralizer (Set.univ : Set (H →L[ℂ] H)) = Set.range (algebraMap ℂ (H →L[ℂ] H)) := by
  refine Set.eq_of_subset_of_subset (fun T hT => ?_) ?_
  · have hT' : ∀ S : H →L[ℂ] H, S * T = T * S := fun S =>
      Set.mem_centralizer_iff.mp hT S (Set.mem_univ S)
    rcases subsingleton_or_nontrivial H with hH | hH
    · exact ⟨0, ContinuousLinearMap.ext fun x => Subsingleton.elim _ _⟩
    · obtain ⟨e, he⟩ := exists_ne (0 : H)
      have hee : inner ℂ e e ≠ 0 := inner_self_ne_zero.mpr he
      refine ⟨inner ℂ e (T e) / inner ℂ e e, ContinuousLinearMap.ext fun x => ?_⟩
      have key := congrArg (fun S : H →L[ℂ] H => S e) (hT' ((innerSL ℂ e).smulRight x))
      simp only [mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, map_smul] at key
      rw [Algebra.algebraMap_eq_smul_one, smul_apply,
        one_apply_eq_self, div_eq_inv_mul, mul_smul, key, smul_smul,
        inv_mul_cancel₀ hee, one_smul]
  · rintro _ ⟨c, rfl⟩
    exact Set.mem_centralizer_iff.mpr fun S _ => (Algebra.commutes c S).symm

theorem coe_scalars :
    (scalars H : Set (H →L[ℂ] H)) = Set.range (algebraMap ℂ (H →L[ℂ] H)) := by
  rw [coe_commutant, coe_allOps, centralizer_univ_eq_range_algebraMap]

theorem isFactor_allOps [Nontrivial H] : (allOps H).IsFactor where
  inter_commutant := by
    rw [coe_commutant, coe_allOps, Set.univ_inter, centralizer_univ_eq_range_algebraMap]

theorem isFactor_scalars [Nontrivial H] : (scalars H).IsFactor where
  inter_commutant := by
    rw [commutant_commutant, coe_allOps, Set.inter_univ, coe_scalars]

end General

section Two

abbrev E2 : Type := EuclideanSpace ℂ (Fin 2)

instance : Nontrivial E2 :=
  Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [finrank_euclideanSpace_fin]; norm_num)

noncomputable abbrev toE : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] (E2 →L[ℂ] E2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)

noncomputable abbrev diagProj : E2 →L[ℂ] E2 := toE (Matrix.diagonal ![1, 0])

theorem star_diagProj : star diagProj = diagProj := by
  rw [← map_star]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

noncomputable def diagAlg : VonNeumannAlgebra E2 where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ {diagProj}
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (Set.centralizer ({diagProj} ∪ star {diagProj}))) =
      Set.centralizer ({diagProj} ∪ star {diagProj})
    exact Set.centralizer_centralizer_centralizer _

theorem diagProj_mem_diagAlg : diagProj ∈ diagAlg := by
  change diagProj ∈ StarSubalgebra.centralizer ℂ {diagProj}
  rw [StarSubalgebra.mem_centralizer_iff]
  rintro g rfl
  exact ⟨rfl, by rw [star_diagProj]⟩

theorem diagAlg_le_allOps : diagAlg ≤ allOps E2 := fun x _ => mem_allOps E2 x

theorem scalars_le_allOps : scalars E2 ≤ allOps E2 := fun x _ => mem_allOps E2 x

abbrev OS : Type := (allOps E2).toStarSubalgebra

abbrev DS : Type := diagAlg.toStarSubalgebra

noncomputable def pD : DS := ⟨diagProj, diagProj_mem_diagAlg⟩

noncomputable def e12 : OS := ⟨toE !![0, 1; 0, 0], mem_allOps E2 _⟩

end Two

theorem not_isFactor_diagAlg : ¬ diagAlg.IsFactor := by
  intro h
  have hPM' : diagProj ∈ diagAlg.commutant := by
    rw [mem_commutant_iff]
    intro g hg
    have hg' : g ∈ StarSubalgebra.centralizer ℂ {diagProj} := hg
    exact (((StarSubalgebra.mem_centralizer_iff ℂ).mp hg') diagProj rfl).1.symm
  have hmem : diagProj ∈ (diagAlg : Set (E2 →L[ℂ] E2)) ∩
      (diagAlg.commutant : Set (E2 →L[ℂ] E2)) := ⟨diagProj_mem_diagAlg, hPM'⟩
  rw [h.inter_commutant] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hD := congrArg toE.symm hc
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, StarAlgEquiv.symm_apply_apply] at hD
  have h0 : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = Matrix.diagonal ![1, 0] 0 0 := by rw [hD]
  have h1 : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = Matrix.diagonal ![1, 0] 1 1 := by rw [hD]
  simp at h0 h1
  simp_all

end TensorCategoryWidening
