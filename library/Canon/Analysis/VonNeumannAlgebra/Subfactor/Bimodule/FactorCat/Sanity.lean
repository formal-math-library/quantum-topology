import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule.FactorCat
import Mathlib.Analysis.CStarAlgebra.Matrix

universe u

namespace FactorAlgCat

open CategoryTheory VonNeumannAlgebra
open scoped InnerProductSpace

/-- The Hilbert space `ℂ²` (helper abbreviation). -/
abbrev C2 : Type := EuclideanSpace ℂ (Fin 2)

/-- `B(ℂ²) = M₂(ℂ)`, all bounded operators on `ℂ²`, as a von Neumann algebra. -/
noncomputable def allOpsC2 : VonNeumannAlgebra C2 :=
  { toStarSubalgebra := ⊤
    centralizer_centralizer' := by
      have h : ∀ x, x ∈ (⊤ : StarSubalgebra ℂ (C2 →L[ℂ] C2)).carrier :=
        fun x => StarSubalgebra.mem_top
      refine Set.eq_of_subset_of_subset (fun x _ => h x) (fun x _ => ?_)
      exact Set.mem_centralizer_iff.mpr fun m hm => (Set.mem_centralizer_iff.mp hm x (h x)).symm }

/-- The commutant of `B(ℂ²)` is the scalars `ℂ1`. -/
theorem centralizer_univ_C2 :
    Set.centralizer (Set.univ : Set (C2 →L[ℂ] C2)) = Set.range (algebraMap ℂ (C2 →L[ℂ] C2)) := by
  refine Set.eq_of_subset_of_subset (fun T hT => ?_) ?_
  · have hT' : ∀ S : C2 →L[ℂ] C2, S * T = T * S := fun S =>
      Set.mem_centralizer_iff.mp hT S (Set.mem_univ S)
    obtain ⟨e, he⟩ := exists_ne (0 : C2)
    have hee : ⟪e, e⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr he
    refine ⟨⟪e, T e⟫_ℂ / ⟪e, e⟫_ℂ, ContinuousLinearMap.ext fun x => ?_⟩
    have key := congrArg (fun S : C2 →L[ℂ] C2 => S e) (hT' ((innerSL ℂ e).smulRight x))
    simp only [mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, map_smul] at key
    rw [Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, div_eq_inv_mul, mul_smul, key, smul_smul,
      inv_mul_cancel₀ hee, one_smul]
  · rintro _ ⟨c, rfl⟩
    exact Set.mem_centralizer_iff.mpr fun S _ => (Algebra.commutes c S).symm

/-- `B(ℂ²)` is a factor. -/
theorem isFactor_allOpsC2 : allOpsC2.IsFactor :=
  { inter_commutant := by
      have h : (allOpsC2 : Set (C2 →L[ℂ] C2)) = Set.univ :=
        Set.eq_univ_of_forall fun _ => StarSubalgebra.mem_top
      rw [coe_commutant, h, Set.univ_inter, centralizer_univ_C2] }

/-- The type I₂ factor `B(ℂ²) = M₂(ℂ)` on `ℂ²`, an object of `MOR`. -/
noncomputable def matrixFactor : FactorAlgCat.{0} := ⟨⟨C2, allOpsC2⟩, isFactor_allOpsC2⟩

/-- The projection `diag(1, 0)` of `ℂ²` exists: it acts coordinatewise and is self-adjoint. -/
theorem exists_diagProj : ∃ p : C2 →L[ℂ] C2,
    (∀ (v : C2) (i : Fin 2), p v i = ![1, 0] i * v i) ∧ star p = p := by
  refine ⟨Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal ![1, 0]),
    fun v i => ?_, ?_⟩
  · change (Matrix.diagonal ![1, 0]).mulVec v.ofLp i = ![1, 0] i * v i
    exact Matrix.mulVec_diagonal _ v.ofLp i
  · rw [← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 2
    ext i
    fin_cases i
    · exact star_one ℂ
    · exact star_zero ℂ

/-- Near miss: `ℂ ⊕ ℂ`, the commutant of `diag(1, 0)` on `ℂ²`, is a von Neumann algebra that is
not a factor; in the ambient 2-category of all von Neumann algebras its identity 1-morphism has a
2-endomorphism that is no scalar. -/
theorem exists_not_isFactor_endId_ne_algebraMap :
    ∃ (P : VonNeumannAlgCat.{0}) (t : 𝟙 P ⟶ 𝟙 P), ¬ P.alg.IsFactor ∧
      ∀ c : ℂ, ((Subtype.val t : P.alg.toStarSubalgebra) : P.space →L[ℂ] P.space) ≠
        algebraMap ℂ (P.space →L[ℂ] P.space) c := by
  obtain ⟨p, hp, hps⟩ := exists_diagProj
  let M : VonNeumannAlgebra C2 :=
    { toStarSubalgebra := StarSubalgebra.centralizer ℂ {p}
      centralizer_centralizer' := by
        change Set.centralizer (Set.centralizer (Set.centralizer ({p} ∪ star {p}))) =
          Set.centralizer ({p} ∪ star {p})
        exact Set.centralizer_centralizer_centralizer _ }
  have hpM : p ∈ M.toStarSubalgebra :=
    (StarSubalgebra.mem_centralizer_iff ℂ).2 fun g hg => by
      rw [Set.mem_singleton_iff.1 hg, hps]; exact ⟨rfl, rfl⟩
  have hne : ∀ c : ℂ, p ≠ algebraMap ℂ (C2 →L[ℂ] C2) c := fun c h => by
    have h0 := congrArg (fun T : C2 →L[ℂ] C2 => T (WithLp.toLp 2 fun _ => (1 : ℂ)) 0) h
    have h1 := congrArg (fun T : C2 →L[ℂ] C2 => T (WithLp.toLp 2 fun _ => (1 : ℂ)) 1) h
    simp only [hp, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      PiLp.smul_apply, smul_eq_mul, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    exact one_ne_zero (h0.trans h1.symm)
  refine ⟨⟨C2, M⟩, ⟨⟨p, hpM⟩, fun x => Subtype.ext ?_⟩, fun hM => ?_, fun c => hne c⟩
  · exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 x.2 p rfl).1
  · have hc : p ∈ (M : Set (C2 →L[ℂ] C2)) ∩ (M.commutant : Set (C2 →L[ℂ] C2)) :=
      ⟨hpM, mem_commutant_iff.2 fun g hg =>
        (((StarSubalgebra.mem_centralizer_iff ℂ).1 hg p rfl).1).symm⟩
    rw [hM.inter_commutant] at hc
    obtain ⟨c, hc⟩ := hc
    exact hne c hc.symm

/-- Probe: in `MOR` every 2-endomorphism of the identity 1-morphism of an object is a scalar
`c • 1` (objects are factors: centre `ℂ1`). -/
theorem endId_eq_algebraMap :
    ∀ (P : FactorAlgCat.{0}) (t : 𝟙 P ⟶ 𝟙 P), ∃ c : ℂ,
      ((Subtype.val t : P.toVonNeumannAlgCat.alg.toStarSubalgebra) :
        P.toVonNeumannAlgCat.space →L[ℂ] P.toVonNeumannAlgCat.space) =
        algebraMap ℂ (P.toVonNeumannAlgCat.space →L[ℂ] P.toVonNeumannAlgCat.space) c := by
  intro P t
  have hc : ((Subtype.val t : P.toVonNeumannAlgCat.alg.toStarSubalgebra) :
      P.toVonNeumannAlgCat.space →L[ℂ] P.toVonNeumannAlgCat.space) ∈
      (P.toVonNeumannAlgCat.alg : Set _) ∩ (P.toVonNeumannAlgCat.alg.commutant : Set _) :=
    ⟨(Subtype.val t).2, mem_commutant_iff.2 fun g hg =>
      (congrArg Subtype.val ((NormalStarAlgHom.mem_intertwiners.1 t.2) ⟨g, hg⟩)).symm⟩
  rw [P.isFactor.inter_commutant] at hc
  obtain ⟨c, hc⟩ := hc
  exact ⟨c, hc.symm⟩

/-- The 1-morphisms of `MOR` compose as maps: `(ρ ≫ σ) x = σ (ρ x)`. -/
theorem comp_apply {P Q R : FactorAlgCat.{u}} (ρ : P ⟶ Q) (σ : Q ⟶ R)
    (x : P.toVonNeumannAlgCat.alg.toStarSubalgebra) :
    (show NormalStarAlgHom _ _ from ρ ≫ σ) x =
      (show NormalStarAlgHom _ _ from σ) ((show NormalStarAlgHom _ _ from ρ) x) :=
  rfl

end FactorAlgCat
