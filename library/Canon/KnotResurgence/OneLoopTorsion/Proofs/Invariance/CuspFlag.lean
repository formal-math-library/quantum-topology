/-
The flag of the adjoint representation on the cusp tori.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Flag
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Peripheral.ParallelVector
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Surface
import Canon.Lemmas.SpineCalculus.AdjointDet
import Canon.Torsion.Adjoint
import Mathlib.Topology.Connected.PathConnected

/-!
# The flag on the cusp tori

The holonomy of the loops on the truncation surface fixes a vector up to sign at every point, so
in bases transported from one point of each path component the adjoint representation is upper
unitriangular along all paths on the surface.

## Main results

* `SpineCalculus.exists_isFlagOn_truncationSurface`, `exists_isFlagOn_cuspTori`
-/

noncomputable section

open Matrix TuraevViro TuraevViro.GluedTetrahedra
open scoped MatrixGroups

namespace SpineCalculus

open Singular Singular.LocalSystem

/-- Conjugation by a matrix that fixes the first basis vector up to sign is upper unitriangular
on `sl(2, ℂ)`. -/
theorem adjointMatrixHom_apply_of_lower_left_eq_zero {A : SL(2, ℂ)} {ε : ℂ} (hε : ε * ε = 1)
    (h0 : A 0 0 = ε) (h1 : A 1 0 = 0) {i j : Fin 3} (h : j ≤ i) :
    Hyperbolic.adjointMatrixHom A i j = if i = j then 1 else 0 := by
  have h11 : A 1 1 = ε := by
    have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := (Matrix.det_fin_two _).symm.trans A.det_coe
    rw [h0, h1, mul_zero, sub_zero] at hd
    linear_combination ε * hd - A 1 1 * hε
  fin_cases i <;> fin_cases j <;>
    simp_all [Hyperbolic.adjointMatrixHom, sq]

/-- A non-zero vector is the first column of a matrix of determinant one. -/
theorem exists_mulVec_eq_of_ne_zero {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    ∃ H : SL(2, ℂ), (H : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0] = w := by
  by_cases h0 : w 0 = 0
  · have h1 : w 1 ≠ 0 := fun h1 => hw (funext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
    refine ⟨⟨!![w 0, -(w 1)⁻¹; w 1, 0], by simp [Matrix.det_fin_two, h1]⟩, ?_⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨⟨!![w 0, 0; w 1, (w 0)⁻¹], by simp [Matrix.det_fin_two, h0]⟩, ?_⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M}
  {ρ : FundamentalGroup M x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- **The flag on the truncation surface.**  In bases of determinant one the adjoint of a
developing holonomy is upper unitriangular along the paths on the surface. -/
theorem exists_isFlagOn_truncationSurface {z : T.Tet → ℂ} (hI : ∀ t a, T.ideal t a)
    (hz : T.IsCompleteShape z) (hdev : T.HasDevelopingHolonomy z ρ)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    ∃ g : M → ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      IsFlagOn (ofRepresentation γ (Hyperbolic.adjointPSL.comp ρ))
        (fun x => (Hyperbolic.adjointPSL (g x) : Matrix (Fin 3) (Fin 3) ℂ))
        T.truncationSurface := by
  classical
  -- the base point of a path component, and a path from it
  let base : T.truncationSurface → T.truncationSurface := fun x =>
    (Quotient.mk (pathSetoid T.truncationSurface) x).out
  have hbase : ∀ x, Joined (base x) x := fun x => @Quotient.mk_out _ (pathSetoid _) x
  let p : ∀ x, Path (base x : M) (x : M) := fun x =>
    (hbase x).somePath.map continuous_subtype_val
  -- the fixed vector at each point and a matrix with it as first column
  have hv : ∀ y : T.truncationSurface, ∃ H : SL(2, ℂ), ∀ η : Path (y : M) y,
      (∀ s, η s ∈ T.truncationSurface) → ∀ i j, j ≤ i →
        (Hyperbolic.adjointPSL ((H : ProjectiveSpecialLinearGroup (Fin 2) ℂ)⁻¹ *
          ρ (FundamentalGroup.fromPath (((γ y).trans (Path.Homotopic.Quotient.mk η)).trans
            (γ y).symm)) * H) : Matrix (Fin 3) (Fin 3) ℂ) i j = if i = j then 1 else 0 := by
    intro y
    obtain ⟨v, hv0, hv⟩ := Peripheral.exists_fixedVector hI hz hdev y.2 (γ y)
    obtain ⟨H, hH⟩ := exists_mulVec_eq_of_ne_zero hv0
    refine ⟨H, fun η hη i j hij => ?_⟩
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ (FundamentalGroup.fromPath
      (((γ y).trans (Path.Homotopic.Quotient.mk η)).trans (γ y).symm)))
    have hinv : ((H⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = ![1, 0] := by
      rw [← hH, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    obtain ⟨ε, hε, hfix⟩ : ∃ ε : ℂ, ε * ε = 1 ∧
        ((H⁻¹ * A * H : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0] = ε • ![1, 0] := by
      have he : ((H⁻¹ * A * H : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0] =
          ((H⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
            ((A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) := by
        rw [← hH, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp [Matrix.mul_assoc]
      rcases hv η hη A hA with h | h <;> rw [h] at he
      · exact ⟨1, one_mul 1, by rw [he, hinv, one_smul]⟩
      · exact ⟨-1, by norm_num, by rw [he, Matrix.mulVec_neg, hinv, neg_one_smul]⟩
    rw [← hA]
    show Hyperbolic.adjointMatrixHom (H⁻¹ * A * H) i j = _
    refine adjointMatrixHom_apply_of_lower_left_eq_zero hε ?_ ?_ hij
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hfix 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hfix 1
  choose H hH using hv
  let e : T.truncationSurface → FundamentalGroup M x₀ := fun x => FundamentalGroup.fromPath
    (((γ (base x)).trans (Path.Homotopic.Quotient.mk (p x))).trans (γ x).symm)
  let g₀ : T.truncationSurface → ProjectiveSpecialLinearGroup (Fin 2) ℂ := fun x =>
    ρ (e x) * H (base x)
  refine ⟨fun x => if hx : x ∈ T.truncationSurface then g₀ ⟨x, hx⟩ else 1,
    fun σ hσ i j hij => ?_⟩
  set c := σ.comp edgePoint with hc
  have hmem : ∀ t, c t ∈ T.truncationSurface := fun t => hσ ⟨_, rfl⟩
  have e0 : σ (SingularSubdivision.vertices 1 0) = c 0 := (congrArg σ edgePoint_zero).symm
  have e1 : σ (SingularSubdivision.vertices 1 1) = c 1 := (congrArg σ edgePoint_one).symm
  let a : T.truncationSurface := ⟨c 0, hmem 0⟩
  let b : T.truncationSurface := ⟨c 1, hmem 1⟩
  let q : Path (a : M) (b : M) := ⟨c, rfl, rfl⟩
  have hsame : base a = base b := by
    refine congrArg (fun z : Quotient (pathSetoid T.truncationSurface) => z.out)
      (Quotient.sound ⟨?_⟩)
    exact { toFun := fun t => ⟨c t, hmem t⟩
            continuous_toFun := c.continuous.subtype_mk _
            source' := rfl
            target' := rfl }
  -- the loop at the base point
  let η : Path (base a : M) (base a : M) :=
    ((p a).trans q).trans ((p b).symm.cast rfl (congrArg Subtype.val hsame))
  have hp : ∀ x t, p x t ∈ T.truncationSurface := fun x t => ((hbase x).somePath t).2
  have hη : ∀ t, η t ∈ T.truncationSurface := fun t => by
    simp only [η, Path.trans_apply, Path.cast_coe, Path.symm_apply, Function.comp_apply]
    split_ifs
    exacts [hp _ _, hmem _, hp _ _]
  have hloop : FundamentalGroup.fromPath
      (((γ (base a)).trans (Path.Homotopic.Quotient.mk η)).trans (γ (base a)).symm) =
      (e b)⁻¹ * loopOf γ c * e a := by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq, loopOf_eq γ c q fun _ => rfl]
    have key : ∀ (y₁ y₂ : M) (he : y₁ = y₂) (pa : Path y₁ a) (pb : Path y₂ b),
        FundamentalGroup.fromPath (((γ y₂).trans (Path.Homotopic.Quotient.mk pb)).trans
            (γ b).symm) *
          FundamentalGroup.fromPath (((γ y₁).trans (Path.Homotopic.Quotient.mk
            ((pa.trans q).trans (pb.symm.cast rfl he)))).trans (γ y₁).symm) =
        FundamentalGroup.fromPath (((γ (a : M)).trans (Path.Homotopic.Quotient.mk q)).trans
            (γ b).symm) *
          FundamentalGroup.fromPath (((γ y₁).trans (Path.Homotopic.Quotient.mk pa)).trans
            (γ a).symm) := by
      intro y₁ y₂ he pa pb
      subst he
      rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.cast_rfl_rfl,
        Path.Homotopic.Quotient.mk_symm, FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
        Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (γ y₁).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk pb).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc (γ (a : M)).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    exact key _ _ (congrArg Subtype.val hsame) (p a) (p b)
  have h1 := hH (base a) η hη i j hij
  rw [hloop] at h1
  rw [← h1, show LinearMap.toMatrix' ((ofRepresentation γ (Hyperbolic.adjointPSL.comp ρ)).val
      σ).toLinearMap = (Hyperbolic.adjointPSL (ρ (loopOf γ c)) : Matrix (Fin 3) (Fin 3) ℂ) from
    LinearMap.toMatrix'_toLin' _]
  dsimp only
  rw [dif_pos (e1 ▸ hmem 1), dif_pos (e0 ▸ hmem 0),
    show (⟨σ (SingularSubdivision.vertices 1 1), e1 ▸ hmem 1⟩ : T.truncationSurface) = b from
      Subtype.ext e1,
    show (⟨σ (SingularSubdivision.vertices 1 0), e0 ▸ hmem 0⟩ : T.truncationSurface) = a from
      Subtype.ext e0, ← Matrix.coe_units_inv, ← map_inv, ← Units.val_mul, ← map_mul,
    ← Units.val_mul, ← map_mul]
  refine congrArg (fun m => (Hyperbolic.adjointPSL m : Matrix (Fin 3) (Fin 3) ℂ) i j) ?_
  simp only [g₀, map_mul, map_inv, _root_.mul_inv_rev, mul_assoc, ← hsame]

/-- The flag on the union of the cusp tori of an ideal triangulation. -/
theorem exists_isFlagOn_cuspTori {z : T.Tet → ℂ} (hI : ∀ t a, T.ideal t a)
    (hz : T.IsCompleteShape z) (hdev : T.HasDevelopingHolonomy z ρ)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    ∃ g : M → ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      IsFlagOn (ofRepresentation γ (Hyperbolic.adjointPSL.comp ρ))
        (fun x => (Hyperbolic.adjointPSL (g x) : Matrix (Fin 3) (Fin 3) ℂ))
        (⋃ h, T.cuspTorus h) := by
  rw [Peripheral.iUnion_cuspTorus hI]
  exact exists_isFlagOn_truncationSurface hI hz hdev γ

end SpineCalculus

end
