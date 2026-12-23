/-
Translates of one chart cover `GL_n`.
-/
import Canon.Lemmas.AffineGroup.Cohomological.Chart
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Finitely many charts

The rational points of `GL_n` over an infinite field are dense, so the left translates of a
nonzero semi-invariant by them generate the unit ideal.  Left translations commute with the
coaction, so finitely many semi-invariants without common zero have localisations with total
integrals.

## Main results

* `AffineGroup.span_range_leftTranslate_eq_top`: translates have no common zero.
* `AffineGroup.exists_finset_semiInvariant_totalIntegral`: the finite family.
-/

noncomputable section

open TensorProduct Coalgebra MvPolynomial
open scoped MatrixGroups

namespace AffineGroup

variable {d : ℕ} {k : Type*} [Field k]

/-- Left translation of the coordinate ring by a rational point. -/
def leftTranslate (h : GL (Fin d) k) : GLCoord d k →ₐ[k] GLCoord d k :=
  IsLocalization.Away.liftAlgHom (Matrix.genDet (Fin d) k)
    (f := aeval fun p : Fin d × Fin d ↦
      ∑ l, algebraMap k _ ((h : Matrix (Fin d) (Fin d) k) p.1 l) * entry d k (l, p.2)) <| by
    refine (congrArg IsUnit ?_).mpr
      (((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit).map (algebraMap k (GLCoord d k)) |>.mul
        (isUnit_det_entryFun (d := d) (k := k)))
    refine (AlgHom.map_det _ (Matrix.mvPolynomialX (Fin d) (Fin d) k)).trans ?_
    rw [RingHom.map_det, ← Matrix.det_mul]
    congr 1
    ext i j
    simp [Matrix.mul_apply, entryFun]

/-- Left translation on an entry. -/
theorem leftTranslate_entry (h : GL (Fin d) k) (i j : Fin d) :
    leftTranslate h (entry d k (i, j)) =
      ∑ l, algebraMap k _ ((h : Matrix (Fin d) (Fin d) k) i l) * entry d k (l, j) := by
  simp [leftTranslate, entry, toGLCoord_apply]

/-- Translates of a nonzero function by rational points have no common zero. -/
theorem span_range_leftTranslate_eq_top [Infinite k] {q : GLCoord d k} (hq : q ≠ 0) :
    Ideal.span (Set.range fun h : GL (Fin d) k ↦ leftTranslate h q) = ⊤ := by
  classical
  have := isDomain_glCoord d k
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  let L := GLCoord d k ⧸ M
  let : Field L := Ideal.Quotient.field M
  let π : GLCoord d k →ₐ[k] L := Ideal.Quotient.mkₐ k M
  obtain ⟨r, p, hp⟩ := IsLocalization.Away.surj (Matrix.genDet (Fin d) k) q
  let D : GLCoord d k := toGLCoord d k (Matrix.genDet (Fin d) k)
  have hD : IsUnit D := isUnit_toGLCoord_genDet
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hp
    exact hp.elim hq (hD.pow r).ne_zero
  let x₀ : Matrix (Fin d) (Fin d) L := (Matrix.of (entryFun (d := d) (k := k))).map π
  have hx₀ : IsUnit x₀.det := by
    have h := (isUnit_det_entryFun (d := d) (k := k)).map π
    rwa [AlgHom.map_det] at h
  let σ : Matrix (Fin d) (Fin d) L → MvPolynomial (Fin d × Fin d) L →ₐ[L]
      MvPolynomial (Fin d × Fin d) L := fun N ↦ Matrix.rightSubst N
  let P : MvPolynomial (Fin d × Fin d) L := σ x₀ (MvPolynomial.map (algebraMap k L) p)
  have hPeval : ∀ h : GL (Fin d) k, MvPolynomial.eval
      (fun s ↦ algebraMap k L ((h : Matrix (Fin d) (Fin d) k) s.1 s.2)) P = 0 := by
    intro h
    have hzero : π (leftTranslate h (toGLCoord d k p)) = 0 := by
      have : toGLCoord d k p = q * D ^ r := hp.symm
      rw [this, map_mul, map_mul,
        show π (leftTranslate h q) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span ⟨h, rfl⟩)), zero_mul]
    rw [← hzero]
    have : ((MvPolynomial.aeval fun s : Fin d × Fin d ↦
        algebraMap k L ((h : Matrix (Fin d) (Fin d) k) s.1 s.2)).restrictScalars k).comp
          (((σ x₀).restrictScalars k).comp
            (MvPolynomial.mapAlgHom (Algebra.ofId k L))) =
        π.comp ((leftTranslate h).comp (toGLCoord d k)) := by
      refine MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ ?_
      have := leftTranslate_entry h i j
      rw [entry] at this
      simp [σ, x₀, this, entryFun, mul_comm]
    have h' := AlgHom.congr_fun this p
    rw [← MvPolynomial.coe_aeval_eq_eval]
    exact h'
  have hP : P * Matrix.genDet (Fin d) L = 0 := by
    refine MvPolynomial.funext_set (fun _ ↦ Set.range (algebraMap k L))
      (fun _ ↦ Set.infinite_range_of_injective (algebraMap k L).injective) fun v hv ↦ ?_
    choose u hu using fun s ↦ hv s (Set.mem_univ s)
    have hv' : v = fun s ↦ algebraMap k L (u s) := funext fun s ↦ (hu s).symm
    rw [hv', map_mul, map_zero]
    rcases eq_or_ne (Matrix.of fun i j ↦ u (i, j)).det 0 with hdet | hdet
    · rw [show Matrix.genDet (Fin d) L = (Matrix.mvPolynomialX (Fin d) (Fin d) L).det from rfl,
        Matrix.eval_det_mvPolynomialX]
      have : (Matrix.of fun i j ↦ algebraMap k L (u (i, j))).det = 0 := by
        rw [← map_zero (algebraMap k L), ← hdet, RingHom.map_det]
        rfl
      rw [this, mul_zero]
    · have h := hPeval (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet)
      exact mul_eq_zero_of_left h _
  have hP0 : P = 0 := (mul_eq_zero.mp hP).resolve_right (Matrix.det_mvPolynomialX_ne_zero _ _)
  have hinv : ∀ Q, σ x₀⁻¹ (σ x₀ Q) = Q := by
    intro Q
    have h : (σ x₀⁻¹).comp (σ x₀) = AlgHom.id L _ := by
      refine MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ ?_
      simp only [σ, AlgHom.comp_apply, Matrix.rightSubst_X, map_sum, map_mul,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← map_mul, ← Finset.mul_sum, ← map_sum, ← Matrix.mul_apply,
        Matrix.nonsing_inv_mul _ hx₀, Matrix.one_apply, apply_ite (algebraMap L _), map_one,
        map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        AlgHom.id_apply]
    exact AlgHom.congr_fun h Q
  have h := hinv (MvPolynomial.map (algebraMap k L) p)
  rw [show σ x₀ (MvPolynomial.map (algebraMap k L) p) = P from rfl, hP0, map_zero] at h
  exact hp0 ((MvPolynomial.map_injective _ (algebraMap k L).injective) (by rw [← h, map_zero]))

variable {H : Type*} [CommRing H] [HopfAlgebra k H] {c : Fin d → Fin d → H}
  (hc : FDComod.IsComatrix (k := k) c)

/-- Left translations commute with the coaction. -/
theorem isEquivariant_leftTranslate (h : GL (Fin d) k) :
    (coordComodule hc).IsEquivariant (coordComodule hc) (leftTranslate h).toLinearMap := by
  rw [RightComodule.isEquivariant_algHom_iff (isAlgebraCoaction_coordComodule hc)
    (isAlgebraCoaction_coordComodule hc)]
  refine glCoord_algHom_ext fun i j ↦ ?_
  simp only [AlgHom.comp_apply, RightComodule.IsAlgebraCoaction.algHom_apply, coordComodule_coact,
    coordCoact_entry, leftTranslate_entry, map_sum, map_mul, AlgHom.commutes,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.sum_tmul, Finset.mul_sum,
    Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  exact Finset.sum_comm

/-- A left translate of a semi-invariant is semi-invariant. -/
theorem isSemiInvariant_leftTranslate (h : GL (Fin d) k) {q : GLCoord d k}
    (hq : (coordComodule hc).IsSemiInvariant q) :
    (coordComodule hc).IsSemiInvariant (leftTranslate h q) := by
  obtain ⟨u, hu, hqu⟩ := hq
  refine ⟨u, hu, ?_⟩
  have := (isEquivariant_leftTranslate hc h).apply q
  rw [hqu] at this
  exact this.symm

/-- A total integral on a localisation moves along an equivariant map of algebras. -/
theorem _root_.RightComodule.IsAlgebraCoaction.exists_isTotalIntegral_away {A A₁ A₂ : Type*}
    [CommRing A] [Algebra k A] {P : RightComodule k H A} (hP : P.IsAlgebraCoaction)
    {τ : A →ₐ[k] A} (hτ : P.IsEquivariant P τ.toLinearMap) {q : A} (hq : P.IsSemiInvariant q)
    (hq' : P.IsSemiInvariant (τ q)) [CommRing A₁] [Algebra A A₁] [Algebra k A₁]
    [IsScalarTower k A A₁] [IsLocalization.Away q A₁] [CommRing A₂] [Algebra A A₂] [Algebra k A₂]
    [IsScalarTower k A A₂] [IsLocalization.Away (τ q) A₂] {φ : H →ₗ[k] A₁}
    (hφ : (hP.away A₁ q hq).IsTotalIntegral φ) :
    ∃ φ' : H →ₗ[k] A₂, (hP.away A₂ (τ q) hq').IsTotalIntegral φ' := by
  let i : A →ₐ[k] A₂ := IsScalarTower.toAlgHom k _ _
  have hu : IsUnit (i.comp τ q) := IsLocalization.Away.algebraMap_isUnit (τ q)
  let f : A₁ →ₐ[k] A₂ := IsLocalization.Away.liftAlgHom q hu
  have hf : f.comp (IsScalarTower.toAlgHom k A A₁) = i.comp τ :=
    AlgHom.ext fun a ↦ IsLocalization.Away.lift_eq (S := A₁) q hu a
  refine ⟨f.toLinearMap ∘ₗ φ, hφ.map ?_ (map_one f)⟩
  refine hP.isEquivariant_away_of_comp A₁ q hq (hP.isAlgebraCoaction_away _ _ _) ?_
  rw [hf, AlgHom.comp_toLinearMap]
  exact (hP.isEquivariant_algebraMap_away _ _ _).comp hτ

/-- A total integral moves along a left translation. -/
theorem exists_totalIntegral_leftTranslate (h : GL (Fin d) k) {q : GLCoord d k}
    (hq : (coordComodule hc).IsSemiInvariant q) {φ : H →ₗ[k] Localization.Away q}
    (hφ : ((isAlgebraCoaction_coordComodule hc).away (Localization.Away q) q hq).IsTotalIntegral
      φ) :
    ∃ φ' : H →ₗ[k] Localization.Away (leftTranslate h q),
      ((isAlgebraCoaction_coordComodule hc).away (Localization.Away (leftTranslate h q))
        (leftTranslate h q) (isSemiInvariant_leftTranslate hc h hq)).IsTotalIntegral φ' :=
  (isAlgebraCoaction_coordComodule hc).exists_isTotalIntegral_away
    (isEquivariant_leftTranslate hc h) hq (isSemiInvariant_leftTranslate hc h hq) hφ

include hc in
/-- Finitely many semi-invariants without common zero whose localisations have total
integrals. -/
theorem exists_finset_semiInvariant_totalIntegral [Infinite k]
    (htop : Algebra.adjoin k (Set.range fun p : Fin d × Fin d ↦ c p.1 p.2) = ⊤) :
    ∃ s : Finset (GLCoord d k), Ideal.span (s : Set (GLCoord d k)) = ⊤ ∧
      ∀ q ∈ s, ∃ (hq : (coordComodule hc).IsSemiInvariant q) (φ : H →ₗ[k] Localization.Away q),
        ((isAlgebraCoaction_coordComodule hc).away (Localization.Away q) q hq).IsTotalIntegral
          φ := by
  classical
  obtain ⟨q, hq0, hq, φ, hφ⟩ := exists_semiInvariant_totalIntegral hc htop
  obtain ⟨s, hs, hspan⟩ := Submodule.mem_span_finite_of_mem_span
    (show (1 : GLCoord d k) ∈ Ideal.span (Set.range fun h : GL (Fin d) k ↦ leftTranslate h q) by
      rw [span_range_leftTranslate_eq_top hq0]; exact Submodule.mem_top)
  refine ⟨s, (Ideal.eq_top_iff_one _).mpr hspan, fun q' hq' ↦ ?_⟩
  obtain ⟨h, rfl⟩ := hs hq'
  exact ⟨isSemiInvariant_leftTranslate hc h hq, exists_totalIntegral_leftTranslate hc h hq hφ⟩

end AffineGroup
