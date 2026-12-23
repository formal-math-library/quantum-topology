/-
A gauge from a lift of the group to SL(2, ℂ).
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.CuspSection
import Canon.Lemmas.Hyperbolic.IdealSimplex

/-!
# A gauge from a lift of the group

A nowhere zero equivariant field of vectors completes to an equivariant map to `SL(2, ℂ)`: the
second column is orthogonal to the first for the Hermitian form of the point, and is normalised by
the determinant. If deep in the cusps the field lies on the lines of the centres it is a gauge.

## Main definitions and results

* `FiniteTypeFoundations.frameOfField`: the matrix of a field.
* `FiniteTypeFoundations.exists_isGauge`: a gauge exists.
-/

noncomputable section

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace DecoratedSimplex CrossRatioCocycle
  ComplexConjugate
open scoped MatrixGroups ContDiff

namespace FiniteTypeFoundations

/-- The vector orthogonal to a vector for a Hermitian matrix, before normalisation. -/
def orthogonalVector (H : Matrix (Fin 2) (Fin 2) ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (H 0 1 * conj v.1 - H 0 0 * conj v.2, H 1 1 * conj v.1 - H 1 0 * conj v.2)

/-- The orthogonal vector is equivariant. -/
theorem orthogonalVector_act (A : SL(2, ℂ)) (H : Matrix (Fin 2) (Fin 2) ℂ) (v : ℂ × ℂ) :
    orthogonalVector ((A : Matrix (Fin 2) (Fin 2) ℂ) * H * (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
      (act A v) = act A (orthogonalVector H v) := by
  have hd : conj (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 1 := by
    rw [Geodesic.det_eq A, map_one]
  simp only [map_sub, map_mul] at hd
  simp only [orthogonalVector, act, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Complex.star_def, map_add, map_mul]
  ext
  · show _ = A 0 0 * _ + A 0 1 * _
    linear_combination ((A 0 0 * H 0 1 + A 0 1 * H 1 1) * conj v.1 -
      (A 0 0 * H 0 0 + A 0 1 * H 1 0) * conj v.2) * hd
  · show _ = A 1 0 * _ + A 1 1 * _
    linear_combination ((A 1 0 * H 0 1 + A 1 1 * H 1 1) * conj v.1 -
      (A 1 0 * H 0 0 + A 1 1 * H 1 0) * conj v.2) * hd

/-- The determinant of a vector and the orthogonal one is not zero. -/
theorem area_orthogonalVector_ne_zero (p : UpperHalfSpace) {v : ℂ × ℂ} (hv : v ≠ 0) :
    area v (orthogonalVector (HalfSpaceAux.herm p.z p.t) v) ≠ 0 := by
  have ht := p.t_pos
  have e : area v (orthogonalVector (HalfSpaceAux.herm p.z p.t) v) =
      (((Complex.normSq (v.1 - p.z * v.2) + p.t ^ 2 * Complex.normSq v.2) / p.t : ℝ) : ℂ) := by
    simp [area, orthogonalVector, HalfSpaceAux.herm, ← Complex.mul_conj]
    field_simp
    ring
  rw [e, Complex.ofReal_ne_zero]
  refine (div_pos ?_ ht).ne'
  by_cases h : v.2 = 0
  · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h)
    simp [h, Complex.normSq_pos.2 h1]
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
      (mul_pos (pow_pos ht 2) (Complex.normSq_pos.2 h))

/-- The second column. -/
def secondColumn (p : UpperHalfSpace) (v : ℂ × ℂ) : ℂ × ℂ :=
  (area v (orthogonalVector (HalfSpaceAux.herm p.z p.t) v))⁻¹ •
    orthogonalVector (HalfSpaceAux.herm p.z p.t) v

/-- The second column has determinant one with the first. -/
theorem area_secondColumn (p : UpperHalfSpace) {v : ℂ × ℂ} (hv : v ≠ 0) :
    area v (secondColumn p v) = 1 := by
  conv_lhs => arg 1; rw [← one_smul ℂ v]
  rw [secondColumn, area_smul_smul, one_mul, inv_mul_cancel₀ (area_orthogonalVector_ne_zero p hv)]

/-- The second column is equivariant. -/
theorem secondColumn_act (A : SL(2, ℂ)) (p : UpperHalfSpace) (v : ℂ × ℂ) :
    secondColumn (A • p) (act A v) = act A (secondColumn p v) := by
  simp only [secondColumn, herm_smul_point, orthogonalVector_act, area_act, act_smul]

/-- The matrix of a field of nonzero vectors. -/
def frameOfField (σ : ℂ × ℝ → ℂ × ℂ) (hσ : ∀ p : UpperHalfSpace, σ (coords p) ≠ 0)
    (p : UpperHalfSpace) : SL(2, ℂ) :=
  ⟨!![(σ (coords p)).1, (secondColumn p (σ (coords p))).1;
    (σ (coords p)).2, (secondColumn p (σ (coords p))).2], by
    rw [det_fin_two_of]
    have e := area_secondColumn p (hσ p)
    rw [area] at e
    linear_combination e⟩

variable {σ : ℂ × ℝ → ℂ × ℂ} {hne : ∀ p : UpperHalfSpace, σ (coords p) ≠ 0}

/-- The matrix of a smooth field is smooth. -/
theorem contDiffOn_frameOfField (hs : ContDiffOn ℝ ∞ σ {x | 0 < x.2}) :
    ContDiffOn ℝ ∞ (matrixEntries (frameOfField σ hne)) {x | 0 < x.2} := by
  intro x hx
  obtain ⟨p, rfl⟩ := exists_coords_eq hx
  refine ContDiffAt.contDiffWithinAt ?_
  have h1 := hs.contDiffAt (isOpen_halfSpace.mem_nhds hx)
  set W : ℂ × ℝ → ℂ × ℂ := fun y => orthogonalVector (HalfSpaceAux.herm y.1 y.2) (σ y)
  have hW : ContDiffAt ℝ ∞ W (coords p) := by
    have hc : ∀ {u : ℂ × ℝ → ℂ}, ContDiffAt ℝ ∞ u (coords p) →
        ContDiffAt ℝ ∞ (fun y => conj (u y)) (coords p) :=
      fun hu => Complex.conjCLE.contDiff.contDiffAt.comp _ hu
    have ht : ContDiffAt ℝ ∞ (fun y : ℂ × ℝ => (y.2 : ℂ)) (coords p) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd
    have ht0 : ((coords p).2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.t_pos.ne'
    have hn : ContDiffAt ℝ ∞ (fun y : ℂ × ℝ => ((Complex.normSq y.1 + y.2 ^ 2 : ℝ) : ℂ))
        (coords p) := by
      simp only [Complex.normSq_apply]
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp _
        ((((Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_fst).mul
          (Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_fst)).add
            ((Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_fst).mul
              (Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_fst))).add
                (contDiffAt_snd.pow 2))
    have a1 := hc (contDiffAt_fst.comp _ h1)
    have a2 := hc (contDiffAt_snd.comp _ h1)
    simp only [W, orthogonalVector, HalfSpaceAux.herm, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.of_apply, div_eq_mul_inv, one_mul]
    exact (((contDiffAt_fst.mul (ht.inv ht0)).mul a1).sub ((hn.mul (ht.inv ht0)).mul a2)).prodMk
      (((ht.inv ht0).mul a1).sub (((hc contDiffAt_fst).mul (ht.inv ht0)).mul a2))
  have hA : ContDiffAt ℝ ∞ (fun y => area (σ y) (W y)) (coords p) :=
    ((contDiffAt_fst.comp _ h1).mul (contDiffAt_snd.comp _ hW)).sub
      ((contDiffAt_snd.comp _ h1).mul (contDiffAt_fst.comp _ hW))
  have hU : ContDiffAt ℝ ∞ (fun y => (area (σ y) (W y))⁻¹ • W y) (coords p) :=
    (hA.inv (area_orthogonalVector_ne_zero p (hne p))).smul hW
  refine (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_halfSpace.mem_nhds hx) fun y hy => show matrixEntries _ y =
      fun i j => !![(σ y).1, ((area (σ y) (W y))⁻¹ • W y).1;
        (σ y).2, ((area (σ y) (W y))⁻¹ • W y).2] i j by
      obtain ⟨r, rfl⟩ := exists_coords_eq hy
      rw [matrixEntries_coords]
      rfl)
  fin_cases i <;> fin_cases j
  exacts [contDiffAt_fst.comp _ h1, contDiffAt_fst.comp _ hU, contDiffAt_snd.comp _ h1,
    contDiffAt_snd.comp _ hU]

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {ρ : S.Γ →* SL(2, ℂ)}

/-- The matrix of an equivariant field is equivariant. -/
theorem frameOfField_apply (he : IsEquivariantField ρ σ)
    (hρ : ∀ γ : S.Γ, moebius (ρ γ) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)) (γ : S.Γ)
    (p : UpperHalfSpace) :
    frameOfField σ hne ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
      ρ γ * frameOfField σ hne p := by
  have hp : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p = ρ γ • p := by
    show _ = moebius (ρ γ) p
    rw [hρ]
  have e1 : σ (coords (ρ γ • p)) = act (ρ γ) (σ (coords p)) := by rw [← hp, he γ p]
  rw [hp]
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  refine Eq.trans ?_ (specialLinearGroup_two_mul_apply (ρ γ) (frameOfField σ hne p) i j).symm
  simp only [frameOfField, e1, secondColumn_act]
  fin_cases i <;> fin_cases j <;> simp [act]

/-- **A gauge exists once the group lifts to `SL(2, ℂ)`.** -/
theorem exists_isGauge {k : ℕ} {g : Fin k → SL(2, ℂ)} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
    (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hρ : ∀ γ : S.Γ, moebius (ρ γ) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    ∃ f : UpperHalfSpace → SL(2, ℂ), S.IsGauge f := by
  obtain ⟨σ₀, h₀, h₀e, h₀d⟩ := exists_cuspField hΓ h hρ
  obtain ⟨K, hK, hK'⟩ := exists_isCompact_forall_exists_lt_t hΓ h 2
  obtain ⟨σ, hs, he, hne, L, hL, hσ⟩ := exists_forall_ne_zero h₀ h₀e hK fun p hp => by
    obtain ⟨i, A, q, hA, hq, rfl⟩ := hK' p hp
    exact (h₀d i A q hA hq).1
  refine ⟨frameOfField σ hne, contDiffOn_frameOfField hs, fun γ hγ p => ?_, ?_⟩
  · rw [show frameOfField σ hne (γ p) = _ from frameOfField_apply he hρ ⟨γ, hγ⟩ p, map_mul, hρ]
  obtain ⟨T, hT1, hT⟩ := h.exists_forall_disjoint_deepCusp (hL.image S.proj_continuous)
  set D := max 2 T
  have hD : 0 < D := two_pos.trans_le (le_max_left _ _)
  obtain ⟨K', hK'c, hK''⟩ := exists_isCompact_forall_exists_lt_t hΓ h D
  refine ⟨K', hK'c, fun p hp => ?_⟩
  obtain ⟨i, A, q, hA, hq, rfl⟩ := hK'' p hp
  refine ⟨A * g i * dilationMatrix D hD, ?_, fun r hr => ?_⟩
  · rw [horoball_mul_dilationMatrix]
    exact ⟨q, hq, rfl⟩
  rw [horoball_mul_dilationMatrix] at hr
  obtain ⟨u, hu, rfl⟩ := hr
  have hu2 : 2 < u.t := (le_max_left _ _).trans_lt hu
  have hu' : ∀ γ ∈ S.Γ, γ ((A * g i) • u) ∉ L := fun γ hγ hmem => by
    refine Set.disjoint_left.1 (hT i) ⟨g i • u, ⟨u, show T < u.t from (le_max_right _ _).trans_lt hu, rfl⟩, rfl⟩
      ⟨_, hmem, ?_⟩
    rw [S.proj_apply_of_mem hγ, mul_smul]
    exact S.proj_apply_of_mem hA _
  have hline := (h₀d i A u hA hu2).2
  rw [← hσ _ hu'] at hline
  have hcol : (act (dilationMatrix D hD)⁻¹ (act (A * g i)⁻¹ (σ (coords ((A * g i) • u))))).2 =
      0 := by
    simp only [act] at hline ⊢
    rw [hline, inv_lower_left_eq_zero (dilationMatrix D hD) (by simp [dilationMatrix])]
    ring
  rw [← act_mul, ← _root_.mul_inv_rev] at hcol
  rw [specialLinearGroup_two_mul_apply]
  exact hcol

end FiniteTypeFoundations

end
