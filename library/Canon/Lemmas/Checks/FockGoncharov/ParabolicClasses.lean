/-
Conjugacy classes of unipotent homomorphisms of the integers to `PGL₂(ℝ)`.
-/
import Canon.FockGoncharov.HigherTeichmuller.Hitchin

/-!
# Classes of parabolic homomorphisms

The classes of `FockGoncharov.conjClass` are those under the whole group `PGL₂(ℝ)`, with the
topology of pointwise convergence.  Two facts on the homomorphisms `ℤ → PGL₂(ℝ)` given by unipotent
matrices show this.

* `not_conj_psl`: a unipotent matrix and its inverse have one class, although no element of
  `PSL₂(ℝ)` conjugates one into the other.
* `one_mem_closure`: the class of the trivial homomorphism lies in the closure of that class, so
  all homomorphisms together have no Hausdorff space of classes.
-/

open Matrix MatrixGroups FockGoncharov

namespace Checks.ParabolicClasses

/-- The class in `PGL₂(ℝ)` of the unipotent matrix with corner entry `t`. -/
@[simps]
def shear (t : ℝ) : GL (Fin 2) ℝ where
  val := !![1, t; 0, 1]
  inv := !![1, -t; 0, 1]
  val_inv := by simp [one_fin_two]
  inv_val := by simp [one_fin_two]

/-- The homomorphism `ℤ → PGL₂(ℝ)` that takes `1` to the class of the shear by `t`. -/
noncomputable def shearHom (t : ℝ) : Multiplicative ℤ →* RealPGL 2 :=
  zpowersHom _ (shear t : RealPGL 2)

/-- The class of the homomorphism of a shear, among all homomorphisms. -/
noncomputable def shearClass (t : ℝ) :
    ConjClassSpace fun _ : Multiplicative ℤ →* RealPGL 2 => True :=
  conjClass (shearHom t) trivial

/-- Two homomorphisms have one class when an element of the target group conjugates them. -/
theorem conjClass_eq_iff {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace G] (ρ σ : Γ →* G) :
    conjClass (P := fun _ => True) ρ trivial = conjClass σ trivial ↔
      ∃ g : G, ∀ γ, σ γ = g * ρ γ * g⁻¹ :=
  Quotient.eq (r := conjSetoid fun _ => True)

/-- All shears but the identity have one class: they are conjugate in `PGL₂(ℝ)`. -/
theorem shearClass_eq {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) : shearClass s = shearClass t := by
  let g : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![t, 0; 0, s]
    (by simp [det_fin_two, hs, ht])
  have h : shear t = g * shear s * g⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  refine (conjClass_eq_iff _ _).2 ⟨(g : RealPGL 2), fun n => ?_⟩
  simp only [shearHom, zpowersHom_apply, h, QuotientGroup.mk_mul, QuotientGroup.mk_inv, conj_zpow]

/-- The class sees conjugation by all of `PGL₂(ℝ)`: a shear and its inverse have one class, but no
element of `PSL₂(ℝ)` conjugates one into the other. -/
theorem not_conj_psl {s t : ℝ} (hs : 0 < s) (ht : t < 0) :
    shearClass s = shearClass t ∧
      ¬ ∃ g : PSL(2, ℝ), ∀ n, shearHom t n = pslToPGL g * shearHom s n * (pslToPGL g)⁻¹ := by
  refine ⟨shearClass_eq hs.ne' ht.ne, ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
  have h := hg (Multiplicative.ofAdd 1)
  simp only [shearHom, zpowersHom_apply, toAdd_ofAdd, zpow_one] at h
  rw [eq_mul_inv_iff_mul_eq] at h
  have h' : ((shear t * SpecialLinearGroup.toGL M : GL (Fin 2) ℝ) : RealPGL 2) =
    (SpecialLinearGroup.toGL M * shear s : GL (Fin 2) ℝ) := h
  rw [QuotientGroup.eq, GeneralLinearGroup.center_eq_range_scalar] at h'
  obtain ⟨u, hu⟩ := h'
  rw [eq_inv_mul_iff_mul_eq] at hu
  have e : ∀ i j, (shear t * SpecialLinearGroup.toGL M * GeneralLinearGroup.scalar (Fin 2) u) i j =
      (SpecialLinearGroup.toGL M * shear s) i j := fun i j => by rw [hu]
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := (det_fin_two M.1).symm.trans M.2
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.coe_scalar,
    val_shear] at e01 e10 e11
  simp at e01 e10 e11
  by_cases hc : M.1 1 0 = 0
  · rw [hc, mul_zero, sub_zero] at hdet
    have hd : M.1 1 1 ≠ 0 := fun h0 => by simp [h0] at hdet
    have hu1 : (u : ℝ) = 1 := by simpa [hc, hd] using e11
    rw [hu1, mul_one] at e01
    have : t = M.1 0 0 ^ 2 * s := by linear_combination M.1 0 0 * e01 - t * hdet
    exact (this ▸ ht).not_ge (by positivity)
  · have hu1 : (u : ℝ) = 1 := by simpa [hc] using e10
    rw [hu1, mul_one, right_eq_add] at e11
    exact (mul_ne_zero hc hs.ne') e11

/-- The classes of all homomorphisms do not form a Hausdorff space: the class of the trivial one
lies in the closure of that of a shear. -/
theorem one_mem_closure :
    conjClass 1 trivial ∈ closure {shearClass 1} ∧ shearClass 1 ≠ conjClass 1 trivial := by
  have h0 : shearHom 0 = 1 := by
    have : shear 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    ext
    simp [shearHom, this]
  have hc : Continuous shear := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    all_goals
      refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [shear] <;> fun_prop
  have hcont : Continuous shearClass := by
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk (continuous_pi fun n => ?_) _)
    simp only [shearHom, zpowersHom_apply]
    exact (QuotientGroup.continuous_mk.comp hc).zpow _
  refine ⟨?_, fun h => ?_⟩
  · have := map_mem_closure (t := {shearClass 1}) hcont ((dense_compl_singleton (0 : ℝ)) 0)
      fun t (ht : t ≠ 0) => shearClass_eq ht one_ne_zero
    simpa only [shearClass, h0] using this
  · obtain ⟨g, hg⟩ := (conjClass_eq_iff _ _).1 h.symm
    have h1 := hg (Multiplicative.ofAdd 1)
    simp [shearHom, GeneralLinearGroup.center_eq_range_scalar] at h1
    obtain ⟨u, hu⟩ := h1
    simpa using congrArg (fun A : GL (Fin 2) ℝ => A 0 1) hu

end Checks.ParabolicClasses
