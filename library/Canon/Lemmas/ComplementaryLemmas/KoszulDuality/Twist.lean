import Canon.AlgebraicGeometry.IndCoh.KoszulDuality

/-!
# Koszul duals of modules with homotopic actions

If the actions of a generator on two DG modules over an exterior algebra differ by the commutator of
the differential with an operator `Q` of degree `-2` that commutes with the actions, the Koszul
duals of the two modules are isomorphic, by `1 + y Q` for the dual generator `y`.
-/

universe u v w

open TensorProduct

namespace ComplementaryLemmas.KoszulDuality

open ExteriorAlgebra

variable {R : Type u} {W : Type v} [CommRing R] [AddCommGroup W] [Module R W] {κ : Type*}
  [Fintype κ] [DecidableEq κ] (b : Module.Basis κ R W) {M : Type w} [AddCommGroup M] [Module R M]

/-- Two structures of DG module on a graded module that agree but for the action of the `j`-th
generator, which they change by the commutator of the differential with `Q`. -/
structure IsTwist (A A' : DGModule R W M) (j : κ) (Q : M →ₗ[R] M) : Prop where
  grade_eq : A'.grade = A.grade
  d_eq : A'.d = A.d
  act_eq (l : κ) : A'.act (ι R (b l)) =
    A.act (ι R (b l)) + if l = j then Q ∘ₗ A.d - A.d ∘ₗ Q else 0
  act_comp (l : κ) : A.act (ι R (b l)) ∘ₗ Q = Q ∘ₗ A.act (ι R (b l))
  map_grade (n : ℤ) : (A.grade n).map Q ≤ A.grade (n - 2)
  comp_self : Q ∘ₗ Q = 0
  comp_d_comp : Q ∘ₗ A.d ∘ₗ Q = 0

namespace IsTwist

variable {b} {A A' : DGModule R W M} {j : κ} {Q : M →ₗ[R] M} (h : IsTwist b A A' j Q)
include h

omit [Fintype κ] in
/-- The opposite operator changes the action back. -/
theorem symm : IsTwist b A' A j (-Q) where
  grade_eq := h.grade_eq.symm
  d_eq := h.d_eq.symm
  act_eq l := by
    rw [h.act_eq, h.d_eq]
    split_ifs
    · simp only [LinearMap.neg_comp, LinearMap.comp_neg]
      abel
    · simp
  act_comp l := by
    have h₁ : Q ∘ₗ Q ∘ₗ A.d = 0 := by rw [← LinearMap.comp_assoc, h.comp_self, LinearMap.zero_comp]
    rw [h.act_eq]
    split_ifs
    · simp only [LinearMap.comp_neg, LinearMap.neg_comp, LinearMap.add_comp, LinearMap.comp_add,
        h.act_comp, LinearMap.sub_comp, LinearMap.comp_sub, h₁, LinearMap.comp_assoc,
        h.comp_d_comp, h.comp_self, LinearMap.comp_zero, sub_zero, neg_zero, add_zero]
    · simp [h.act_comp]
  map_grade n := by
    rw [h.grade_eq, Submodule.map_neg]
    exact h.map_grade n
  comp_self := by simp [h.comp_self]
  comp_d_comp := by simp [h.d_eq, h.comp_d_comp]

/-- The map `1 + y Q` between the Koszul duals of the two modules. -/
noncomputable def hom : (A.koszulDual b).Hom (A'.koszulDual b) where
  toLinearMap := LinearMap.id + AlgebraTensorModule.map
    (LinearMap.mul _ _ (SymmetricAlgebra.ι R _ (b.coord j))) Q
  map_grade n := by
    rw [Submodule.map_le_iff_le_comap, DGModule.koszulDual, DGModule.koszulDual, Submodule.span_le]
    rintro _ ⟨k, s, m, hs, hm, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    simp only [LinearMap.coe_restrictScalars, LinearMap.add_apply, LinearMap.id_apply,
      AlgebraTensorModule.map_tmul, LinearMap.mul_apply']
    refine add_mem (Submodule.subset_span ⟨k, s, m, hs, h.grade_eq ▸ hm, rfl⟩)
      (Submodule.subset_span ⟨k + 1, _, _, ?_, ?_, rfl⟩)
    · rw [SymmetricAlgebra.sym, pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hs
    · rw [h.grade_eq]
      convert h.map_grade _ (Submodule.mem_map_of_mem hm) using 2
      push_cast
      ring
  comp_d := by
    refine AlgebraTensorModule.ext fun s m => ?_
    have h₁ (l : κ) (m : M) := LinearMap.congr_fun (h.act_comp l) m
    have h₂ (m : M) := LinearMap.congr_fun h.comp_self m
    have h₃ (m : M) := LinearMap.congr_fun h.comp_d_comp m
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h₁ h₂ h₃
    have h₄ (s : SymmetricAlgebra R (Module.Dual R W)) (m : M) :
        ∑ l, (SymmetricAlgebra.ι R _ (b.coord l) * s) ⊗ₜ[R]
          (if l = j then Q ∘ₗ A.d - A.d ∘ₗ Q else 0) m =
        (SymmetricAlgebra.ι R _ (b.coord j) * s) ⊗ₜ[R] (Q (A.d m) - A.d (Q m)) := by
      rw [Finset.sum_eq_single j (fun l _ hl => by rw [if_neg hl, LinearMap.zero_apply, tmul_zero])
        fun hj => absurd (Finset.mem_univ j) hj, if_pos rfl]
      rfl
    simp only [DGModule.koszulDual, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.sum_apply, AlgebraTensorModule.map_tmul, LinearMap.id_apply, LinearMap.mul_apply',
      map_add, map_sum, h.d_eq, h.act_eq, tmul_add, Finset.sum_add_distrib, h₁, h₄, h₂, h₃,
      map_zero, sub_zero, tmul_zero, tmul_sub, mul_left_comm (SymmetricAlgebra.ι R _ (b.coord j))]
    abel

/-- The map `1 + y Q` is an isomorphism, with inverse `1 - y Q`. -/
noncomputable def equiv : (SymmetricAlgebra R (Module.Dual R W) ⊗[R] M) ≃ₗ[
    SymmetricAlgebra R (Module.Dual R W)] (SymmetricAlgebra R (Module.Dual R W) ⊗[R] M) :=
  have h₂ (m : M) : Q (Q m) = 0 := LinearMap.congr_fun h.comp_self m
  LinearEquiv.ofLinearMap h.hom.toLinearMap h.symm.hom.toLinearMap
    (AlgebraTensorModule.ext fun s m => by simp [hom, h₂, tmul_neg])
    (AlgebraTensorModule.ext fun s m => by simp [hom, h₂, tmul_neg])

/-- The isomorphism on a pure tensor. -/
theorem equiv_tmul (s : SymmetricAlgebra R (Module.Dual R W)) (m : M) :
    h.equiv (s ⊗ₜ m) = s ⊗ₜ m + (SymmetricAlgebra.ι R _ (b.coord j) * s) ⊗ₜ Q m :=
  rfl

/-- The isomorphism identifies the gradings. -/
theorem map_grade_equiv (n : ℤ) :
    ((A.koszulDual b).grade n).map (h.equiv.toLinearMap.restrictScalars R) =
      (A'.koszulDual b).grade n :=
  le_antisymm (h.hom.map_grade n) fun x hx =>
    ⟨_, h.symm.hom.map_grade n (Submodule.mem_map_of_mem hx), h.equiv.apply_symm_apply x⟩

end IsTwist

end ComplementaryLemmas.KoszulDuality
