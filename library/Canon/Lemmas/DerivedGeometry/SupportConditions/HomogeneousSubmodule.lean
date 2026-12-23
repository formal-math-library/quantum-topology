import Canon.Lemmas.DerivedGeometry.SupportConditions.GradedKoszulDual
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous submodules of graded modules over a polynomial algebra

A submodule that contains the homogeneous components of its elements is graded, and so is the
quotient by it.  Kernel and image of a homogeneous map are such submodules, and multiplication by a
homogeneous polynomial of degree `p` lowers the degree by `2p`.

## Main results

* `DerivedGeometry.SupportConditions.PolyGrading.IsHomogeneous`, with `sub` and `quotient`;
* `DerivedGeometry.SupportConditions.PolyGrading.isHomogeneous_ker_range`;
* `DerivedGeometry.SupportConditions.PolyGrading.smul_mem_piece`.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.SupportConditions.PolyGrading

variable {C : Type u} [CommRing C] {n : ℕ} {N : Type u} [AddCommGroup N] [Module C N]
  [Module (MvPolynomial (Fin n) C) N] [IsScalarTower C (MvPolynomial (Fin n) C) N]
  (G : PolyGrading C n N)

/-- The component of an element in a degree. -/
noncomputable def component (m : ℤ) : N →ₗ[C] N :=
  (G.piece m).subtype ∘ₗ DirectSum.component C ℤ (fun m => G.piece m) m ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap G.piece) G.isInternal).symm.toLinearMap

omit [IsScalarTower C (MvPolynomial (Fin n) C) N] in
theorem component_mem (m : ℤ) (x : N) : G.component m x ∈ G.piece m := by
  rw [component, LinearMap.comp_apply]
  exact Submodule.coe_mem _

omit [IsScalarTower C (MvPolynomial (Fin n) C) N] in
theorem component_of_mem {m e : ℤ} {x : N} (hx : x ∈ G.piece e) :
    G.component m x = if e = m then x else 0 := by
  classical
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap G.piece) G.isInternal).symm x =
      DirectSum.lof C ℤ (fun m => G.piece m) e ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of G.piece e ⟨x, hx⟩).symm
  simp only [component, LinearMap.comp_apply, LinearEquiv.coe_coe, h, Submodule.subtype_apply]
  split_ifs with he
  · subst he
    rw [DirectSum.component.lof_self]
  · rw [DirectSum.component.of, dif_neg he, Submodule.coe_zero]

omit [IsScalarTower C (MvPolynomial (Fin n) C) N] in
/-- An element is the sum of its components. -/
theorem exists_sum_component (x : N) : ∃ s : Finset ℤ, ∑ m ∈ s, G.component m x = x := by
  classical
  obtain ⟨z, rfl⟩ := G.isInternal.surjective x
  refine ⟨z.support, ?_⟩
  conv_rhs => rw [← DirectSum.sum_support_of z, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap G.piece) G.isInternal).symm
      (DirectSum.coeAddMonoidHom G.piece z) = z :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap G.piece) G.isInternal).symm_apply_apply z
  simp only [component, LinearMap.comp_apply, LinearEquiv.coe_coe, h, Submodule.subtype_apply,
    DirectSum.coeAddMonoidHom_of]
  rfl

/-- The submodule contains the components of its elements. -/
def IsHomogeneous (P : Submodule (MvPolynomial (Fin n) C) N) : Prop :=
  ∀ x ∈ P, ∀ m, G.component m x ∈ P

variable {G} {P : Submodule (MvPolynomial (Fin n) C) N}

/-- The grading of a homogeneous submodule. -/
noncomputable def IsHomogeneous.sub (hP : G.IsHomogeneous P) : PolyGrading C n P where
  piece m := (G.piece m).comap (P.subtype.restrictScalars C)
  isInternal := by
    classical
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_def.2 fun m => Submodule.disjoint_def.2 fun x hx hne => Subtype.ext ?_) ?_
    · have h : (⨆ e ≠ m, (G.piece e).comap (P.subtype.restrictScalars C)) ≤
          (⨆ e ≠ m, G.piece e).comap (P.subtype.restrictScalars C) :=
        iSup₂_le fun e he => Submodule.comap_mono (le_iSup₂_of_le e he le_rfl)
      exact Submodule.disjoint_def.1
        (iSupIndep_def.1 G.isInternal.submodule_iSupIndep m) _ hx (h hne)
    · refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨s, hs⟩ := G.exists_sum_component x.1
      rw [show x = ∑ m ∈ s, (⟨G.component m x.1, hP _ x.2 m⟩ : P) from
        Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact hs.symm)]
      exact sum_mem fun m _ => Submodule.mem_iSup_of_mem m (G.component_mem m x.1)
  X_smul_mem i _ _ hx := G.X_smul_mem i hx

theorem IsHomogeneous.mem_sub (hP : G.IsHomogeneous P) {m : ℤ} {x : P} :
    x ∈ hP.sub.piece m ↔ (x : N) ∈ G.piece m :=
  Iff.rfl

/-- The grading of the quotient by a homogeneous submodule. -/
noncomputable def IsHomogeneous.quotient (hP : G.IsHomogeneous P) :
    PolyGrading C n (N ⧸ P) where
  piece m := (G.piece m).map (P.mkQ.restrictScalars C)
  isInternal := by
    classical
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_def.2 fun m => Submodule.disjoint_def.2 ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩ hne
      simp only [← Submodule.map_iSup] at hne
      obtain ⟨z, hz, hzy⟩ := hne
      have hc : G.component m z = 0 := by
        have hle : (⨆ e ≠ m, G.piece e) ≤ LinearMap.ker (G.component m) :=
          iSup₂_le fun e he v hv => LinearMap.mem_ker.2 ((G.component_of_mem hv).trans (if_neg he))
        exact hle hz
      have h := hP (y - z) ((Submodule.Quotient.eq P).1 hzy.symm) m
      rw [map_sub, hc, sub_zero, G.component_of_mem hy, if_pos rfl] at h
      exact (Submodule.Quotient.mk_eq_zero P).2 h
    · rw [← Submodule.map_iSup, G.isInternal.submodule_iSup_eq_top, Submodule.map_top,
        LinearMap.range_eq_top]
      exact P.mkQ_surjective
  X_smul_mem i {_ _} hx := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨_, G.X_smul_mem i hy, (P.mkQ.map_smul _ _)⟩

/-- A map that changes all degrees by the same amount commutes with the components. -/
theorem component_map {N' : Type u} [AddCommGroup N'] [Module C N']
    [Module (MvPolynomial (Fin n) C) N'] [IsScalarTower C (MvPolynomial (Fin n) C) N']
    {G' : PolyGrading C n N'} (f : N →ₗ[MvPolynomial (Fin n) C] N') {d : ℤ}
    (hf : ∀ m, ∀ v ∈ G.piece m, f v ∈ G'.piece (m + d)) (m : ℤ) (x : N) :
    G'.component (m + d) (f x) = f (G.component m x) := by
  classical
  obtain ⟨s, hs⟩ := G.exists_sum_component x
  conv_lhs => rw [← hs, map_sum, map_sum]
  conv_rhs => rw [← hs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [G'.component_of_mem (hf e _ (G.component_mem e x)),
    G.component_of_mem (G.component_mem e x)]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (add_right_cancel h₁) h₂
  · exact absurd (congrArg (· + d) h₂) h₁
  · exact (map_zero f).symm

/-- Kernel and image of a map of constant degree are homogeneous. -/
theorem isHomogeneous_ker_range {N' : Type u} [AddCommGroup N'] [Module C N']
    [Module (MvPolynomial (Fin n) C) N'] [IsScalarTower C (MvPolynomial (Fin n) C) N']
    {G' : PolyGrading C n N'} (f : N →ₗ[MvPolynomial (Fin n) C] N') {d : ℤ}
    (hf : ∀ m, ∀ v ∈ G.piece m, f v ∈ G'.piece (m + d)) :
    G.IsHomogeneous (LinearMap.ker f) ∧ G'.IsHomogeneous (LinearMap.range f) := by
  refine ⟨fun x hx m => ?_, ?_⟩
  · rw [LinearMap.mem_ker] at hx ⊢
    rw [← component_map f hf m x, hx, map_zero]
  · rintro _ ⟨x, rfl⟩ m
    refine ⟨G.component (m - d) x, ?_⟩
    rw [← component_map f hf (m - d) x, sub_add_cancel]

variable (G)

omit [IsScalarTower C (MvPolynomial (Fin n) C) N] in
/-- A power of a variable lowers the degree by twice the exponent. -/
theorem X_pow_smul_mem_piece (i : Fin n) (e : ℕ) {m : ℤ} {v : N} (hv : v ∈ G.piece m) :
    (MvPolynomial.X i : MvPolynomial (Fin n) C) ^ e • v ∈ G.piece (m - 2 * e) := by
  induction e with
  | zero => simpa using hv
  | succ e ih =>
    rw [pow_succ', mul_smul, Nat.cast_succ, show m - 2 * ((e : ℤ) + 1) = m - 2 * e - 2 by ring]
    exact G.X_smul_mem i ih

/-- A monomial lowers the degree by twice its degree. -/
theorem monomial_smul_mem_piece (μ : Fin n →₀ ℕ) (c : C) {m : ℤ} {v : N} (hv : v ∈ G.piece m) :
    MvPolynomial.monomial μ c • v ∈ G.piece (m - 2 * (μ.degree : ℕ)) := by
  induction μ using Finsupp.induction generalizing m v with
  | zero =>
    rw [show (0 : Fin n →₀ ℕ).degree = 0 from map_zero _, Nat.cast_zero, mul_zero, sub_zero,
      MvPolynomial.monomial_zero',
      ← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ c hv
  | single_add i e μ _ _ ih =>
    rw [MvPolynomial.monomial_single_add, mul_smul, map_add, Finsupp.degree_single,
      Nat.cast_add, show m - 2 * ((e : ℤ) + (μ.degree : ℕ)) = m - 2 * (μ.degree : ℕ) - 2 * e by
        ring]
    exact G.X_pow_smul_mem_piece i e (ih hv)

/-- A homogeneous polynomial of degree `p` lowers the degree by `2p`. -/
theorem smul_mem_piece {g : MvPolynomial (Fin n) C} {p : ℕ} (hg : g.IsHomogeneous p) {m : ℤ}
    {v : N} (hv : v ∈ G.piece m) : g • v ∈ G.piece (m - 2 * p) := by
  classical
  rw [g.as_sum, Finset.sum_smul]
  refine sum_mem fun μ hμ => ?_
  have h := G.monomial_smul_mem_piece μ (g.coeff μ) hv
  rwa [Finsupp.degree_eq_weight_one,
    show Finsupp.weight (fun _ : Fin n => 1) μ = p from hg (MvPolynomial.mem_support_iff.1 hμ)] at h

end DerivedGeometry.SupportConditions.PolyGrading
