/-
Comparisons of cyclic subquotients.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCyclic
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientHom

/-!
# Comparisons of cyclic subquotients

Linear maps between subquotients that are cyclic with the same ideals give an isomorphism of the
sheaves, one twisted, as soon as they carry generators to unit multiples of generators.

## Main results

* `GradedRingDiagram.Subquotient.LinearHom.nonempty_twist_iso_of_isCyclicBy`
-/

open CategoryTheory Matrix LaurentPolynomial LaurentCoaction

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- An inverse modulo a homogeneous ideal of a homogeneous function may be taken homogeneous. -/
theorem exists_mem_piece_mul_sub_one_mem {U : P} {I : Ideal (X.ring U)} (hI : HasComponents I)
    {u : X.ring U} {d : ℤ} (hu : u ∈ X.piece U d) (h : IsUnit (Ideal.Quotient.mk I u)) :
    ∃ r ∈ X.piece U (-d), u * r - 1 ∈ I := by
  obtain ⟨s, hs⟩ := h.exists_right_inv
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hs
  refine ⟨(X.coaction U r).coeff (-d), coeff_mem_piece (X.isCoaction U) r _, ?_⟩
  have := hI _ hs 0
  rw [map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_coaction_mul hu, zero_sub,
    (mem_piece _).1 (one_mem_piece U), coeff_C_mul_T, if_pos rfl] at this
  exact this

namespace Subquotient.LinearHom

variable {ι κ : Type} [Fintype ι] [Fintype κ] {S : X.Subquotient ι} {T : X.Subquotient κ} {m : ℤ}

/-- **Linear maps between cyclic subquotients with the same ideals that carry generators to unit
multiples of generators** give an isomorphism. -/
theorem nonempty_twist_iso_of_isCyclicBy (L : S.LinearHom T m)
    (h : ∀ U : P, ∃ (g φ : ι → X.ring U) (η : ℤ) (g' φ' : κ → X.ring U) (η' : ℤ)
      (I : Ideal (X.ring U)), S.IsCyclicBy U g φ η I ∧ T.IsCyclicBy U g' φ' η' I ∧
        IsUnit (Ideal.Quotient.mk I (φ' ⬝ᵥ L.lin U g))) :
    Nonempty ((X.twist m).obj S.toModule ≅ T.toModule) := by
  have hbij : ∀ A : X.Site, Function.Bijective (L.toHomTwist.hom.app A) := by
    rintro ⟨U, k⟩
    obtain ⟨g, φ, η, g', φ', η', I, hS, hT, hu⟩ := h U
    have hlin : ∀ v ∈ S.num U, φ' ⬝ᵥ L.lin U v - (φ ⬝ᵥ v) * (φ' ⬝ᵥ L.lin U g) ∈ I := fun v hv => by
      rw [← smul_eq_mul, ← dotProduct_smul, ← dotProduct_sub, ← map_smul, ← map_sub]
      exact hT.dot_den _ (L.mem_den U _ (sub_mem hv (Submodule.smul_mem _ _ hS.mem_num))
        (hS.sub_mem v hv))
    refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_⟩
    · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have h0 := hT.dot_den _ ((L.toHomTwist_eq_zero_iff v).1 hy)
      have ha : φ ⬝ᵥ v.1 ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← hu.mul_left_eq_zero, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem]
        simpa only [sub_sub_cancel] using sub_mem h0 (hlin v.1 v.2.1)
      refine (Submodule.Quotient.mk_eq_zero (S.weightZero _)).2 ?_
      show v.1 ∈ S.den U
      rw [← sub_add_cancel v.1 ((φ ⬝ᵥ v.1) • g)]
      exact add_mem (hS.sub_mem v.1 v.2.1) (hS.smul_mem _ ha)
    · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have hu' : φ' ⬝ᵥ L.lin U g ∈ X.piece U (η + m - η') :=
        hT.dot_mem_piece (L.piece U g η hS.mem_num hS.isHomogeneous)
      obtain ⟨r, hr, hr1⟩ := exists_mem_piece_mul_sub_one_mem hS.hasComponents hu' hu
      let a := (φ' ⬝ᵥ w.1) * r
      have hv : a • g ∈ S.weightPart ((Site.shiftWeight m).obj ⟨U, k⟩) :=
        ⟨Submodule.smul_mem _ _ hS.mem_num, fun i => by
          show a * g i ∈ X.piece U (k - m - S.exp i)
          rw [show k - m - S.exp i = (k - η') + -(η + m - η') + (η - S.exp i) by ring]
          exact mul_mem_piece (mul_mem_piece (hT.dot_mem_piece w.2.2) hr) (hS.isHomogeneous i)⟩
      refine ⟨Submodule.Quotient.mk ⟨a • g, hv⟩, (Submodule.Quotient.eq (T.weightZero _)).2 ?_⟩
      show L.lin U (a • g) - w.1 ∈ T.den U
      have hI : φ' ⬝ᵥ (L.lin U (a • g) - w.1) ∈ I := by
        rw [dotProduct_sub, map_smul, dotProduct_smul, smul_eq_mul,
          show a * (φ' ⬝ᵥ L.lin U g) - φ' ⬝ᵥ w.1 =
            (φ' ⬝ᵥ w.1) * ((φ' ⬝ᵥ L.lin U g) * r - 1) by ring]
        exact Ideal.mul_mem_left _ _ hr1
      rw [← sub_add_cancel (L.lin U (a • g) - w.1) ((φ' ⬝ᵥ (L.lin U (a • g) - w.1)) • g')]
      exact add_mem (hT.sub_mem _ (sub_mem (L.mem_num U _ hv.1) w.2.1)) (hT.smul_mem _ hI)
  have : ∀ A, IsIso (L.toHomTwist.hom.app A) := fun A =>
    (ConcreteCategory.isIso_iff_bijective _).2 (hbij A)
  have : IsIso L.toHomTwist.hom := NatIso.isIso_of_isIso_app _
  exact ⟨ObjectProperty.isoMk _ (asIso L.toHomTwist.hom)⟩

end Subquotient.LinearHom

end AlgebraicGeometry.GradedRingDiagram

end
