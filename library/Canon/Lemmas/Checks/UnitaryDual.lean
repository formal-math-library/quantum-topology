import Canon.Lemmas.Anyon.UnitaryDual
import Canon.Lemmas.TensorCat.Unitary

/-!
# Unitary duals are unique

In a unitary fusion category the adjoints of the evaluation and the coevaluation of a right dual
make it a left dual.  The unitary duals of a simple object are the right duals for which the two
loops agree, so they belong to a spherical structure.  There is only one such structure.

## Main results

* `Checks.UnitaryDual.exists_iso`: two unitary duals of a simple object differ by exactly one
  isomorphism, and it is unitary.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory IsUnitaryFusion

namespace Checks.UnitaryDual

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- Exactly one morphism `u` between the dual objects carries the coevaluation of one unitary dual
of a simple object to that of another.  It is unitary, and it carries the other coevaluation, whose
adjoint is the evaluation, to the other coevaluation. -/
theorem exists_iso {a : C} [Simple a] (p q : Anyon.UnitaryDual a) :
    ∃ u : p.dual ≅ q.dual, dagger u.hom = u.inv ∧ p.coev' ≫ u.hom ▷ a = q.coev' ∧
      ∀ v : p.dual ⟶ q.dual, p.coev ≫ a ◁ v = q.coev ↔ v = u.hom := by
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  let P := p.exactPairing
  let Q := q.exactPairing
  have hs : Simple p.dual := IsMultitensor.simple_of_exactPairing ℂ a p.dual
  let u : p.dual ≅ q.dual := rightDualIso P Q
  have h1 : p.coev ≫ a ◁ u.hom = q.coev :=
    (@coevaluation_comp_rightAdjointMate C _ _ a a ⟨q.dual⟩ ⟨p.dual⟩ (𝟙 a)).trans
      ((congrArg (q.coev ≫ ·) (id_whiskerRight a q.dual)).trans (Category.comp_id _))
  have h2 : u.hom ▷ a ≫ dagger q.coev' = dagger p.coev' :=
    (@rightAdjointMate_comp_evaluation C _ _ a a ⟨q.dual⟩ ⟨p.dual⟩ (𝟙 a)).trans
      ((congrArg (· ≫ dagger p.coev') (whiskerLeft_id p.dual a)).trans (Category.id_comp _))
  have h3 : q.coev' ≫ dagger u.hom ▷ a = p.coev' := by
    rw [← dagger_dagger p.coev', ← h2, dagger_comp, dagger_dagger, dagger_whiskerRight]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • 𝟙 p.dual = u.hom ≫ dagger u.hom :=
    exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ p.dual) _
  have hc' : dagger u.hom ≫ u.hom = c • 𝟙 q.dual := by
    rw [← cancel_epi u.hom, ← Category.assoc, ← hc]
    simp
  have hq : ((q.dim : ℂ) - c * p.dim) • 𝟙 (𝟙_ C) = 0 := by
    rw [sub_smul, mul_smul, ← q.coev_comp_dagger, ← p.coev_comp_dagger, ← h1, dagger_comp,
      dagger_whiskerLeft, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← hc,
      MonoidalLinear.whiskerLeft_smul]
    simp
  have hp : ((p.dim : ℂ) - c * q.dim) • 𝟙 (𝟙_ C) = 0 := by
    rw [sub_smul, mul_smul, ← q.coev_comp_dagger, ← p.coev_comp_dagger, p.balanced, q.balanced,
      ← h3, dagger_comp, dagger_whiskerRight, dagger_dagger, Category.assoc,
      ← comp_whiskerRight_assoc, hc', MonoidalLinear.smul_whiskerRight]
    simp
  have hq' := sub_eq_zero.1 ((smul_eq_zero.1 hq).resolve_right (id_nonzero _))
  have hp' := sub_eq_zero.1 ((smul_eq_zero.1 hp).resolve_right (id_nonzero _))
  have hd : q.dim = p.dim := by
    refine (pow_left_inj₀ q.dim_pos.le p.dim_pos.le two_ne_zero).1 ?_
    have h : (q.dim : ℂ) ^ 2 = (p.dim : ℂ) ^ 2 := by linear_combination q.dim * hq' - p.dim * hp'
    exact_mod_cast h
  have hc1 : c = 1 := by
    have hne : (p.dim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.dim_pos.ne'
    rw [hd] at hq'
    exact mul_right_cancel₀ hne (hq'.symm.trans (one_mul _).symm)
  rw [hc1, one_smul] at hc hc'
  have hinv : dagger u.hom = u.inv := (cancel_epi u.hom).1 (hc.symm.trans u.hom_inv_id.symm)
  refine ⟨u, hinv, ?_, fun v => ⟨fun h => ?_, fun h => h ▸ h1⟩⟩
  · rw [← h3, Category.assoc, ← comp_whiskerRight, hc', id_whiskerRight, Category.comp_id]
  · have h' := congrArg (tensorLeftHomEquiv (𝟙_ C) a p.dual q.dual).symm (h.trans h1.symm)
    have e (w : p.dual ⟶ q.dual) : (tensorLeftHomEquiv (𝟙_ C) a p.dual q.dual).symm
        (p.coev ≫ a ◁ w) = (ρ_ p.dual).hom ≫ w :=
      tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft w
    rwa [e, e, cancel_epi] at h'

end Checks.UnitaryDual
