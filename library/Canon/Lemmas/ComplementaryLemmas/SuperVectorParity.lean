/-
The 2-group of braided autoequivalences of super vector spaces.
-/
import Canon.HigherFusion.FusionTwo.Classification.Parity
import Canon.Lemmas.ComplementaryLemmas.SuperVectorAutomorphism

/-!
# The parity generates the automorphisms of super vector spaces

When `2 ≠ 0` the parity `HigherFusion.parity` is the only monoidal automorphism of the identity
functor of super vector spaces other than the identity. Over an algebraically closed field every
braided linear functor from super vector spaces to themselves has exactly two monoidal isomorphisms
to the identity functor, and they differ by the parity. So the braided autoequivalences of super
vector spaces form the 2-group `Bℤ/2`.

## Main results

* `ComplementaryLemmas.SuperVectorAutomorphism.isMonoidal_iff_eq_parity`
* `ComplementaryLemmas.SuperVectorAutomorphism.exists_isMonoidal_iff_eq_trans_parity`
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG HigherFusion

universe u

namespace ComplementaryLemmas.SuperVectorAutomorphism

variable (k : Type u) [Field k]

/-- **The parity is the only monoidal automorphism** of the identity functor of super vector spaces
other than the identity. -/
theorem isMonoidal_iff_eq_parity (h2 : (2 : k) ≠ 0) :
    (parity k).natIso ≠ Iso.refl _ ∧ ∀ τ : 𝟭 (SuperVec k).1 ≅ 𝟭 (SuperVec k).1,
      NatTrans.IsMonoidal τ.hom ↔ τ = Iso.refl _ ∨ τ = (parity k).natIso := by
  obtain ⟨σ, hσ, -, h⟩ := exists_parity k h2
  have hp : (parity k).natIso ≠ Iso.refl _ := fun e => h2 (by
    let X := single k (groupCohomology.mulAbelianCocycles₃.toCocycle (sVecCocycle k))
      (Multiplicative.ofAdd 1)
    have e' : mat ((parity k).natIso.hom.app X) PUnit.unit PUnit.unit =
        mat (𝟙 X) PUnit.unit PUnit.unit :=
      congrArg (fun τ : 𝟭 (SuperVec k).1 ≅ 𝟭 _ => mat (τ.hom.app X) PUnit.unit PUnit.unit) e
    have h1 : mat ((parity k).natIso.hom.app X) PUnit.unit PUnit.unit = -1 :=
      (mat_mono_apply _ (.refl _) _ _ _).trans ((if_pos rfl).trans
        ((congrArg Units.val (zsign_one k)).trans (by rw [Units.val_neg, Units.val_one])))
    rw [h1, mat_id, Matrix.one_apply_eq] at e'
    linear_combination -e')
  obtain hp' := ((h _).1 inferInstance).resolve_left hp
  exact ⟨hp, fun τ => hp' ▸ h τ⟩

/-- **Every braided linear endofunctor of super vector spaces is the identity functor in exactly two
ways**, which differ by the parity. -/
theorem exists_isMonoidal_iff_eq_trans_parity [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (F : (SuperVec k).1 ⥤ (SuperVec k).1) [F.Braided] [F.Additive] [F.Linear k] :
    ∃ e : F ≅ 𝟭 _, e ≠ e ≪≫ (parity k).natIso ∧
      ∀ e' : F ≅ 𝟭 _, NatTrans.IsMonoidal e'.hom ↔ e' = e ∨ e' = e ≪≫ (parity k).natIso := by
  obtain ⟨e, he⟩ := exists_iso_id k h2 F
  obtain ⟨hp, h⟩ := isMonoidal_iff_eq_parity k h2
  refine ⟨e, fun h' => hp ?_, fun e' => ⟨fun he' => ?_, ?_⟩⟩
  · rw [← Iso.symm_self_id_assoc e (parity k).natIso, ← h', Iso.symm_self_id]
  · have hi : NatTrans.IsMonoidal (e.symm ≪≫ e').hom := by
      have : NatTrans.IsMonoidal e.inv := inferInstance
      exact inferInstanceAs (NatTrans.IsMonoidal (e.inv ≫ e'.hom))
    refine ((h _).1 hi).imp (fun h' => ?_) fun h' => ?_
    · rw [← Iso.self_symm_id_assoc e e', h', Iso.trans_refl]
    · rw [← h', Iso.self_symm_id_assoc]
  · rintro (rfl | rfl)
    · exact he
    · exact inferInstanceAs (NatTrans.IsMonoidal (e.hom ≫ (parity k).natIso.hom))

end ComplementaryLemmas.SuperVectorAutomorphism
