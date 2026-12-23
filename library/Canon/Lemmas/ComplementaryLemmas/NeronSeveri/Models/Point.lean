import Canon.AlgebraicGeometry.AbelianVariety.Endomorphism.Sanity
import Canon.AlgebraicGeometry.AbelianVariety.Polarization
import Canon.ClassicalLanglands.AbelianVariety.Dual.Sanity
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Basic

/-!
# The Néron-Severi datum of the zero abelian variety

The dual of a point is a point and every line bundle on a point is trivial, so that `NS(0) = 0`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open IsogenyCategory.Sanity (zero)
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.NeronSeveriPoint

variable {κ : Type u} [Field κ]

/-- Every line bundle on a point is trivial. -/
theorem nonempty_iso_unit {M : (𝟙_ (Over (Spec (.of κ))) ⊗ 𝟙_ (Over (Spec (.of κ)))).left.Modules}
    (hM : M.IsInvertible) : Nonempty (M ≅ SheafOfModules.unit _) := by
  let O := 𝟙_ (Over (Spec (.of κ)))
  have h := DualSanity.hasPicZeroFibres_tensorUnit O ⟨M, hM⟩ κ (𝟙 _) (𝟙 O)
  have hid : (O ◁ 𝟙 O).left = 𝟙 _ := by
    rw [MonoidalCategory.whiskerLeft_id]
    exact Over.id_left _
  obtain ⟨e⟩ := (DualSanity.isPicZero_tensorUnit_iff O
    ((Scheme.LineBundle.pullback (O ◁ 𝟙 O).left).obj ⟨M, hM⟩)).1 h
  exact ⟨((Scheme.Modules.pullbackId _).app M).symm ≪≫
    ((Scheme.Modules.pullbackCongr hid).app M).symm ≪≫ e⟩

variable (κ)

/-- The Néron-Severi datum of the zero abelian variety: its dual is zero and `NS(0) = 0`. -/
def datum : NeronSeveri (zero κ ℚ) :=
  have h := (DualSanity.exists_isDualAbelianVariety_point (k := κ)).choose_spec
  have h₀ := IsogenyCategory.Sanity.subsingleton_hom_zero (zero κ ℚ)
  have : Subsingleton (End (zero κ ℚ)) := h₀
  have : Subsingleton (End (zero κ ℚ))ᵐᵒᵖ := MulOpposite.unop_injective.subsingleton
  { dual := zero κ ℚ
    poincare := h.choose
    isDual := h.choose_spec.1
    isTensorLaw := h.choose_spec.2
    carrier := PUnit
    classOf _ := PUnit.unit
    classOf_surjective _ := ⟨Scheme.Pic.mk _ (Scheme.Modules.isInvertible_unit _), rfl⟩
    classOf_tensorObj _ _ _ _ _ := rfl
    toHom := 0
    isPolarizationHom L hL := by
      obtain ⟨a⟩ := nonempty_iso_unit (hL.pullback μ[(zero κ ℚ).toOver].left)
      obtain ⟨b⟩ := nonempty_iso_unit (hL.pullback (fst (zero κ ℚ).toOver
        (zero κ ℚ).toOver).left)
      obtain ⟨c⟩ := nonempty_iso_unit (hL.pullback (snd (zero κ ℚ).toOver
        (zero κ ℚ).toOver).left)
      obtain ⟨d⟩ := nonempty_iso_unit (h.choose.bundle.2.pullback
        ((zero κ ℚ).toOver ◁ (0 : HomGroup (zero κ ℚ).toOver
          (zero κ ℚ).toOver).hom).left)
      obtain ⟨w⟩ := Scheme.Modules.nonempty_tensorObj_unit_iso (SheafOfModules.unit
        ((zero κ ℚ).toOver ⊗ (zero κ ℚ).toOver).left.ringCatSheaf)
      exact ⟨a ≪≫ w.symm ≪≫ Scheme.Modules.tensorMapIso d.symm
        (w.symm ≪≫ Scheme.Modules.tensorMapIso b.symm c.symm)⟩
    toHom_injective _ _ _ := Subsingleton.elim _ _
    isIso_toHom _ _ _ := ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    dualEnd :=
      { toFun _ := 1
        map_one' := rfl
        map_mul' _ _ := Subsingleton.elim _ _
        map_zero' := Subsingleton.elim _ _
        map_add' _ _ := Subsingleton.elim _ _
        commutes' _ := Subsingleton.elim _ _ }
    exists_isTranspose u := by
      obtain ⟨a⟩ := nonempty_iso_unit (h.choose.bundle.2.pullback
        ((zero κ ℚ).toOver ◁ u.hom).left)
      obtain ⟨b⟩ := nonempty_iso_unit (h.choose.bundle.2.pullback
        (u.hom ▷ (zero κ ℚ).toOver).left)
      exact ⟨u, ⟨a ≪≫ b.symm⟩, Subsingleton.elim _ _⟩ }

instance : Subsingleton (datum κ).carrier := inferInstanceAs (Subsingleton PUnit)

theorem eq_zero (p : ℚ ⊗[ℤ] (datum κ).carrier) : p = 0 := by
  induction p using TensorProduct.induction_on with
  | zero => rfl
  | tmul r m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- The zero abelian variety is polarized by `0`. -/
theorem isPolarization (p : ℚ ⊗[ℤ] (datum κ).carrier) : (datum κ).IsPolarization p :=
  have : IsAffine (zero κ ℚ).toOver.left := inferInstanceAs (IsAffine (Spec (.of κ)))
  have h := Scheme.Modules.isInvertible_unit (zero κ ℚ).toOver.left
  ⟨1, one_pos, _, ⟨_, h, StatementNotions.isAmple_of_isAffine h, rfl⟩,
    (eq_zero _ _).trans (eq_zero _ _).symm⟩

end ComplementaryLemmas.NeronSeveriPoint
