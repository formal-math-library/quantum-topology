import Canon.Bridge.Proofs.SpinModular.Fermion
import Canon.Bridge.Proofs.SpinModular.FrameClasses.Matrix
import Canon.Bridge.Proofs.SpinModular.Link.StatementValue
import Canon.Bridge.Proofs.TensorCat.RibbonFusion

/-!
# The signs of a fermion as degrees

The signs of the double braiding with a fermion are degrees in the group of the two signs, and
the unit and the fermion are their braiding classes.

## Main results

* `Canon.SpinModular.existsUnique_sign_of_fermion`
* `Canon.SpinModular.exists_braidingClass_of_fermion`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.SpinModular

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)] {f : C} [Simple f]
  (hff : Nonempty (f ⊗ f ≅ 𝟙_ C))

include hff

omit [Simple f] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)] in
/-- Different signs are different multiples of the identity. -/
theorem eq_of_smul_id_eq {X : C} [Simple X] {a b : ℂ}
    (h : a • 𝟙 (f ⊗ X) = b • 𝟙 (f ⊗ X)) : a = b := by
  have hi : IsInvertibleObject f := ⟨f, hff, hff⟩
  have := hi.simple_tensor X
  exact smul_left_injective ℂ (id_nonzero (f ⊗ X)) h

omit [Finite (SimpleClass C)] in
/-- **The double braiding of a fermion with a simple class is one sign.** -/
theorem existsUnique_sign_of_fermion (a : TensorCat.SimpleClass C) [Simple a.out] :
    ∃! e : ℤˣ, (β_ f a.out).hom ≫ (β_ a.out f).hom = ((e : ℤ) : ℂ) • 𝟙 (f ⊗ a.out) := by
  obtain ⟨e, he, hβ, -⟩ := exists_sign_braiding_comp_braiding hff a.out
  have key : ∀ e' : ℤˣ, ((e' : ℤ) : ℂ) = e →
      ∃! e : ℤˣ, (β_ f a.out).hom ≫ (β_ a.out f).hom = ((e : ℤ) : ℂ) • 𝟙 (f ⊗ a.out) :=
    fun e' h' => ⟨e', by beta_reduce; rw [hβ, h'], fun e'' h'' => Units.ext (Int.cast_injective
      ((eq_of_smul_id_eq hff (hβ.symm.trans h'')).symm.trans h'.symm))⟩
  rcases he with rfl | rfl
  exacts [key 1 (by simp), key (-1) (by simp)]

/-- **The signs are degrees with braiding classes of degree zero and twist the character.** -/
theorem exists_braidingClass_of_fermion (hθ : twistScalar ℂ f = -1)
    (ε : TensorCat.SimpleClass C → ℤˣ)
    (hε : ∀ a : TensorCat.SimpleClass C,
      (β_ f a.out).hom ≫ (β_ a.out f).hom = ((ε a : ℤ) : ℂ) • 𝟙 (f ⊗ a.out)) :
    IsDegree ℂ (additiveDegree ε) ∧
      ∃ J : AddChar (Additive ℤˣ) ℂ → SimpleClass C,
        (∀ χ, IsBraidingClass (additiveDegree ε) χ (J χ)) ∧
        (∀ χ, additiveDegree ε (J χ) = 0) ∧
        ∀ χ, twistScalar ℂ (J χ).rep = χ (Additive.ofMul (-1)) := by
  obtain ⟨deg, J, hdeg, hβ, hJ, hd, hJθ, -⟩ := exists_isDegree_of_fermion hff hθ
  let φ : ZMod 2 →+ Additive ℤˣ :=
    _root_.SpinModular.twoTorsionHom (Additive.ofMul (-1)) rfl
  have hφ : ∀ s, additiveDegree ε s = φ (deg s) := fun s => by
    have : Simple s.rep := inferInstance
    have h := hε (TensorCat.otherSimpleClassEquiv s)
    rw [TensorCat.out_otherSimpleClassEquiv] at h
    have he := eq_of_smul_id_eq hff (h.symm.trans (hβ s))
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (deg s) with ha | ha <;>
      rcases Int.units_eq_one_or (ε (TensorCat.otherSimpleClassEquiv s)) with hu | hu <;>
      rw [ha, hu] at he <;> rw [additiveDegree, ha, hu] <;>
      first
        | rw [map_zero]; rfl
        | exact (_root_.SpinModular.twoTorsionHom_one (c := Additive.ofMul (-1 : ℤˣ)) rfl).symm
        | norm_num [ZMod.val_one] at he
  refine ⟨fun s t u hu => ?_, fun χ => J (χ.compAddMonoidHom φ), fun χ s => ?_, fun χ => ?_,
    fun χ => ?_⟩
  · rw [hφ, hφ, hφ, hdeg s t u hu, map_add]
  · rw [hφ]
    exact hJ (χ.compAddMonoidHom φ) s
  · rw [hφ, hd, map_zero]
  · rw [hJθ]
    exact congrArg χ (_root_.SpinModular.twoTorsionHom_one _)

end Canon.SpinModular

end
