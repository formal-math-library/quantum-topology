import Canon.Bridge.Proofs.SpinModular.Grading
import Mathlib.Data.ZMod.Basic

/-!
# The grading of a modular category by a fermion

A simple object `f` with `f ⊗ f ≅ 𝟙` and twist `-1` in a modular category grades the simple
classes by `ℤ/2`: the double braiding with `f` is `(-1)` to the power of the degree.  The unit
and `f` are the braiding classes of this grading, `f` has degree zero, and the twist of a
braiding class is the value of its character at `1`.

## Main results

* `Canon.SpinModular.exists_isDegree_of_fermion`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.SpinModular

universe v u

variable {C : Type u} [Category.{v} C]
  [Abelian C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory ℂ C]
  [Finite (SimpleClass C)] {f : C} [Simple f] (hff : Nonempty (f ⊗ f ≅ 𝟙_ C))

include hff

omit [Finite (SimpleClass C)] [Simple f] [IsFusionCategory ℂ C] in
/-- The squared dimension of an object with unit square is one. -/
theorem qdim_sq_of_tensor_self [HasScalarEnd_o ℂ (𝟙_ C)] : qdim ℂ f * qdim ℂ f = 1 := by
  rw [← qdim_tensor, qdim_congr hff.some, qdim_tensorUnit]

omit [Finite (SimpleClass C)] in
/-- The double braiding of such an object with a simple object is a sign. -/
theorem exists_sign_braiding_comp_braiding (X : C) [Simple X] :
    ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ (β_ f X).hom ≫ (β_ X f).hom = e • 𝟙 (f ⊗ X) ∧
      hopfLinkScalar ℂ f X = e * qdim ℂ f * qdim ℂ X := by
  have hi : IsInvertibleObject f := ⟨f, hff, hff⟩
  have := hi.simple_tensor X
  have hd := qdim_sq_of_tensor_self hff
  have hX : qdim ℂ X ≠ 0 := qdim_simple_ne_zero X
  have hsq := hopfLinkScalar_mul (k := ℂ) X f f
  rw [hopfLinkScalar_congr (Iso.refl X) hff.some, hopfLinkScalar_unit_right] at hsq
  refine ⟨hopfLinkScalar ℂ f X / (qdim ℂ f * qdim ℂ X), mul_self_eq_one_iff.1 ?_, ?_, ?_⟩
  · rw [hopfLinkScalar_comm, div_mul_div_comm, hsq,
      mul_mul_mul_comm (qdim ℂ f) (qdim ℂ X) (qdim ℂ f), hd, one_mul,
      div_self (mul_ne_zero hX hX)]
  · refine monodromy_eq_smul f X (qdim_simple_ne_zero _) ?_
    rw [qdim_tensor, div_mul_cancel₀ _ (mul_ne_zero (qdim_simple_ne_zero f) hX)]
  · rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (qdim_simple_ne_zero f) hX)]

omit [Finite (SimpleClass C)] [RibbonCategory C] [Simple f] in
/-- The signs multiply along fusion. -/
theorem sign_eq_mul_of_multiplicity_ne_zero {s t u : SimpleClass C}
    (h : multiplicity ℂ (s.rep ⊗ t.rep) u ≠ 0) {a b c : ℂ}
    (ha : (β_ f s.rep).hom ≫ (β_ s.rep f).hom = a • 𝟙 (f ⊗ s.rep))
    (hb : (β_ f t.rep).hom ≫ (β_ t.rep f).hom = b • 𝟙 (f ⊗ t.rep))
    (hc : (β_ f u.rep).hom ≫ (β_ u.rep f).hom = c • 𝟙 (f ⊗ u.rep)) : c = a * b := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := C)
  have hi : IsInvertibleObject f := ⟨f, hff, hff⟩
  rw [multiplicity_eq_finrank_hom] at h
  obtain ⟨i, hi0⟩ : ∃ i : u.rep ⟶ s.rep ⊗ t.rep, i ≠ 0 := by
    by_contra! h0
    have : Subsingleton (u.rep ⟶ s.rep ⊗ t.rep) := ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    exact h Module.finrank_zero_of_subsingleton
  have hne : f ◁ i ≠ 0 := fun h0 => hi0 (hi.whiskerLeft_injective (by simpa using h0))
  have hnat := monodromy_naturality (𝟙 f) i
  rw [id_tensorHom] at hnat
  have hst : (β_ f (s.rep ⊗ t.rep)).hom ≫ (β_ (s.rep ⊗ t.rep) f).hom =
      (a * b) • 𝟙 (f ⊗ s.rep ⊗ t.rep) := by
    have h1 := monodromy_tensor_right f s.rep t.rep
    rw [hb] at h1
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Iso.hom_inv_id] at h1
    rw [← comp_whiskerRight, ha, MonoidalLinear.smul_whiskerRight, id_whiskerRight, smul_smul,
      mul_comm b a] at h1
    rw [← cancel_epi (α_ f s.rep t.rep).hom, ← cancel_mono (α_ f s.rep t.rep).inv,
      Category.assoc, h1]
    simp
  rw [hst, reassoc_of% hc] at hnat
  simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] at hnat
  have h2 : (c - a * b) • (f ◁ i) = 0 := by rw [sub_smul, hnat, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hne)

variable (hθ : twistScalar ℂ f = -1)

include hθ

/-- **The grading by a fermion.** The simple classes of a modular category with a fermion `f`
are graded by `ℤ/2` through the double braiding with `f`; the unit and `f` are the braiding
classes, both of degree zero, with twist the value of the character at `1`. -/
theorem exists_isDegree_of_fermion :
    ∃ (deg : SimpleClass C → ZMod 2) (J : AddChar (ZMod 2) ℂ → SimpleClass C),
      IsDegree ℂ deg ∧
      (∀ s, (β_ f s.rep).hom ≫ (β_ s.rep f).hom =
        (-1 : ℂ) ^ (deg s).val • 𝟙 (f ⊗ s.rep)) ∧
      (∀ χ, IsBraidingClass deg χ (J χ)) ∧ (∀ χ, deg (J χ) = 0) ∧
      (∀ χ, twistScalar ℂ (J χ).rep = χ 1) ∧
      ∀ χ, χ 1 = -1 → J χ = SimpleClass.mk f := by
  classical
  choose e he hβ hS using fun s : SimpleClass C => exists_sign_braiding_comp_braiding hff s.rep
  let deg : SimpleClass C → ZMod 2 := fun s => if e s = 1 then 0 else 1
  have hdeg : ∀ s, e s = (-1 : ℂ) ^ (deg s).val := fun s => by
    rcases he s with h | h <;> norm_num [deg, h, ZMod.val_one]
  have hchar : ∀ (χ : AddChar (ZMod 2) ℂ) (a : ZMod 2), χ a = χ 1 ^ a.val := fun χ a => by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_one, ZMod.natCast_zmod_val]
  have hone : ∀ χ : AddChar (ZMod 2) ℂ, χ 1 = 1 ∨ χ 1 = -1 := fun χ => by
    refine mul_self_eq_one_iff.1 ?_
    rw [← AddChar.map_add_eq_mul, show (1 : ZMod 2) + 1 = 0 from rfl, AddChar.map_zero_eq_one]
  let J : AddChar (ZMod 2) ℂ → SimpleClass C := fun χ =>
    if χ 1 = 1 then unitClass ℂ C else SimpleClass.mk f
  obtain ⟨r⟩ := SimpleClass.rep_mk f
  have hrow : ∀ s, sMatrix ℂ C (SimpleClass.mk f) s =
      e s * qdim ℂ f * qdim ℂ s.rep := fun s => by
    rw [sMatrix, Matrix.of_apply, hopfLinkScalar_congr r (Iso.refl _), hS]
  have hd : IsDegree ℂ deg := by
    intro s t u h
    have h1 := sign_eq_mul_of_multiplicity_ne_zero hff h (hβ s) (hβ t) (hβ u)
    have h2 : (1 : ZMod 2) + 1 = 0 := rfl
    rcases he s with hs | hs <;> rcases he t with ht | ht <;>
      norm_num [deg, hs, ht, h1, h2]
  refine ⟨deg, J, hd, fun s => hdeg s ▸ hβ s, fun χ s => ?_, fun χ => ?_, fun χ => ?_,
    fun χ hχ => if_neg (by rw [hχ]; norm_num)⟩
  · rcases hone χ with h | h
    · simp [J, h, hchar χ (deg s), sMatrix_unitClass_left, qdim_unitClass]
    · simp only [J, h, show (-1 : ℂ) ≠ 1 by norm_num, if_false, hrow, hchar χ (deg s), ← hdeg,
        qdim_congr r]
      ring
  · rcases hone χ with h | h
    · simp [J, h, hd.deg_unitClass]
    · have hbal := twist_mul_twist_mul_hopfLinkScalar (k := ℂ) f f
      rw [hθ] at hbal
      have := simple_unit ℂ (C := C)
      simp only [multiplicity_congr ℂ hff.some, multiplicity_simple, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true] at hbal
      rw [twistScalar_congr (SimpleClass.rep_mk (𝟙_ C)).some, twistScalar_tensorUnit,
        qdim_congr (SimpleClass.rep_mk (𝟙_ C)).some, qdim_tensorUnit] at hbal
      have h1 : e (SimpleClass.mk f) = 1 := by
        have h2 := hS (SimpleClass.mk f)
        rw [hopfLinkScalar_congr (Iso.refl f) r, qdim_congr r, mul_assoc,
          qdim_sq_of_tensor_self hff, mul_one] at h2
        rw [← h2]
        linear_combination hbal
      simp [J, h, deg, h1, show (-1 : ℂ) ≠ 1 by norm_num]
  · rcases hone χ with h | h
    · rw [h]
      simp [J, h, twistScalar_congr (nonempty_unitClass_iso (k := ℂ) (C := C)).some]
    · simp [J, h, show (-1 : ℂ) ≠ 1 by norm_num, twistScalar_congr r, hθ]

end Canon.SpinModular
