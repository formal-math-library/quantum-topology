/-
Which objects of a realisation of fusion rules are invertible for the tensor product: those
with a partner whose two products with it have the unit as their only channel; an object with
two channels in some product is not invertible.
-/
import Canon.TensorCat.Invertible
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.FSymbol.Fusion
import Canon.Lemmas.TambaraYamagami.Family
import Canon.Lemmas.TensorCat.InvertibleSimple

/-!
# Invertible objects of a realisation of fusion rules

Let `R` be a realisation of multiplicity-free fusion rules `N` in a linear monoidal category.

* `FSymbol.Realization.isInvertible_X`: if the unit label `e` is the only channel of `s ⊗ s'`
  and of `s' ⊗ s`, then `X s` is invertible.
* `FSymbol.Realization.finrank_end_X`: the endomorphisms of `X s` form a line.
* `FSymbol.Realization.not_isInvertible_X`: if `s ⊗ t` has two different channels, then `X s`
  is not invertible.
* `FSymbol.Realization.not_isInvertible_X_right`: if `t ⊗ s` has two different channels, then
  `X s` is not invertible.
-/

namespace FSymbol.Realization

open CategoryTheory MonoidalCategory TensorCat

universe w v u uS

section Ring

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  (R : Realization k C N)

/-- If the label `e` of the unit object is the only channel of `s ⊗ s'` and of `s' ⊗ s`, then
`X s` is invertible, with inverse `X s'`. -/
theorem isInvertible_X {e : S} (ε : 𝟙_ C ≅ R.X e) {s s' : S} (h : N s s' e)
    (hu : ∀ u, N s s' u → u = e) (h' : N s' s e) (hu' : ∀ u, N s' s u → u = e) :
    IsInvertible (R.X s) :=
  (exists_exactPairing_isIso_iff (R.X s)).2
    ⟨R.X s', ⟨R.isoOfUnique h hu ≪≫ ε.symm⟩, ⟨R.isoOfUnique h' hu' ≪≫ ε.symm⟩⟩

end Ring

section Field

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  (R : Realization k C N)

/-- The endomorphisms of an object of a realisation form a line. -/
theorem finrank_end_X (s : S) : Module.finrank k (R.X s ⟶ R.X s) = 1 :=
  finrank_eq_one_iff'.2
    ⟨𝟙 (R.X s), R.id_ne_zero s, fun f => ⟨R.coeff s f, (R.eq_coeff_smul s f).symm⟩⟩

/-- The projection of `X s ⊗ X t` onto a channel is not zero. -/
theorem w_comp_v_ne_zero {s t u : S} (h : N s t u) : R.w s t u ≫ R.v s t u ≠ 0 := by
  intro h0
  apply R.id_ne_zero u
  have h1 : R.v s t u ≫ (R.w s t u ≫ R.v s t u) ≫ R.w s t u = 𝟙 (R.X u) := by
    rw [Category.assoc, R.v_w s t u h, Category.comp_id, R.v_w s t u h]
  rw [← h1, h0, Limits.zero_comp, Limits.comp_zero]

/-- If the endomorphisms of `X s ⊗ X t` form a line, then `s ⊗ t` has at most one channel. -/
theorem eq_of_finrank_end_tensor {s t u u' : S}
    (h1 : Module.finrank k (R.X s ⊗ R.X t ⟶ R.X s ⊗ R.X t) = 1) (h : N s t u)
    (h' : N s t u') : u = u' := by
  by_contra hne
  obtain ⟨p, -, hp⟩ := finrank_eq_one_iff'.1 h1
  obtain ⟨a, ha⟩ := hp (R.w s t u ≫ R.v s t u)
  obtain ⟨b, hb⟩ := hp (R.w s t u' ≫ R.v s t u')
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hb
    exact R.w_comp_v_ne_zero h' hb.symm
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact R.w_comp_v_ne_zero h ha.symm
  have hpp : p ≫ p = 0 := by
    have h0 : (R.w s t u ≫ R.v s t u) ≫ R.w s t u' ≫ R.v s t u' = 0 := by
      rw [Category.assoc, reassoc_of% R.v_w_of_ne (s := s) (t := t) hne, Limits.zero_comp,
        Limits.comp_zero]
    rw [← ha, ← hb, Linear.smul_comp, Linear.comp_smul, smul_smul] at h0
    exact (smul_eq_zero.1 h0).resolve_left (mul_ne_zero ha0 hb0)
  apply R.w_comp_v_ne_zero h
  have h2 : (R.w s t u ≫ R.v s t u) ≫ R.w s t u ≫ R.v s t u = R.w s t u ≫ R.v s t u := by
    rw [Category.assoc, reassoc_of% R.v_w s t u h]
  rw [← h2, ← ha, Linear.smul_comp, Linear.comp_smul, hpp, smul_zero, smul_zero]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- If `s ⊗ t` has two different channels, then `X s` is not invertible: tensoring with an
invertible object preserves the dimensions of the spaces of morphisms. -/
theorem not_isInvertible_X {s t u u' : S} (h : N s t u) (h' : N s t u') (hne : u ≠ u') :
    ¬ IsInvertible (R.X s) := by
  rintro ⟨Y, _, _, _⟩
  refine hne (R.eq_of_finrank_end_tensor ?_ h h')
  rw [finrank_tensorLeft_hom k (R.X s) Y, R.finrank_end_X t]

/-- If `t ⊗ s` has two different channels, then `X s` is not invertible. -/
theorem not_isInvertible_X_right {s t u u' : S} (h : N t s u) (h' : N t s u') (hne : u ≠ u') :
    ¬ IsInvertible (R.X s) := by
  rintro ⟨Y, _, _, _⟩
  refine hne (R.eq_of_finrank_end_tensor ?_ h h')
  rw [finrank_tensorRight_hom k (R.X s) Y, R.finrank_end_X t]

end Field

end FSymbol.Realization
