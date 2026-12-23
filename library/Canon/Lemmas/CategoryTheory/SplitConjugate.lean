import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Conjugates of pointwise split extensions of left adjoints

If left adjoints form pointwise split short sequences then so do their right adjoints under the
conjugates.  The splittings need not be natural: sections of the conjugates come from retractions
at the values of the right adjoints.  For a split extension of the identity by a shift, such as
tensoring with dual numbers, this gives the split extension of the adjoint comonad.

## Main results

* `CategoryTheory.Adjunction.nonempty_splitting_conjugateEquiv`
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

open Limits

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] {B : Type u₂} [Category.{v₂} B]
  [Preadditive B] {P T N : A ⥤ B} {P' T' N' : B ⥤ A} [P.Additive] [T.Additive] [N.Additive]
  (adjP : P ⊣ P') (adjT : T ⊣ T') (adjN : N ⊣ N') (η : P ⟶ T) (q : T ⟶ N)

omit [T.Additive] [N.Additive] in
/-- The conjugates of a sequence composing to zero compose to zero. -/
theorem conjugateEquiv_app_comp_eq_zero (w : ∀ a, η.app a ≫ q.app a = 0) (x : B) :
    (conjugateEquiv adjN adjT q).app x ≫ (conjugateEquiv adjT adjP η).app x = 0 := by
  apply (adjP.homEquiv _ _).symm.injective
  simp only [homEquiv_counit, Functor.map_comp, Category.assoc, conjugateEquiv_counit,
    Functor.map_zero, zero_comp]
  rw [η.naturality_assoc, conjugateEquiv_counit adjN adjT q x, reassoc_of% w, zero_comp]

/-- **Conjugates of split short sequences of left adjoints are split short.** -/
theorem nonempty_splitting_conjugateEquiv (w : ∀ a, η.app a ≫ q.app a = 0)
    (hs : ∀ a, Nonempty (ShortComplex.mk _ _ (w a)).Splitting) (x : B) :
    Nonempty (ShortComplex.mk _ _
      (conjugateEquiv_app_comp_eq_zero adjP adjT adjN η q w x)).Splitting := by
  let S a := (hs a).some
  have hηr (a : A) : η.app a ≫ (S a).r = 𝟙 _ := (S a).f_r
  have hid (a : A) : (S a).r ≫ η.app a + q.app a ≫ (S a).s = 𝟙 _ := (S a).id
  -- the section
  let s : P'.obj x ⟶ T'.obj x := adjT.homEquiv _ _ ((S (P'.obj x)).r ≫ adjP.counit.app x)
  have hsg : s ≫ (conjugateEquiv adjT adjP η).app x = 𝟙 _ := by
    apply (adjP.homEquiv _ _).symm.injective
    simp only [homEquiv_counit, Functor.map_comp, Category.assoc, conjugateEquiv_counit,
      Functor.map_id, Category.id_comp]
    rw [η.naturality_assoc, ← homEquiv_counit, Equiv.symm_apply_apply, reassoc_of% hηr]
  have : Mono ((conjugateEquiv adjN adjT q).app x) := Preadditive.mono_of_cancel_zero _
    fun {a} m hm => by
      have h := congrArg (adjT.homEquiv _ _).symm hm
      simp only [homEquiv_counit, Functor.map_comp, Category.assoc, conjugateEquiv_counit,
        Functor.map_zero, zero_comp] at h
      rw [q.naturality_assoc] at h
      have : Epi (q.app a) := (S a).epi_g
      apply (adjN.homEquiv _ _).symm.injective
      simpa [homEquiv_counit] using (cancel_epi (q.app a)).1 (h.trans comp_zero.symm)
  -- the retraction
  let e : T'.obj x ⟶ T'.obj x := 𝟙 _ - (conjugateEquiv adjT adjP η).app x ≫ s
  let φ := T.map e ≫ adjT.counit.app x
  have hφ : η.app _ ≫ φ = 0 := by
    have he : e ≫ (conjugateEquiv adjT adjP η).app x = 0 := by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hsg, Category.comp_id, sub_self]
    simp only [φ]
    rw [← η.naturality_assoc, ← conjugateEquiv_counit adjT adjP η x, ← P.map_comp_assoc, he,
      P.map_zero, zero_comp]
  let r : T'.obj x ⟶ N'.obj x := adjN.homEquiv _ _ ((S (T'.obj x)).s ≫ φ)
  have hr : r ≫ (conjugateEquiv adjN adjT q).app x = e := by
    apply (adjT.homEquiv _ _).symm.injective
    simp only [homEquiv_counit, Functor.map_comp, Category.assoc, conjugateEquiv_counit]
    rw [q.naturality_assoc, ← homEquiv_counit, Equiv.symm_apply_apply]
    have := congrArg (· ≫ φ) (hid (T'.obj x))
    simpa [hφ, φ] using this
  refine ⟨{ r := r, s := s, f_r := ?_, s_g := hsg, id := ?_ }⟩
  · dsimp
    rw [← cancel_mono ((conjugateEquiv adjN adjT q).app x), Category.assoc, hr]
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      conjugateEquiv_app_comp_eq_zero adjP adjT adjN η q w x, zero_comp, sub_zero,
      Category.id_comp]
  · dsimp
    rw [hr]
    exact sub_add_cancel _ _

end CategoryTheory.Adjunction
