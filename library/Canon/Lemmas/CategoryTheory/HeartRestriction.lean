import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Functors over an exact functor on the hearts

Let `H n` be functors from `D` to `A` that together detect isomorphisms, like the homology
functors of a derived category, `ℓ` a section of `H n₀` whose other values vanish, and `P` a
functor from `D` lying over a faithful `F` on the values of the `H n`.  An endofunctor `φ` of `D`
with `φ ⋙ P ≅ P` restricts to an endofunctor `ℓ ⋙ φ ⋙ H n₀` of `A` over `F`, and a map
`ℓ M ⟶ φ (ℓ M)` prescribed after `u : x ⟶ P (ℓ M)` is invertible when the corresponding maps
in `A` are.

## Main definitions

* `CategoryTheory.heartRestrictionIso`: the restriction lies over `F`.

## Main results

* `CategoryTheory.isIso_of_heartRestriction`: invertibility is tested in `A`.
-/

namespace CategoryTheory

open Limits

variable {A B D D' : Type*} [Category* A] [Category* B] [Category* D] [Category* D']
  [HasZeroMorphisms A] [HasZeroMorphisms B] {F : A ⥤ B} {P : D ⥤ D'} {H : ℤ → D ⥤ A}
  {H' : ℤ → D' ⥤ B} (e : ∀ n, P ⋙ H' n ≅ H n ⋙ F) {n₀ : ℤ} {ℓ : A ⥤ D}
  (ι : ℓ ⋙ H n₀ ≅ 𝟭 A) {φ : D ⥤ D}
  (γ : P ≅ φ ⋙ P)

/-- The restriction of `φ` to the heart lies over `F`. -/
def heartRestrictionIso : F ≅ (ℓ ⋙ φ ⋙ H n₀) ⋙ F :=
  F.leftUnitor.symm ≪≫ Functor.isoWhiskerRight ι.symm F ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ℓ ((e n₀).symm ≪≫ Functor.isoWhiskerRight γ (H' n₀) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft φ (e n₀) ≪≫
      (Functor.associator _ _ _).symm) ≪≫ (Functor.associator _ _ _).symm

variable [F.Faithful] [F.PreservesZeroMorphisms]

/-- **Invertibility tested on the heart.**  A map `ℓ M ⟶ φ (ℓ M)` that agrees with `γ` after
`u` is invertible if every map of the heart that agrees with the restriction of `γ` after the
restriction of `u` is. -/
theorem isIso_of_heartRestriction (hdet : ∀ ⦃a b : D⦄ (g : a ⟶ b),
      (∀ n, IsIso ((H n).map g)) → IsIso g)
    {M : A} (hM : ∀ n, n ≠ n₀ → IsZero ((H n).obj (ℓ.obj M))) {x : D'} (u : x ⟶ P.obj (ℓ.obj M))
    (ν : ℓ.obj M ⟶ φ.obj (ℓ.obj M)) (hν : u ≫ P.map ν = u ≫ γ.hom.app (ℓ.obj M))
    (h : ∀ ν₀ : M ⟶ (H n₀).obj (φ.obj (ℓ.obj M)),
      ((H' n₀).map u ≫ (e n₀).hom.app (ℓ.obj M) ≫ F.map (ι.hom.app M)) ≫ F.map ν₀ =
        ((H' n₀).map u ≫ (e n₀).hom.app (ℓ.obj M) ≫ F.map (ι.hom.app M)) ≫
          (heartRestrictionIso e ι γ).hom.app M → IsIso ν₀) : IsIso ν := by
  refine hdet ν fun n => ?_
  obtain hn | hn := eq_or_ne n n₀
  · subst n
    have := h (ι.inv.app M ≫ (H n₀).map ν) (by
      have hn := (e n₀).hom.naturality ν
      dsimp at hn
      have hu := congr((H' n₀).map $hν)
      simp only [Functor.map_comp] at hu
      simp [heartRestrictionIso, ← Functor.map_comp_assoc F (ι.hom.app M)]
      rw [← hn, reassoc_of% hu])
    exact IsIso.of_isIso_comp_left (ι.inv.app M) _
  · have h₁ := hM n hn
    have h₂ : IsZero (F.obj ((H n).obj (φ.obj (ℓ.obj M)))) :=
      IsZero.of_iso (F.map_isZero h₁) (((e n).app _).symm ≪≫
        ((H' n).mapIso (γ.app _)).symm ≪≫ (e n).app _)
    have h₃ : IsZero ((H n).obj (φ.obj (ℓ.obj M))) :=
      (IsZero.iff_id_eq_zero _).2 (F.map_injective (h₂.eq_of_src _ _))
    exact ⟨h₃.to_ _, h₁.eq_of_src _ _, h₃.eq_of_src _ _⟩

end CategoryTheory
