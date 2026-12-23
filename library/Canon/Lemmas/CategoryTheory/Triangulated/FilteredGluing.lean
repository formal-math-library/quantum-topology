import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# The fibre of the unit of a localisation

For a triangulated functor with fully faithful right adjoint, the triangles on the units are
functorial: a map into the fibre from an object killed by the functor is determined by its
composite to the object.

## Main results

* `CategoryTheory.Triangulated.exists_fibreFunctor`: the fibre of the unit is natural.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated

variable {T : Type u₁} [Category.{v₁} T] [Preadditive T] [HasShift T ℤ] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {A : Type u₂} [Category.{v₂} A] [Preadditive A] [HasShift A ℤ] [HasZeroObject A]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  {LY : T ⥤ A} {RY : A ⥤ T} (adjY : LY ⊣ RY) [LY.CommShift ℤ] [LY.IsTriangulated]

include adjY in
omit [HasZeroObject A] [Pretriangulated A] [LY.IsTriangulated] in
/-- A map from an object killed by `LY` to the fibre of a unit is determined by its composite to
the object. -/
theorem fibre_hom_ext {F F' M : T} (hF : IsZero (LY.obj F)) {ι : F' ⟶ M}
    {δ : RY.obj (LY.obj M) ⟶ F'⟦(1 : ℤ)⟧}
    (h : Triangle.mk ι (adjY.unit.app M) δ ∈ distTriang T) {a b : F ⟶ F'}
    (hab : a ≫ ι = b ≫ ι) : a = b := by
  obtain ⟨l, hl⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ h) (a - b) (by
    change (a - b) ≫ ι = 0
    rw [Preadditive.sub_comp, hab, sub_self])
  have h₀ : IsZero (LY.obj (F⟦(1 : ℤ)⟧)) :=
    ((shiftFunctor A (1 : ℤ)).map_isZero hF).of_iso ((LY.commShiftIso (1 : ℤ)).app F)
  have hl0 : l = 0 := by
    apply ((shiftEquiv' T (1 : ℤ) (-1) (by omega)).toAdjunction.homEquiv F
      (RY.obj (LY.obj M))).symm.injective
    exact (adjY.homEquiv _ _).symm.injective (h₀.eq_of_src _ _)
  exact sub_eq_zero.1 (hl.trans ((congrArg (· ≫ _) hl0).trans zero_comp))

variable [RY.Full] [RY.Faithful]

include adjY in
/-- The fibre of the unit of a reflective localisation, as a functor to distinguished
triangles. -/
theorem exists_fibreFunctor :
    ∃ Ξ : T ⥤ Triangle T, (∀ M, Ξ.obj M ∈ distTriang T) ∧
      (∀ M, IsZero (LY.obj (Ξ.obj M).obj₁)) ∧ Nonempty (Ξ ⋙ Triangle.π₂ ≅ 𝟭 T) ∧
      Nonempty (Ξ ⋙ Triangle.π₃ ≅ LY ⋙ RY) := by
  choose F ι δ hT using fun M : T => distinguished_cocone_triangle₁ (adjY.unit.app M)
  have hF : ∀ M, IsZero (LY.obj (F M)) := fun M =>
    (Triangle.isZero₁_iff_isIso₂ _ (LY.map_distinguished _ (hT M))).2
      (inferInstanceAs (IsIso (LY.map (adjY.unit.app M))))
  choose a ha ha' using fun (M N : T) (φ : M ⟶ N) =>
    complete_distinguished_triangle_morphism₁ _ _ (hT M) (hT N) φ (RY.map (LY.map φ))
      (adjY.unit_naturality φ)
  let Ξ : T ⥤ Triangle T :=
    { obj := fun M => Triangle.mk (ι M) (adjY.unit.app M) (δ M)
      map := fun {M N} φ =>
        { hom₁ := a M N φ
          hom₂ := φ
          hom₃ := RY.map (LY.map φ)
          comm₁ := ha M N φ
          comm₂ := adjY.unit_naturality φ
          comm₃ := ha' M N φ }
      map_id := fun M => by
        refine Triangle.hom_ext _ _ (fibre_hom_ext adjY (hF M) (hT M) ?_) rfl ?_
        · exact (ha M M (𝟙 M)).symm.trans ((comp_id _).trans (id_comp _).symm)
        · change RY.map (LY.map (𝟙 M)) = 𝟙 (RY.obj (LY.obj M))
          rw [LY.map_id, RY.map_id]
      map_comp := fun {M N P} φ ψ => by
        refine Triangle.hom_ext _ _ (fibre_hom_ext adjY (hF M) (hT P) ?_) rfl ?_
        · exact (ha M P (φ ≫ ψ)).symm.trans ((assoc (ι M) φ ψ).symm.trans
            ((congrArg (· ≫ ψ) (ha M N φ)).trans ((assoc (a M N φ) (ι N) ψ).trans
              ((congrArg (a M N φ ≫ ·) (ha N P ψ)).trans (assoc _ _ _).symm))))
        · change RY.map (LY.map (φ ≫ ψ)) = RY.map (LY.map φ) ≫ RY.map (LY.map ψ)
          rw [LY.map_comp, RY.map_comp] }
  exact ⟨Ξ, hT, hF, ⟨NatIso.ofComponents (fun M => Iso.refl M) fun φ =>
      (comp_id _).trans (id_comp _).symm⟩,
    ⟨NatIso.ofComponents (fun M => Iso.refl _) fun φ => (comp_id _).trans (id_comp _).symm⟩⟩

end CategoryTheory.Triangulated
