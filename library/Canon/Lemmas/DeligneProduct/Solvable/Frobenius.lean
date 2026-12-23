import Canon.Lemmas.DeligneProduct.Solvable.Defs
import Canon.Lemmas.Bimod.Ambient

/-!
# Special Frobenius algebras under monoidal functors and external products

A monoidal functor `F` carries a special Frobenius algebra `A` to a special Frobenius algebra:
the form of `F A` is `F ε` followed by the unit comparison of `F`, its copairing is `F b`
between the two comparisons, and the four identities are the images of those of `A`
(`TensorCat.IsSpecialFrobenius.mapMon`). The external product of two special Frobenius
algebras is special Frobenius componentwise (`TensorCat.IsSpecialFrobenius.prod`). Hence the
algebra `T (B, B')` is special Frobenius (`TensorCat.isSpecialFrobenius_deligneMon`).
-/

universe w v v₁ v₂ u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonObj

namespace TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal in
/-- A monoidal functor carries special Frobenius algebras to special Frobenius
algebras. -/
theorem IsSpecialFrobenius.mapMon {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
    {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E] (F : P ⥤ E) [F.Monoidal] (A : Mon P)
    (h : IsSpecialFrobenius A.X) : IsSpecialFrobenius (F.mapMon.obj A).X := by
  obtain ⟨e, b, h1, h2, h3, h4⟩ := h
  have hone : η[(F.mapMon.obj A).X] = ε F ≫ F.map η[A.X] := rfl
  have hmul : μ[(F.mapMon.obj A).X] = Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X] := rfl
  refine ⟨F.map e ≫ Functor.OplaxMonoidal.η F, ε F ≫ F.map b ≫ δ F A.X A.X, ?_, ?_, ?_, ?_⟩
  · -- the form kills the right factor of the copairing
    rw [hone]
    change (ε F ≫ F.map b ≫ δ F A.X A.X) ≫ F.obj A.X ◁ (F.map e ≫ Functor.OplaxMonoidal.η F) =
      (ε F ≫ F.map η[A.X]) ≫ (ρ_ (F.obj A.X)).inv
    rw [Functor.OplaxMonoidal.right_unitality, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [δ_natural_right_assoc, ← F.map_comp_assoc, h1, F.map_comp_assoc]
  · -- the form kills the left factor of the copairing
    rw [hone]
    change (ε F ≫ F.map b ≫ δ F A.X A.X) ≫ (F.map e ≫ Functor.OplaxMonoidal.η F) ▷ F.obj A.X =
      (ε F ≫ F.map η[A.X]) ≫ (λ_ (F.obj A.X)).inv
    rw [Functor.OplaxMonoidal.left_unitality, MonoidalCategory.comp_whiskerRight]
    simp only [Category.assoc]
    rw [δ_natural_left_assoc, ← F.map_comp_assoc, h2, F.map_comp_assoc]
  · -- centrality: both sides are the image of the two sides for `A`, followed by `δ`
    rw [hmul]
    change (λ_ (F.obj A.X)).inv ≫ (ε F ≫ F.map b ≫ δ F A.X A.X) ▷ F.obj A.X ≫
        (α_ (F.obj A.X) (F.obj A.X) (F.obj A.X)).hom ≫
        F.obj A.X ◁ (Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X]) =
      (ρ_ (F.obj A.X)).inv ≫ F.obj A.X ◁ (ε F ≫ F.map b ≫ δ F A.X A.X) ≫
        (α_ (F.obj A.X) (F.obj A.X) (F.obj A.X)).inv ≫
        (Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X]) ▷ F.obj A.X
    have hl : (λ_ (F.obj A.X)).inv ≫ (ε F ≫ F.map b ≫ δ F A.X A.X) ▷ F.obj A.X ≫
        (α_ (F.obj A.X) (F.obj A.X) (F.obj A.X)).hom ≫
        F.obj A.X ◁ (Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X]) =
        F.map ((λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫
          δ F A.X A.X := by
      rw [Functor.OplaxMonoidal.left_unitality]
      simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, Functor.map_comp]
      rw [whiskerRight_η_ε_assoc, δ_natural_left_assoc, Functor.OplaxMonoidal.associativity_assoc,
        whiskerLeft_δ_μ_assoc, δ_natural_right]
    have hr : (ρ_ (F.obj A.X)).inv ≫ F.obj A.X ◁ (ε F ≫ F.map b ≫ δ F A.X A.X) ≫
        (α_ (F.obj A.X) (F.obj A.X) (F.obj A.X)).inv ≫
        (Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X]) ▷ F.obj A.X =
        F.map ((ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ≫
          δ F A.X A.X := by
      rw [Functor.OplaxMonoidal.right_unitality]
      simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, Functor.map_comp]
      rw [whiskerLeft_η_ε_assoc, δ_natural_right_assoc,
        Functor.OplaxMonoidal.associativity_inv_assoc, whiskerRight_δ_μ_assoc, δ_natural_left]
    rw [hl, hr, h3]
  · -- the copairing splits the multiplication
    rw [hone, hmul]
    change (ε F ≫ F.map b ≫ δ F A.X A.X) ≫ Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X] =
      ε F ≫ F.map η[A.X]
    simp only [Category.assoc]
    rw [δ_μ_assoc, ← F.map_comp, h4]

/-- The external product of two special Frobenius algebras is a special Frobenius
algebra of the product category. -/
theorem IsSpecialFrobenius.prod {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (B : Mon C) (B' : Mon D)
    (hB : IsSpecialFrobenius B.X) (hB' : IsSpecialFrobenius B'.X) :
    IsSpecialFrobenius (Mon.prod B B').X := by
  obtain ⟨e, b, h1, h2, h3, h4⟩ := hB
  obtain ⟨e', b', h1', h2', h3', h4'⟩ := hB'
  exact ⟨Prod.mkHom e e', Prod.mkHom b b', Prod.ext h1 h1', Prod.ext h2 h2', Prod.ext h3 h3',
    Prod.ext h4 h4'⟩

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E]
  (T : C × D ⥤ E) [T.Monoidal] (B : Mon C) (B' : Mon D)

/-- The algebra `T (B, B')` is special Frobenius when `B` and `B'` are. -/
theorem isSpecialFrobenius_deligneMon (hB : IsSpecialFrobenius B.X)
    (hB' : IsSpecialFrobenius B'.X) : IsSpecialFrobenius (deligneMon T B B').X :=
  (IsSpecialFrobenius.prod B B' hB hB').mapMon T (Mon.prod B B')

end TensorCat
