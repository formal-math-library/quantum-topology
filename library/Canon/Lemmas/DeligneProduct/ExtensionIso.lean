import Canon.Lemmas.BraidedDualizability.ProductExtension.Glue
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.FurtherTheory.RTDefect.MonoidalExtension
import Canon.TensorCat.DeligneProduct

/-!
# Braided functors out of a braided Deligne product, with their isomorphism

`TensorCat.IsDeligneProduct.exists_braided_extension_iso`: let `T : C × D ⥤ R` exhibit a braided
Deligne product, and let `F : C ⥤ M` and `G : D ⥤ M` be linear braided functors with centralizing
images to a braided linear category with finite direct sums.  Then there are a linear braided
functor `Φ : R ⥤ M` and a monoidal isomorphism `Φ (T (X, Y)) ≅ F X ⊗ G Y`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct FurtherTheory.RTDefect

universe w v u₁ u₂ u₃ u₄

namespace TensorCat

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  {R : Type u₃} [Category.{v} R] [Preadditive R] [Linear k R] [MonoidalCategory R]
  [MonoidalPreadditive R] [MonoidalLinear k R] [BraidedCategory R]
  {M : Type u₄} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [MonoidalPreadditive M] [MonoidalLinear k M] [BraidedCategory M] [HasFiniteBiproducts M]

attribute [local instance] BraidedDualizability.ProductExtension.pairBraiding in
/-- **The universal property of a braided Deligne product.**  Linear braided functors `F` and `G`
on the factors with centralizing images extend to a linear braided functor `Φ` on the product, with
a monoidal isomorphism `Φ (T (X, Y)) ≅ F X ⊗ G Y`. -/
theorem IsDeligneProduct.exists_braided_extension_iso {T : C × D ⥤ R} [T.Monoidal]
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T) (F : C ⥤ M) [F.Braided] [F.Additive]
    [F.Linear k] (G : D ⥤ M) [G.Braided] [G.Additive] [G.Linear k]
    (h : ∀ X Y, Centralize (F.obj X) (G.obj Y)) :
    ∃ (Φ : R ⥤ M) (_ : Φ.Braided) (_ : Φ.Additive) (_ : Φ.Linear k)
      (e : T ⋙ Φ ≅ F.prod G ⋙ tensor M), NatTrans.IsMonoidal e.hom := by
  have := hT.hasFiniteBiproducts
  have hS : IsBilinear k (F.prod G ⋙ tensor M) := fun X X' Y Y' =>
    ⟨TensorProduct.lift ((tensorHomₗ k (F.obj X) (F.obj X') (G.obj Y) (G.obj Y')).compl₁₂
      (F.mapLinearMap k) (G.mapLinearMap k)), fun f g => TensorProduct.lift.tmul f g⟩
  let _ : T.Braided := { braided := fun p q => hb p.1 q.1 p.2 q.2 }
  let _ : (F.prod G ⋙ tensor M).Braided :=
    { braided := fun p q => isProdBraided_prod_comp_tensor F G h p.1 q.1 p.2 q.2 }
  exact hT.generates.exists_braided_extension (hS.isLinearOver hT)

end TensorCat
