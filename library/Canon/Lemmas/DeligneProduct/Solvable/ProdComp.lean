import Canon.Lemmas.DeligneProduct.Solvable.Defs
import Canon.Lemmas.DeligneProduct.ProductFunctor

/-!
# A multiplicative Deligne product along tensor equivalences of the factors

The Deligne product part is `TensorCat.IsDeligneProduct.prod_comp`.
-/

universe w v u₁ u₂ u₃ u₄ u₅ x

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

/-- A multiplicative Deligne product along tensor
functors of the factors that are fully faithful and essentially surjective. -/
theorem IsMultiplicativeDeligneProduct.prod_comp
    {C' : Type u₄} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
    {D' : Type u₅} [Category.{v} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
    {T : C × D ⥤ E} (hT : IsMultiplicativeDeligneProduct k T)
    (F : C' ⥤ C) (G : D' ⥤ D) [F.Monoidal] [G.Monoidal] [F.Additive] [G.Additive]
    [F.Linear k] [G.Linear k] [F.Full] [F.Faithful] [F.EssSurj] [G.Full] [G.Faithful]
    [G.EssSurj] : IsMultiplicativeDeligneProduct k (F.prod G ⋙ T) := by
  refine { toIsDeligneProduct := hT.toIsDeligneProduct.prod_comp k F G, unit := ?_, tensor := ?_ }
  · obtain ⟨e⟩ := hT.unit
    exact ⟨T.mapIso (Iso.prod (Functor.Monoidal.εIso F).symm (Functor.Monoidal.εIso G).symm) ≪≫ e⟩
  · intro X X' Y Y'
    obtain ⟨e⟩ := hT.tensor (F.obj X) (F.obj X') (G.obj Y) (G.obj Y')
    exact ⟨e ≪≫ T.mapIso (Iso.prod (Functor.Monoidal.μIso F X X') (Functor.Monoidal.μIso G Y Y'))⟩

end TensorCat
