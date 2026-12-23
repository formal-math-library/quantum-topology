/-
Surface defects are fusion categories with a braided equivalence from the Deligne product.
-/
import Canon.Lemmas.BraidedDualizability.ProductExtension.Glue
import Canon.Lemmas.FurtherTheory.RTDefect.MonoidalExtension
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.TensorCat.SurfaceDefects.Defect

/-!
# Surface defects as braided equivalences from the Deligne product

A surface defect is given by a monoidal functor of pairs to the centre of a fusion category.  With
a category `P` that represents the Deligne product `C ⊠ D^rev` this is the same as a braided
equivalence from `P` to the centre.

## Main results

* `TensorCat.exists_braidedEquivalence_iso`: two braided Deligne products are braided equivalent,
  with a monoidal isomorphism of the functors of pairs.
* `TensorCat.SurfaceDefect.forall_exists_braidedEquivalence_and`
-/

open CategoryTheory MonoidalCategory FurtherTheory.RTDefect

universe w v u u₁ u₂ u₃ u₄

namespace TensorCat

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] [BraidedCategory P]
  {Q : Type u₄} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear k Q] [BraidedCategory Q]
  {T : C × D ⥤ P} [T.Monoidal] {G : C × D ⥤ Q} [G.Monoidal]

attribute [local instance] BraidedDualizability.ProductExtension.pairBraiding in
/-- Two braided Deligne products are related by a linear braided equivalence and a monoidal
isomorphism of the functors of pairs. -/
theorem exists_braidedEquivalence_iso (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hG : IsDeligneProduct k G) (hGb : IsProdBraided G) :
    ∃ (F : P ⥤ Q) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k) (e : T ⋙ F ≅ G),
      F.IsEquivalence ∧ NatTrans.IsMonoidal e.hom := by
  have := hT.hasFiniteBiproducts
  have := hG.hasFiniteBiproducts
  let _ : T.Braided := { braided := fun p q => hb p.1 q.1 p.2 q.2 }
  let _ : G.Braided := { braided := fun p q => hGb p.1 q.1 p.2 q.2 }
  have bT : IsBilinear k T := fun X X' Y Y' =>
    (hT.exists_homEquiv X X' Y Y').imp' LinearEquiv.toLinearMap fun _ h => h
  have bG : IsBilinear k G := fun X X' Y Y' =>
    (hG.exists_homEquiv X X' Y Y').imp' LinearEquiv.toLinearMap fun _ h => h
  obtain ⟨F, _, _, _, e, he⟩ := hT.generates.exists_braided_extension (bG.isLinearOver hT)
  obtain ⟨F', _, _, ⟨e'⟩⟩ := hG.generates.exists_linear_extension (bT.isLinearOver hG)
  obtain ⟨η, -⟩ := hT.generates.exists_iso (𝟭 P) (F ⋙ F')
    (e'.symm ≪≫ Functor.isoWhiskerRight e.symm F')
  obtain ⟨ε, -⟩ := hG.generates.exists_iso (F' ⋙ F) (𝟭 Q) (Functor.isoWhiskerRight e' F ≪≫ e)
  exact ⟨F, inferInstance, inferInstance, inferInstance, e,
    (CategoryTheory.Equivalence.mk F F' η ε).isEquivalence_functor, he⟩

/-- **Surface defects are braided equivalences from the Deligne product.** Let the category `P`,
with the functor of pairs `T`, be the Deligne product of `C` and the reverse of `D`. The
trivialisation of every surface defect is, up to a monoidal isomorphism, the restriction to pairs
of a linear braided equivalence from `P` to the Drinfeld centre of its fusion category; and every
linear braided equivalence from `P` to the centre of a fusion category restricts to the
trivialisation of a surface defect. -/
theorem SurfaceDefect.forall_exists_braidedEquivalence_and (hT : IsDeligneProduct k T)
    (hb : @IsProdBraided C _ _ _ D _ _ (reverseBraiding D) P _ _ _ T _) :
    (∀ S : SurfaceDefect.{w, v, u} k C D,
      ∃ (F : P ⥤ DrinfeldCenter S.wall.carrier) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k)
        (e : T ⋙ F ≅ S.functor), F.IsEquivalence ∧ NatTrans.IsMonoidal e.hom) ∧
    ∀ W : FinTensorCat.{w, v, u} k, IsFusion k W.carrier →
      ∀ (F : P ⥤ DrinfeldCenter W.carrier) [F.Braided] [F.Additive] [F.Linear k],
        F.IsEquivalence → ∃ S : SurfaceDefect.{w, v, u} k C D,
          (⟨S.wall, S.functor⟩ :
            (W : FinTensorCat.{w, v, u} k) × (C × D ⥤ DrinfeldCenter W.carrier)) =
              ⟨W, T ⋙ F⟩ := by
  refine ⟨fun S => ?_, fun W hW F _ _ _ _ => ⟨{
    wall := W
    isFusion := hW
    functor := T ⋙ F
    isDeligneProduct := ⟨inferInstance, inferInstance, DrinfeldCenter.isInherited k W.carrier,
      hT.comp_isEquivalence F⟩
    isProdBraided := fun X X' Y Y' => ?_ }, rfl⟩⟩
  · have hS := S.isProdBraided
    obtain ⟨i₁, i₂, hi, hG⟩ := S.isDeligneProduct
    obtain rfl := hi.preadditive_eq
    obtain rfl := hi.linear_eq
    let _ := reverseBraiding D
    exact exists_braidedEquivalence_iso hT hb hG hS
  · simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc, ← F.map_comp,
      hb X X' Y Y']
    rw [F.map_comp, Functor.LaxBraided.braided_assoc]
    rfl

end TensorCat
