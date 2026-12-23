/-
Braided functors out of a Deligne product of ribbon categories.
-/
import Canon.Lemmas.DeligneProduct.ExtensionIso
import Canon.Lemmas.TensorCat.TwistCentralize
import Canon.Lemmas.TensorCat.WittRelation.ProductExtension
import Canon.TensorCat.ProdTwist

/-!
# Ribbon functors out of a Deligne product

`TensorCat.IsDeligneProduct.exists_ribbon_extension`: linear braided functors on two categories with
twists that respect the twists, and whose images centralise each other, extend to a braided functor
on the Deligne product that respects the twists.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u₁ u₂ u₃ u₄

namespace TensorCat

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {θC : 𝟭 C ≅ 𝟭 C}
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] {θD : 𝟭 D ≅ 𝟭 D}
  {R : Type u₃} [Category.{v} R] [Preadditive R] [Linear k R] [MonoidalCategory R]
  [MonoidalPreadditive R] [MonoidalLinear k R] [BraidedCategory R] {θR : 𝟭 R ≅ 𝟭 R}
  {M : Type u₄} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [MonoidalPreadditive M] [MonoidalLinear k M] [BraidedCategory M] [HasFiniteBiproducts M]
  {θM : 𝟭 M ≅ 𝟭 M}

/-- **The universal property of a Deligne product of ribbon categories**: linear braided functors on
the factors that respect the twists and whose images centralise each other extend to the product. -/
theorem IsDeligneProduct.exists_ribbon_extension {T : C × D ⥤ R} [T.Monoidal]
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T) (hθ : IsProdTwist T θC θD θR)
    (hM : IsTwist θM) (F : C ⥤ M) [F.Braided] [F.Additive] [F.Linear k]
    (hF : ∀ x, F.map (θC.hom.app x) = θM.hom.app (F.obj x)) (G : D ⥤ M) [G.Braided] [G.Additive]
    [G.Linear k] (hG : ∀ x, G.map (θD.hom.app x) = θM.hom.app (G.obj x))
    (h : ∀ X Y, Centralize (F.obj X) (G.obj Y)) :
    ∃ (Φ : R ⥤ M) (_ : Φ.Braided) (_ : Φ.Additive) (_ : Φ.Linear k),
      (∀ z, Φ.map (θR.hom.app z) = θM.hom.app (Φ.obj z)) ∧
      ∀ X Y, Nonempty (Φ.obj (T.obj (X, Y)) ≅ F.obj X ⊗ G.obj Y) := by
  obtain ⟨Φ, _, _, _, e, -⟩ := hT.exists_braided_extension_iso hb F G h
  refine ⟨Φ, inferInstance, inferInstance, inferInstance, fun z => ?_, fun X Y => ⟨e.app (X, Y)⟩⟩
  have key : Functor.whiskerRight θR.hom Φ = Functor.whiskerLeft Φ θM.hom := by
    refine hT.app_ext (𝟭 R ⋙ Φ) (Φ ⋙ 𝟭 M) fun p => ?_
    change Φ.map (θR.hom.app (T.obj p)) = θM.hom.app (Φ.obj (T.obj p))
    rw [hθ p.1 p.2]
    have h1 := e.hom.naturality (Prod.mkHom (θC.hom.app p.1) (θD.hom.app p.2))
    have h2 : (F.prod G ⋙ tensor M).map (Prod.mkHom (θC.hom.app p.1) (θD.hom.app p.2)) =
        θM.hom.app (F.obj p.1 ⊗ G.obj p.2) := by
      rw [(hM.app_tensor_eq_iff_centralize _ _).2 (h _ _), ← hF, ← hG]
      rfl
    have h3 := θM.hom.naturality (e.hom.app p)
    rw [← cancel_mono (e.hom.app p)]
    exact (h1.trans (congrArg _ h2)).trans h3
  exact congrArg (fun t => t.app z) key

end TensorCat
