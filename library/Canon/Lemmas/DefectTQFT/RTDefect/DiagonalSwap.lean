import Canon.Lemmas.DefectTQFT.RTDefect.AlgebraRecovery
import Canon.Lemmas.DefectTQFT.RTDefect.DiagonalAlgebra
import Canon.Lemmas.TensorCat.Dual.ProductSwap

/-!
# The invisible algebra in `C ⊠ C^rev`

The diagonal algebra for a product presented with `C` first, as in the labels `C ⊠ D^rev` of
surface defects, and the recovery of an algebra `a` of `C` from `(a ⊠ 1) ⊗ T_C`.

* `DefectTQFT.exists_invisibleAlgebra`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
open scoped TensorProduct CategoryTheory.Obj

universe w v u u'

namespace DefectTQFT

open TensorCat

attribute [local instance] monoidalProdSwap

section Swap

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  {P : Type u'} [Category.{v} P] {T : C × D ⥤ P}

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D] in
/-- A Deligne product with exchanged factors is a Deligne product. -/
theorem isDeligneProduct_swap [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
    [Preadditive P] [Linear k P] (hT : IsDeligneProduct k T) :
    IsDeligneProduct k (CategoryTheory.Prod.swap D C ⋙ T) where
  hasFiniteBiproducts := hT.hasFiniteBiproducts
  exists_homEquiv X X' Y Y' := by
    obtain ⟨e, he⟩ := hT.exists_homEquiv Y Y' X X'
    refine ⟨TensorProduct.comm k _ _ ≪≫ₗ e, fun f g => ?_⟩
    simp [he]
  exists_biproduct Z := by
    obtain ⟨n, X, Y, b, hb, hi⟩ := hT.exists_biproduct Z
    exact ⟨n, Y, X, b, hb, hi⟩

variable [MonoidalCategory P] [BraidedCategory P] [T.Monoidal]

/-- A product braided for the pair of braidings stays so with exchanged factors. -/
theorem isProdBraided_swap (hb : IsProdBraided T) :
    IsProdBraided (CategoryTheory.Prod.swap D C ⋙ T) := by
  intro X X' Y Y'
  have h := hb Y Y' X X'
  change (Functor.LaxMonoidal.μ T _ _ ≫ T.map (𝟙 (Y ⊗ Y', X ⊗ X'))) ≫
      T.map (Prod.mkHom (β_ Y Y').hom (β_ X X').hom) =
    (β_ (T.obj (Y, X)) (T.obj (Y', X'))).hom ≫
      Functor.LaxMonoidal.μ T _ _ ≫ T.map (𝟙 (Y' ⊗ Y, X' ⊗ X))
  exact (congrArg (fun t => (_ ≫ t) ≫ _) (T.map_id _)).trans (by
    rw [Category.comp_id, h]
    exact congrArg (fun t => _ ≫ t) ((congrArg (fun t => _ ≫ t) (T.map_id _)).trans
      (Category.comp_id _)).symm)

end Swap

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]
  {P : Type u'} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [RightRigidCategory P] [IsFusion k P] [MonoidalPreadditive P]
  [MonoidalLinear k P]

/-- **The invisible algebra.** In `C ⊠ C^rev` there is a Δ-separable symmetric, connected étale
Frobenius algebra `T_C` such that `a ⊠ 1 ↦ (a ⊠ 1) ⊗ T_C` reflects isomorphisms of algebras. -/
theorem exists_invisibleAlgebra {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {θP : 𝟭 P ≅ 𝟭 P}
    (hθP : IsRibbon θP) (T : C × RevBraided C ⥤ P) [T.Monoidal] (hT : IsDeligneProduct k T)
    (hb : IsProdBraided T) (ht : IsProdTwist T θ (RevBraided.twist θ) θP) :
    ∃ (A : P) (_ : FrobeniusObj A),
      (letI := twistPivotal θP hθP.1; IsDeltaSeparableSymmetric A) ∧ IsCondensable k A ∧
        ∀ (G : C ⥤ P) [G.Monoidal]
          (_ : G ≅ CategoryTheory.Prod.sectL C (𝟙_ (RevBraided C)) ⋙ T)
          (a a' : C) [MonObj a] [MonObj a'] (φ : G.obj a ⊗ A ≅ G.obj a' ⊗ A)
          [IsMonHom φ.hom], ∃ e : a ≅ a', IsMonHom e.hom := by
  obtain ⟨A, F, hd, hc, -, hbij⟩ := exists_diagonalFrobenius k hθ hθP
    (T := CategoryTheory.Prod.swap _ _ ⋙ T)
    (isDeligneProduct_swap hT) (isProdBraided_swap hb) fun X Y => ht Y X
  refine ⟨A, F, hd, hc, fun G _ ι a a' _ _ φ _ => exists_iso_of_iso (fun X b => ?_) φ⟩
  let p : ∀ Z : C, G.obj Z ≅ T.obj (Z, 𝟙_ (RevBraided C)) := fun Z => ι.app Z
  let e := Iso.homCongr (p X).symm (whiskerRightIso (p b).symm A)
  have h : (fun f : X ⟶ b => G.map f ≫ unitInclusion G A b) = fun f =>
      e (T.map (Prod.mkHom f (𝟙 (𝟙_ (RevBraided C)))) ≫
        (ρ_ (T.obj (b, 𝟙_ (RevBraided C)))).inv ≫ T.obj (b, 𝟙_ (RevBraided C)) ◁ η[A]) := by
    funext f
    have hn : G.map f ≫ (p b).hom =
        (p X).hom ≫ T.map (Prod.mkHom f (𝟙 (𝟙_ (RevBraided C)))) := ι.hom.naturality f
    simp only [e, Iso.homCongr_apply, Iso.symm_inv, Iso.symm_hom, whiskerRightIso_hom,
      Category.assoc, unitInclusion]
    rw [← reassoc_of% hn]
    congr 1
    rw [whisker_exchange, rightUnitor_inv_naturality_assoc, ← comp_whiskerRight_assoc,
      Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  rw [h]
  exact e.bijective.comp (hbij X b)

end DefectTQFT
