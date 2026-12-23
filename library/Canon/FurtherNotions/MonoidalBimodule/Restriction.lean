/-
The restriction of monoidal bimodule structures, functors on a Deligne product, to the two factors.
-/
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.FurtherNotions.MonoidalBimodule
import Canon.PrTensor.Central

/-!
# Restriction of monoidal bimodule structures to the two factors

Let `C` and `D` be finite braided monoidal categories over a field `k`, and write `C^flp` for `C`
with the reversed braiding. The monoidal `C`–`D`-bimodule structures on a finite monoidal category
`M` form a groupoid, and so do the pairs `(T, S)` of braided functors on `C^flp` and on `D` whose
values centralise each other. The arrows are the monoidal natural isomorphisms.

* `restriction hK bK hE M`: the functor between the two groupoids that sends `φ`, a functor on
  `C^flp ⊠ D`, to the pair of the functors `a ↦ φ (a ⊠ 𝟙)` and `b ↦ φ (𝟙 ⊠ b)`.
-/

noncomputable section

namespace ComparisonTheorems.MonoidalBimodule

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat FurtherTheory

universe w v u

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

namespace BimodulePair

variable {M : LinearMonoidalCat.{w, v, u} k}

/-- The functor `T` of a pair `(T, S)`. -/
abbrev leftFunctor (p : BimodulePair k C D M) : C ⥤ DrinfeldCenter M :=
  @MonoidalRightModule.functor k _ C _ _ _ _ (reverseBraiding C) M p.left.toMonoidalRightModule

/-- Pairs form a groupoid. Its arrows are the pairs of monoidal natural isomorphisms. -/
instance instGroupoid : Groupoid (BimodulePair k C D M) where
  Hom p q := { α : p.leftFunctor ≅ q.leftFunctor // NatTrans.IsMonoidal α.hom } ×
    { β : p.right.functor ≅ q.right.functor // NatTrans.IsMonoidal β.hom }
  id p := (⟨Iso.refl _, by dsimp; infer_instance⟩, ⟨Iso.refl _, by dsimp; infer_instance⟩)
  comp := fun (⟨α, _⟩, ⟨β, _⟩) (⟨α', _⟩, ⟨β', _⟩) =>
    (⟨α ≪≫ α', by dsimp; infer_instance⟩, ⟨β ≪≫ β', by dsimp; infer_instance⟩)
  inv := fun (⟨α, _⟩, ⟨β, _⟩) =>
    (⟨α.symm, by dsimp; infer_instance⟩, ⟨β.symm, by dsimp; infer_instance⟩)
  id_comp _ := Prod.ext (Subtype.ext (Iso.refl_trans _)) (Subtype.ext (Iso.refl_trans _))
  comp_id _ := Prod.ext (Subtype.ext (Iso.trans_refl _)) (Subtype.ext (Iso.trans_refl _))
  assoc _ _ _ :=
    Prod.ext (Subtype.ext (Iso.trans_assoc _ _ _)) (Subtype.ext (Iso.trans_assoc _ _ _))
  inv_comp _ := Prod.ext (Subtype.ext (Iso.symm_self_id _)) (Subtype.ext (Iso.symm_self_id _))
  comp_inv _ := Prod.ext (Subtype.ext (Iso.self_symm_id _)) (Subtype.ext (Iso.self_symm_id _))

end BimodulePair

variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

omit [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] [Preadditive E] [Linear k E] in
/-- After a functor of two variables that is braided for the reversed braiding of the first factor,
a braided functor gives another one. -/
theorem isProdBraided_comp {K : C × D ⥤ E} [K.Monoidal]
    (bK : letI := reverseBraiding C; IsProdBraided K) {M : LinearMonoidalCat.{w, v, u} k}
    (φ : E ⥤ DrinfeldCenter M) [φ.Braided] :
    letI := reverseBraiding C
    IsProdBraided (K ⋙ φ) :=
  letI := reverseBraiding C
  comp_braided_braiding K φ bK

variable [IsFiniteMonoidal k C] [IsFiniteMonoidal k D] {K : C × D ⥤ E} [K.Monoidal]
  {hK : IsDeligneTensorProduct k (Functor.curry.obj K)}
  {bK : letI := reverseBraiding C; IsProdBraided K} {hE : IsRightExactBilinear k (curriedTensor E)}
  {M : LinearMonoidalCat.{w, v, u} k} [IsFiniteMonoidal k M]

namespace BimoduleStructure

instance instBraided (φ : BimoduleStructure hK bK hE M) : φ.functor.Braided :=
  φ.braided

/-- Bimodule structures form a groupoid. Its arrows are the monoidal natural isomorphisms. -/
instance instGroupoid : Groupoid (BimoduleStructure hK bK hE M) where
  Hom φ ψ := { α : φ.functor ≅ ψ.functor // NatTrans.IsMonoidal α.hom }
  id φ := ⟨Iso.refl _, by dsimp; infer_instance⟩
  comp := fun ⟨α, _⟩ ⟨β, _⟩ => ⟨α ≪≫ β, by dsimp; infer_instance⟩
  inv := fun ⟨α, _⟩ => ⟨α.symm, by dsimp; infer_instance⟩
  id_comp _ := Subtype.ext (Iso.refl_trans _)
  comp_id _ := Subtype.ext (Iso.trans_refl _)
  assoc _ _ _ := Subtype.ext (Iso.trans_assoc _ _ _)
  inv_comp _ := Subtype.ext (Iso.symm_self_id _)
  comp_inv _ := Subtype.ext (Iso.self_symm_id _)

/-- The restriction `b ↦ φ (𝟙 ⊠ b)` of a bimodule structure `φ`, with the monoidal structure induced
by the unit isomorphism `𝟙 ⊗ 𝟙 ≅ 𝟙` of `C`: a monoidal right module over `D`. -/
def right (φ : BimoduleStructure hK bK hE M) : MonoidalRightModule k D M where
  functor := Prod.sectR (𝟙_ C) D ⋙ K ⋙ φ.functor
  additive := by
    have := (hK.isRightExactBilinear.1 (𝟙_ C)).1
    have := φ.additive
    exact inferInstanceAs (((Functor.curry.obj K).obj (𝟙_ C)) ⋙ φ.functor).Additive
  linear := by
    obtain ⟨_, _, -⟩ := hK.isRightExactBilinear.1 (𝟙_ C)
    have := φ.additive
    have := φ.linear
    exact inferInstanceAs ((((Functor.curry.obj K).obj (𝟙_ C)) ⋙ φ.functor).Linear k)
  preservesFiniteColimits := by
    have := (hK.isRightExactBilinear.1 (𝟙_ C)).2.2
    have := φ.preservesFiniteColimits
    exact comp_preservesFiniteColimits ((Functor.curry.obj K).obj (𝟙_ C)) φ.functor
  braided := @PrTensorLemmas.braided_sectR C _ _ (reverseBraiding C) D _ _ _ _ _ _ _ _ _
    (isProdBraided_comp bK φ.functor)

/-- The restriction `a ↦ φ (a ⊠ 𝟙)` of a bimodule structure `φ`, with the monoidal structure induced
by the unit isomorphism `𝟙 ⊗ 𝟙 ≅ 𝟙` of `D`: a monoidal `C`–`D`-bimodule whose right module is the
restriction of `φ` to `D`. -/
def left (φ : BimoduleStructure hK bK hE M) :
    FurtherTheory.MonoidalBimodule C (braiding := ‹BraidedCategory C›) φ.right where
  functor := Prod.sectL C (𝟙_ D) ⋙ K ⋙ φ.functor
  monoidal := inferInstance
  additive := by
    have := (hK.isRightExactBilinear.2 (𝟙_ D)).1
    have := φ.additive
    exact inferInstanceAs (((Functor.curry.obj K).flip.obj (𝟙_ D)) ⋙ φ.functor).Additive
  linear := by
    obtain ⟨_, _, -⟩ := hK.isRightExactBilinear.2 (𝟙_ D)
    have := φ.additive
    have := φ.linear
    exact inferInstanceAs ((((Functor.curry.obj K).flip.obj (𝟙_ D)) ⋙ φ.functor).Linear k)
  preservesFiniteColimits := by
    have := (hK.isRightExactBilinear.2 (𝟙_ D)).2.2
    have := φ.preservesFiniteColimits
    exact comp_preservesFiniteColimits ((Functor.curry.obj K).flip.obj (𝟙_ D)) φ.functor
  braided := @PrTensorLemmas.braided_sectL C _ _ (reverseBraiding C) D _ _ _ _ _ _ _ _ _
    (isProdBraided_comp bK φ.functor)
  centralize a b := (@PrTensorLemmas.centralize_sectL_sectR C _ _ (reverseBraiding C) D _ _ _ _ _ _
    _ _ _ (isProdBraided_comp bK φ.functor) a b).symm

end BimoduleStructure

variable (hK bK hE M) in
/-- Restriction of the monoidal `C`–`D`-bimodule structures on `M`, functors on `C^flp ⊠ D`, to the
two factors. It sends `φ` to the pair of the functors `a ↦ φ (a ⊠ 𝟙)` and `b ↦ φ (𝟙 ⊠ b)`, with the
monoidal structures induced by the unit isomorphisms, and a monoidal isomorphism to the pair of its
components at the objects `a ⊠ 𝟙` and `𝟙 ⊠ b`.

See more: dgno-braided-fusion-i p.51 -/
def restriction : BimoduleStructure hK bK hE M ⥤ BimodulePair k C D M where
  obj φ := ⟨φ.right, φ.left⟩
  map := fun ⟨α, _⟩ =>
    (⟨Functor.isoWhiskerLeft (Prod.sectL C (𝟙_ D)) (Functor.isoWhiskerLeft K α),
      inferInstanceAs (NatTrans.IsMonoidal
        (Functor.whiskerLeft (Prod.sectL C (𝟙_ D)) (Functor.whiskerLeft K α.hom)))⟩,
    ⟨Functor.isoWhiskerLeft (Prod.sectR (𝟙_ C) D) (Functor.isoWhiskerLeft K α),
      inferInstanceAs (NatTrans.IsMonoidal
        (Functor.whiskerLeft (Prod.sectR (𝟙_ C) D) (Functor.whiskerLeft K α.hom)))⟩)

end ComparisonTheorems.MonoidalBimodule
