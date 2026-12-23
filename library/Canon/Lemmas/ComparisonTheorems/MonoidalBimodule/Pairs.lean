/-
Monoidal bimodules, as functors on a Deligne product, and pairs of functors on the two factors.
-/
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.CentreExact
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.Restriction
import Canon.FurtherNotions.MonoidalBimodule.Restriction

/-!
# Monoidal bimodules are braided functors on the Deligne product

Let the functor `K`, `(a, b) ↦ a ⊠ b`, exhibit the braided category `E` as the Deligne product of
the finite braided monoidal categories `C`, with the reversed braiding, and `D`, and let `M` be a
finite monoidal category.

The restriction functor from the monoidal bimodules, as braided functors on `E`, to the pairs of
functors on the two factors is fully faithful (`existsUnique_restriction_map_eq`) and essentially
surjective (`exists_restriction_iso`). A functor that restricts to `(T, S)` is `a ⊠ b ↦ T a ⊗ S b`
(`exists_iso_prod_tensor_of_hom`).

## Main results

* `FurtherTheory.MonoidalBimodule.exists_of_deligneFunctor`: every right exact linear braided
  functor from `E` to the Drinfeld centre of `M` comes from a monoidal bimodule, its restrictions to
  the two factors, which is unique up to isomorphism.
* `FurtherTheory.MonoidalBimodule.exists_deligneFunctor`: every monoidal bimodule gives such a
  functor, which is unique up to isomorphism.
-/

noncomputable section

namespace ComparisonTheorems.MonoidalBimodule

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat FurtherTheory

universe w v u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {k : Type w} [Field k] {M : LinearMonoidalCat.{w, v, u} k} [IsFiniteMonoidal k M]

/-- A functor to the centre is right exact and linear exactly when the underlying functor is. -/
theorem isRightExactLinear_forget_iff {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
    (F : A ⥤ DrinfeldCenter M) : IsRightExactLinear k (F ⋙ DrinfeldCenter.forget M) ↔
      F.Additive ∧ F.Linear k ∧ PreservesFiniteColimits F :=
  isRightExactLinear_comp_forget_iff (IsLocallyFinite.abelian k) IsFiniteMonoidal.tensor_bilinear F

section RightModule

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  {_ : BraidedCategory A} (S : MonoidalRightModule k A M)

omit [IsFiniteMonoidal k M] in
/-- The functor of a monoidal right module is braided. -/
@[instance_reducible]
def braidedFunctor : S.functor.Braided :=
  { S.monoidal with braided := S.braided }

/-- The functor of a monoidal right module is right exact and linear as a functor to `M`. -/
theorem isRightExactLinear_functor_forget :
    IsRightExactLinear k (S.functor ⋙ DrinfeldCenter.forget M) :=
  (isRightExactLinear_forget_iff S.functor).2 ⟨S.additive, S.linear, S.preservesFiniteColimits⟩

end RightModule

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

variable [IsFiniteMonoidal k C] [IsFiniteMonoidal k D]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {K : C × D ⥤ E} [K.Monoidal]
  {hK : IsDeligneTensorProduct k (Functor.curry.obj K)}
  {bK : letI := reverseBraiding C; IsProdBraided K} {hE : IsRightExactBilinear k (curriedTensor E)}

/-- The functor of a monoidal bimodule is right exact and linear as a functor to `M`. -/
theorem BimoduleStructure.isRightExactLinear_forget (φ : BimoduleStructure hK bK hE M) :
    IsRightExactLinear k (φ.functor ⋙ DrinfeldCenter.forget M) :=
  (isRightExactLinear_forget_iff φ.functor).2 ⟨φ.additive, φ.linear, φ.preservesFiniteColimits⟩

/-- A monoidal bimodule whose restrictions to the two factors are `T` and `S` has the value
`T a ⊗ S b` at `a ⊠ b`. -/
theorem exists_iso_prod_tensor_of_hom {p : BimodulePair k C D M}
    {φ : BimoduleStructure hK bK hE M} (f : (restriction hK bK hE M).obj φ ⟶ p) :
    ∃ i : K ⋙ φ.functor ≅ p.leftFunctor.prod p.right.functor ⋙ tensor (DrinfeldCenter M),
      NatTrans.IsMonoidal i.hom :=
  @exists_iso_prod_tensor C _ _ D _ _ (DrinfeldCenter M) _ _ (K ⋙ φ.functor) _ _
    (reverseBraiding C) _ (isProdBraided_comp bK φ.functor) p.leftFunctor p.right.functor _ _
    f.1.1 f.1.2 f.2.1 f.2.2

/-- An arrow between the restrictions of two monoidal bimodules to the two factors comes from a
unique arrow. -/
theorem existsUnique_restriction_map_eq {φ ψ : BimoduleStructure hK bK hE M}
    (f : (restriction hK bK hE M).obj φ ⟶ (restriction hK bK hE M).obj ψ) :
    ∃! α, (restriction hK bK hE M).map α = f := by
  obtain ⟨α, ⟨hα, ha, hb⟩, h⟩ := @existsUnique_iso_of_restrictions _ _ C _ _ _ D _ _ _ E _ _ _ _ M
    _ _ _ _ _ (reverseBraiding C) _ _ _ K _ hK bK hE
    (IsLocallyFinite.abelian k) IsFiniteMonoidal.tensor_bilinear φ.functor ψ.functor _ _
    φ.isRightExactLinear_forget ψ.isRightExactLinear_forget f.1.1 f.1.2 f.2.1 f.2.2
  refine ⟨⟨α, hα⟩, Prod.ext (Subtype.ext (Iso.ext (NatTrans.ext (funext ha))))
    (Subtype.ext (Iso.ext (NatTrans.ext (funext hb)))), fun β hβ => Subtype.ext (h _ ?_)⟩
  subst hβ
  exact ⟨β.2, fun _ => rfl, fun _ => rfl⟩

/-- Every pair of functors on the two factors whose values centralise each other is the restriction
of a monoidal bimodule. -/
theorem exists_restriction_iso (p : BimodulePair k C D M) :
    ∃ φ : BimoduleStructure hK bK hE M, Nonempty ((restriction hK bK hE M).obj φ ≅ p) := by
  obtain ⟨Φ, hb, i, hΦ, hi⟩ := @exists_braided_extension _ _ C _ _ _ D _ _ _ E _ _ _ _ M _ _ _ _ _
    (reverseBraiding C) _ _ _ K _ hK bK hE
    (IsLocallyFinite.abelian k) IsFiniteMonoidal.tensor_bilinear p.leftFunctor p.right.functor
    (braidedFunctor p.left.toMonoidalRightModule) (braidedFunctor p.right)
    (isRightExactLinear_functor_forget p.left.toMonoidalRightModule)
    (isRightExactLinear_functor_forget p.right) fun a b => (p.left.centralize a b).symm
  obtain ⟨h₁, h₂, h₃⟩ := (isRightExactLinear_forget_iff Φ).1 hΦ
  obtain ⟨⟨t, ht⟩, s, hs⟩ := exists_section_isos i hi
  let f : (restriction hK bK hE M).obj ⟨Φ, h₁, h₂, h₃⟩ ⟶ p := (⟨t, ht⟩, ⟨s, hs⟩)
  exact ⟨_, ⟨asIso f⟩⟩

end ComparisonTheorems.MonoidalBimodule

namespace FurtherTheory.MonoidalBimodule

open CategoryTheory MonoidalCategory TensorCat ComparisonTheorems.MonoidalBimodule

universe w v u

variable {k : Type w} [Field k] {A B E : Type u}
  [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [bA : BraidedCategory A]
  [IsFiniteMonoidal k A] [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] [IsFiniteMonoidal k B] [Category.{v} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {P : LinearMonoidalCat.{w, v, u} k}
  [IsFiniteMonoidal k P] {K : A × B ⥤ E} [K.Monoidal]

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

/-- **Every braided functor on the Deligne product is a monoidal bimodule.** Let `K`,
`(a, b) ↦ a ⊠ b`, exhibit `E` as the Deligne product of `A`, with the reversed braiding, and `B`. A
right exact linear braided functor `Φ` from `E` to the Drinfeld centre of `P` has the values
`T a ⊗ S b` at `a ⊠ b` for a monoidal bimodule `T` on a right module `S`: its restrictions
`a ↦ Φ (a ⊠ 𝟙)` and `b ↦ Φ (𝟙 ⊠ b)` to the two factors. They are unique up to isomorphism. -/
theorem exists_of_deligneFunctor (hK : IsDeligneTensorProduct k (Functor.curry.obj K))
    (bK : @IsProdBraided A _ _ (reverseBraiding A) B _ _ _ E _ _ _ K _)
    (hE : IsRightExactBilinear k (curriedTensor E)) (Φ : E ⥤ DrinfeldCenter P) [Φ.Braided]
    [Φ.Additive] [Φ.Linear k] [Limits.PreservesFiniteColimits Φ] :
    ∃ (S : MonoidalRightModule k B P) (T : @MonoidalBimodule k _ A _ _ _ _ bA B _ _ _ _ _ P S),
      (BimodulePair.mk S T).leftFunctor = Prod.sectL A (𝟙_ B) ⋙ K ⋙ Φ ∧
      S.functor = Prod.sectR (𝟙_ A) B ⋙ K ⋙ Φ ∧
      (∃ i : K ⋙ Φ ≅ (BimodulePair.mk S T).leftFunctor.prod S.functor ⋙ tensor (DrinfeldCenter P),
        NatTrans.IsMonoidal i.hom) ∧
      ∀ (p : BimodulePair k A B P)
        (i : K ⋙ Φ ≅ p.leftFunctor.prod p.right.functor ⋙ tensor (DrinfeldCenter P)),
        NatTrans.IsMonoidal i.hom → Nonempty (BimodulePair.mk S T ≅ p) := by
  let φ : BimoduleStructure hK bK hE P := ⟨Φ, inferInstance, inferInstance, inferInstance⟩
  refine ⟨φ.right, φ.left, rfl, rfl,
    exists_iso_prod_tensor_of_hom (𝟙 ((restriction hK bK hE P).obj φ)), fun p i hi => ?_⟩
  obtain ⟨⟨t, ht⟩, s, hs⟩ := exists_section_isos i hi
  exact ⟨(Groupoid.isoEquivHom _ p).symm (⟨t, ht⟩, ⟨s, hs⟩)⟩

/-- **Every monoidal bimodule is a braided functor on the Deligne product.** Let `K`,
`(a, b) ↦ a ⊠ b`, exhibit `E` as the Deligne product of `A`, with the reversed braiding, and `B`.
For a monoidal bimodule `T` on the right module `S` there is a right exact linear braided functor
from `E` to the Drinfeld centre of `P` with the values `T a ⊗ S b` at `a ⊠ b`, unique up to
isomorphism. -/
theorem exists_deligneFunctor {S : MonoidalRightModule k B P}
    (T : @MonoidalBimodule k _ A _ _ _ _ bA B _ _ _ _ _ P S)
    (hK : IsDeligneTensorProduct k (Functor.curry.obj K))
    (bK : @IsProdBraided A _ _ (reverseBraiding A) B _ _ _ E _ _ _ K _)
    (hE : IsRightExactBilinear k (curriedTensor E)) :
    ∃ (Φ : E ⥤ DrinfeldCenter P) (_ : Φ.Braided) (_ : Φ.Additive) (_ : Φ.Linear k),
      Limits.PreservesFiniteColimits Φ ∧
      (∃ i : K ⋙ Φ ≅ (BimodulePair.mk S T).leftFunctor.prod S.functor ⋙ tensor (DrinfeldCenter P),
        NatTrans.IsMonoidal i.hom) ∧
      ∀ (Ψ : E ⥤ DrinfeldCenter P) [Ψ.Braided] [Ψ.Additive] [Ψ.Linear k]
        [Limits.PreservesFiniteColimits Ψ]
        (i : K ⋙ Ψ ≅ (BimodulePair.mk S T).leftFunctor.prod S.functor ⋙ tensor (DrinfeldCenter P)),
        NatTrans.IsMonoidal i.hom → ∃ α : Φ ≅ Ψ, NatTrans.IsMonoidal α.hom := by
  obtain ⟨φ, ⟨f⟩⟩ := exists_restriction_iso (hK := hK) (bK := bK) (hE := hE) ⟨S, T⟩
  refine ⟨φ.functor, φ.braided, φ.additive, φ.linear, φ.preservesFiniteColimits,
    exists_iso_prod_tensor_of_hom f.hom, fun Ψ _ _ _ _ i hi => ?_⟩
  let ψ : BimoduleStructure hK bK hE P := ⟨Ψ, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨⟨t, ht⟩, s, hs⟩ := exists_section_isos i hi
  let g : (restriction hK bK hE P).obj ψ ⟶ ⟨S, T⟩ := (⟨t, ht⟩, ⟨s, hs⟩)
  obtain ⟨α, -⟩ := existsUnique_restriction_map_eq (f.hom ≫ Groupoid.inv g)
  exact ⟨α.1, α.2⟩

end FurtherTheory.MonoidalBimodule

end
