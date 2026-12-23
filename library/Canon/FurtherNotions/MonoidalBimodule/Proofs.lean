/-
Proof that monoidal bimodule structures, as functors on a Deligne product, are pairs of functors on
the two factors.
-/
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.BraidedProduct
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.Pairs
import Canon.FurtherNotions.MonoidalBimodule.Statements

/-!
# Monoidal bimodules and pairs of functors whose values centralise each other

The functor `(a, b) ↦ T a ⊗ S b` of a pair `(T, S)` is right exact and linear in each variable
(`isRightExactBilinear_tensorFunctor`), and braided for the reversed braiding of the first factor
(`isProdBraided_tensorFunctor`). Restriction of the monoidal bimodules, as braided functors on a
Deligne product, to the two factors is an equivalence (`restriction_isEquivalence_proved`).
-/

noncomputable section

namespace ComparisonTheorems.MonoidalBimodule

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal TensorCat
  FurtherTheory

universe w v

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {k : Type w} [Field k] {M : LinearMonoidalCat.{w, v, v + 1} k} [IsFiniteMonoidal k M]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- The functor `(a, b) ↦ T a ⊗ S b` of a pair is right exact and linear in each variable. -/
theorem isRightExactBilinear_tensorFunctor (p : BimodulePair k C D M) :
    IsRightExactBilinear k (Functor.curry.obj
      (p.leftFunctor.prod p.right.functor ⋙ tensor (DrinfeldCenter M))) := by
  obtain ⟨h₁, h₂⟩ := isRightExactBilinear_prod_tensor (k := k) (T := p.leftFunctor)
    (S := p.right.functor) IsFiniteMonoidal.tensor_bilinear
    (isRightExactLinear_functor_forget p.left.toMonoidalRightModule)
    (isRightExactLinear_functor_forget p.right)
  exact ⟨fun a => (isRightExactLinear_forget_iff _).1 (h₁ a),
    fun b => (isRightExactLinear_forget_iff _).1 (h₂ b)⟩

omit [IsFiniteMonoidal k M] in
/-- The functor `(a, b) ↦ T a ⊗ S b` of a pair is braided for the reversed braiding of `C`. -/
theorem isProdBraided_tensorFunctor (p : BimodulePair k C D M) :
    @IsProdBraided C _ _ (reverseBraiding C) D _ _ _ _ _ _ _
      (p.leftFunctor.prod p.right.functor ⋙ tensor (DrinfeldCenter M)) _ :=
  (@prod_comp_tensor_braiding_iff C _ _ D _ _ _ _ _ (reverseBraiding C) _ _ p.leftFunctor
    p.right.functor (braidedFunctor p.left.toMonoidalRightModule) (braidedFunctor p.right)).2
    fun a b => (p.left.centralize a b).symm

/-- Restriction to the two factors is an equivalence from the monoidal bimodules, as braided
functors on a Deligne product, to the pairs of functors whose values centralise each other.

Route: the source defines monoidal bimodules and does not compare the two forms; functors are
extended by the universal property of the Deligne product. The existence of the product with
its braiding is `exists_braidedProduct`. Departure: the universal property speaks of functors to an
abelian category, and the centre of `M` need not be abelian, so functors and isomorphisms are first
extended after the forgetful functor to `M`, and then lifted along the half-braidings
(`exists_monoidal_extension`, `existsUnique_natIso_centre`). That the functor
`(a, b) ↦ T a ⊗ S b` is braided exactly when the values of `T` and `S` centralise each other is
`TensorCat.prod_comp_tensor_braiding_iff`. -/
theorem restriction_isEquivalence_proved {k : Type w} [Field k]
    (C : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFiniteMonoidal k C]
    (D : Type (v + 1)) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [IsFiniteMonoidal k D]
    (M : LinearMonoidalCat.{w, v, v + 1} k) [IsFiniteMonoidal k M] :
    (HasFiniteColimits (DrinfeldCenter M) ∧ PreservesFiniteColimits (DrinfeldCenter.forget M) ∧
      ReflectsFiniteColimits (DrinfeldCenter.forget M)) ∧
    (∃ (E : Type (v + 1)) (_ : Category.{v} E) (_ : Preadditive E) (_ : Linear k E)
      (_ : MonoidalCategory E) (_ : BraidedCategory E) (K : C × D ⥤ E) (_ : K.Monoidal),
      IsFiniteMonoidal k E ∧ IsDeligneTensorProduct k (Functor.curry.obj K) ∧
        (letI := reverseBraidedCategory C; IsProdBraided K)) ∧
    ∀ (E : Type (v + 1)) [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
      [BraidedCategory E] (K : C × D ⥤ E) [K.Monoidal]
      (hK : IsDeligneTensorProduct k (Functor.curry.obj K))
      (bK : letI := reverseBraidedCategory C; IsProdBraided K)
      (hE : IsRightExactBilinear k (curriedTensor E)),
      (restriction hK bK hE M).IsEquivalence ∧
      (∃ extension : BimodulePair k C D M ⥤ BimoduleStructure hK bK hE M,
        Nonempty (restriction hK bK hE M ⋙ extension ≅ 𝟭 _) ∧
        Nonempty (extension ⋙ restriction hK bK hE M ≅ 𝟭 _) ∧
        ∀ (S : MonoidalRightModule k D M)
          (T : FurtherTheory.MonoidalBimodule C (braiding := ‹BraidedCategory C›) S),
          (letI := reverseBraidedCategory C
          IsRightExactBilinear k
              (Functor.curry.obj (T.functor.prod S.functor ⋙ tensor (DrinfeldCenter M))) ∧
            IsProdBraided (T.functor.prod S.functor ⋙ tensor (DrinfeldCenter M)) ∧
            ∀ (a a' : C) (b b' : D),
              μ (T.functor.prod S.functor ⋙ tensor (DrinfeldCenter M)) (a, b) (a', b') =
                tensorμ (T.functor.obj a) (S.functor.obj b) (T.functor.obj a')
                    (S.functor.obj b') ≫ (μ T.functor a a' ⊗ₘ μ S.functor b b')) ∧
          ∃ i : K ⋙ (extension.obj ⟨S, T⟩).functor ≅
              (letI := reverseBraidedCategory C
              T.functor.prod S.functor ⋙ tensor (DrinfeldCenter M)),
            NatTrans.IsMonoidal i.hom) ∧
      (∀ (φ ψ : BimoduleStructure hK bK hE M) (j : K ⋙ φ.functor ≅ K ⋙ ψ.functor),
        NatTrans.IsMonoidal j.hom → ∃! α : φ ⟶ ψ, Functor.isoWhiskerLeft K α.1 = j) ∧
      ∀ (Φ Ψ : E ⥤ DrinfeldCenter M) (j : K ⋙ Φ ≅ K ⋙ Ψ), IsRightExactLinear k Φ →
        IsRightExactLinear k Ψ → ∃! α : Φ ≅ Ψ, Functor.isoWhiskerLeft K α = j := by
  refine ⟨finiteColimits_centre (k := k) (IsLocallyFinite.abelian k)
    IsFiniteMonoidal.tensor_bilinear, ?_, fun E _ _ _ _ _ K _ hK bK hE => ?_⟩
  · obtain ⟨E, _, _, _, _, _, K, _, h₁, h₂, h₃, h₄⟩ := @exists_braidedProduct k _ C _ _ _ _ _
      (reverseBraiding C) D _ _ _ _ _ _ IsFiniteMonoidal.tensor_bilinear
      IsFiniteMonoidal.tensor_bilinear
    exact ⟨E, _, _, _, _, _, K, _, { h₁ with tensor_bilinear := h₂ }, h₃, h₄⟩
  · have : (restriction hK bK hE M).Full :=
      ⟨fun f => (existsUnique_restriction_map_eq f).exists⟩
    have : (restriction hK bK hE M).Faithful :=
      ⟨fun {_ _} f g h => (existsUnique_restriction_map_eq _).unique h rfl⟩
    have : (restriction hK bK hE M).EssSurj := ⟨fun p => exists_restriction_iso p⟩
    have he : (restriction hK bK hE M).IsEquivalence := {}
    let e := (restriction hK bK hE M).asEquivalence
    have key := fun {Φ Ψ : E ⥤ DrinfeldCenter M} (hΦ : IsRightExactLinear k Φ)
        (hΨ : IsRightExactLinear k Ψ) (j : K ⋙ Φ ≅ K ⋙ Ψ) =>
      existsUnique_natIso_centre hK (IsLocallyFinite.abelian k)
        ((isRightExactLinear_forget_iff Φ).2 hΦ) ((isRightExactLinear_forget_iff Ψ).2 hΨ)
        IsFiniteMonoidal.tensor_bilinear j
    refine ⟨he, ⟨e.inverse, ⟨e.unitIso.symm⟩, ⟨e.counitIso⟩, fun S T =>
      ⟨⟨isRightExactBilinear_tensorFunctor ⟨S, T⟩, isProdBraided_tensorFunctor ⟨S, T⟩,
        fun _ _ _ _ => rfl⟩, exists_iso_prod_tensor_of_hom (e.counitIso.hom.app ⟨S, T⟩)⟩⟩,
      fun φ ψ j hj => ?_, fun Φ Ψ j hΦ hΨ => key hΦ hΨ j⟩
    obtain ⟨α, hα, h⟩ := key ⟨φ.additive, φ.linear, φ.preservesFiniteColimits⟩
      ⟨ψ.additive, ψ.linear, ψ.preservesFiniteColimits⟩ j
    have h' : Functor.whiskerLeft K α.hom = j.hom := congrArg Iso.hom hα
    exact ⟨⟨α, isMonoidal_of_pairs hK hE (IsLocallyFinite.abelian k)
      IsFiniteMonoidal.tensor_bilinear φ.isRightExactLinear_forget ψ.isRightExactLinear_forget
      α.hom (h' ▸ hj)⟩, hα, fun β hβ => Subtype.ext (h _ hβ)⟩

end ComparisonTheorems.MonoidalBimodule

end
