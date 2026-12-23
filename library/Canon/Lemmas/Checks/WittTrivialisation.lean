/-
Ribbon Witt trivialisations are ribbon equivalences from the Deligne product.
-/
import Canon.DefectTQFT.Walls.WittEquivalence
import Canon.Lemmas.FurtherTheory.BraidedDeligneUnique
import Canon.Lemmas.TensorCat.Condensation.Transport

/-!
# Ribbon Witt trivialisations

`Checks.WittTrivialisation.isRibbonWittTrivialisation_iff`: the functor of pairs by which a ribbon
Witt trivialisation is given amounts to an equivalence of ribbon categories from the Deligne
product, whichever category represents this product.
-/

universe w v u u' u'' u₃

open CategoryTheory MonoidalCategory DefectTQFT TensorCat

namespace Checks.WittTrivialisation

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D] {θ' : 𝟭 D ≅ 𝟭 D}
  {S : Type u''} [Category.{v} S] [Preadditive S] [Linear k S] [MonoidalCategory S]
  [MonoidalPreadditive S] [MonoidalLinear k S] [RigidCategory S] [PivotalCategoryB S]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [BraidedCategory P] {θP : 𝟭 P ≅ 𝟭 P} {T : C × D ⥤ P} [T.Monoidal]

/-- **A ribbon Witt trivialisation is a ribbon equivalence from the Deligne product**: if `P`, with
its braiding and the twist `θP`, is the Deligne product of `C` and the reverse of `D`, then `S`
trivialises it exactly when a linear braided equivalence from `P` to the centre of `S` carries `θP`
to the twist of the centre. -/
theorem isRibbonWittTrivialisation_iff (hT : IsDeligneProduct k T)
    (hb : @IsProdBraided C _ _ _ D _ _ (reverseBraiding D) P _ _ _ T _)
    (hθ : IsProdTwist T θ θ'.symm θP) :
    IsRibbonWittTrivialisation k θ θ' S ↔ IsSphericalFusion k S ∧
      ∃ (F : P ⥤ DrinfeldCenter S) (_ : F.Braided), F.Additive ∧ F.Linear k ∧ F.IsEquivalence ∧
        ∀ X, F.map (θP.hom.app X) = (pivotalTwist (DrinfeldCenter S) PivotalCategoryB.pivotalIso
          PivotalCategoryB.pivotalIso_naturality).hom.app (F.obj X) := by
  refine and_congr_right fun hS => ⟨?_, ?_⟩
  · rintro ⟨i₁, i₂, G, _, hi, hG, hGb, hGθ⟩
    obtain rfl := hi.preadditive_eq
    obtain rfl := hi.linear_eq
    let _ := reverseBraiding D
    obtain ⟨F, hFb, hFa, hFl, hFe, -, hFθ⟩ :=
      FurtherTheory.exists_braidedEquivalence_map_twist hT hb hG hGb
    exact ⟨F, hFb, hFa, hFl, hFe, hFθ hθ hGθ⟩
  · rintro ⟨F, _, _, _, _, hF⟩
    refine ⟨inferInstance, inferInstance, T ⋙ F, inferInstance, DrinfeldCenter.isInherited k S,
      hT.comp_isEquivalence F, ?_, fun X Y => ?_⟩
    · intro X X' Y Y'
      simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc, ← F.map_comp,
        hb X X' Y Y']
      rw [F.map_comp, Functor.LaxBraided.braided_assoc]
      rfl
    · exact (hF _).symm.trans (congrArg F.map (hθ X Y))

end Checks.WittTrivialisation
