/-
The double loops at the value at the point form a multifusion category.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.ChainSegal
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.ChainFunctors
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.EndDuals
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.Existence
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.EndMultiples
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.UnitArrowModel
import Canon.Lemmas.TensorCat.DeligneProductPremodular
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.LocallyFinite

/-!
# The double loops at the value at the point are multifusion

The double loops at an object over the value at the point are linearly a semisimple bimodule
category over vector spaces, and the endomorphisms of an identity in the fully dualizable part are
rigid with a linear product. So they form a braided multifusion category.

## Main results

* `HigherFusion.FusEmbedding.isFiniteAbelian_and_isSemisimple_of_linearComparison`
* `HigherFusion.FusEmbedding.isMultitensor_of_isEndModel`
* `HigherFusion.FusEmbedding.IsLoopCategory.isMultifusion`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord TensorCat

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B]

/-- A linear model of 3-morphisms is finite and semisimple if some linear model is. -/
theorem isFiniteAbelian_and_isSemisimple_of_linearComparison {x y : (E.part.obj (1 : ℕ)).Obj}
    {f f' : ((E.part.obj (1 : ℕ)).homSpace x y).Obj} {M : Type 1} [Category.{0} M] [Preadditive M]
    [Linear ℂ M] [IsFiniteAbelian ℂ M] [IsSemisimple M]
    (G : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤ M) [G.IsEquivalence]
    (hl : E.PreservesScalarMultiples G)
    (G' : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤ B) [G'.IsEquivalence]
    (hl' : E.PreservesScalarMultiples G') : IsFiniteAbelian ℂ B ∧ TensorCat.IsSemisimple B := by
  have : HasFiniteBiproducts M := IsLocallyFinite.hasFiniteBiproducts ℂ M
  have : HasBinaryBiproducts M := hasBinaryBiproducts_of_finite_biproducts _
  let F := G.inv ⋙ G'
  have : F.IsEquivalence := inferInstanceAs (G.inv ⋙ G').IsEquivalence
  have hadd : F.Additive := F.additive_of_preserves_binary_products
  have hlin : F.Linear ℂ := ⟨fun {X Y} m z => by
    obtain ⟨θ, hθ⟩ := FurtherProofs.TVRT.exists_isScalarMultiple E z (G.inv.map m)
    have h₁ : θ = G.inv.map (z • m) := G.map_injective <| by
      rw [hl z _ _ hθ]
      simp [G.fun_inv_map, Linear.comp_smul, Linear.smul_comp]
      rfl
    change G'.map (G.inv.map (z • m)) = z • G'.map (G.inv.map m)
    rw [← h₁, hl' z _ _ hθ]⟩
  have : F.asEquivalence.functor.Additive := hadd
  have : F.asEquivalence.functor.Linear ℂ := hlin
  exact ⟨IsFiniteAbelian.of_equivalence ℂ F.asEquivalence, IsSemisimple.of_isEquivalence F⟩

variable [MonoidalCategory B]

/-- A locally finite category of endomorphisms in the fully dualizable part is multitensor. -/
theorem isMultitensor_of_isEndModel [IsLocallyFinite ℂ B]
    {a b : (E.part.obj (1 : ℕ)).Obj} {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj}
    (h : IsEndModel B ((E.part.obj (1 : ℕ)).homSpace a b) f E.PreservesScalarMultiples) :
    IsMultitensor ℂ B := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨B₀, _, _, hr, ⟨c₀⟩⟩ := exists_rigid_endComparisons_homSpace E.isPart.2.1.2 f
  have := c.isEquivalence
  obtain ⟨F, hF, ⟨e⟩, hw⟩ := exists_comparison_whisker_smul E c₀ c.realize hc
  have : c₀.toReading.realize.IsEquivalence := c₀.isEquivalence
  have : c₀.realize.IsEquivalence := c₀.isEquivalence
  let H := EndReading.functor c₀.toReading c.toReading
  let iM : H.Monoidal := EndReading.functorMonoidal c₀.toReading c.toReading
    (isSegalChains _ (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) a b))
  let i : H ≅ F := (Functor.isoWhiskerRight c₀.realize.asEquivalence.counitIso H).symm ≪≫
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (EndReading.functorIso c₀.toReading c.toReading ≪≫ e.symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight c₀.realize.asEquivalence.counitIso F
  have : H.IsEquivalence := Functor.isEquivalence_of_iso i.symm
  have hH : ∀ {P Q : B₀} (u v : P ⟶ Q) (z : ℂ),
      (H.map v = z • H.map u ↔ F.map v = z • F.map u) := fun u v z => by
    rw [← NatIso.naturality_2 i u, ← NatIso.naturality_2 i v, ← Linear.comp_smul,
      ← Linear.smul_comp, cancel_epi, cancel_mono]
  let _ : H.asEquivalence.functor.Monoidal := iM
  obtain ⟨r⟩ := nonempty_rigidCategory_of_equivalence H.asEquivalence hr
  have : HasFiniteBiproducts B := IsLocallyFinite.hasFiniteBiproducts ℂ B
  have : HasBinaryBiproducts B := hasBinaryBiproducts_of_finite_biproducts _
  have : MonoidalPreadditive B := monoidalPreadditive_of_rigid
  have hl : ∀ (X : B) {Y Y' : B} (m : Y ⟶ Y') (z : ℂ),
      X ◁ (z • m) = z • X ◁ m ∧ (z • m) ▷ X = z • m ▷ X := by
    intro X Y Y' m z
    let iX := H.objObjPreimageIso X
    let iY := H.objObjPreimageIso Y
    let iY' := H.objObjPreimageIso Y'
    obtain ⟨u, hu⟩ := H.map_surjective (iY.hom ≫ m ≫ iY'.inv)
    obtain ⟨v, hv⟩ := H.map_surjective (iY.hom ≫ (z • m) ≫ iY'.inv)
    have huv : H.map v = z • H.map u := by
      rw [hu, hv, Linear.smul_comp, Linear.comp_smul]
    obtain ⟨k₁, k₂⟩ := hw (H.objPreimage X) u v z ((hH u v z).1 huv)
    have l₁ := (hH _ _ z).2 k₁
    have l₂ := (hH _ _ z).2 k₂
    simp only [Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
      ← Linear.comp_smul, cancel_epi, hu, hv] at l₁ l₂
    rw [Linear.comp_smul, ← Linear.smul_comp, cancel_mono] at l₁ l₂
    have w₁ : ∀ t : Y ⟶ Y', X ◁ t = (iX.inv ⊗ₘ iY.inv) ≫
        (H.obj (H.objPreimage X) ◁ (iY.hom ≫ t ≫ iY'.inv)) ≫ (iX.hom ⊗ₘ iY'.hom) :=
      fun t => by simp [← id_tensorHom]
    have w₂ : ∀ t : Y ⟶ Y', t ▷ X = (iY.inv ⊗ₘ iX.inv) ≫
        ((iY.hom ≫ t ≫ iY'.inv) ▷ H.obj (H.objPreimage X)) ≫ (iY'.hom ⊗ₘ iX.hom) :=
      fun t => by simp [← tensorHom_id]
    constructor
    · rw [w₁, w₁, l₁, Linear.smul_comp, Linear.comp_smul]
    · rw [w₂, w₂, l₂, Linear.smul_comp, Linear.comp_smul]
  exact { ‹IsLocallyFinite ℂ B› with
    rigid := ⟨r⟩
    monoidalPreadditiveB := inferInstance
    monoidalLinear := { whiskerLeft_smul := fun X {_ _} z m => (hl X m z).1
                        smul_whiskerRight := fun z {_ _} m X => (hl X m z).2 } }

variable [BraidedCategory B]

/-- **The double loops at an object over the value at the point are multifusion.** -/
theorem IsLoopCategory.isMultifusion {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    {x : (E.part.obj (1 : ℕ)).Obj}
    (hx : E.IsObjLift x ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F))
    (h : E.IsLoopCategory B x) : IsMultifusion ℂ B := by
  obtain ⟨c, hc⟩ := h
  have := c.isEquivalence
  obtain ⟨M, hM, L, hL, hl⟩ := E.exists_linearComparison_loops F hx
  have := M.isFiniteAbelian
  obtain ⟨hfin, hs⟩ := E.isFiniteAbelian_and_isSemisimple_of_linearComparison L hl c.realize hc
  exact { E.isMultitensor_of_isEndModel ⟨c.toEndComparisons, hc⟩, hfin, hs with }

end HigherFusion.FusEmbedding

end
