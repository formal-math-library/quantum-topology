import Canon.Lemmas.DefectTQFT.Walls.LocalModular
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.LocalModule.FreeFunctor
import Canon.Lemmas.TensorCat.WittGroup.FullyFaithful
import Canon.Lemmas.TensorCat.WittGroup.LocalDimension
import Canon.TensorCat.RibbonEquivalence

/-!
# Recognising the local modules of a phase algebra

* `DefectTQFT.Walls.isRibbonEquivalent_twistIso_of_centralize`: let `A` be a condensable algebra
  with trivial twist of a modular category `E` and `G` a braided functor that respects twists from
  a modular category `C` to the centralizer of `A`.  If `FPdim C · (FPdim A)² = FPdim E` then
  `C` is ribbon equivalent to the local modules of `A`, by the free modules on the values of `G`.
-/

universe w v u u'

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat

namespace DefectTQFT.Walls

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u'} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θC : 𝟭 C ≅ 𝟭 C}
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [BraidedCategory E] [RightRigidCategory E]
  {θ : 𝟭 E ≅ 𝟭 E} [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : E} [MonObj A] [IsCommMonObj A]

/-- **Recognition of local modules.**  A modular category that maps by a braided functor
respecting the twists into the centralizer of a condensable algebra `A` with trivial twist, and
has the dimension `FPdim E / (FPdim A)²`, is ribbon equivalent to the local modules of `A`. -/
theorem isRibbonEquivalent_twistIso_of_centralize [IsFusion k C] [IsFusion k E]
    [RightRigidCategory (LocalMod A)] (hC : IsModular k θC) (hE : IsModular k θ)
    (hA : IsCondensable k A)
    (hθA : θ.hom.app A = 𝟙 A) (G : C ⥤ E) [G.Braided] [G.Additive] [G.Linear k]
    (hG : ∀ x, Centralize (G.obj x) A) (hθ : ∀ x, G.map (θC.hom.app x) = θ.hom.app (G.obj x))
    (hd : FPdimCat k C * FPdim A ^ 2 = FPdimCat k E) :
    IsRibbonEquivalent k θC (LocalMod.twistIso (A := A) hE.1.2.1 hθA) := by
  have hM := hasTrivialMugerCenter_of_isModular hE
  have := LocalMod.isFusion_of_isNondegenerate k hM hA
  refine ⟨hC.1.2, LocalMod.isRibbon_twistIso hA hE.1.2 hθA, LocalMod.freeFunctor G hG,
    inferInstance, ?_⟩
  let F := LocalMod.freeFunctor G hG
  have hU : Function.Bijective (algebraMap k (End (𝟙_ (LocalMod A)))) := IsTensor.unit_end
  have : F.Faithful := faithful_of_monoidal k F fun h => by
    have := IsFusion.simple_unit k (LocalMod A)
    exact id_nonzero (𝟙_ (LocalMod A)) h
  have : F.Full :=
    full_of_hasTrivialMugerCenter k F (hasTrivialMugerCenter_of_isModular hC) hU.2
  have : F.EssSurj := by
    refine essSurj_of_FPdimCat_le k F (le_of_eq ?_)
    have h := LocalMod.FPdimCat_mul_FPdim_sq (k := k) hM hA
    rw [← hd] at h
    refine mul_right_cancel₀ (fun h0 => ?_) h
    rw [h0, mul_zero] at hd
    exact (lt_of_lt_of_le one_pos (one_le_FPdimCat_of_isFusion k E)).ne hd
  have : F.IsEquivalence := { }
  refine ⟨IsTensorFunctor.of_isEquivalence F, this, fun x => ?_⟩
  apply LocalMod.hom_ext
  change G.map (θC.hom.app x) ▷ A = θ.hom.app (G.obj x ⊗ A)
  rw [hθ, hE.1.2.1, hθA, tensorHom_id]
  erw [reassoc_of% (hG x)]

end DefectTQFT.Walls
