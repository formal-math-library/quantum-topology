/-
The endomorphisms of a 1-morphism out of a unit form a fusion category.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.EndDuals
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.EndMultiples
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.UnitArrowModel
import Canon.Lemmas.HigherFusion.GappedBoundary.EndPush
import Canon.Lemmas.HigherFusion.GappedBoundary.FusionTransport
import Canon.Lemmas.FurtherNotions.EndAlgebra.Category

/-!
# Endomorphisms form a fusion category

The endomorphisms of a 1-morphism of the fully dualizable part form a rigid monoidal category.
Where they are, compatibly with scalar multiples, a semisimple category, as is the category of
2-morphisms from the identity of a unit to a 1-morphism, and the identity is not zero, they form
a fusion category.

* `HigherFusion.exists_isFusionCat_of_comparison`: from a semisimple comparison.
* `HigherFusion.exists_isFusionCat_of_transposition`: from a transposition to a unit.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat

noncomputable section

namespace HigherFusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- A comparison sends the unit to a nonzero object when the identity has two endomorphisms. -/
theorem not_isZero_map_unit {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2)} {y : Y.Obj}
    {B : Type} [Category.{0} B] [MonoidalCategory B] (c : EndComparisons Y y B) {M : Type 1}
    [Category.{0} M] {F : B ⥤ M} {G : hoCat (Y.homSpace y y) ⥤ M} [G.Faithful]
    (e : c.realize ⋙ F ≅ G) (hf : ¬ Subsingleton (End (hoCat.mk (Y.idHom y)))) :
    ¬ IsZero (F.obj (𝟙_ B)) := fun h0 => hf ⟨fun s t => by
  have hz : IsZero (G.obj (hoCat.mk (Y.idHom y))) := by
    refine h0.of_iso ((e.app _).symm ≪≫ F.mapIso ?_)
    exact eqToIso (congrArg (fun p => c.realize.obj (hoCat.mk p))
      (objMap_chainEdge_idChain y (SimplexCategory.σ (0 : Fin 1))).symm) ≪≫
      (c.unitIso.app (hoCat.mk (idChain Y y ⦋0⦌))).symm
  exact G.map_injective (hz.eq_of_src _ _)⟩

/-- A comparison that preserves multiples, after a functor that does, preserves them. -/
theorem preservesScalarMultiples_comp {x y x' y' : (E.part.obj (1 : ℕ)).Obj}
    {k k' : ((E.part.obj (1 : ℕ)).homSpace x y).Obj}
    {l l' : ((E.part.obj (1 : ℕ)).homSpace x' y').Obj}
    {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M]
    (T : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace k k') ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace x' y').homSpace l l'))
    (hT : ∀ {z : ℂ} {g h} {η θ : g ⟶ h}, E.IsScalarMultiple z η θ →
      E.IsScalarMultiple z (T.map η) (T.map θ))
    {G : hoCat (((E.part.obj (1 : ℕ)).homSpace x' y').homSpace l l') ⥤ M}
    (hG : E.PreservesScalarMultiples G) : E.PreservesScalarMultiples (T ⋙ G) := by
  intro z g h η θ H
  rw [Functor.comp_map, Functor.comp_map]
  exact hG z _ _ (hT H)

/-- The endomorphisms of a nonzero 1-morphism form a fusion category when a comparison with a
semisimple category is an equivalence and preserves scalar multiples. -/
theorem exists_isFusionCat_of_comparison {a b : (E.part.obj (1 : ℕ)).Obj}
    (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj) {M : Type 1} [Category.{0} M] [Preadditive M]
    [Linear ℂ M] [IsFiniteAbelian ℂ M] [IsSemisimple M]
    (G : hoCat (((E.part.obj (1 : ℕ)).homSpace a b).homSpace f f) ⥤ M) [G.IsEquivalence]
    (hG : E.PreservesScalarMultiples G)
    (hf : ¬ Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace a b).idHom f)))) :
    ∃ Φ : FinTensorCat.{0, 0, 1} ℂ, IsFusionCat Φ ∧ E.IsEndCategory Φ.carrier f := by
  obtain ⟨B, _, _, hr, ⟨c⟩⟩ := exists_rigid_endComparisons_homSpace E.isPart.2.1.2 f
  obtain ⟨F, hF, he, hw⟩ := @exists_comparison_whisker_smul C E a b f B _ _ M _ _ _ c G _ hG
  obtain ⟨e⟩ := he
  have h1 := not_isZero_map_unit c e hf
  obtain ⟨Φ, hΦ, H, hH, hHe, hHl⟩ := exists_isFusionCat_of_rigid hr F hw h1
  refine ⟨Φ, hΦ, (FurtherNotions.EndAlgebra.isEndCategory_iff E).2 ⟨c.push H,
    fun z g h η θ hm => hHl _ _ z ?_⟩⟩
  have n := fun m : g ⟶ h => (NatIso.naturality_2 e m).symm
  simp only [Functor.comp_map] at n
  rw [n η, n θ]
  exact map_conj_smul (𝟭 _) _ _ (hG z η θ hm)

/-- The endomorphisms of a nonzero 1-morphism form a fusion category when, compatibly with scalar
multiples, they are the 2-morphisms from the identity of a unit to a 1-morphism. -/
theorem exists_isFusionCat_of_transposition {a b : (E.part.obj (1 : ℕ)).Obj}
    (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj) {u : (E.part.obj (1 : ℕ)).Obj}
    (hu : IsUnitObj E.part u) {w : ((E.part.obj (1 : ℕ)).homSpace u u).Obj}
    (T : hoCat (((E.part.obj (1 : ℕ)).homSpace a b).homSpace f f) ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) w))
    [T.IsEquivalence]
    (hT : ∀ {z : ℂ} {g h : hoCat (((E.part.obj (1 : ℕ)).homSpace a b).homSpace f f)}
      {η θ : g ⟶ h}, E.IsScalarMultiple z η θ → E.IsScalarMultiple z (T.map η) (T.map θ))
    (hf : ¬ Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace a b).idHom f)))) :
    ∃ Φ : FinTensorCat.{0, 0, 1} ℂ, IsFusionCat Φ ∧ E.IsEndCategory Φ.carrier f := by
  obtain ⟨M, hM, G, hG, hl⟩ := E.exists_linearComparison_unitArrow hu w
  exact exists_isFusionCat_of_comparison E f (T ⋙ G) (preservesScalarMultiples_comp E T hT hl) hf

end HigherFusion

end
