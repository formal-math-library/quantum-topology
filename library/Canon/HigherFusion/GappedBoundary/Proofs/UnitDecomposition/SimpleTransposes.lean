/-
The inclusions of a splitting, read in a multifusion category, and their duals.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.UnitSplitting
import Canon.Lemmas.Pivotal.DualFamily
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.UnitSplit
import Canon.Lemmas.TensorCat.MignardSchauenburg.BraidedInvariant

/-!
# Transposed inclusions are the simples

An equivalence from the category of the inclusions of a splitting to a multifusion category
carries them to a split semisimple family, and left duals of such a family form one too.

* `HigherFusion.UnitSplitting.isSplitSemisimple_map`
* `HigherFusion.isSplitSemisimple_of_exactPairing`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple TensorCat
open CenterInduction (IsSplitSemisimple)

noncomputable section

namespace HigherFusion

universe w v u v₁ u₁ w₁

/-- **The inclusions of a splitting are carried to all the simples.** -/
theorem UnitSplitting.isSplitSemisimple_map {K : Type u} [Bicategory.{w, v} K] {a b : K}
    (S : UnitSplitting a b) {Φ : Type u₁} [Category.{v₁} Φ] [Preadditive Φ] [Linear ℂ Φ]
    [MonoidalCategory Φ] [IsMultifusion ℂ Φ] (G : (a ⟶ b) ⥤ Φ) [G.IsEquivalence] :
    IsSplitSemisimple ℂ fun j => G.obj (S.s j) := by
  let H := S.equiv.inverse ⋙ G
  let e : ∀ j, H.obj (S.equiv.functor.obj (S.s j)) ≅ G.obj (S.s j) :=
    fun j => G.mapIso (S.equiv.unitIso.app (S.s j)).symm
  have : H.Additive := H.additive_of_preserves_binary_products
  have hscalar : ∀ (X : Φ) [Simple X] (f : X ⟶ X), ∃ c : ℂ, f = c • 𝟙 X := fun X _ f =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end ℂ X).2 f
  refine ⟨fun i j h => ?_, fun i => ?_, fun Z => ?_⟩
  · have := S.orth h
    refine ⟨fun f g => ?_⟩
    rw [← cancel_epi (e i).hom, ← cancel_mono (e j).inv, ← H.map_preimage (((e i).hom ≫ f) ≫ _),
      ← H.map_preimage (((e i).hom ≫ g) ≫ _)]
    exact congrArg H.map (Subsingleton.elim _ _)
  · have := S.simple i
    have := MignardSchauenburg.simple_map_of_isEquivalence H (S.equiv.functor.obj (S.s i))
    have := Simple.of_iso (e i).symm
    exact hscalar _
  · obtain ⟨d⟩ := S.decomp (H.objPreimage Z)
    exact ⟨{
      n := d.n, idx := d.idx
      ι := fun j => (e (d.idx j)).inv ≫ H.map (d.ι j) ≫ (H.objObjPreimageIso Z).hom
      π := fun j => (H.objObjPreimageIso Z).inv ≫ H.map (d.π j) ≫ (e (d.idx j)).hom
      ι_π := fun j => by simp [← H.map_comp_assoc, d.ι_π j]
      ι_π_ne := fun j j' h => by simp [← H.map_comp_assoc, d.ι_π_ne j j' h]
      total := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Preadditive.comp_sum,
          ← Preadditive.sum_comp, ← H.map_comp_assoc, ← H.map_sum, d.total]
        simp }⟩

/-- Left duals of a split semisimple family form one, when all objects have right duals. -/
theorem isSplitSemisimple_of_exactPairing {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] {k : Type w} [Semiring k] [Linear k C]
    [MonoidalLinear k C] [RightRigidCategory C] {ι : Type w₁} {t : ι → C} (t' : ι → C)
    [∀ i, ExactPairing (t' i) (t i)] (h : IsSplitSemisimple k t) : IsSplitSemisimple k t' := by
  refine ⟨fun i j hij => ?_, fun i f => ?_, fun Z => ?_⟩
  · have := h.orth hij.symm
    exact (Pivotal.rightMateEquiv (t' i) (t i) (t' j) (t j)).subsingleton
  · let M := Pivotal.rightMateEquiv (t' i) (t i) (t' i) (t i)
    obtain ⟨c, hc⟩ := h.scalar i (M f)
    refine ⟨c, M.injective (hc.trans ?_)⟩
    exact ((CenterInduction.rightMate_smul c _).trans
      (congrArg (c • ·) (CenterInduction.rightMate_id (t' i) (t i)))).symm
  · obtain ⟨d⟩ := h.decomp (Zᘁ)
    let M := fun j => Pivotal.rightMateEquiv (t' (d.idx j)) (t (d.idx j)) Z (Zᘁ)
    let N := fun j => Pivotal.rightMateEquiv Z (Zᘁ) (t' (d.idx j)) (t (d.idx j))
    exact ⟨{
      n := d.n, idx := d.idx
      ι := fun j => (M j).symm (d.π j)
      π := fun j => (N j).symm (d.ι j)
      ι_π := fun j => (Pivotal.rightMateEquiv (t' (d.idx j)) (t (d.idx j)) _ _).injective
        ((CenterInduction.rightMate_comp _ _).trans <| by
          rw [show Pivotal.rightMate _ _ _ _ ((M j).symm (d.π j)) = d.π j from
              (M j).apply_symm_apply _,
            show Pivotal.rightMate _ _ _ _ ((N j).symm (d.ι j)) = d.ι j from
              (N j).apply_symm_apply _, d.ι_π j]
          exact (CenterInduction.rightMate_id _ _).symm)
      ι_π_ne := fun j j' hj => (Pivotal.rightMateEquiv (t' (d.idx j)) (t (d.idx j))
          (t' (d.idx j')) (t (d.idx j'))).injective
        ((CenterInduction.rightMate_comp _ _).trans <| by
          rw [show Pivotal.rightMate _ _ _ _ ((M j).symm (d.π j)) = d.π j from
              (M j).apply_symm_apply _,
            show Pivotal.rightMate _ _ _ _ ((N j').symm (d.ι j')) = d.ι j' from
              (N j').apply_symm_apply _, d.ι_π_ne j' j (Ne.symm hj)]
          exact CenterInduction.rightMate_zero.symm)
      total := (Pivotal.rightMateEquiv Z (Zᘁ) Z (Zᘁ)).injective <| by
        refine (CenterInduction.rightMate_sum _ _).trans (Eq.trans ?_
          (CenterInduction.rightMate_id Z (Zᘁ)).symm)
        refine (Finset.sum_congr rfl fun j _ => ?_).trans d.total
        refine (CenterInduction.rightMate_comp (Y' := t (d.idx j)) _ _).trans ?_
        exact congrArg₂ (· ≫ ·) ((M j).apply_symm_apply _) ((N j).apply_symm_apply _) }⟩

end HigherFusion
