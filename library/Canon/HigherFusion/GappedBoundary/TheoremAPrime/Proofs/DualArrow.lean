/-
A nonzero 1-morphism out of a unit into an object gives one into its dual.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.HomSemisimple
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.ScalarExistence
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.SplitTranspose
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.NullCells

/-!
# Nonzero 1-morphisms into duals

A 1-morphism out of a unit of the fully dualizable part is zero exactly when it has a single class
of endomorphisms. Transposition and the passage to adjoints keep the classes of endomorphisms, so
a nonzero 1-morphism from a unit into an object gives one into its dual.

* `HigherFusion.FusEmbedding.subsingleton_end_iff_classes`: zero 1-morphisms.
* `HigherFusion.FusEmbedding.exists_nonzero_arrow_dual`: the arrow into the dual.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading TensorCat
open BraidedDualizability.ThreeCells CobordismLow.DimensionTwo.DualPart
open scoped Bicategory ZeroObject

noncomputable section

namespace HigherFusion

section Classes

variable {Y : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y) {v : Y.Obj}
  {B : Type*} [Category B] (G : hoCat (Y.homSpace v v) ⥤ B) [G.IsEquivalence]

include hY G

/-- If all endomorphisms of `v` read as zero objects, they form one class. -/
theorem subsingleton_classes_of_forall_isZero (h : ∀ c, IsZero (G.obj c)) :
    Subsingleton (End (hoCat.mk v)) := by
  have hone : ∀ e : End (hoCat.mk v), e = 𝟙 _ := fun e => by
    obtain ⟨q, rfl⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice e
    exact (homMk_eq_of_iso hY (p := q) (q := Y.idHom v)
      (G.preimageIso ((h (hoCat.mk q)).iso (h (hoCat.mk (Y.idHom v)))))).trans
        (hoCat.homMk_idHom v)
  exact ⟨fun e e' => (hone e).trans (hone e').symm⟩

/-- If the endomorphisms of `v` form one class, its identity reads as a zero object. -/
theorem subsingleton_end_of_classes [HasZeroObject B] (h : Subsingleton (End (hoCat.mk v))) :
    Subsingleton (End (hoCat.mk (Y.idHom v))) := by
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq hY (a := (G.objPreimage 0).as) (a' := Y.idHom v)
    (@Subsingleton.elim _ h _ _)
  have hz : IsZero (G.obj (hoCat.mk (Y.idHom v))) :=
    (isZero_zero B).of_iso ((G.mapIso i).symm ≪≫ G.objObjPreimageIso 0)
  exact ⟨fun s t => G.map_injective (hz.eq_of_src _ _)⟩

end Classes

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **A 1-morphism out of a unit is zero exactly when it has one class of endomorphisms.** -/
theorem subsingleton_end_iff_classes {u z : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    (v : ((E.part.obj (1 : ℕ)).homSpace u z).Obj) :
    Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace u z).idHom v))) ↔
      Subsingleton (End (hoCat.mk v)) := by
  have hY := isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u z
  obtain ⟨M, -, G, hG, hm⟩ := E.exists_linearComparison_hom hu v v
  constructor
  · intro h
    obtain ⟨o, φ, hφ⟩ := E.exists_isScalar 0
    have H := IsNullCell.of_subsingleton E.part_complete (φ := φ) (o := o) (Iso.refl _)
      (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace u z).idHom v))
    refine subsingleton_classes_of_forall_isZero hY G fun c => ?_
    have h0 := hm 0 (𝟙 c) (𝟙 c) ⟨_, φ, hφ, H.of_source E.part_complete c⟩
    rw [zero_smul] at h0
    exact (IsZero.iff_id_eq_zero _).2 (by rw [← G.map_id, h0])
  · exact subsingleton_end_of_classes hY G

/-- **A nonzero 1-morphism from a unit into an object gives one into its dual.** -/
theorem exists_nonzero_arrow_dual {z z' d : (E.part.obj (1 : ℕ)).Obj}
    (hzz : @ExactPairing _ _ (tensorCategory E.part_complete) (hoCat.mk z) (hoCat.mk z'))
    (hd : IsUnitObj E.part d) (f : ((E.part.obj (1 : ℕ)).homSpace d z).Obj)
    (hf : ¬ Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace d z).idHom f)))) :
    ∃ (u z₂ : (E.part.obj (1 : ℕ)).Obj) (v : ((E.part.obj (1 : ℕ)).homSpace u z₂).Obj),
      IsUnitObj E.part u ∧ Nonempty (hoCat.mk z₂ ≅ hoCat.mk z') ∧
        ¬ Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace u z₂).idHom v))) := by
  have hD := E.part_complete
  have hX := hD.2 (1 : ℕ)
  obtain ⟨z₀, d₀, W, hd₀, ⟨iz⟩, -, G, ⟨i⟩⟩ :=
    exists_transposition_retraction hD hD (𝟙 E.part) hzz d
  let l := (W.obj (hoCat.mk f)).as
  obtain ⟨g₁, ⟨adj₁⟩⟩ := (adjoints_of_admitsAdjointCells (n := 0 + 1) hX
    (admitsAdjointCells_one_of_isFullyDualizable E.isPart.2.1.2)
    ((arrowHom (n := 0) hX z₀ d₀).obj (hoCat.mk l))).2
  have := essSurj_markedHom (n := 0 + 1) hX (x := d₀) (y := z₀)
  let v := (arrowHom (n := 0) hX d₀ z₀).objPreimage g₁
  let adj := adj₁.ofIsoRight ((arrowHom (n := 0) hX d₀ z₀).objObjPreimageIso g₁).symm
  obtain ⟨j⟩ := nonempty_iso_unit_of_isUnitObj hD hd
  refine ⟨d₀, z₀, v.as, hd₀,
    letI := tensorCategory hD
    ⟨iz ≪≫ whiskerLeftIso _ j.symm ≪≫ ρ_ _⟩, fun hv => hf ?_⟩
  rw [E.subsingleton_end_iff_classes hd₀ v.as] at hv
  have hvv : Subsingleton ((arrowHom (n := 0) hX d₀ z₀).obj v ⟶
      (arrowHom (n := 0) hX d₀ z₀).obj v) :=
    @Function.Surjective.subsingleton (hoCat.mk v.as ⟶ hoCat.mk v.as) _ _ hv
      (arrowHom (n := 0) hX d₀ z₀).map_surjective
  have hll : Subsingleton ((arrowHom (n := 0) hX z₀ d₀).obj (hoCat.mk l) ⟶
      (arrowHom (n := 0) hX z₀ d₀).obj (hoCat.mk l)) :=
    (Bicategory.conjugateEquiv adj adj).subsingleton
  rw [E.subsingleton_end_iff_classes hd f]
  have hone : ∀ e : End (hoCat.mk f), e = 𝟙 _ := fun e => by
    have hW : W.map e = W.map (𝟙 _) :=
      (arrowHom (n := 0) hX z₀ d₀).map_injective (@Subsingleton.elim _ hll _ _)
    have h1 := NatIso.naturality_1 i e
    have h2 := NatIso.naturality_1 i (𝟙 (hoCat.mk f))
    simp only [Functor.comp_map, hW] at h1 h2
    exact (show (hoCat.map (homSpaceMap ((𝟙 E.part : E.part ⟶ E.part).app (1 : ℕ)) d z)).Faithful by
      rw [NatTrans.id_app, homSpaceMap_id]
      exact (hoCat.map_id _).symm ▸ (inferInstance : (𝟭 _).Faithful)).map_injective
        (h1.symm.trans h2)
  exact ⟨fun e e' => (hone e).trans (hone e').symm⟩

end FusEmbedding

end HigherFusion

end
