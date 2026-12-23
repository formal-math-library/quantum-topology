/-
Mapping objects out of a glued object.
-/
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationRestrict
import Canon.Lemmas.InfinityCat.PathFibreProductComparison
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Mapping objects out of a pushout

Triples preserve pushouts along monomorphisms in their ends, so the mapping object out of such a
pushout is the strict fibre product of the mapping objects out of the pieces. Restriction along a
monomorphism is a left fibration, so for a left fibration as target this is also their fibre product
by paths: maps out of a prestack glued from two charts are the pairs of maps out of the charts with
a homotopy on the overlap.

## Main results

* `SSet.ArrowRetraction.isPullback_endMap`, `SSet.ArrowRetraction.isPushout_endMap`
* `InfinityCat.mappingFibration.isPullback_precomp`
* `InfinityCat.mappingFibration.exists_glue_pathFibreProduct`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace SSet.ArrowRetraction

variable {B T Z₀ Z₁ Z₂ Z : SSet.{u}} (q : T ⟶ B)

/-- Triples are pulled back along maps of their ends. -/
theorem isPullback_endMap (j : Z₁ ⟶ Z) {z₁ : Z₁ ⟶ B} {z : Z ⟶ B} (hj : j ≫ z = z₁) :
    IsPullback (endMap q j hj) (tripleEnd q z₁) (tripleEnd q z) j := by
  subst hj
  refine IsPullback.of_right (h₁₂ := pullback.fst (pullback.snd q (source B) ≫ target B) z)
    (v₁₃ := pullback.snd q (source B) ≫ target B) (h₂₂ := z) ?_ (endMap_end q j rfl)
    (IsPullback.of_hasPullback _ _)
  have h : endMap q j rfl ≫ pullback.fst (pullback.snd q (source B) ≫ target B) z =
      pullback.fst _ _ := by
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans (endMap_point q j rfl)
    · exact (Category.assoc _ _ _).trans (endMap_arrow q j rfl)
  rw [h]
  exact IsPullback.of_hasPullback _ _

/-- Triples preserve pushouts along monomorphisms in their ends. -/
theorem isPushout_endMap {z₀ : Z₀ ⟶ B} {z₁ : Z₁ ⟶ B} {z₂ : Z₂ ⟶ B} {z : Z ⟶ B}
    {a : Z₀ ⟶ Z₁} {b : Z₀ ⟶ Z₂} {c : Z₁ ⟶ Z} {d : Z₂ ⟶ Z} [Mono a]
    (ha : a ≫ z₁ = z₀) (hb : b ≫ z₂ = z₀) (hc : c ≫ z = z₁) (hd : d ≫ z = z₂)
    (H : IsPushout a b c d) :
    IsPushout (endMap q a ha) (endMap q b hb) (endMap q c hc) (endMap q d hd) :=
  (Adhesive.van_kampen H _ _ _ _ (tripleEnd q z₀) (tripleEnd q z₁) (tripleEnd q z₂) (tripleEnd q z)
    (isPullback_endMap q a ha) (isPullback_endMap q b hb) ⟨endMap_end q c hc⟩
    ⟨endMap_end q d hd⟩ ⟨by
      refine triples_ext ?_ ?_ ?_
      · simp only [Category.assoc, endMap_point]
      · simp only [Category.assoc, endMap_arrow]
      · simp only [Category.assoc, endMap_end]
        rw [← Category.assoc, endMap_end, ← Category.assoc (endMap q b hb), endMap_end,
          Category.assoc, Category.assoc, H.w]⟩).2
    ⟨isPullback_endMap q c hc, isPullback_endMap q d hd⟩

end SSet.ArrowRetraction

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N₀ N₁ N₂ N : Over S} {a : N₀ ⟶ N₁} {b : N₀ ⟶ N₂} {c : N₁ ⟶ N}
  {d : N₂ ⟶ N} (W : Over S)

/-- **Maps out of a pushout.** The mapping object out of a pushout along a monomorphism is the
strict fibre product of those out of the pieces. -/
theorem isPullback_precomp [Mono a.left] (H : IsPushout a.left b.left c.left d.left) :
    IsPullback (precomp c W) (precomp d W) (precomp a W) (precomp b W) := by
  have hP : ∀ T : Over S, IsPushout (endMap T.hom a.left (Over.w a)) (endMap T.hom b.left (Over.w b))
      (endMap T.hom c.left (Over.w c)) (endMap T.hom d.left (Over.w d)) :=
    fun T => isPushout_endMap T.hom (Over.w a) (Over.w b) (Over.w c) (Over.w d) H
  have w : precomp c W ≫ precomp a W = precomp d W ≫ precomp b W := by
    refine hom_ext_adjunctMap ?_
    rw [← Category.id_comp (precomp c W), ← Category.id_comp (precomp d W), adjunctMap_precomp,
      adjunctMap_precomp, adjunctMap_precomp, adjunctMap_precomp, ← Category.assoc,
      ← Category.assoc, (hP _).w]
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ w) (PullbackCone.IsLimit.mk w
    (fun s => ofAdjunct (Over.homMk ((hP s.pt).desc (adjunctMap s.fst) (adjunctMap s.snd) (by
      rw [← adjunctMap_precomp, ← adjunctMap_precomp, s.condition])) ((hP s.pt).hom_ext (by
        rw [IsPushout.inl_desc_assoc, adjunctMap_hom]
        exact (endMap_hom _ _ _).symm) (by
        rw [IsPushout.inr_desc_assoc, adjunctMap_hom]
        exact (endMap_hom _ _ _).symm)))) (fun s => ?_) (fun s => ?_) fun s m h₁ h₂ => ?_)
  · refine hom_ext_adjunctMap ?_
    rw [adjunctMap_precomp, adjunctMap_ofAdjunct]
    exact IsPushout.inl_desc _ _ _ _
  · refine hom_ext_adjunctMap ?_
    rw [adjunctMap_precomp, adjunctMap_ofAdjunct]
    exact IsPushout.inr_desc _ _ _ _
  · refine hom_ext_adjunctMap ((hP s.pt).hom_ext ?_ ?_)
    · rw [← adjunctMap_precomp, h₁, adjunctMap_ofAdjunct]
      exact (IsPushout.inl_desc _ _ _ _).symm
    · rw [← adjunctMap_precomp, h₂, adjunctMap_ofAdjunct]
      exact (IsPushout.inr_desc _ _ _ _).symm

variable {W}

/-- **Gluing.** A pair of maps out of the pieces with a homotopy on the overlap over the base gives
a map out of the pushout that restricts to the given one on the second piece. -/
theorem exists_glue_pathFibreProduct [SSet.Quasicategory S] [Mono a.left]
    (H : IsPushout a.left b.left c.left d.left) (hW : SSet.leftFibrations W.hom) :
    ∃ glue : pathFibreProduct (precomp a W) (precomp b W) ⟶ mappingFibration N W,
      glue ≫ precomp d W = pathFibreProduct.snd (precomp a W) (precomp b W) := by
  obtain ⟨r, hr, -, -⟩ := pathFibreProduct.exists_strictification (precomp a W) (precomp b W)
    (leftFibrations_precomp a hW)
  have hP := isPullback_precomp W H
  have hQ : IsPullback (precomp c W).left (precomp d W).left (precomp a W).left (precomp b W).left :=
    hP.map (Over.forget S)
  refine ⟨Over.homMk (r.left ≫ hQ.isoPullback.inv) ?_, Over.OverMorphism.ext ?_⟩
  · rw [Category.assoc, ← Over.w (precomp c W)]
    erw [hQ.isoPullback_inv_fst_assoc]
    exact Over.w r
  · change (r.left ≫ hQ.isoPullback.inv) ≫ (precomp d W).left = _
    rw [Category.assoc, hQ.isoPullback_inv_snd, hr]

end InfinityCat.mappingFibration

end
