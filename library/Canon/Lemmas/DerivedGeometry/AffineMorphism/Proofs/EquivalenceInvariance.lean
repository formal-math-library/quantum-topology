import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientProjection
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres

/-!
# Affine diagonals along equivalences

A map is affine when its composite with an equivalence out of its target is: the slice under a
vertex of the target of the equivalence pulls back to a left fibration with a strongly initial
vertex over any vertex with that image.  So equivalent left fibrations have affine diagonal
together, as equivalences are affine.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_slice_baseChange`: pullbacks of slices.
* `DerivedGeometry.IsAffineMorphism.of_comp_isEquivalence`: cancelling an equivalence on the left.
* `DerivedGeometry.HasAffineDiagonal.iff_of_isEquivalence`: the invariance.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace DerivedGeometry

variable {W X Y B : SSet.{u}}

/-- Along an equivalence, the slice under the image of a vertex pulls back to a left fibration
with a strongly initial vertex over that vertex. -/
theorem exists_isStronglyInitial_slice_baseChange [Quasicategory Y] {E : W ⟶ Y}
    (hE : InfinityCat.IsEquivalence E) (w : W _⦋0⦌) :
    ∃ l : (pullback (altSlice.forget (SSet.const (E.app _ w) : Δ[0] ⟶ Y)) E : SSet.{u}) _⦋0⦌,
      IsStronglyInitial l ∧ (pullback.snd _ _ : pullback
        (altSlice.forget (SSet.const (E.app _ w) : Δ[0] ⟶ Y)) E ⟶ W).app _ l = w := by
  obtain ⟨i, hi, hiw⟩ := exists_slice_vertex (E.app _ w)
  let τ := altSlice.forget (SSet.const (E.app _ w) : Δ[0] ⟶ Y)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hc : (SSet.const i : Δ[0] ⟶ altSlice (SSet.const (E.app _ w) : Δ[0] ⟶ Y)) ≫ τ =
      SSet.const w ≫ E := by
    rw [SSet.const_comp, SSet.const_comp, hiw]
  refine ⟨SSet.yonedaEquiv (pullback.lift _ _ hc), ?_, ?_⟩
  · obtain ⟨-, -, G, -, hG⟩ := id hE
    refine ((SSet.leftFibrations.isCoCartesianFibration hτ).exists_isEquivalence_lift_of_isPullback
      (IsPullback.of_hasPullback τ E) hE hG.symm).1.isStronglyInitial_of_app ?_
    rwa [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]

/-- **Cancelling an equivalence out of the target**: a map is affine when its composite with an
equivalence is. -/
theorem IsAffineMorphism.of_comp_isEquivalence [Quasicategory W] [Quasicategory Y] {f : X ⟶ W}
    {E : W ⟶ Y} (h : IsAffineMorphism (f ≫ E)) (hE : InfinityCat.IsEquivalence E) :
    IsAffineMorphism f := by
  refine isAffineMorphism_iff_forall_underObjects.2 fun w => ?_
  obtain ⟨i, hi, -⟩ := exists_slice_vertex (E.app _ w)
  obtain ⟨l, hl, hlw⟩ := exists_isStronglyInitial_slice_baseChange hE w
  have hτ : leftFibrations (altSlice.forget (SSet.const (E.app _ w) : Δ[0] ⟶ Y)) :=
    altSlice.leftFibrations_forget _
  rw [← hlw, ← exists_isStronglyInitial_pullback_iff
    (MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ E hτ) hl]
  exact (exists_isStronglyInitial_iff_of_iso (pullbackLeftPullbackSndIso _ E f)).2
    (h.exists_isStronglyInitial_pullback hτ hi)

/-- A left fibration equivalent over the base to one with affine diagonal has affine diagonal. -/
theorem HasAffineDiagonal.of_isEquivalence [Quasicategory B] {p : W ⟶ B} {q : Y ⟶ B}
    (hp : leftFibrations p) (hq : leftFibrations q) {e : W ⟶ Y} (he : e ≫ q = p)
    (h : InfinityCat.IsEquivalence e) (hY : HasAffineDiagonal q) : HasAffineDiagonal p := by
  have := quasicategory_of_leftFibrations hq
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hp)
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hq)
  refine (hasAffineDiagonal_iff hp).2 ?_
  have hE := isEquivalence_pullback_map (π := p) (π' := q) (p := p) (p' := q) hq hp he h he h
  refine IsAffineMorphism.of_comp_isEquivalence ?_ hE
  rw [show pullback.diagonal p ≫ pullback.map p p q q e e (𝟙 B) (by simp [he]) (by simp [he]) =
    e ≫ pullback.diagonal q by
      refine pullback.hom_ext ?_ ?_ <;>
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
          pullback.diagonal_snd, pullback.diagonal_fst_assoc, pullback.diagonal_snd_assoc,
          Category.comp_id]]
  exact (isAffineMorphism_of_isEquivalence h).comp ((hasAffineDiagonal_iff hq).1 hY)

/-- **Affine diagonals are invariant under equivalences** of left fibrations over the base. -/
theorem HasAffineDiagonal.iff_of_isEquivalence [Quasicategory B] {p : W ⟶ B} {q : Y ⟶ B}
    (hp : leftFibrations p) (hq : leftFibrations q) {e : W ⟶ Y} (he : e ≫ q = p)
    (h : InfinityCat.IsEquivalence e) : HasAffineDiagonal p ↔ HasAffineDiagonal q := by
  refine ⟨fun hW => ?_, HasAffineDiagonal.of_isEquivalence hp hq he h⟩
  have := quasicategory_of_leftFibrations hp
  have := quasicategory_of_leftFibrations hq
  obtain ⟨-, g, hg, h₁, h₂⟩ := h.isEquivalenceOver (SSet.leftFibrations.isCoCartesianFibration hp)
    (SSet.leftFibrations.isCoCartesianFibration hq) he
  exact HasAffineDiagonal.of_isEquivalence hq hp hg
    ⟨inferInstance, inferInstance, e, (AreNaturallyEquivalentOver.areNaturallyEquivalent h₂).symm,
      (AreNaturallyEquivalentOver.areNaturallyEquivalent h₁).symm⟩ hW

end DerivedGeometry

end
