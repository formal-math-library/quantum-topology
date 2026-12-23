import Canon.Bridge.Proofs.InfinityCat.IndCompletion.CoconesOverValues
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.LocalObjects.HomotopyLifting
import Canon.Lemmas.InfinityCat.LocalObjects.OrthRetract
import Canon.Lemmas.InfinityCat.RightFibrationDeformation

/-!
# Orthogonality to slices along a fully faithful functor

For a fully faithful functor `f : C ⟶ D` and an object `z` of `C` the slice over `z` is a homotopy
retract, over `C` and in both directions, of the base change of the slice over `f z`.  So a map
over a diagram in `C` is orthogonal to the one slice exactly when over the image diagram it is
orthogonal to the other.

See more: Lurie, *Higher topos theory*, Remark 2.2.3.3 and Definition 5.5.4.1.

## Main results

* `InfinityCat.IsFullyFaithful.exists_inverse_slice`
* `InfinityCat.isOrth_comp_iff_of_isFullyFaithful`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {f : C ⟶ D}

/-- The slice over an object of the source of a fully faithful functor is homotopy equivalent, over
the source, to the base change of the slice over its value. -/
theorem IsFullyFaithful.exists_inverse_slice (hf : InfinityCat.IsFullyFaithful f) (z : C _⦋0⦌) :
    let π := altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)
    let π' := pullback.snd (altSliceOver.forget
      (SSet.yonedaEquiv.symm (f.app _ z) : Δ[0] ⟶ D)) f
    ∃ m g, m ≫ π' = π ∧ g ≫ π = π' ∧
      (∃ Φ, ι₀ ≫ Φ = m ≫ g ∧ ι₁ ≫ Φ = 𝟙 _ ∧ Φ ≫ π = fst _ _ ≫ π) ∧
        ∃ Ψ, ι₀ ≫ Ψ = g ≫ m ∧ ι₁ ≫ Ψ = 𝟙 _ ∧ Ψ ≫ π' = fst _ _ ≫ π' := by
  intro π π''
  let π' := altSliceOver.forget (SSet.yonedaEquiv.symm (f.app _ z) : Δ[0] ⟶ D)
  obtain ⟨μ, hμc, hμ, -⟩ := altSliceOver.exists_map (x := z) f rfl
  have sq := IsPullback.of_hasPullback π' f
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m, m ≫ pullback.fst π' f = μ ∧ m ≫ π'' = π :=
    ⟨pullback.lift μ π hμ, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨g, hg, hΦ, hΨ⟩ :=
    SSet.IsRightFibration_o.exists_inverse_over (isRightFibration_altSliceOver_forget z)
      ((isRightFibration_altSliceOver_forget (f.app _ z)).of_isPullback sq) m hm₂ fun b => by
    -- the fibres of the base change are those over the values
    let c : (Δ[0] : SSet.{u}) ⟶ C := SSet.const b
    have h₂ := (IsPullback.of_hasPullback π'' c).paste_horiz sq
    rw [show c ≫ f = SSet.const (f.app _ b) from SSet.const_comp _ _] at h₂
    let e' := h₂.isoIsPullback _ _ (IsPullback.of_hasPullback π' _)
    refine (HigherCat.isWeakEquivalence_of_isIso e'.hom).of_comp_right ?_
    convert isWeakEquivalence_map_fibre_altSliceOver f b z μ hμc hμ (isFullyFaithful_iff.1 hf b z)
      using 1
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_fst, pullback.lift_fst_assoc,
        pullback.lift_fst, Category.assoc, hm₁]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact ⟨m, g, hm₂, hg, hΦ, hΨ⟩

/-- A map over a diagram of a fully faithful source is orthogonal to the slice over a value exactly
when it is orthogonal to the slice over the object. -/
theorem isOrth_comp_iff_of_isFullyFaithful (hf : InfinityCat.IsFullyFaithful f) (z : C _⦋0⦌)
    {A W : SSet.{u}} (p : W ⟶ C) (i : A ⟶ W) [Mono i] :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm (f.app _ z) : Δ[0] ⟶ D)) (p ≫ f) i ↔
      IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)) p i := by
  have sq := IsPullback.of_hasPullback
    (altSliceOver.forget (SSet.yonedaEquiv.symm (f.app _ z) : Δ[0] ⟶ D)) f
  have hπ := LiftsHomotopiesFromOne.altSliceOver_forget z
  have hπ'' := (LiftsHomotopiesFromOne.altSliceOver_forget (f.app _ z)).of_isPullback sq
  obtain ⟨m, g, hm, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ := hf.exists_inverse_slice z
  obtain ⟨Φ', hΦ', hΦ'₀, hΦ'₁⟩ := exists_reverse_homotopy
    ((Export.isRightFibration_iff_o _).2 (isRightFibration_altSliceOver_forget z)) _ Φ hΦ
  obtain ⟨Ψ', hΨ', hΨ'₀, hΨ'₁⟩ := exists_reverse_homotopy
    ((Export.isRightFibration_iff_o _).2
      ((isRightFibration_altSliceOver_forget (f.app _ z)).of_isPullback sq)) _ Ψ hΨ
  rw [← isOrth_iff_of_isPullback sq]
  exact ⟨fun h => hπ.isOrth_of_retraction m g hm hg Φ' (hΦ'₀.trans hΦ₁) (hΦ'₁.trans hΦ₀) hΦ' h,
    fun h => hπ''.isOrth_of_retraction g m hg hm Ψ' (hΨ'₀.trans hΨ₁) (hΨ'₁.trans hΨ₀) hΨ' h⟩

end InfinityCat
