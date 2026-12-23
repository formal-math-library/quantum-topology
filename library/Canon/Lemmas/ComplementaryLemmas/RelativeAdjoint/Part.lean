import Canon.InfinityCat.RelativeLeftAdjoint
import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# Adjunctions over a part of the base

An adjunction over a base restricts to the parts over a simplicial subset of the base.

## Main results

* `ComplementaryLemmas.isRelativeLeftAdjoint_part`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial InfinityCat

namespace ComplementaryLemmas

variable {S : SSet.{u}} {C D C' D' : SSet.QCat.{u}} {p : C.obj ⟶ S} {q : D.obj ⟶ S}

/-- A map over a map to a part of the base lifts to the preimage of the part. -/
theorem exists_lift_part {i : C' ⟶ C} {W : S.Subcomplex}
    (hi : ∀ {K : SSet.{u}} (f : K ⟶ C.obj), Subcomplex.range (f ≫ p) ≤ W → ∃ l, l ≫ i.hom = f)
    {X K : SSet.{u}} {r : X ⟶ S} (hr : Subcomplex.range r ≤ W) {f : X ⊗ K ⟶ C.obj}
    (hf : f ≫ p = fst X K ≫ r) : ∃ l, l ≫ i.hom = f :=
  hi f (hf ▸ fun _ _ ⟨x, hx⟩ => hr _ ⟨x.1, hx⟩)

/-- **An adjunction over a base restricts to the preimages of a part of the base.** -/
theorem isRelativeLeftAdjoint_part {F : C ⟶ D} {G : D ⟶ C} {adj : InfinityCat.Adjunction F G}
    (h : adj.IsOver p q) {i : C' ⟶ C} {j : D' ⟶ D} [Mono i.hom] [Mono j.hom] (W : S.Subcomplex)
    (hp : Subcomplex.range (i.hom ≫ p) ≤ W) (hq : Subcomplex.range (j.hom ≫ q) ≤ W)
    (hi : ∀ {K : SSet.{u}} (f : K ⟶ C.obj), Subcomplex.range (f ≫ p) ≤ W → ∃ l, l ≫ i.hom = f)
    (hj : ∀ {K : SSet.{u}} (f : K ⟶ D.obj), Subcomplex.range (f ≫ q) ≤ W → ∃ l, l ≫ j.hom = f)
    {F' : C' ⟶ D'} (hF : F'.hom ≫ j.hom = i.hom ≫ F.hom) {G' : D' ⟶ C'}
    (hG : G'.hom ≫ i.hom = j.hom ≫ G.hom) :
    IsRelativeLeftAdjoint (i.hom ≫ p) (j.hom ≫ q) G' F' := by
  obtain ⟨hFq, hGp, hu, hc, ⟨σ, hσ, hσ₂, hσ₀, hσ₁⟩, τ, hτ, hτ₂, hτ₀, hτ₁⟩ := id h
  obtain ⟨u, hu'⟩ := exists_lift_part hi hp (f := i.hom ▷ Δ[1] ≫ adj.unit)
    (by rw [Category.assoc, hu, whiskerRight_fst_assoc])
  obtain ⟨c, hc'⟩ := exists_lift_part hj hq (f := j.hom ▷ Δ[1] ≫ adj.counit)
    (by rw [Category.assoc, hc, whiskerRight_fst_assoc])
  obtain ⟨s, hs⟩ := exists_lift_part hj hp (f := i.hom ▷ Δ[2] ≫ σ)
    (by rw [Category.assoc, hσ, whiskerRight_fst_assoc])
  obtain ⟨t, ht⟩ := exists_lift_part hi hq (f := j.hom ▷ Δ[2] ≫ τ)
    (by rw [Category.assoc, hτ, whiskerRight_fst_assoc])
  refine ⟨by rw [← Category.assoc, hG, Category.assoc, hGp],
    by rw [← Category.assoc, hF, Category.assoc, hFq],
    { unit := u
      counit := c
      ι₀_unit := ?_
      ι₁_unit := ?_
      ι₀_counit := ?_
      ι₁_counit := ?_
      left_triangle := ⟨s, ?_, ?_, ?_⟩
      right_triangle := ⟨t, ?_, ?_, ?_⟩ }, ?_⟩
  · rw [← cancel_mono i.hom, Category.assoc, hu', ι₀_comp_assoc, adj.ι₀_unit, Category.comp_id,
      Category.id_comp]
  · rw [← cancel_mono i.hom, Category.assoc, hu', ι₁_comp_assoc, adj.ι₁_unit, Category.assoc, hG,
      reassoc_of% hF]
  · rw [← cancel_mono j.hom, Category.assoc, hc', ι₀_comp_assoc, adj.ι₀_counit, Category.assoc, hF,
      reassoc_of% hG]
  · rw [← cancel_mono j.hom, Category.assoc, hc', ι₁_comp_assoc, adj.ι₁_counit, Category.comp_id,
      Category.id_comp]
  · rw [← cancel_mono j.hom, Category.assoc, hs, whisker_exchange_assoc, hσ₂, Category.assoc, hF,
      reassoc_of% hu']
  · rw [← cancel_mono j.hom, Category.assoc, hs, whisker_exchange_assoc, hσ₀, Category.assoc, hc',
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hF]
  · rw [← cancel_mono j.hom, Category.assoc, hs, whisker_exchange_assoc, hσ₁,
      whiskerRight_fst_assoc, Category.assoc, hF]
  · rw [← cancel_mono i.hom, Category.assoc, ht, whisker_exchange_assoc, hτ₂, Category.assoc, hu',
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hG]
  · rw [← cancel_mono i.hom, Category.assoc, ht, whisker_exchange_assoc, hτ₀, Category.assoc, hG,
      reassoc_of% hc']
  · rw [← cancel_mono i.hom, Category.assoc, ht, whisker_exchange_assoc, hτ₁,
      whiskerRight_fst_assoc, Category.assoc, hG]
  · rw [reassoc_of% hu', hu, whiskerRight_fst_assoc]

end ComplementaryLemmas
