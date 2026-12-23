import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectingCriterion
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.IndCompletionRetract
import Canon.Lemmas.InfinityCat.Stable.OrthogonalDetects
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.StablePushouts

/-!
# Compact generators of a stable ∞-category exhibit an Ind-completion

Let `A` be stable and cocomplete and `f : C ⟶ A` a right exact fully faithful functor of stable
∞-categories with compact values, such that only zero objects receive no nonzero map from its
values.  Then `f` exhibits `A` as the Ind-completion of `C`, and if idempotents of `C` split, the
compact objects of `A` are the objects equivalent to values of `f`.

See more: Lurie, *Higher topos theory*, Proposition 5.3.5.11 and Lemma 5.4.2.4; Lurie, *Higher
algebra*, Section 1.1.3.

## Main results

* `InfinityCat.isIndCompletion_of_stable`: the criterion.
* `InfinityCat.exists_iso_app_of_retract`: retracts of values are values.
* `InfinityCat.IsIndCompletion.isCardinalCompact_iff`: the compact objects.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite
open scoped Cardinal

namespace InfinityCat

variable {C A : SSet.{u}} [Quasicategory C] [Quasicategory A] {f : C ⟶ A}

/-- **Compact generators of a stable ∞-category exhibit an Ind-completion.** -/
theorem isIndCompletion_of_stable (hC : IsStableCategory C) (hA : IsStableCategory A)
    (hcolim : ∀ K : SSet.{u}, (∀ d, Small.{w} (K.obj d)) → HasColimitsOfShape K A)
    (hfill : HasSmallFillers.{w} A) (hf : Quasicategory.IsFullyFaithful f)
    (hfe : SSet.IsRightExact f) (hcpt : ∀ a, SSet.IsCardinalCompact.{w} ℵ₀ (f.app _ a))
    (T : Set (C _⦋0⦌)) [Small.{w} T] (hT : ∀ a, ∃ t ∈ T, Nonempty (hoObj a ≅ hoObj t))
    (horth : ∀ Z : A _⦋0⦌, (∀ a, Subsingleton (hoObj (f.app _ a) ⟶ hoObj Z)) →
      IsZeroVertex A Z) :
    IsIndCompletion.{w} f := by
  have hfin : ∀ N : SSet.{u}, HasCardinalLT (Σ n, N.nonDegenerate n) (ℵ₀ : Cardinal.{w}) →
      N.Finite := fun N hN => by
    have := (hasCardinalLT_aleph0_iff _).1 hN
    exact ⟨Finite.of_surjective (fun p : Σ n, N.nonDegenerate n => SSet.N.mk p.2.1 p.2.2)
      fun x => ⟨⟨x.dim, x.simplex, x.nonDegenerate⟩, rfl⟩⟩
  have hT' : ∀ a, ∃ t ∈ T, Nonempty (hoObj (f.app _ a) ≅ hoObj (f.app _ t)) := fun a => by
    obtain ⟨t, ht, ⟨i⟩⟩ := hT a
    exact ⟨t, ht, ⟨(hoFunctor.map f).toFunctor.mapIso i⟩⟩
  refine isIndCompletion_of_detecting hcolim hfill (isFullyFaithful_iff.2 hf) hcpt T hT'
    (fun N hN => have := hfin N hN
      hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hC) N)
    (fun N hN => have := hfin N hN
      fun h x hh => (isRightExact_iff_isColimitCocone f).1 hfe N h x hh)
    (detectsInvertible_of_orthogonal hA _ fun Z hZ => horth Z fun a => ?_)
  obtain ⟨t, ht, ⟨i⟩⟩ := hT' a
  have := hZ _ ⟨t, ht, rfl⟩
  exact (Equiv.subsingleton_congr (i.homFromEquiv)).2 this

/-- A retract of a value of a fully faithful functor out of a category with split idempotents is
isomorphic to a value. -/
theorem exists_iso_obj_of_retract {D E : Type*} [Category D] [Category E] [IsIdempotentComplete D]
    (F : D ⥤ E) [F.Faithful] {a : D} {x : E} (r : Retract x (F.obj a)) {p : a ⟶ a}
    (hp : F.map p = r.r ≫ r.i) : ∃ c, Nonempty (F.obj c ≅ x) := by
  have hpp : p ≫ p = p := F.map_injective (by
    rw [F.map_comp, hp, Category.assoc, r.retract_assoc])
  obtain ⟨c, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split a p hpp
  refine ⟨c, ⟨{ hom := F.map i ≫ r.r, inv := r.i ≫ F.map q,
                hom_inv_id := ?_, inv_hom_id := ?_ }⟩⟩
  · rw [Category.assoc, ← Category.assoc r.r, ← hp, ← hqi, F.map_comp, Category.assoc,
      ← Category.assoc (F.map i), ← F.map_comp, ← F.map_comp, hiq, Category.id_comp, F.map_id]
  · rw [Category.assoc, ← Category.assoc (F.map q), ← F.map_comp, hqi, hp, Category.assoc,
      r.retract_assoc, r.retract]

/-- If idempotents of the source of a fully faithful functor split, a retract of a value in the
homotopy category is equivalent to a value. -/
theorem exists_iso_app_of_retract
    [IsIdempotentComplete (hoFunctor.obj C)] (hf : Quasicategory.IsFullyFaithful f)
    {x : A _⦋0⦌} {a : C _⦋0⦌} (r : Retract (hoObj x) (hoObj (f.app _ a))) :
    ∃ c, Nonempty (hoObj (f.app _ c) ≅ hoObj x) := by
  let Q : Set (A _⦋0⦌) := {d | ∃ (c : C _⦋0⦌) (e : Edge (f.app _ c) d), IsInvertibleEdge e}
  have := quasicategory_fullSubcomplex (X := A) Q
  obtain ⟨g, hg, -, -, G, hG, -⟩ :=
    exists_isEquivalence_lift (C := C) (A := A) (isFullyFaithful_iff.2 hf)
  have : Quasicategory ((fullSubcomplex A Q : SSet.{u})) := this
  obtain ⟨η⟩ := AreNaturallyEquivalent.nonempty_iso_hoFunctor (X := C) (Y := C) hG
  have : (hoFunctor.map (𝟙 C)).toFunctor.Faithful := by
    rw [hoFunctor.map_id]
    exact inferInstanceAs (Functor.id _).Faithful
  have : ((hoFunctor.map g).toFunctor ⋙ (hoFunctor.map G).toFunctor).Faithful := by
    have := Functor.Faithful.of_iso η
    rwa [Functor.map_comp] at this
  have hgF : (hoFunctor.map g).toFunctor.Faithful :=
    Functor.Faithful.of_comp (hoFunctor.map g).toFunctor (hoFunctor.map G).toFunctor
  have hιF : (hoFunctor.map (fullSubcomplex A Q).ι).toFunctor.Faithful :=
    faithful_mapHomotopyCategory_ι (C := A) Q
  have : (hoFunctor.map f).toFunctor.Faithful := by
    rw [← hg, Functor.map_comp]
    exact Functor.Faithful.comp (hoFunctor.map g).toFunctor
      (hoFunctor.map (fullSubcomplex A Q).ι).toFunctor
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (r.r ≫ r.i)
  obtain ⟨p, hp⟩ := exists_homMk_map_eq_of_isFullyFaithful hf e
  obtain ⟨c, hc⟩ := exists_iso_obj_of_retract (hoFunctor.map f).toFunctor (a := hoObj a) r
    (p := Truncated.HomotopyCategory.homMk p.toTruncated) (hp.trans he)
  exact ⟨c.as.as, hc⟩

omit [Quasicategory C] [Quasicategory A] in
/-- **The compact objects of an Ind-completion** of a category with split idempotents are the
objects equivalent to values. -/
theorem IsIndCompletion.isCardinalCompact_iff [IsIdempotentComplete (hoFunctor.obj C)]
    (hf : IsIndCompletion.{w} f) (x : A _⦋0⦌) :
    SSet.IsCardinalCompact.{w} ℵ₀ x ↔ ∃ a, Nonempty (hoObj (f.app _ a) ≅ hoObj x) := by
  obtain ⟨_, _, _, hff, hcpt, _⟩ := id hf
  refine ⟨fun hx => ?_, fun ⟨a, ⟨i⟩⟩ =>
    isCardinalCompact_of_retract ⟨i.inv, i.hom, i.inv_hom_id⟩ (hcpt a)⟩
  obtain ⟨a, ⟨r⟩⟩ := hf.exists_retract hx
  exact exists_iso_app_of_retract hff r

end InfinityCat
