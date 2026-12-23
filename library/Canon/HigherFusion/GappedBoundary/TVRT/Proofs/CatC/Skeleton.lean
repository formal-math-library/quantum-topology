/-
Skeletons of displayed categories.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.GlueObjects
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexEquiv

/-!
# Skeletons of displayed categories

Every displayed category is equivalent to one in which isomorphic objects are equal, and
equivalences of such categories are isomorphisms.

## Main results

* `FurtherProofs.CatC.Displayed.exists_isSkeletal`
* `FurtherProofs.CatC.Displayed.IsEquiv.isIso`
-/

open CategoryTheory HigherCat

noncomputable section

namespace FurtherProofs.CatC.Displayed

variable {m : SegalGamma} {P : Type} [Preorder P] {V V' : Displayed m P}

/-- The chosen object in the isomorphism class of an object. -/
private def representative {i : P} {k : SegalGamma} {r : m ⟶ k} (x : V.Fib i r) : V.Fib i r :=
  (Quotient.mk (isIsomorphicSetoid (V.Fib i r)) x).out

private theorem nonempty_representative_iso {i : P} {k : SegalGamma} {r : m ⟶ k} (x : V.Fib i r) :
    Nonempty (representative x ≅ x) :=
  Quotient.mk_out (s := isIsomorphicSetoid (V.Fib i r)) x

private theorem representative_eq {i : P} {k : SegalGamma} {r : m ⟶ k} {x y : V.Fib i r}
    (h : Nonempty (x ≅ y)) : representative x = representative y :=
  congrArg Quotient.out (Quotient.sound (s := isIsomorphicSetoid (V.Fib i r)) h)

/-- The chosen objects with all morphisms between them. -/
private def skeleton (V : Displayed m P) : Displayed m P where
  Ob i _ r := {x : V.Fib i r // representative x = x}
  Hom h _ _ _ g x y := V.Hom h g x.1 y.1
  id x := V.id x.1
  comp a b := V.comp a b
  scal x z := V.scal x.1 z
  id_comp a := V.id_comp a
  comp_id a := V.comp_id a
  assoc a b c := V.assoc a b c

/-- Every displayed category is equivalent to a skeletal one. -/
theorem exists_isSkeletal (V : Displayed m P) :
    ∃ (V' : Displayed m P) (F : V' ⟶ V), IsEquiv F ∧ V'.IsSkeletal := by
  refine ⟨skeleton V, ⟨fun x => x.1, fun a => a, fun _ => rfl, fun _ _ => rfl⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact Function.bijective_id
  · exact fun y => ⟨⟨representative y, representative_eq (nonempty_representative_iso y)⟩,
      nonempty_representative_iso y⟩
  · exact fun _ _ => rfl
  · rintro i k r x y ⟨e⟩
    exact Subtype.ext (x.2.symm.trans ((representative_eq (x := x.1) (y := y.1)
      ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩).trans y.2))

/-- The functors of an equivalence are fully faithful. -/
theorem IsEquiv.nonempty_fullyFaithful {F : V ⟶ V'} (hF : IsEquiv F) (i : P) {k : SegalGamma}
    (r : m ⟶ k) : Nonempty (Map.fib F i r).FullyFaithful :=
  (Functor.FullyFaithful.nonempty_iff_map_bijective _).2 fun _ _ => hF.bijective

/-- Equivalences of skeletal displayed categories are isomorphisms. -/
theorem IsEquiv.isIso {F : V ⟶ V'} (hF : IsEquiv F) (hV : V.IsSkeletal) (hV' : V'.IsSkeletal) :
    IsIso F := by
  refine isIso_of_bijective F (fun {i k r} => ⟨fun x y h => hV ?_, fun y => ?_⟩) hF.bijective
  · obtain ⟨h'⟩ := hF.nonempty_fullyFaithful i r
    exact ⟨h'.preimageIso (eqToIso h)⟩
  · obtain ⟨x, hx⟩ := hF.exists_iso y
    exact ⟨x, hV' hx⟩

end FurtherProofs.CatC.Displayed
