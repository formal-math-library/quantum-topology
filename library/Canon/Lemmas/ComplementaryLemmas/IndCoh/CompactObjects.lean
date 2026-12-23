import Canon.Algebra.PDG.GrothendieckGroup
import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick

/-!
# Two forms of compactness

In an additive category with coproducts, an object is compact in the sense that each map to a
coproduct factors through the coproduct of finitely many terms if and only if each such map is fixed
by a projection to finitely many terms.

## Main results

* `ComplementaryLemmas.isCompact_iff_factorsFiniteSums`
-/

universe w v u

open CategoryTheory Limits CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A compact object has its maps to coproducts fixed by projections to finitely many terms. -/
theorem factorsFiniteSums_of_isCompact {X : C} (hX : PDG.IsCompact.{w} X) :
    factorsFiniteSums.{w} C X := fun J Y _ f => by
  obtain ⟨s, c', hc', g, rfl⟩ := hX J Y (Cofan.mk (∐ Y) (Sigma.ι Y)) (coproductIsCoproduct Y) f
  refine ⟨s, (Category.assoc _ _ _).trans (congrArg (g ≫ ·) ?_)⟩
  refine Cofan.IsColimit.hom_ext hc' _ _ fun j => ?_
  rw [← Category.assoc, Cofan.IsColimit.fac]
  exact ι_sigmaRestrict_of_mem Y j.2

/-- An object is compact if its maps to coproducts are fixed by projections to finitely many
terms. -/
theorem isCompact_of_factorsFiniteSums [HasFiniteCoproducts C] {X : C}
    (hX : factorsFiniteSums.{w} C X) : PDG.IsCompact.{w} X := fun J Y c hc f => by
  have : HasCoproduct Y := ⟨⟨⟨c, hc⟩⟩⟩
  let e : c.pt ≅ ∐ Y := hc.coconePointUniqueUpToIso (coproductIsCoproduct Y)
  obtain ⟨s, hs⟩ := hX Y (f ≫ e.hom)
  let Y' : s → C := fun i => Y i
  refine ⟨s, Cofan.mk (∐ Y') (Sigma.ι Y'), coproductIsCoproduct Y',
    ∑ j : s, (f ≫ e.hom) ≫ sigmaProj Y j ≫ Sigma.ι Y' j, ?_⟩
  have he (j : J) : c.inj j ≫ e.hom = Sigma.ι Y j :=
    hc.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct Y) ⟨j⟩
  refine (cancel_mono e.hom).1 (Eq.trans ?_ hs)
  rw [Preadditive.sum_comp, Preadditive.sum_comp, sigmaRestrict, Preadditive.comp_sum,
    ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Sigma.ι Y' j ≫ Cofan.IsColimit.desc (coproductIsCoproduct Y') (fun i => c.inj i) =
      c.inj j := Cofan.IsColimit.fac (coproductIsCoproduct Y') (fun i => c.inj i) j
  simp only [Category.assoc]
  rw [reassoc_of% h, he]

/-- **Two forms of compactness** agree. -/
theorem isCompact_iff_factorsFiniteSums [HasFiniteCoproducts C] {X : C} :
    PDG.IsCompact.{w} X ↔ factorsFiniteSums.{w} C X :=
  ⟨factorsFiniteSums_of_isCompact, isCompact_of_factorsFiniteSums⟩

end ComplementaryLemmas
