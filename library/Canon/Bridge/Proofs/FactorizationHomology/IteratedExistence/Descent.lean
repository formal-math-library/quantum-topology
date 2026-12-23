import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.SectionEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.VerticalData
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Localisation

/-!
# Descent of sections along a projection with final contractible fibres

If in the collage of `q : C ⥤ B` the arrows to the images are vertical data, a section on `C`
that inverts the class extends to the collage, left extended and inverting these arrows, and so
is equivalent to the pullback of its restriction to `B`, which inverts the images of the arrows
that the section inverts.

## Main results

* `Canon.NerveSection.exists_descent`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst)

universe u

namespace Canon.NerveSection

variable {I C B : Type} [SmallCategory I] [SmallCategory C] [SmallCategory B] {F : I ⥤ SSet.{u}}

/-- A section which inverts the vertical class descends along the projection. -/
theorem exists_descent (hF : ∀ i, SSet.Quasicategory (F.obj i)) {q : C ⥤ B} {G : B ⥤ I}
    {W : MorphismProperty C}
    (hV : IsVerticalData (FunctorCollage.inclLeft q) (FunctorCollage.vertical q W))
    {s : NerveSection (nerveMap (q ⋙ G)) F}
    (hs : ∀ e : ComposableArrows C 1, W e.hom →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e))) :
    ∃ a : NerveSection (nerveMap G) F,
      (s.IsEquivalentTo fun {_} x ↦ (a.pullback (nerveMap q)).app x) ∧
        ∀ {c c' : C} (f : c ⟶ c'),
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.arrowValue f)) →
            SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (a.arrowValue (q.map f))) := by
  let D := toTarget q ⋙ G
  let t₀ : NerveSection (nerveMap (FunctorCollage.inclLeft q) ≫ nerveMap D) F :=
    { app := fun {m} x ↦ s.app x, compat := fun {m m'} g x ↦ s.compat g x }
  have h₀ : InvertsArrows (FunctorCollage.vertical q W)
      (nerveMap (FunctorCollage.inclLeft q)) t₀ := fun e he ↦ hs e he
  obtain ⟨t, ht, htl⟩ := hV.exists_extension hF FunctorCollage.injective_inclLeft_obj t₀ h₀
  have hlow : InvertsArrows (FunctorCollage.vertical q W) (nerveMap (FunctorCollage.inclLeft q))
      (t.pullback (nerveMap (FunctorCollage.inclLeft q))) := fun e he ↦
    SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) (eq_of_heq (htl e)).symm (h₀ e he)
  have hall := hV.invertsArrows hF ht hlow
  let a : NerveSection (nerveMap G) F :=
    { app := fun {m} x ↦ t.app ((nerveMap (FunctorCollage.inclRight q)).app m x)
      compat := fun {m m'} g x ↦
        (t.pullback (nerveMap (FunctorCollage.inclRight q))).compat g x }
  have hunit : ∀ c,
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue ((FunctorCollage.unit q).app c))) :=
    fun c ↦ hall (ComposableArrows.mk₁ ((FunctorCollage.unit q).app c)) ⟨rfl, rfl⟩
  have hedge : ∀ {c c' : C} (f : c ⟶ c'),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.arrowValue f)) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (a.arrowValue (q.map f))) := fun {c c'} f hf ↦ by
    let u := (FunctorCollage.unit q).app
    let L := FunctorCollage.inclLeft q
    let R := FunctorCollage.inclRight q
    have hl : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue (L.map f))) := by
      have e : (nerveMap L).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
          ComposableArrows.mk₁ (L.map f) := ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm
      have hw : SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
          (t₀.app (m := op ⦋1⦌) (ComposableArrows.mk₁ f))) := hf
      exact isEquivalenceEdge_app_congr (s := t) e (SSet.isEquivalenceEdge_of_edge_eq
        (e := SSet.Edge.mk' _) (eq_of_heq (htl (m := op ⦋1⦌) (ComposableArrows.mk₁ f))).symm hw)
    have hcomp :
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue (u c ≫ R.map (q.map f)))) := by
      rw [show u c ≫ R.map (q.map f) = L.map f ≫ u c' from
        ((FunctorCollage.unit q).naturality f).symm]
      exact (isEquivalenceEdge_comp_iff_of_right hF t (L.map f) (u c') (hunit c')).1
        (SSet.isEquivalenceEdge_mk'_app hl (F.map (D.map (u c'))))
    have hr := (isEquivalenceEdge_comp_iff_of_left hF t (u c) (R.map (q.map f)) (hunit c)).2 hcomp
    have e : (nerveMap R).app (op ⦋1⦌) (ComposableArrows.mk₁ (q.map f)) =
        ComposableArrows.mk₁ (R.map (q.map f)) := ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact isEquivalenceEdge_app_congr (s := t) e.symm hr
  refine ⟨a, t.isEquivalentTo_of_natTrans (FunctorCollage.unit q) (G₀ := q ⋙ G) ?_
    hunit s (fun x ↦ (htl x).symm) _ fun _ ↦ HEq.rfl, hedge⟩
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, c⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, c⟩ ⟨l, c'⟩ ⟨h, f⟩
    match i, l with
    | 0, 0 =>
      refine heq_of_eq ?_
      show G.map ((toTarget q).map (𝟙 _ ≫ (FunctorCollage.inclLeft q).map f)) = G.map (q.map f)
      rw [Category.id_comp]
      rfl
    | 0, 1 =>
      refine heq_of_eq ?_
      show G.map ((toTarget q).map ((FunctorCollage.unit q).app c ≫
        (FunctorCollage.inclRight q).map (q.map f))) = G.map (q.map f)
      rw [FunctorCollage.unit_comp]
      exact congrArg G.map (Category.id_comp (q.map f))
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 =>
      refine heq_of_eq ?_
      show G.map ((toTarget q).map (𝟙 _ ≫ (FunctorCollage.inclRight q).map (q.map f))) = _
      rw [Category.id_comp]
      rfl

end Canon.NerveSection
