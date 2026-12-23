import Canon.TangleGeneral.Glued.Proofs.SectionsSlices
import Canon.TangleGeneral.Pointed.Proofs.Fibrewise

/-!
# Fibrations whose sections are their values at a point

Let `V` be a Kan fibration over a connected Kan complex `B`. If a section is determined, up to a
contractible choice, by its value at one vertex, then the sections trivialise the fibration. So then
maps from `B` to the fibre are determined by their values at the vertex as well.

## Main results

* `FurtherTheorems.NormalTangles.isWeakEquivalence_evalAt_fibre`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open TangleGeneral.Glued TangleGeneral.Pointed

noncomputable section

namespace FurtherTheorems.NormalTangles

variable {B V : SSet.{0}}

/-- **Sections trivialise a fibration over a connected base** if they are their values at one
vertex. -/
theorem isWeakEquivalence_uncurry_sectionSpaceι [SSet.KanComplex B] [Subsingleton (SSet.π₀ B)]
    (ε : V ⟶ B) [Fibration ε] (x : B _⦋0⦌) (h : Canon.IsWeakEquivalence (sectionEval ε x)) :
    Canon.IsWeakEquivalence (uncurry (sectionSpaceι ε)) := by
  have := kanComplex_sectionSpace ε
  have := HigherCat.fibration_fst B (sectionSpace ε)
  have hev : uncurry (sectionSpaceι ε) ≫ ε = fst B (sectionSpace ε) := by
    simpa using uncurry_sectionSpaceι_comp ε (𝟙 (sectionSpace ε))
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_of_hoFibres hev {x}
    (fun z ↦ ⟨x, rfl, Subsingleton.elim _ _⟩) ?_)
  intro r hr
  obtain rfl : x = r := hr.symm
  refine (isWeakEquivalence_fibreMap_iff hev _).2 ((HigherCat.Bridge.isWeakEquivalence_iff _).1 ?_)
  let j : sectionSpace ε ⟶ pullback (fst B (sectionSpace ε)) (SSet.const (X := Δ[0]) x) :=
    pullback.lift (lift (SSet.const x) (𝟙 _)) (SSet.stdSimplex.isTerminalObj₀.from _)
      (by rw [lift_fst, SSet.comp_const])
  have hj : j ≫ pullback.fst _ _ = lift (SSet.const x) (𝟙 _) := pullback.lift_fst _ _ _
  have : IsIso j := by
    refine ⟨pullback.fst _ _ ≫ snd _ _, by rw [← Category.assoc, hj, lift_snd],
      pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    · rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% hj, lift_fst,
        SSet.comp_const, SSet.comp_const, Category.id_comp, pullback.condition, SSet.comp_const]
    · rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% hj, lift_snd,
        Category.comp_id, Category.id_comp]
  refine (Canon.IsWeakEquivalence.comp_iff_right (f := j) (.of_isIso _)).1 ?_
  convert h using 1
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [j, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  rw [sectionEval, pullback.lift_fst, comp_evalAt]

/-- **If sections of a fibration over a connected base are their values at a vertex, so are maps to
the fibre.** -/
theorem isWeakEquivalence_evalAt_fibre [SSet.KanComplex B] [Subsingleton (SSet.π₀ B)]
    (ε : V ⟶ B) [Fibration ε] (x : B _⦋0⦌) (h : Canon.IsWeakEquivalence (sectionEval ε x)) :
    Canon.IsWeakEquivalence (SSet.evalAt (pullback ε (SSet.const (X := Δ[0]) x)) x) := by
  have hS := kanComplex_sectionSpace ε
  have := HigherCat.fibration_fst B (sectionSpace ε)
  have : Fibration (pullback.snd ε (SSet.const (X := Δ[0]) x)) := Canon.fibration_pullback_snd _ _
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := HigherCat.kanComplex_stdSimplex_zero
  have hF : SSet.KanComplex (pullback ε (SSet.const (X := Δ[0]) x)) :=
    isFibrant_of_fibration (pullback.snd ε (SSet.const (X := Δ[0]) x))
  have hev : uncurry (sectionSpaceι ε) ≫ ε = fst B (sectionSpace ε) := by
    simpa using uncurry_sectionSpaceι_comp ε (𝟙 (sectionSpace ε))
  have hm := isWeakEquivalence_sectionSpaceMap _ hev (isWeakEquivalence_uncurry_sectionSpaceι ε x h)
  -- maps to the sections are sections of the product
  obtain ⟨j, hj⟩ := exists_section_of_family (fst B (sectionSpace ε))
    (lift (fst B ((ihom B).obj (sectionSpace ε))) ((ihom.ev B).app (sectionSpace ε)))
    (lift_fst _ _)
  have : IsIso j := by
    refine ⟨sectionSpaceι _ ≫ (ihom B).map (snd _ _), ?_, ?_⟩
    · rw [← Category.assoc, ← uncurry_injective.eq_iff, uncurry_natural_right, hj, lift_snd,
        uncurry_eq, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    · refine (cancel_mono (sectionSpaceι _)).1 (uncurry_injective ?_)
      rw [Category.assoc, uncurry_natural_left, hj]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, whiskerLeft_fst, uncurry_sectionSpaceι_comp]
      · rw [Category.assoc, lift_snd, ← uncurry_eq, uncurry_natural_right, Category.id_comp]
  -- constant maps to the sections
  have hc : curry (snd B (sectionSpace ε)) ≫ j ≫ sectionSpaceMap _ hev = 𝟙 _ := by
    refine (cancel_mono (sectionSpaceι _)).1 (uncurry_injective ?_)
    rw [Category.assoc, Category.assoc, sectionSpaceMap_ι, ← Category.assoc, ← Category.assoc,
      uncurry_natural_right, Category.assoc, uncurry_natural_left, hj,
      comp_lift, whiskerLeft_fst, ← uncurry_eq, uncurry_curry, lift_fst_snd, Category.id_comp,
      Category.id_comp]
  have hc' : curry (snd B (sectionSpace ε)) ≫ SSet.evalAt (sectionSpace ε) x = 𝟙 _ := by
    rw [comp_evalAt, uncurry_curry, lift_snd]
  have hcw : Canon.IsWeakEquivalence (curry (snd B (sectionSpace ε))) := by
    refine (Canon.IsWeakEquivalence.comp_iff_left
      ((Canon.IsWeakEquivalence.of_isIso j).comp hm)).1 ?_
    rw [hc]
    exact .id _
  have he : Canon.IsWeakEquivalence (SSet.evalAt (sectionSpace ε) x) := by
    refine (Canon.IsWeakEquivalence.comp_iff_right hcw).1 ?_
    rw [hc']
    exact .id _
  have hn : (ihom B).map (sectionEval ε x) ≫ SSet.evalAt (pullback ε (SSet.const (X := Δ[0]) x)) x =
      SSet.evalAt (sectionSpace ε) x ≫ sectionEval ε x := by
    rw [comp_evalAt, uncurry_eq, ihom.ev_naturality]
    exact (Category.assoc _ _ _).symm
  exact (Canon.IsWeakEquivalence.comp_iff_right
    (CobordismLow.Local.isWeakEquivalence_ihom_map B h)).1 (hn ▸ he.comp h)

end FurtherTheorems.NormalTangles

end
