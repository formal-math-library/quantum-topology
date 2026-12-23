/-
Figures of tagged colours without their invisible parts.
-/
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.Erasure.Tagged

/-!
# Erasing the invisible parts of a figure

A coupon of tagged colours is kept when no leg of it is invisible.  A figure is pure when every
ribbon is either visible or invisible and every coupon that is not kept has only invisible legs
and is canonical.  The erased figure has the visible ribbons and the kept coupons, with the tags
forgotten; erasing commutes with unions, maps and images.

## Main definitions

* `FieldTheoryResults.RTDefect.Tagged.IsKept`, `FieldTheoryResults.RTDefect.Tagged.IsPureArrow`,
  `FieldTheoryResults.RTDefect.Tagged.IsTag`: the conditions on coupons and colours.
* `FieldTheoryResults.RTDefect.Tagged.eraseSpace`, `FieldTheoryResults.RTDefect.Tagged.eraseFigure`: the erased
  figures in space and in a manifold.
* `FieldTheoryResults.RTDefect.Tagged.IsPureSpace`, `FieldTheoryResults.RTDefect.Tagged.IsPureFigure`: purity.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open LatticeConjectures.Skein (mapFigure mapSpaceFigure)
open RibbonSkein
open scoped Manifold

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect.Tagged

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The colour of a ribbon is visible or invisible, not both. -/
def IsTag (a : Tagged C) : Prop :=
  a.invisible = !a.visible

/-- The coupon has no invisible leg. -/
def IsKept (w : Arrow (Tagged C)) : Prop :=
  w.left.invisible = false ∧ w.right.invisible = false

/-- The coupon is kept or is canonical with invisible legs alone. -/
def IsPureArrow (w : Arrow (Tagged C)) : Prop :=
  IsKept w ∨ w.left.visible = false ∧ w.right.visible = false ∧ Respects w.hom

/-- The visible ribbons and the kept coupons of a figure in space. -/
def keptSpace (T : Figure (Tagged C)) : Figure (Tagged C) :=
  ({z ∈ T.1 | z.2.2.2.visible = true}, {w ∈ T.2 | IsKept w.2})

/-- A figure in space without its invisible parts, with the tags forgotten. -/
def eraseSpace (T : Figure (Tagged C)) : Figure C :=
  mapSpaceFigure forget (keptSpace T)

/-- The colours of a figure in space are pure. -/
def IsPureSpace (T : Figure (Tagged C)) : Prop :=
  (∀ z ∈ T.1, IsTag z.2.2.2) ∧ ∀ w ∈ T.2, IsPureArrow w.2

/-- The parts of a pure figure are pure. -/
theorem IsPureSpace.mono {T T' : Figure (Tagged C)} (h : IsPureSpace T) (hle : T' ≤ T) :
    IsPureSpace T' :=
  ⟨fun z hz => h.1 z (hle.1 hz), fun w hw => h.2 w (hle.2 hw)⟩

/-- A figure is pure when a moved one is. -/
theorem IsPureSpace.of_map {T : Figure (Tagged C)} {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : IsPureSpace (T.map g)) : IsPureSpace T :=
  ⟨fun z hz => h.1 (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2) ⟨z, hz, rfl⟩, fun w hw => h.2 (g ∘ w.1, w.2) ⟨w, hw, rfl⟩⟩

/-- Erasing keeps unions. -/
theorem eraseSpace_sup (T T' : Figure (Tagged C)) :
    eraseSpace (T ⊔ T') = eraseSpace T ⊔ eraseSpace T' :=
  (congrArg (mapSpaceFigure forget) (Prod.ext (sep_union ..) (sep_union ..) :
    keptSpace (T ⊔ T') = keptSpace T ⊔ keptSpace T')).trans
      (LatticeConjectures.Skein.mapSpaceFigure_sup forget _ _)

/-- Erasing commutes with maps of space. -/
theorem eraseSpace_map (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure (Tagged C)) :
    eraseSpace (T.map g) = (eraseSpace T).map g := by
  refine Eq.trans (congrArg (mapSpaceFigure forget) ?_)
    (LatticeConjectures.Skein.mapSpaceFigure_map forget g (keptSpace T))
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · exact ⟨fun ⟨⟨y, hy, e⟩, h⟩ => ⟨y, ⟨hy, by subst e; exact h⟩, e⟩,
      fun ⟨y, ⟨hy, h⟩, e⟩ => ⟨⟨y, hy, e⟩, by subst e; exact h⟩⟩
  · exact ⟨fun ⟨⟨y, hy, e⟩, h⟩ => ⟨y, ⟨hy, by subst e; exact h⟩, e⟩,
      fun ⟨y, ⟨hy, h⟩, e⟩ => ⟨⟨y, hy, e⟩, by subst e; exact h⟩⟩

/-- Erasing keeps unions of families. -/
theorem eraseSpace_iSup {ι : Sort*} (T : ι → Figure (Tagged C)) :
    eraseSpace (⨆ i, T i) = ⨆ i, eraseSpace (T i) := by
  refine (congrArg (mapSpaceFigure forget) (?_ : _ = ⨆ i, keptSpace (T i))).trans
    (LatticeConjectures.Skein.mapSpaceFigure_iSup forget _)
  refine Prod.ext ?_ ?_ <;> simp only [keptSpace, Prod.fst_iSup, Prod.snd_iSup, iSup_eq_iUnion] <;>
    ext z <;> simp only [mem_ofPred_eq, mem_iUnion] <;> exact exists_and_right.symm

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The visible ribbons and the kept coupons of a figure in a manifold. -/
def keptFigure (T : ManifoldFigure (Tagged C) I M) : ManifoldFigure (Tagged C) I M :=
  ({z ∈ T.1 | z.2.2.2.visible = true}, {w ∈ T.2 | IsKept w.2})

/-- A figure in a manifold without its invisible parts, with the tags forgotten. -/
def eraseFigure (T : ManifoldFigure (Tagged C) I M) : ManifoldFigure C I M :=
  mapFigure forget (keptFigure T)

/-- The colours of a figure in a manifold are pure. -/
def IsPureFigure (T : ManifoldFigure (Tagged C) I M) : Prop :=
  (∀ z ∈ T.1, IsTag z.2.2.2) ∧ ∀ w ∈ T.2, IsPureArrow w.2

/-- The erasing of an image is the image of the erasing. -/
theorem eraseFigure_image (ψ : ℝ × ℝ × ℝ → M) (T : Figure (Tagged C)) :
    eraseFigure (Figure.image I ψ T) = Figure.image I ψ (eraseSpace T) := by
  refine Eq.trans (congrArg (mapFigure forget) ?_)
    (LatticeConjectures.Skein.mapFigure_image forget ψ (keptSpace T))
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · exact ⟨fun ⟨⟨y, hy, e⟩, h⟩ => ⟨y, ⟨hy, by subst e; exact h⟩, e⟩,
      fun ⟨y, ⟨hy, h⟩, e⟩ => ⟨⟨y, hy, e⟩, by subst e; exact h⟩⟩
  · exact ⟨fun ⟨⟨y, hy, e, hs⟩, h⟩ => ⟨y, ⟨hy, e ▸ h⟩, e, hs⟩,
      fun ⟨y, ⟨hy, h⟩, e, hs⟩ => ⟨⟨y, hy, e, hs⟩, e.symm ▸ h⟩⟩

end Manifold

end FieldTheoryResults.RTDefect.Tagged

end
