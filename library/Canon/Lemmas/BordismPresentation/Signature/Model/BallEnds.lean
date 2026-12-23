/-
Ends glued of balls along discs have the extension property.
-/
import Canon.Bordism.SignatureCircle
import Canon.Lemmas.BordismPresentation.Signature.Model.GoodCells
import Canon.Lemmas.BordismPresentation.Signature.Model.GoodTietze
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Ends bounded by balls

A bounding 3-manifold glued of two with the extension property along a bounding surface which has
it, and a product over such a surface, has the extension property.  So a 2-cell is good at an end
which is the identity of the circle, a pair of pants, a disc, or two of these composed at the
circle.

## Main results

* `tietzeExtension_of_isGluing`, `tietzeExtension_of_isProductOver`.
* `tietzeExtension_of_isDiscBounded`, `tietzeExtension_hom_id`, `tietzeExtension_hom_comp`.
* `isTargetGoodCell_of_tietzeExtension`, `isSourceGoodCell_of_tietzeExtension`.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology CategoryTheory Bicategory BordismB BordismB.CSig Bordism
open Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid

noncomputable section

namespace BordismPresentation.Signature

/-- A space with the extension property has a point. -/
theorem nonempty_of_tietzeExtension (Y : Type) [TopologicalSpace Y] [TietzeExtension.{0, 0} Y] :
    Nonempty Y := by
  obtain ⟨g, -⟩ := ContinuousMap.exists_restrict_eq (X := PUnit.{1}) isClosed_empty
    (⟨fun p => p.2.elim, continuous_of_discreteTopology⟩ : C((∅ : Set PUnit.{1}), Y))
  exact ⟨g PUnit.unit⟩

variable {A B C : Obj}

/-- Two bounding 3-manifolds with the extension property glued along a bounding surface with the
extension property give one with the extension property. -/
theorem tietzeExtension_of_isGluing {f : CSig.Hom A B} {g : CSig.Hom B C} {h : CSig.Hom A C}
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hh : f.IsGluing g h a₁ a₂ k₁ k₂) [TietzeExtension.{0, 0} f.bounding.carrier]
    [TietzeExtension.{0, 0} g.bounding.carrier] [TietzeExtension.{0, 0} B.bounding.carrier] :
    TietzeExtension.{0, 0} h.bounding.carrier := by
  obtain ⟨-, hl, -, -, -, -⟩ := hh
  let _ : TopologicalSpace.MetrizableSpace h.bounding.carrier :=
    Manifold.metrizableSpace ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) h.bounding.carrier
  let _ : MetricSpace h.bounding.carrier :=
    TopologicalSpace.metrizableSpaceMetric h.bounding.carrier
  have := nonempty_of_tietzeExtension f.bounding.carrier
  have := nonempty_of_tietzeExtension g.bounding.carrier
  have e₁ : IsClosedEmbedding k₁ := hl.1.1.isClosedEmbedding hl.2.1.1
  have e₂ : IsClosedEmbedding k₂ := hl.1.2.isClosedEmbedding hl.2.1.2
  have hcb : Continuous fun y : B.bounding.carrier => f.boundaryIncl (f.inclOut y) :=
    (Hom.continuous_incl f).2.comp (Hom.continuous_incl f).1.2.2
  have hib : Injective fun y : B.bounding.carrier => f.boundaryIncl (f.inclOut y) :=
    fun y y' h => by
      obtain ⟨G, c₁, c₂, c, hG, hC, -, -⟩ := f.isClosedUp
      exact hC.injective_right (congrArg Prod.snd (f.bounding.injective_targetCollar h))
  have e₀ : IsClosedEmbedding (k₁ ∘ fun y : B.bounding.carrier => f.boundaryIncl (f.inclOut y)) :=
    e₁.comp (hcb.isClosedEmbedding hib)
  have hPQ : range k₁ ∩ range k₂ =
      range (k₁ ∘ fun y : B.bounding.carrier => f.boundaryIncl (f.inclOut y)) := by
    ext z
    constructor
    · rintro ⟨⟨a, rfl⟩, b, hb⟩
      obtain ⟨y, hy, -⟩ := (hl.2.2.1.2 a b).1 hb.symm
      exact ⟨y, congrArg k₁ hy.symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨mem_range_self _, _, ((hl.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩).symm⟩
  have hd : ∀ z : h.bounding.carrier, (z ∈ range k₁ ↔
      Metric.infDist z (range k₁) - Metric.infDist z (range k₂) ≤ 0) ∧ (z ∈ range k₂ ↔
      0 ≤ Metric.infDist z (range k₁) - Metric.infDist z (range k₂)) := fun z => by
    have h₁ := e₁.isClosed_range.mem_iff_infDist_zero (range_nonempty k₁) (x := z)
    have h₂ := e₂.isClosed_range.mem_iff_infDist_zero (range_nonempty k₂) (x := z)
    have n₁ : 0 ≤ Metric.infDist z (range k₁) := Metric.infDist_nonneg
    have n₂ : 0 ≤ Metric.infDist z (range k₂) := Metric.infDist_nonneg
    rcases hl.2.2.1.1.ge (mem_univ z) with hz | hz
    · have hz' := h₁.1 hz
      refine ⟨iff_of_true hz (by linarith), h₂.trans ⟨fun h => by linarith, fun h => ?_⟩⟩
      linarith
    · have hz' := h₂.1 hz
      refine ⟨h₁.trans ⟨fun h => by linarith, fun h => ?_⟩, iff_of_true hz (by linarith)⟩
      linarith
  have : TietzeExtension.{0, 0} (range k₁) :=
    TietzeExtension.of_homeo e₁.isEmbedding.toHomeomorph.symm
  have : TietzeExtension.{0, 0} (range k₂) :=
    TietzeExtension.of_homeo e₂.isEmbedding.toHomeomorph.symm
  have : TietzeExtension.{0, 0} ↥(range k₁ ∩ range k₂) :=
    TietzeExtension.of_homeo ((Homeomorph.setCongr hPQ).trans e₀.isEmbedding.toHomeomorph.symm)
  exact tietzeExtension_of_union (P := range k₁) (Q := range k₂)
    ⟨fun z => Metric.infDist z (range k₁) - Metric.infDist z (range k₂),
      (Metric.continuous_infDist_pt _).sub (Metric.continuous_infDist_pt _)⟩
    (Set.ext fun z => (hd z).1) (Set.ext fun z => (hd z).2)

/-- A product over a bounding surface with the extension property has it too. -/
theorem tietzeExtension_of_isProductOver {h : CSig.Hom A B}
    {Φ : A.bounding.carrier → B.bounding.carrier} (hh : h.IsProductOver Φ)
    [TietzeExtension.{0, 0} A.bounding.carrier] : TietzeExtension.{0, 0} h.bounding.carrier := by
  obtain ⟨φ, c, e, -⟩ := hh
  have : TietzeExtension.{0, 0} (Icc (0 : ℝ) 1) := unitInterval.instTietzeExtension
  exact TietzeExtension.of_homeo e.symm

/-- A disc has the extension property. -/
theorem tietzeExtension_of_isDiscBounded (h : IsDiscBounded A) :
    TietzeExtension.{0, 0} A.bounding.carrier := by
  obtain ⟨e⟩ := h
  have := Metric.instTietzeExtensionClosedBall.{0} ℂ (0 : ℂ) one_pos
  exact TietzeExtension.of_homeo e

section Cells

variable {M : ComponentwiseSignatureBordismBicategory} {a b c : M.toSymMonBicat.carrier}

/-- The identity of a disc bounded object is bounded by a ball, as far as extensions go. -/
theorem tietzeExtension_hom_id (h : IsDiscBounded (M.obj a)) :
    TietzeExtension.{0, 0} (M.hom (𝟙 a)).bounding.carrier :=
  have := tietzeExtension_of_isDiscBounded h
  tietzeExtension_of_isProductOver (M.bicategoryCells.hom_id a)

/-- A composite at a disc bounded object of two 1-cells with the extension property has it. -/
theorem tietzeExtension_hom_comp (f : a ⟶ b) (g : b ⟶ c) (h : IsDiscBounded (M.obj b))
    [TietzeExtension.{0, 0} (M.hom f).bounding.carrier]
    [TietzeExtension.{0, 0} (M.hom g).bounding.carrier] :
    TietzeExtension.{0, 0} (M.hom (f ≫ g)).bounding.carrier :=
  have := tietzeExtension_of_isDiscBounded h
  tietzeExtension_of_isGluing (M.bicategoryCells.isGluing f g)

/-- A 2-cell into a 1-cell with the extension property is good at its target. -/
theorem isTargetGoodCell_of_tietzeExtension {f g : a ⟶ b} (η : f ⟶ g)
    [TietzeExtension.{0, 0} (M.hom g).bounding.carrier] : IsTargetGoodCell (B := M) η :=
  fun x _ => isTargetGood_of_tietzeExtension x

/-- A 2-cell out of a 1-cell with the extension property is good at its source. -/
theorem isSourceGoodCell_of_tietzeExtension {f g : a ⟶ b} (η : f ⟶ g)
    [TietzeExtension.{0, 0} (M.hom f).bounding.carrier] : IsSourceGoodCell (B := M) η :=
  fun x _ => isSourceGood_of_tietzeExtension x

end Cells

end BordismPresentation.Signature
