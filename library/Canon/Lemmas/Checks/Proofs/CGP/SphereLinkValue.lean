/-
The invariant of coloured links of the 3-sphere as a value of the surgery invariant.
-/
import Canon.Bridge.Proofs.CGP.FigureValue
import Canon.Bridge.Proofs.CGP.SurgeryValueUnique
import Canon.CGP.SphereLinkInvariant
import Canon.Lemmas.Checks.Proofs.CGP.RenormalizedValue
import Canon.Lemmas.Checks.Proofs.CGP.SphereLinkClass
import Canon.Lemmas.FurtherTheory.SphereLinkCut
import Canon.Lemmas.RibbonDiagram.LinkCode
import Canon.Lemmas.RibbonDiagram.NoCoupon
import Canon.Lemmas.RibbonDiagram.ZeroColour
import Canon.Lemmas.RibbonGraph.FamilyPieces

/-!
# The invariant of coloured links of the 3-sphere

In the source `N_r(S³, T, ω)`, for a link `T` whose components have typical colours, is the value of
the invariant of compatible triples, and the colours of `T` determine the class `ω`.
`CGP.IsSphereLinkValue` mentions neither the class nor a surgery.  It is shown here that it is this
value, for links with any number of components and colours.

## Main results

* `Checks.SphereLinkValue.exists_isCompatible_isSurgeryValue_iff`
-/

open RibbonGraphB CategoryTheory MonoidalCategory CGP QuantumGroup QuantumGroup.UnrolledSl2
open WeightModuleB
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SphereLinkValue

variable {r : ℕ} [NeZero r]
  {D : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
  {Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty}

/-- The number got by cutting an edge of typical colour is the value of `F'` on a ribbon graph with
the figure of the diagram. -/
theorem isRenormalizedValue_of_figure_eq (hΛ : Λ.figure = D.figure) {x : ℂ}
    (h : IsRenormalizedInvariant r D x) : IsRenormalizedValue r Λ x := by
  obtain ⟨hr, α, hα, T, c, hT, hc, rfl⟩ := h
  obtain ⟨t, ht⟩ := exists_isModifiedTrace r
  refine ⟨hr, t, ht, D, ⟨Λ, hΛ, Relation.EqvGen.refl _⟩, ht.1, typicalModule r α,
    projective_typicalModule hα, T, hT, ?_⟩
  rw [hc, map_smul, ht.2 α _ hα, smul_eq_mul, mul_comm]

/-- **`N_r` of a coloured link is a value of the surgery invariant.**  Let `r ≥ 2` be not divisible
by `4` and let `D` draw a link with at least one component, whose colours are modules `V_β` with `β`
in `(ℂ ∖ ℤ) ∪ rℤ`.  Let the ribbon graph `Λ` of the cube have the figure of `D`.  Then there is one
and only one class `w` that is compatible with the link in the 3-sphere, and the values of the
invariant of the coloured link are those of `N(S³, T, w)`. -/
theorem exists_isCompatible_isSurgeryValue_iff (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    (hD : (RibbonDiagramB.linkCode D).isSome = true)
    (hne : (RibbonDiagramB.strandColours D).Nonempty)
    (hcol : ∀ V ∈ RibbonDiagramB.strandColours D,
      ∃ β : ℂ, ((∀ n : ℤ, β ≠ n) ∨ ∃ n : ℤ, β = n * r) ∧ V = typicalModule r β)
    (hΛ : Λ.figure = D.figure) :
    ∃ w, (IsCompatible r (sphereGraph Λ) w ∧
      ∀ w', IsCompatible r (sphereGraph Λ) w' → w' = w) ∧
        ∀ x : ℂ, IsSphereLinkValue r D x ↔ IsSurgeryValue r (sphereGraph Λ) w x := by
  have : r.AtLeastTwo := ⟨hr⟩
  -- a component is cut
  obtain ⟨W, hW⟩ := hne
  obtain ⟨V, ⟨β, hβ, rfl⟩, T, hT⟩ := FurtherTheory.exists_closure_isotopic_of_mem_strandColours
    (I := fun V => ∃ β : ℂ, ((∀ n : ℤ, β ≠ n) ∨ ∃ n : ℤ, β = n * r) ∧ V = typicalModule r β)
    D hW (hcol W hW)
  obtain ⟨c, hc⟩ := (typicalModule_smul_id_bijective (NeZero.pos r) β).2
    (RibbonDiagramB.eval (WeightModuleB.twist r) T)
  have hx : IsRenormalizedInvariant r D (modifiedDim r β * c) :=
    ⟨hr, β, hβ, T, c, hT, hc.symm, rfl⟩
  have hxΛ := isRenormalizedValue_of_figure_eq hΛ hx
  -- the colours
  choose g hgt hg using fun ρ => hcol (Λ.colouring.ribbon ρ)
    (RibbonDiagramB.colours_figure_subset_strandColours _
      (hΛ ▸ (Diagram.colours_figure Λ).symm ▸ ⟨ρ, rfl⟩))
  obtain ⟨w, hw, huniq⟩ := SphereLinkClass.existsUnique_isCompatible (Λ := Λ)
    (hΛ ▸ RibbonDiagramB.figure_snd_eq_empty D
      (RibbonDiagramB.LinkPicture.noCoupon_of_linkCode_isSome D hD)) hg
  refine ⟨w, ⟨hw, huniq⟩, fun x => ?_⟩
  have hs : IsSurgeryValue r (sphereGraph Λ) w (modifiedDim r β * c) :=
    isSurgeryValue_sphereGraph_of_isCompatible h4 Λ hw
      (fun ρ => ((g ρ + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (fun ρ a ha => (hasDegree_typicalModule_iff r (g ρ) a).1 (hg ρ ▸ ha))
      ((RenormalizedValue.existsUnique_isRenormalizedValue_iff hr Λ).1
        ⟨_, hxΛ, fun _ hy => hy.unique hxΛ⟩) (fun i : Fin 0 => i.elim0) hxΛ
  constructor
  · intro h
    rwa [(isRenormalizedValue_of_figure_eq hΛ h.2.2).unique hxΛ]
  · intro h
    rw [h.eq_of_hasValue (figuresHaveValues_of_wordsAreDrawn (wordsAreDrawn r)) hs]
    exact ⟨hD, hcol, hx⟩

end Checks.SphereLinkValue
