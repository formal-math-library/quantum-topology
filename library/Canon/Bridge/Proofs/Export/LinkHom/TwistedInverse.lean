/-
The inverse of a coloured cylinder is the cylinder upside down.
-/
import Canon.Bridge.Proofs.Export.LinkHom.ColouredStatesInverse
import Canon.Lemmas.ClarkMorrisonWalker.UpsideDown
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DrawnComparison

/-!
# The inverse of a coloured cylinder

Over the Gaussian integers a comparison that is the coloured cylinder at a state without marks has
the same cylinder upside down as inverse there, with no scalar: their composite is a unit times
the identity, and it takes the value one on the colouring.

## Main results

* `Export.inv_eq_ofSurface_reverse`;
* `Export.isHomeomorphic_upsideDown_relabel`;
* `Export.eq_one_of_colourCylinder_comp_reverse`.
-/

noncomputable section

open scoped Classical

open CategoryTheory Sum
open ClarkMorrisonWalker (DisorientedSmoothing DisorientedSurface)

attribute [local instance]
  ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

/-- At the oriented state the smoothing of a diagram has no marks. -/
theorem isEmpty_mark_orientedState (X : BarNatan.OrientedTangleDiagram []) :
    IsEmpty (X.toCode.1.disorientedSmoothing X.toCode.2
      (X.toCode.1.orientedState X.toCode.2)).Mark :=
  have h : ∀ m : {c // X.toCode.1.IsDisorientedAt X.toCode.2
      (X.toCode.1.orientedState X.toCode.2) c}, False := fun m => m.2 rfl
  ⟨Sum.elim (fun m => (h m).elim) fun m => (h m).elim⟩

/-- Turning upside down agrees in the two forms of surfaces. -/
theorem isHomeomorphic_upsideDown_relabel {S T : DisorientedSmoothing} [IsEmpty S.Mark]
    [IsEmpty T.Mark] {S' T' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    {α : Canon.ClarkMorrisonWalker.Relabelling S.toOther S'}
    {β : Canon.ClarkMorrisonWalker.Relabelling T.toOther T'} {Y : DisorientedSurface S T}
    {f : Canon.ClarkMorrisonWalker.DisorientedSurface S' T'}
    (h : (Y.toOther.relabel α β).IsHomeomorphic f) :
    (Y.upsideDown.toOther.relabel β α).IsHomeomorphic f.reverse := by
  obtain ⟨ε, -, hreg⟩ := h
  have hS' : IsEmpty S'.Mark := α.mark.symm.isEmpty
  have hT' : IsEmpty T'.Mark := β.mark.symm.isEmpty
  refine ⟨ε, fun m => isEmptyElim m, ?_⟩
  let e : Y.upsideDown.Seam ≃ Y.Seam := Equiv.refl _
  have hother : ∀ r : Y.Region, Y.upsideDown.otherRegion r =
      Canon.BarNatan.ComponentData.map
        (Canon.ClarkMorrisonWalker.DisorientedSurface.swapAtom (S := S.toOther) (T := T.toOther))
        (Y.otherRegion r) := by
    intro r
    refine Canon.BarNatan.ComponentData.ext ?_ ?_ rfl
    · ext p
      refine Y.upsideDown.mem_otherRegion.trans ?_
      refine Iff.trans ?_ Finset.mem_image.symm
      constructor
      · intro hp
        exact ⟨ClarkMorrisonWalker.swapEnds p, Y.mem_otherRegion.2 hp,
          by rcases p with c | c | z <;> rfl⟩
      · rintro ⟨q, hq, rfl⟩
        refine (Eq.trans ?_ (Y.mem_otherRegion.1 hq) :)
        rcases q with c | c | z <;> rfl
    · show 4 * Y.euler r - ((Y.upsideDown.markSides r).card : ℤ) =
        4 * Y.euler r - ((Y.markSides r).card : ℤ)
      rw [Finset.eq_empty_of_isEmpty (Y.upsideDown.markSides r),
        Finset.eq_empty_of_isEmpty (Y.markSides r)]
      rfl
  show ((Multiset.map Y.upsideDown.otherRegion _).map _).map _ =
    Multiset.map _ f.regions
  rw [← hreg]
  simp only [Canon.ClarkMorrisonWalker.DisorientedSurface.relabel, DisorientedSurface.regions_toOther,
    Multiset.map_map]
  refine Eq.trans ?_ (Multiset.map_map _ _ _).symm
  refine Multiset.map_congr rfl fun r _ => ?_
  refine (congrArg (fun q => Canon.BarNatan.ComponentData.map _
    (Canon.BarNatan.ComponentData.map _ q)) (hother r)).trans ?_
  refine Canon.BarNatan.ComponentData.ext ?_ rfl rfl
  simp only [Function.comp_apply, Canon.BarNatan.ComponentData.map_boundary]
  refine (Finset.image_image).trans ((Finset.image_image).trans (Eq.trans ?_
    ((Finset.image_image).trans (Finset.image_image)).symm))
  refine Finset.image_congr fun p _ => ?_
  rcases p with c | c | z <;> rfl

open Canon.ClarkMorrisonWalker Canon.ClarkMorrisonWalker.DisorientedSurface Canon.BarNatan
  Canon.UnorientedVirtualTangleDiagram

/-- A unit by which a coloured cylinder and the same upside down compose to the identity is one:
both take the value one between the colouring and the first colour. -/
theorem eq_one_of_colourCylinder_comp_reverse
    {S : Canon.ClarkMorrisonWalker.DisorientedSmoothing} [IsEmpty S.Mark] {A : Type} [Fintype A]
    [DecidableEq A] (e : S.Circle ≃ A) (c : S.Circle → Bool) {u : GaussianInt}
    (h : (DisorientedLocalCob.ofSurface (colourCylinder e c) :
        (DisorientedLocalCob.of _ :
          DisorientedLocalCob (dottedNeckRelations GaussianInt gaussianUnitI)) ⟶
            DisorientedLocalCob.of S) ≫ DisorientedLocalCob.ofSurface (colourCylinder e c).reverse =
      u • 𝟙 _) : u = 1 := by
  have key := (localColour_comp _ _ (c ∘ e.symm) (c ∘ e.symm)).symm.trans
    ((congrArg (localColour _ _) h).trans (localColour_smul _ _ _ _))
  have hid : localColour (c ∘ e.symm) (c ∘ e.symm)
      (𝟙 (DisorientedLocalCob.of (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles A) :
        DisorientedLocalCob (dottedNeckRelations GaussianInt gaussianUnitI))) = 1 := by
    rw [show 𝟙 (DisorientedLocalCob.of (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles A)
        : DisorientedLocalCob (dottedNeckRelations GaussianInt gaussianUnitI)) =
      DisorientedLocalCob.ofSurface (Canon.ClarkMorrisonWalker.DisorientedSurface.refl _) from
        ((CategoryTheory.Quotient.functor _).map_id _).symm,
      localColour_ofSurface, seamedColour_refl, if_pos rfl]
  simp only [localColour_ofSurface, seamedColour_reverse, hid, mul_one] at key
  rw [Finset.sum_eq_single (fun _ => false) (fun y _ hy => ?_)
    (fun hn => absurd (Finset.mem_univ _) hn), seamedColour_colourCylinder, if_pos rfl,
    one_mul] at key
  · exact GaussianInt.toComplex_inj.1 (key.symm.trans (map_one _).symm)
  · obtain ⟨s, hs⟩ := Function.ne_iff.1 hy
    refine mul_eq_zero_of_left (seamedColour_colourCylinder_eq_zero e c (s := s) ?_) _
    rw [Bool.eq_true_of_not_eq_false hs]
    simp

variable {D : Canon.LinkDiagram} {hD : (Canon.VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {B : Finset (Fin D.numCrossings)}

/-- **The inverse of the coloured cylinder** is the cylinder upside down, with no scalar. -/
theorem inv_eq_ofSurface_reverse
    {κ : Canon.ClarkMorrisonWalker.FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD}
    [IsEmpty (disorientedSmoothing D B).Mark]
    (e : (disorientedSmoothing D B).Circle ≃ (stateSmoothing hD B).Circle)
    (c : (disorientedSmoothing D B).Circle → Bool)
    (h : (κ.iso B).hom = UndottedDisorientedCob.ofSurface
      (X := (plainFunctor GaussianInt gaussianUnitI).obj ⟨stateSmoothing hD B⟩)
      (Y := ⟨disorientedSmoothing D B, stateShift D B⟩)
      (colourCylinder e c) (isUndotted_colourCylinder e c)) :
    ∃ hu, (κ.iso B).inv = UndottedDisorientedCob.ofSurface
      (X := ⟨disorientedSmoothing D B, stateShift D B⟩)
      (Y := (plainFunctor GaussianInt gaussianUnitI).obj ⟨stateSmoothing hD B⟩)
      (colourCylinder e c).reverse hu := by
  let π := Sum.elim e (fun m : (disorientedSmoothing D B).Mark => isEmptyElim m)
  let c' : (disorientedSmoothing D B).Circle ⊕ (disorientedSmoothing D B).Mark × Bool → Bool :=
    Sum.elim c fun x => isEmptyElim x
  have hc : IsColouredIso π c' (colourCylinder e c) (colourCylinder e c).reverse := by
    have hlab : ∀ a b, (colourCylinder e c).IsLabelledBy a b ↔ ∀ x, b x = a (inl (π x)) :=
      fun a b => (isLabelledBy_colourCylinder_iff e c).trans ⟨fun h x => x.rec h
        fun m => isEmptyElim m, fun h s => h (inl s)⟩
    have hcol : (colourCylinder e c).IsColouredBy (fun _ => false) c' :=
      isColouredBy_colourCylinder e c
    refine ⟨isUndotted_colourCylinder e c, fun q hq => ?_, eulerChar_colourCylinder e c, ?_,
      spans_colourCylinder e c, (spans_colourCylinder e c).reverse, hcol, hcol.reverse, hlab,
      fun a b => isLabelledBy_reverse_iff.trans (hlab a b)⟩
    · obtain ⟨q, hq', rfl⟩ := Multiset.mem_map.1 hq
      exact (isUndotted_colourCylinder e c q hq' :)
    · rw [← eulerChar_colourCylinder e c]
      simp [Canon.ClarkMorrisonWalker.DisorientedSurface.eulerChar,
        Canon.ClarkMorrisonWalker.DisorientedSurface.reverse, Function.comp_def]
  obtain ⟨u, hu⟩ := hc.exists_unit_comp (R := GaussianInt) (ω := gaussianUnitI)
    (fun x => ⟨inl (e.symm x), e.apply_symm_apply x⟩) (by decide) subset_rfl
  refine ⟨hc.isUndotted_inv, ?_⟩
  rw [eq_one_of_colourCylinder_comp_reverse e c hu, one_smul] at hu
  refine (cancel_epi (κ.iso B).hom).1 ?_
  rw [Iso.hom_inv_id, h]
  exact (Subtype.ext hu).symm

end Export

end
