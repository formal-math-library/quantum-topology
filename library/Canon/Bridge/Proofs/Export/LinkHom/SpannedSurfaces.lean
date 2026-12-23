/-
Surfaces all of whose components reach an end, in the two forms.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Cobordisms
import Canon.Bridge.Proofs.ClarkMorrisonWalker.RelabelledSurfaces
import Canon.Bridge.Proofs.Export.LinkHom.SurfaceColours

/-!
# Surfaces whose components reach their ends

A surface in each component of which lies a circle or a mark of an end is spanned in the other
form, and labels of its ends extend there exactly if they come from labels of the components.
Colours extend in the other form if they do in this one.

## Main results

* `Export.spans_toOther_of_surjective`, `Export.isLabelledBy_toOther_iff`;
* `Export.toOther_isColouredBy`.
-/

noncomputable section

open Sum
open Canon.ClarkMorrisonWalker.DisorientedSurface (atomColour atomLabel)

attribute [local instance] ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

variable {S T : ClarkMorrisonWalker.DisorientedSmoothing}
  {Y : ClarkMorrisonWalker.DisorientedSurface S T}

/-- The component through a circle or a mark of either end. -/
def endComponent (Y : ClarkMorrisonWalker.DisorientedSurface S T) :
    (S.Circle ⊕ S.Mark) ⊕ (T.Circle ⊕ T.Mark) → Y.Component :=
  Sum.elim
    (Sum.elim (fun c => Y.compOf (Y.regionOf (inl c))) fun m => Y.seamComp (Y.seamOf (inl m)))
    (Sum.elim (fun c => Y.compOf (Y.regionOf (inr (inl c)))) fun m => Y.seamComp (Y.seamOf (inr m)))

open scoped Classical in
/-- Labels of the seams that are constant on regions are labels of components. -/
theorem exists_component_of_atomLabel {a : S.Circle ⊕ S.Mark → Bool}
    {b : T.Circle ⊕ T.Mark → Bool} {c : Y.Seam → Bool}
    (hc : ∀ R ∈ Y.toOther.regions, ∀ x ∈ R.boundary, ∀ y ∈ R.boundary,
      atomLabel (S := S.toOther) (T := T.toOther) a b c x = atomLabel a b c y) :
    ∃ f : Y.Component → Bool, (∀ x, f (Y.compOf (Y.regionOf (inl x))) = a (inl x)) ∧
      (∀ x, f (Y.compOf (Y.regionOf (inr (inl x)))) = b (inl x)) ∧
      ∀ z, f (Y.seamComp z) = c z := by
  let g : Y.Region → Bool := fun r =>
    if h : ∃ p, Y.regionOf p = r then atomLabel (S := S.toOther) (T := T.toOther) a b c h.choose
    else false
  have key : ∀ p, g (Y.regionOf p) = atomLabel (S := S.toOther) (T := T.toOther) a b c p := by
    intro p
    have hp : ∃ q, Y.regionOf q = Y.regionOf p := ⟨p, rfl⟩
    show (if h : ∃ q, Y.regionOf q = Y.regionOf p then _ else _) = _
    rw [dif_pos hp]
    exact hc _ (mem_regions_toOther p) _ (Y.mem_otherRegion.2 hp.choose_spec) _
      (Y.mem_otherRegion.2 rfl)
  refine ⟨Quot.lift g ?_, fun x => key (inl x), fun x => key (inr (inl x)),
    fun z => key (inr (inr (z, true)))⟩
  rintro _ _ ⟨z, rfl, rfl⟩
  rw [key, key]
  rfl

variable (hY : Function.Surjective (endComponent Y))
include hY

/-- Every region has a piece of boundary. -/
theorem exists_piece (r : Y.Region) : ∃ p, Y.regionOf p = r := by
  obtain ⟨e, he⟩ := hY (Y.compOf r)
  have key : ∀ r r' : Y.Region, Relation.EqvGen Y.Adjacent r r' →
      ((∃ p, Y.regionOf p = r) ↔ ∃ p, Y.regionOf p = r') := by
    intro r r' h
    induction h with
    | rel r r' h =>
      obtain ⟨z, h₁, h₂⟩ := h
      exact ⟨fun _ => ⟨_, h₂.symm⟩, fun _ => ⟨_, h₁.symm⟩⟩
    | refl r => exact Iff.rfl
    | symm r r' _ ih => exact ih.symm
    | trans r r' r'' _ _ ih ih' => exact ih.trans ih'
  rcases e with (c | m) | c | m <;> exact (key _ _ (Quot.eqvGen_exact he)).1 ⟨_, rfl⟩

/-- **A surface whose components reach the ends is spanned.** -/
theorem spans_toOther_of_surjective : Y.toOther.Spans := by
  refine ⟨fun R hR => ?_, fun c hc hm z => ?_⟩
  · obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hR
    obtain ⟨p, hp⟩ := exists_piece hY r
    exact ⟨p, Y.mem_otherRegion.2 hp⟩
  · obtain ⟨f, hl, hu, hs⟩ := exists_component_of_atomLabel hc
    obtain ⟨e, he⟩ := hY (Y.seamComp z)
    rw [← hs, ← he]
    rcases e with (x | m) | x | m
    exacts [hl x, (hs _).trans (hm _), hu x, (hs _).trans (hm _)]

omit hY in
/-- **Labels extend exactly if components give them.** -/
theorem isLabelledBy_toOther_iff {a : S.Circle ⊕ S.Mark → Bool} {b : T.Circle ⊕ T.Mark → Bool} :
    Y.toOther.IsLabelledBy a b ↔
      ∃ f : Y.Component → Bool, ∀ e, f (endComponent Y e) = Sum.elim a b e := by
  constructor
  · rintro ⟨c, hc, ha, hb⟩
    obtain ⟨f, hl, hu, hs⟩ := exists_component_of_atomLabel hc
    refine ⟨f, ?_⟩
    rintro ((x | m) | x | m)
    exacts [hl x, (hs _).trans (ha m), hu x, (hs _).trans (hb m)]
  · rintro ⟨f, hf⟩
    have h := isLabelledBy_toOther_of_component (Y := Y) f
    rwa [show Sum.elim (fun c => f (Y.compOf (Y.regionOf (inl c))))
        (fun m => f (Y.seamComp (Y.seamOf (inl m)))) = a from funext fun x => by
          rcases x with x | m
          exacts [hf (inl (inl x)), hf (inl (inr m))],
      show Sum.elim (fun c => f (Y.compOf (Y.regionOf (inr (inl c)))))
        (fun m => f (Y.seamComp (Y.seamOf (inr m)))) = b from funext fun x => by
          rcases x with x | m
          exacts [hf (inr (inl x)), hf (inr (inr m))]] at h

omit hY in
/-- **Colours of this form extend in the other.** -/
theorem toOther_isColouredBy {a : S.Circle ⊕ S.Mark × Bool → Bool}
    {b : T.Circle ⊕ T.Mark × Bool → Bool} (h : Y.IsColouredBy a b) :
    Y.toOther.IsColouredBy a b := by
  obtain ⟨⟨col, hcol⟩, ⟨hac, ham⟩, hbc, hbm⟩ := h
  let c : Y.Seam → Bool := fun z => col (Y.regionOf (inr (inr (z, true))))
  have key : ∀ p, atomColour (S := S.toOther) (T := T.toOther) a b c p = col (Y.regionOf p) := by
    rintro (x | x | ⟨z, _ | _⟩)
    exacts [(hac x).symm, (hbc x).symm, (hcol z).symm, rfl]
  refine ⟨c, fun R hR x hx y hy => ?_, fun m i => (key _).trans (ham m i),
    fun m i => (key _).trans (hbm m i)⟩
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hR
  exact (key x).trans ((congrArg col ((Y.mem_otherRegion.1 hx).trans
    (Y.mem_otherRegion.1 hy).symm)).trans (key y).symm)

end Export

end
