/-
Colours and components of surfaces, in the two parts of the library.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Surface
import Canon.Lemmas.ClarkMorrisonWalker.ColouredSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.LabelLaws
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateColours

/-!
# Colours and components of surfaces in the two forms

Colours of the ends that extend to a surface in one form extend in the other, and labels of the
ends that extend are the functions of the components.  So a spanned surface from circles whose
labels are those of the circles, read along a map of the other end to them, has exactly one circle
in each component, the rest of the other end lying where the map says.

## Main results

* `Export.isColouredBy_of_isHomeomorphic`, `Export.isColouredBy_of_relabel`;
* `Export.isColouredBy_of_toOther`;
* `Export.bijective_circleComponent`, `Export.component_upperCircle`,
  `Export.component_upperMark`.
-/

noncomputable section

open Sum
open Canon.ClarkMorrisonWalker.DisorientedSurface (atomColour atomLabel renameSeams)

attribute [local instance] ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

section other

variable {S T S' T' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
  {f g : Canon.ClarkMorrisonWalker.DisorientedSurface S T}

/-- Homeomorphic surfaces are coloured alike. -/
theorem isColouredBy_of_isHomeomorphic (h : f.IsHomeomorphic g)
    {cS : S.Circle ⊕ S.Mark × Bool → Bool} {cT : T.Circle ⊕ T.Mark × Bool → Bool}
    (hf : f.IsColouredBy cS cT) : g.IsColouredBy cS cT := by
  obtain ⟨e, he, hreg⟩ := h
  obtain ⟨c, hc, hS, hT⟩ := hf
  have key : ∀ x, atomColour cS cT (c ∘ e.symm) (renameSeams (S := S) (T := T) e x) =
      atomColour cS cT c x := by
    rintro (x | x | ⟨z, b⟩) <;> first | rfl | simp [atomColour, renameSeams]
  refine ⟨c ∘ e.symm, fun R hR x hx y hy => ?_, fun m b => ?_, fun m b => ?_⟩
  · rw [← hreg] at hR
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
    exact ((key x).trans (hc Q hQ x hx' y hy')).trans (key y).symm
  · rw [← he]; exact (key (inr (inr (_, b)))).trans (hS m b)
  · rw [← he]; exact (key (inr (inr (_, b)))).trans (hT m b)

/-- Homeomorphic surfaces are labelled alike. -/
theorem isLabelledBy_of_isHomeomorphic (h : f.IsHomeomorphic g)
    {a : S.Circle ⊕ S.Mark → Bool} {b : T.Circle ⊕ T.Mark → Bool}
    (hf : f.IsLabelledBy a b) : g.IsLabelledBy a b := by
  obtain ⟨e, he, hreg⟩ := h
  obtain ⟨c, hc, hS, hT⟩ := hf
  have key : ∀ x, atomLabel a b (c ∘ e.symm) (renameSeams (S := S) (T := T) e x) =
      atomLabel a b c x := by
    rintro (x | x | ⟨z, i⟩) <;> first | rfl | simp [atomLabel, renameSeams]
  refine ⟨c ∘ e.symm, fun R hR x hx y hy => ?_, fun m => ?_, fun m => ?_⟩
  · rw [← hreg] at hR
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
    exact ((key x).trans (hc Q hQ x hx' y hy')).trans (key y).symm
  · rw [← he]; simpa using hS m
  · rw [← he]; simpa using hT m

/-- Homeomorphic surfaces are spanned alike. -/
theorem spans_of_isHomeomorphic (h : f.IsHomeomorphic g) (hf : f.Spans) : g.Spans := by
  obtain ⟨e, he, hreg⟩ := h
  refine ⟨fun R hR => ?_, fun c hc hm z => ?_⟩
  · rw [← hreg] at hR
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
    exact (hf.nonempty Q hQ).image _
  · obtain ⟨z, rfl⟩ := e.surjective z
    refine hf.eq_false (c ∘ e) (fun Q hQ x hx y hy => ?_) (fun m => ?_) z
    · have key : ∀ x, atomLabel (fun _ => false) (fun _ => false) c
          (renameSeams (S := S) (T := T) e x) =
          atomLabel (fun _ => false) (fun _ => false) (c ∘ e) x := by
        rintro (x | x | ⟨z, i⟩) <;> rfl
      exact (key x).symm.trans ((hc _ (hreg ▸ Multiset.mem_map_of_mem
          (Canon.BarNatan.ComponentData.map (renameSeams (S := S) (T := T) e)) hQ) _
        (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)).trans (key y))
    · exact (congrArg c (he m)).trans (hm m)

variable {α : Canon.ClarkMorrisonWalker.Relabelling S S'}
  {β : Canon.ClarkMorrisonWalker.Relabelling T T'}

/-- Colours of a relabelled surface, read before relabelling. -/
theorem isColouredBy_of_relabel {cS : S'.Circle ⊕ S'.Mark × Bool → Bool}
    {cT : T'.Circle ⊕ T'.Mark × Bool → Bool} (h : (f.relabel α β).IsColouredBy cS cT) :
    f.IsColouredBy (cS ∘ Sum.map α.circle (Prod.map α.mark id))
      (cT ∘ Sum.map β.circle (Prod.map β.mark id)) := by
  obtain ⟨c, hc, hS, hT⟩ := h
  have key : ∀ x, atomColour cS cT c (Sum.map α.circle (Sum.map β.circle id) x) =
      atomColour (cS ∘ Sum.map α.circle (Prod.map α.mark id))
        (cT ∘ Sum.map β.circle (Prod.map β.mark id)) c x := by
    rintro (x | x | ⟨z, b⟩) <;> rfl
  refine ⟨c, fun R hR x hx y hy => (key x).symm.trans ((hc _ (Multiset.mem_map_of_mem _ hR) _
    (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)).trans (key y)),
    fun m b => ?_, fun m b => ?_⟩
  · simpa [Canon.ClarkMorrisonWalker.DisorientedSurface.relabel, atomColour]
      using hS (α.mark m) b
  · simpa [Canon.ClarkMorrisonWalker.DisorientedSurface.relabel, atomColour]
      using hT (β.mark m) b

/-- A surface is spanned if a relabelled one is. -/
theorem spans_of_relabel (h : (f.relabel α β).Spans) : f.Spans := by
  refine ⟨fun R hR => Finset.image_nonempty.1 (h.nonempty _ (Multiset.mem_map_of_mem _ hR)),
    fun c hc hm => h.eq_false c (fun R hR x hx y hy => ?_) fun m => hm _⟩
  obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
  obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
  have key : ∀ x : Canon.ClarkMorrisonWalker.SurfaceAtom S T f.Seam,
      atomLabel (fun _ => false) (fun _ => false) c
        (Sum.map α.circle (Sum.map β.circle id) x) =
      atomLabel (fun _ => false) (fun _ => false) c x := by
    rintro (x | x | x) <;> rfl
  exact (key x).trans ((hc Q hQ x hx' y hy').trans (key y).symm)

end other

variable {S T : ClarkMorrisonWalker.DisorientedSmoothing}
  {Y : ClarkMorrisonWalker.DisorientedSurface S T}

/-- The pieces on a region of the other form. -/
theorem mem_regions_toOther (p : ClarkMorrisonWalker.BoundaryPiece S T Y.Seam) :
    Y.otherRegion (Y.regionOf p) ∈ Y.toOther.regions := by
  classical
  rw [ClarkMorrisonWalker.DisorientedSurface.regions_toOther]
  exact Multiset.mem_map_of_mem _ (@Finset.mem_univ_val _ (Fintype.ofFinite _) _)

open Classical in
/-- **Colours of the other form extend in this one.** -/
theorem isColouredBy_of_toOther {a : S.Circle ⊕ S.Mark × Bool → Bool}
    {b : T.Circle ⊕ T.Mark × Bool → Bool} (h : Y.toOther.IsColouredBy a b) :
    Y.IsColouredBy a b := by
  obtain ⟨c, hc, hS, hT⟩ := h
  let col : Y.Region → Bool := fun r =>
    if h : ∃ p, Y.regionOf p = r then atomColour (S := S.toOther) (T := T.toOther) a b c h.choose else false
  have key : ∀ p, col (Y.regionOf p) = atomColour (S := S.toOther) (T := T.toOther) a b c p := by
    intro p
    have hp : ∃ q, Y.regionOf q = Y.regionOf p := ⟨p, rfl⟩
    show (if h : ∃ q, Y.regionOf q = Y.regionOf p then _ else _) = _
    rw [dif_pos hp]
    exact hc _ (mem_regions_toOther p) _ (Y.mem_otherRegion.2 hp.choose_spec) _
      (Y.mem_otherRegion.2 rfl)
  refine ⟨⟨col, fun z => ?_⟩, ⟨fun x => key (inl x), fun m i => (key _).trans (hS m i)⟩,
    fun x => key (inr (inl x)), fun m i => (key _).trans (hT m i)⟩
  rw [key, key]
  rfl

/-- The labels that components give. -/
theorem isLabelledBy_toOther_of_component (f : Y.Component → Bool) :
    Y.toOther.IsLabelledBy
      (Sum.elim (fun c => f (Y.compOf (Y.regionOf (inl c))))
        fun m => f (Y.seamComp (Y.seamOf (inl m))))
      (Sum.elim (fun c => f (Y.compOf (Y.regionOf (inr (inl c)))))
        fun m => f (Y.seamComp (Y.seamOf (inr m)))) := by
  classical
  refine ⟨fun z => f (Y.seamComp z), fun R hR x hx y hy => ?_, fun m => rfl, fun m => rfl⟩
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hR
  have key : ∀ p, Y.regionOf p = r → atomLabel (S := S.toOther) (T := T.toOther)
      (Sum.elim (fun c => f (Y.compOf (Y.regionOf (inl c))))
        fun m => f (Y.seamComp (Y.seamOf (inl m))))
      (Sum.elim (fun c => f (Y.compOf (Y.regionOf (inr (inl c)))))
        fun m => f (Y.seamComp (Y.seamOf (inr m)))) (fun z => f (Y.seamComp z)) p =
      f (Y.compOf r) := by
    rintro (p | p | ⟨z, i⟩) rfl
    exacts [rfl, rfl, congrArg f (Y.compOf_side z i).symm]
  exact (key x (Y.mem_otherRegion.1 hx)).trans (key y (Y.mem_otherRegion.1 hy)).symm

open Classical in
/-- Labels of the other form are functions of the components. -/
theorem exists_component_of_isLabelledBy_toOther {a : S.Circle ⊕ S.Mark → Bool}
    {b : T.Circle ⊕ T.Mark → Bool} (h : Y.toOther.IsLabelledBy a b) :
    ∃ f : Y.Component → Bool, (∀ c, f (Y.compOf (Y.regionOf (inl c))) = a (inl c)) ∧
      ∀ c, f (Y.compOf (Y.regionOf (inr (inl c)))) = b (inl c) := by
  obtain ⟨c, hc, -, -⟩ := h
  let g : Y.Region → Bool := fun r =>
    if h : ∃ p, Y.regionOf p = r then atomLabel (S := S.toOther) (T := T.toOther) a b c h.choose else false
  have key : ∀ p, g (Y.regionOf p) = atomLabel (S := S.toOther) (T := T.toOther) a b c p := by
    intro p
    have hp : ∃ q, Y.regionOf q = Y.regionOf p := ⟨p, rfl⟩
    show (if h : ∃ q, Y.regionOf q = Y.regionOf p then _ else _) = _
    rw [dif_pos hp]
    exact hc _ (mem_regions_toOther p) _ (Y.mem_otherRegion.2 hp.choose_spec) _
      (Y.mem_otherRegion.2 rfl)
  refine ⟨Quot.lift g ?_, fun x => key (inl x), fun x => key (inr (inl x))⟩
  rintro _ _ ⟨z, rfl, rfl⟩
  rw [key, key]
  rfl

variable {π : T.Circle ⊕ T.Mark → S.Circle}
  (hlab : ∀ a b, Y.toOther.IsLabelledBy a b ↔ ∀ x, b x = a (inl (π x)))

include hlab in
/-- A circle of the other end lies in the component of its image. -/
theorem component_upperCircle (x : T.Circle) :
    Y.compOf (Y.regionOf (inr (inl x))) = Y.compOf (Y.regionOf (inl (π (inl x)))) := by
  classical
  have h := (hlab _ _).1 (isLabelledBy_toOther_of_component
    fun C => decide (C = Y.compOf (Y.regionOf (inr (inl x))))) (inl x)
  exact (of_decide_eq_true (h.symm.trans (decide_eq_true rfl))).symm

include hlab in
/-- A mark of the other end lies in the component of its image. -/
theorem component_upperMark (m : T.Mark) :
    Y.seamComp (Y.seamOf (inr m)) = Y.compOf (Y.regionOf (inl (π (inr m)))) := by
  classical
  have h := (hlab _ _).1 (isLabelledBy_toOther_of_component
    fun C => decide (C = Y.seamComp (Y.seamOf (inr m)))) (inr m)
  exact (of_decide_eq_true (h.symm.trans (decide_eq_true rfl))).symm

variable [IsEmpty S.Mark]

include hlab in
/-- **Every component has exactly one circle.** -/
theorem bijective_circleComponent (hspans : Y.toOther.Spans) :
    Function.Bijective fun c : S.Circle => Y.compOf (Y.regionOf (inl c)) := by
  classical
  refine ⟨fun c c' h => ?_, fun C => ?_⟩
  · obtain ⟨f, hf, -⟩ := exists_component_of_isLabelledBy_toOther
      ((hlab (Sum.elim (fun x => decide (x = c)) isEmptyElim)
        (fun x => decide (π x = c))).2 fun x => rfl)
    have := ((hf c').symm.trans (congrArg f h.symm)).trans (hf c)
    exact (of_decide_eq_true (this.trans (decide_eq_true rfl))).symm
  · by_contra hC
    push Not at hC
    let f : Y.Component → Bool := fun D => decide (D = C)
    have hlow : ∀ c, f (Y.compOf (Y.regionOf (inl c))) = false := fun c => decide_eq_false (hC c)
    have hseam : ∀ z, f (Y.seamComp z) = false := by
      refine hspans.eq_false (fun z => f (Y.seamComp z)) ?_ ?_
      · intro R hR x hx y hy
        obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hR
        have key : ∀ p, Y.regionOf p = r → atomLabel (S := S.toOther) (T := T.toOther)
            (fun _ => false) (fun _ => false) (fun z => f (Y.seamComp z)) p =
              f (Y.compOf r) := by
          rintro (p | p | ⟨z, i⟩) rfl
          · exact (hlow p).symm
          · exact ((congrArg f (component_upperCircle hlab p)).trans (hlow _)).symm
          · exact congrArg f (Y.compOf_side z i).symm
        exact (key x (Y.mem_otherRegion.1 hx)).trans (key y (Y.mem_otherRegion.1 hy)).symm
      · rintro (m | m)
        · exact isEmptyElim (α := S.Mark) m
        · exact (congrArg f (component_upperMark hlab m)).trans (hlow _)
    induction C using Quot.ind with
    | mk r =>
      obtain ⟨p, hp⟩ := hspans.nonempty _ (Multiset.mem_map_of_mem Y.otherRegion
        (@Finset.mem_univ_val _ (Fintype.ofFinite _) r))
      rw [Y.mem_otherRegion] at hp
      subst hp
      rcases p with p | p | ⟨z, i⟩
      · exact hC p rfl
      · exact hC _ (component_upperCircle hlab p).symm
      · have := hseam z
        rw [decide_eq_false_iff_not] at this
        exact this (Y.compOf_side z i).symm

end Export

end
