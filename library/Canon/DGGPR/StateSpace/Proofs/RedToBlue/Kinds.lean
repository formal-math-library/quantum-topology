import Canon.DGGPR.StateSpace.Proofs.RedToBlue.ColourPart

/-!
# The kinds of the red cycles of a bichrome cobordism

The red cycles of a bichrome cobordism are divided into kinds, each with a label of its own.

## Main results

* `DGGPR.BichromeCobordism.figure_lift`: the figure of a cobordism with labels on the red cycles.
* `DGGPR.BichromeCobordism.colourPart_lift`: the cycles of one kind.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR

open BichromeColour

variable {C : Type u} [Category.{v} C]

namespace LabelColour

variable {J : Type}

/-- Red edges of the kind `j`. -/
theorem relabel_kind (j : J) :
    (relabel fun X : J → C => X j).obj (BichromeColour.red C) = red C j :=
  Discrete.functor_ext fun _ => rfl

variable [Nontrivial C]

/-- Different kinds have different colours. -/
theorem red_injective : Function.Injective (red C : J → LabelColour J C) := by
  classical
  intro j j' h
  by_contra hj
  obtain ⟨a, b, hab⟩ := exists_pair_ne C
  have := congrArg (fun c : LabelColour J C => c.obj ⟨Function.update (fun _ => a) j b⟩) h
  refine hab (Eq.symm ?_)
  simpa [red, Function.update_of_ne (Ne.symm hj)] using this

/-- Red edges are not blue. -/
theorem red_ne_blue (j : J) (V : C) : red C j ≠ blue V := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne V
  exact ha (congrArg (fun c : LabelColour J C => c.obj ⟨fun _ => a⟩) h)

end LabelColour

variable [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {K : Type u} {S S' : DecoratedSurface C}
  (M : BichromeCobordism i S S')

namespace BichromeCobordism

/-- The points of the red edges and of the bichrome coupons. -/
abbrev redPart : Set M.toDecorated.toBordismB.carrier :=
  BordismFigure.colourPart M.toDecorated.graph.figure (red C)

/-- Labels on the red cycles of a bichrome cobordism are labels on those of its drawing. -/
theorem isCycleLabel [Nontrivial C] (h : M.toDecorated.graph.nhd.Nonempty) {L : Type*}
    {l : M.toDecorated.toBordismB.carrier → L}
    (hl : ∀ x ∈ M.redPart, ∀ y ∈ connectedComponentIn M.redPart x, l y = l x) :
    IsCycleLabel M.toDecorated.graph.diagram (l ∘ M.toDecorated.graph.chart h) := by
  intro p hp q hq
  have e := M.isBichrome.colourPart_figure h
  refine hl _ (e.superset (mem_image_of_mem _ hp)) _ ?_
  refine (isPreconnected_connectedComponentIn.image _ ((M.toDecorated.graph.contMDiffOn_chart
    h).continuousOn.mono ((connectedComponentIn_subset _ _).trans
      M.isBichrome.redPart_subset_nhd))).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hp)) ?_ (mem_image_of_mem _ hq)
  exact (image_mono (connectedComponentIn_subset _ _)).trans e.superset

/-- **The figure of a bichrome cobordism with labels on the red cycles.** -/
theorem figure_lift {h : M.toDecorated.graph.nhd.Nonempty}
    {l : M.toDecorated.toBordismB.carrier → K → C}
    (hl : IsCycleLabel M.toDecorated.graph.diagram (l ∘ M.toDecorated.graph.chart h))
    (q : unitSquare) :
    (M.lift hl).graph.figure =
      ((fun z => ⟨z.1, z.2.1, z.2.2.1, (relabel (l z.1)).obj z.2.2.2⟩) ''
          M.toDecorated.graph.figure.1,
        (fun w => (w.1, (relabel (l (w.1 q))).mapArrow.obj w.2)) ''
          M.toDecorated.graph.figure.2) := by
  have hfig := M.isBichrome.figure_lift (A' := (M.liftGraph hl).bottom)
    (B' := (M.liftGraph hl).top) hl ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨0, zero_mem_unitSquare⟩
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · refine ((M.liftGraph hl).mem_figure_fst_iff z).trans ⟨?_, ?_⟩
    · rintro ⟨h', w, hw, hc, rfl⟩
      obtain ⟨w, hw', rfl⟩ := (congrArg Prod.fst hfig).subset hw
      exact ⟨_, (M.toDecorated.graph.mem_figure_fst_iff _).2 ⟨h', w, hw', hc, rfl⟩, rfl⟩
    · rintro ⟨_, hz, rfl⟩
      obtain ⟨h', w, hw, hc, rfl⟩ := (M.toDecorated.graph.mem_figure_fst_iff _).1 hz
      exact ⟨h', _, (congrArg Prod.fst hfig).superset ⟨w, hw, rfl⟩, hc, rfl⟩
  · refine ((M.liftGraph hl).mem_figure_snd_iff w).trans ⟨?_, ?_⟩
    · rintro ⟨h', _, hu, e, hs⟩
      obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := (congrArg Prod.snd hfig).subset hu
      refine ⟨(w.1, Arrow.mk (M.toDecorated.graph.diagram.colouring.coupon c)),
        (M.toDecorated.graph.mem_figure_snd_iff _).2 ⟨h', _, ⟨c, rfl⟩, rfl, hs⟩,
        Prod.ext rfl (Eq.trans ?_ e.symm)⟩
      obtain ⟨ρ, hρ, -⟩ := hs
      show (relabel (l (w.1 q))).mapArrow.obj _ = _
      rw [hρ]
      exact M.isBichrome.relabel_plaque hl (ρ q).2 zero_mem_unitSquare
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨h', _, ⟨c, rfl⟩, e, hs⟩ := (M.toDecorated.graph.mem_figure_snd_iff _).1 hu
      refine ⟨h', _, (congrArg Prod.snd hfig).superset ⟨_, ⟨c, rfl⟩, rfl⟩, ?_, hs⟩
      obtain ⟨ρ, hρ, -⟩ := hs
      show (relabel (l (u.1 q))).mapArrow.obj u.2 = _
      rw [hρ, e]
      exact M.isBichrome.relabel_plaque hl (ρ q).2 zero_mem_unitSquare

/-- **The colours of a bichrome cobordism with kinds of red cycles.** -/
theorem colour_lift {J : Type} {h : M.toDecorated.graph.nhd.Nonempty}
    {κ : M.toDecorated.toBordismB.carrier → J}
    (hl : IsCycleLabel M.toDecorated.graph.diagram
      ((fun x (X : J → C) => X (κ x)) ∘ M.toDecorated.graph.chart h))
    {z : Σ x : M.toDecorated.toBordismB.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × LabelColour J C}
    (hz : z ∈ (M.lift hl).graph.figure.1) :
    z.2.2.2 = LabelColour.red C (κ z.1) ∨ ∃ V, z.2.2.2 = LabelColour.blue V := by
  obtain ⟨z, hz', rfl⟩ :=
    (congrArg Prod.fst (M.figure_lift hl ⟨0, zero_mem_unitSquare⟩)).subset hz
  rcases M.isBichrome.colour_figure hz' with h | ⟨V, h⟩
  · exact .inl ((congrArg (relabel fun X : J → C => X (κ z.1)).obj h).trans
      (LabelColour.relabel_kind _))
  · exact .inr ⟨V, congrArg (relabel fun X : J → C => X (κ z.1)).obj h⟩

end BichromeCobordism

variable [Nontrivial C]

namespace BichromeCobordism

/-- **The cycles of one kind.** -/
theorem colourPart_lift {J : Type} {h : M.toDecorated.graph.nhd.Nonempty}
    {κ : M.toDecorated.toBordismB.carrier → J}
    (hκ : ∀ x ∈ M.redPart, ∀ y ∈ connectedComponentIn M.redPart x, κ y = κ x)
    (hl : IsCycleLabel M.toDecorated.graph.diagram
      ((fun x (X : J → C) => X (κ x)) ∘ M.toDecorated.graph.chart h)) (j : J) :
    BordismFigure.colourPart (M.lift hl).graph.figure (LabelColour.red C j) =
      {x ∈ M.redPart | κ x = j} := by
  rw [M.figure_lift hl ⟨0, zero_mem_unitSquare⟩]
  refine BordismFigure.colourPart_eq_sep (fun x hx y hy h => (hκ x hx y hy).trans h)
    (fun x => ⟨?_, ?_⟩) (image_image _ _ _) fun w hw => M.toDecorated.graph.isPreconnected_range hw
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl, hc⟩
    rcases M.isBichrome.colour_figure hz with h | ⟨V, h⟩
    · exact ⟨⟨z, hz, rfl, h⟩, LabelColour.red_injective (((LabelColour.relabel_kind _).symm.trans
        (congrArg (relabel fun X : J → C => X (κ z.1)).obj h).symm).trans hc)⟩
    · exact (LabelColour.red_ne_blue j V (hc.symm.trans
        (congrArg (relabel fun X : J → C => X (κ z.1)).obj h))).elim
  · rintro ⟨⟨z, hz, rfl, hc⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl, (congrArg (relabel fun X : J → C => X (κ z.1)).obj hc).trans
      (LabelColour.relabel_kind _)⟩

end BichromeCobordism

end DGGPR

end
