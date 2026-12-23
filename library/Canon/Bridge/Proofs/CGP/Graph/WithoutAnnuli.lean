import Canon.Bridge.Proofs.CGP.Graph.Embedded
import Canon.Lemmas.RibbonGraph.Restrict

/-!
# A diagram without some of its annuli

Some annuli of a diagram are left out: the other ribbons are numbered afresh and nothing else
changes.  The figure loses the points of these annuli.

## Main definitions

* `RibbonGraphB.Diagram.withoutAnnuli`: the diagram without the annuli of a set.

## Main results

* `RibbonGraphB.Diagram.figure_withoutAnnuli`: its figure.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Without

variable {Γ : RibbonGraphB} {X : Finset (Fin Γ.ribbons)}

/-- An attached base is not on an annulus. -/
theorem notMem_of_mem_legs (hX : ∀ r ∈ X, Γ.annular r = true) {c : Fin Γ.coupons} {top : Bool}
    {b : Fin Γ.ribbons × Bool} (hb : b ∈ Γ.legs c top) : b.1 ∉ X :=
  fun h => Γ.annular_not_leg _ _ _ _ (hX _ h) hb

/-- The lists of attached bases, renumbered. -/
def keptLegs (hX : ∀ r ∈ X, Γ.annular r = true) (c : Fin Γ.coupons) (top : Bool) :
    List (Fin (Fintype.card {r // r ∉ X}) × Bool) :=
  (Γ.legs c top).pmap (fun b h => ((Γ.keptRibbon X).symm ⟨b.1, h⟩, b.2))
    fun _ hb => notMem_of_mem_legs hX hb

/-- Renumbered back, the lists are those of the graph. -/
theorem map_keptLegs (hX : ∀ r ∈ X, Γ.annular r = true) (c : Fin Γ.coupons) (top : Bool) :
    (keptLegs hX c top).map (Γ.keptBase X) = Γ.legs c top := by
  rw [keptLegs, List.map_pmap]
  simp [keptBase]

/-- An attached base of the graph without the annuli is one of the graph. -/
theorem mem_keptLegs (hX : ∀ r ∈ X, Γ.annular r = true) {c : Fin Γ.coupons} {top : Bool}
    {b : Fin (Fintype.card {r // r ∉ X}) × Bool} :
    b ∈ keptLegs hX c top ↔ Γ.keptBase X b ∈ Γ.legs c top := by
  rw [← map_keptLegs hX, List.mem_map_of_injective (Γ.keptBase_injective X)]

/-- The graph without some annuli. -/
def withoutAnnuli (hX : ∀ r ∈ X, Γ.annular r = true) : RibbonGraphB where
  ribbons := Fintype.card {r // r ∉ X}
  coupons := Γ.coupons
  dir i := Γ.dir (Γ.keptRibbon X i)
  annular i := Γ.annular (Γ.keptRibbon X i)
  legs := keptLegs hX
  legs_nodup c top := List.Nodup.of_map (Γ.keptBase X) <|
    (map_keptLegs hX c top).symm ▸ Γ.legs_nodup c top
  legs_disjoint c top c' top' h _ hb hb' :=
    Γ.legs_disjoint c top c' top' h ((mem_keptLegs hX).1 hb) ((mem_keptLegs hX).1 hb')
  annular_not_leg _ e c top hr hm :=
    Γ.annular_not_leg _ e c top hr ((mem_keptLegs hX).1 hm)

/-- A base is free in the graph without the annuli exactly if it is free in the graph. -/
theorem isFree_withoutAnnuli (hX : ∀ r ∈ X, Γ.annular r = true)
    (b : Fin (Fintype.card {r // r ∉ X}) × Bool) :
    (withoutAnnuli hX).IsFree b ↔ Γ.IsFree (Γ.keptBase X b) :=
  and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ => (mem_keptLegs hX).not)

variable [RightRigidCategory C]

/-- The objects at the bases of coupons are unchanged. -/
theorem baseColour_withoutAnnuli (hX : ∀ r ∈ X, Γ.annular r = true) (col : Fin Γ.ribbons → C)
    (c : Fin Γ.coupons) (top : Bool) :
    (withoutAnnuli hX).baseColour (fun i => col (Γ.keptRibbon X i)) c top =
      Γ.baseColour col c top := by
  unfold baseColour
  rw [← map_keptLegs hX c top, List.map_map]
  rfl

/-- The colouring without some annuli. -/
def Colouring.withoutAnnuli (col : Γ.Colouring C) (hX : ∀ r ∈ X, Γ.annular r = true) :
    (RibbonGraphB.withoutAnnuli hX).Colouring C where
  ribbon i := col.ribbon (Γ.keptRibbon X i)
  coupon c := eqToHom (baseColour_withoutAnnuli hX col.ribbon c false) ≫ col.coupon c ≫
    eqToHom (baseColour_withoutAnnuli hX col.ribbon c true).symm

end Without

namespace Diagram

variable [RightRigidCategory C] {A B : Boundary C} (D : Diagram A B)
  {X : Finset (Fin D.graph.ribbons)}

/-- The diagram without some of its annuli. -/
def withoutAnnuli (hX : ∀ r ∈ X, D.graph.annular r = true) : Diagram A B where
  graph := RibbonGraphB.withoutAnnuli hX
  colouring := D.colouring.withoutAnnuli hX
  strand i := D.strand (D.graph.keptRibbon X i)
  framing i := D.framing (D.graph.keptRibbon X i)
  plaque := D.plaque
  boundary_covered top a ha := by
    obtain ⟨b, hb, e⟩ := D.boundary_covered top a ha
    have hm : b.1 ∉ X := fun h => Bool.noConfusion (hb.1.symm.trans (hX _ h))
    refine ⟨((D.graph.keptRibbon X).symm ⟨b.1, hm⟩, b.2),
      (isFree_withoutAnnuli hX _).2 ?_, ?_⟩
    · show D.graph.IsFree (((D.graph.keptRibbon X) _).1, b.2)
      rw [Equiv.apply_symm_apply]
      exact hb
    · show D.strand ((D.graph.keptRibbon X) _).1 _ = _
      rw [Equiv.apply_symm_apply]
      exact e
  plaque_upward := D.plaque_upward
  strand_contDiff _ := D.strand_contDiff _
  framing_contDiff _ := D.framing_contDiff _
  plaque_contDiff := D.plaque_contDiff
  framing_independent _ := D.framing_independent _
  plaque_immersion := D.plaque_immersion
  annular_periodic _ := D.annular_periodic _
  strand_injective i j s s' hs hs' h :=
    (D.strand_injective _ _ s s' hs hs' h).imp
      (fun e => (D.graph.keptRibbon X).injective (Subtype.ext e)) id
  plaque_injective := D.plaque_injective
  strand_plaque i c s q hs hq h := by
    obtain ⟨e, top, hl, h'⟩ := D.strand_plaque _ c s q hs hq h
    exact ⟨e, top, (mem_keptLegs hX).2 hl, h'⟩
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [← map_keptLegs hX c top, List.forall₂_map_left_iff] at h3
    exact h3
  strand_mem_openCube i s hs h :=
    D.strand_mem_openCube _ s hs fun e he => h e ((isFree_withoutAnnuli hX _).2 he)
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := D.free_end _ ((isFree_withoutAnnuli hX b).1 hb)

/-- A kept ribbon misses the annuli left out. -/
theorem strand_ne_of_notMem (hX : ∀ r ∈ X, D.graph.annular r = true) {r r' : Fin D.graph.ribbons}
    (hr : r ∉ X) (hr' : r' ∈ X) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    D.strand r s ≠ D.strand r' t := fun h => by
  rw [← D.strand_fract (hX r' hr')] at h
  exact hr ((D.strand_injective _ _ _ _ hs ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ h).1 ▸ hr')

/-- **The figure without some annuli.** -/
theorem figure_withoutAnnuli (hX : ∀ r ∈ X, D.graph.annular r = true) :
    (D.withoutAnnuli hX).figure =
      ({z ∈ D.strandFigure | ∀ r ∈ X, ∀ s, z.1 ≠ D.strand r s}, D.couponFigure) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨⟨_, s, hs, a, ha, b, hb, c, rfl⟩,
      fun r hr t => D.strand_ne_of_notMem hX (D.graph.keptRibbon X i).2 hr hs t⟩
  · rintro ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hne⟩
    have hm : r ∉ X := fun hr => hne r hr s rfl
    refine ⟨(D.graph.keptRibbon X).symm ⟨r, hm⟩, s, hs, a, ha, b, hb, c, ?_⟩
    have e : ((D.graph.keptRibbon X ((D.graph.keptRibbon X).symm ⟨r, hm⟩)).1) = r := by
      rw [Equiv.apply_symm_apply]
    show _ = (D.strand _ s, (a * outward (D.graph.dir _)) • deriv (D.strand _) s,
      b • D.framing _ s + c • deriv (D.strand _) s, D.colouring.ribbon _)
    rw [e]
  · refine congrArg range (funext fun c => ?_)
    exact Prod.ext rfl (arrowMk_eqToHom_comp _ _ _)

/-- The points without some annuli. -/
theorem support_withoutAnnuli (hX : ∀ r ∈ X, D.graph.annular r = true) :
    (D.withoutAnnuli hX).support = (⋃ r ∈ (Xᶜ : Finset _), D.strand r '' Icc 0 1) ∪
      ⋃ c, D.plaque c '' unitSquare := by
  refine congrArg (· ∪ _) (Set.ext fun p => ?_)
  simp only [mem_iUnion, Finset.mem_compl]
  refine ⟨fun ⟨i, hi⟩ => ⟨_, (D.graph.keptRibbon X i).2, hi⟩, fun ⟨r, hr, hp⟩ => ?_⟩
  refine ⟨(D.graph.keptRibbon X).symm ⟨r, hr⟩, ?_⟩
  show p ∈ D.strand (D.graph.keptRibbon X _).1 '' Icc 0 1
  rwa [Equiv.apply_symm_apply]

end Diagram

end RibbonGraphB

end
