import Canon.Jacobi.GluingPairing
import Canon.Lemmas.FiniteTypeFoundations.Join.JoinSpace

/-!
# Gluing a diagram into the chords from a joined skeleton to its colours

For a skeleton whose components are lists of colours, the chord kernel of a diagram has one chord
for each leg, from the component of the colour of the leg to that colour, the chords of a colour
following one another and the colours in their order along the component. Gluing the diagram into
it puts the legs of every colour, in all orders, on the joined skeleton.

## Main definitions and results

* `FiniteTypeFoundations.chordKernel`: the kernel.
* `FiniteTypeFoundations.skeletonPart_joinSum_chordKernel`: the sum of the gluings.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram

variable {S Y : Type} (D : TangleDiagram Y) {c : S → List Y} (hc : IsCutting c)

/-- The chords of a diagram: one for each leg, from the component through the colour of the leg to
that colour. The first end of a chord is on the skeleton. -/
def chordKernel : TangleDiagram (S ⊕ Y) where
  V := Empty
  L := D.L ⊕ D.L
  graph :=
    { pair := Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm D.L D.L)
      pair_pair := by
        rintro (⟨v, _⟩ | l | l)
        · exact v.elim
        · rfl
        · rfl
      pair_ne := by
        rintro (⟨v, _⟩ | l | l)
        · exact v.elim
        · exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)
        · exact fun h => Sum.inl_ne_inr (Sum.inr_injective h) }
  legs := Sum.elim (fun s => ((D.join c hc).legs s).map Sum.inl)
    fun y => (D.legs y).map Sum.inr
  legs_nodup := by
    rintro (s | y)
    · exact ((D.join c hc).legs_nodup s).map Sum.inl_injective
    · exact (D.legs_nodup y).map Sum.inr_injective
  legs_disjoint := by
    rintro (s | y) (s' | y') h a ha hb
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x', hx', e⟩ := List.mem_map.mp hb
      obtain rfl := Sum.inl_injective e
      exact (D.join c hc).legs_disjoint s s' (fun e => h (congrArg Sum.inl e)) hx hx'
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x', -, e⟩ := List.mem_map.mp hb
      exact Sum.inr_ne_inl e
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x', -, e⟩ := List.mem_map.mp hb
      exact Sum.inl_ne_inr e
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x', hx', e⟩ := List.mem_map.mp hb
      obtain rfl := Sum.inr_injective e
      exact D.legs_disjoint y y' (fun e => h (congrArg Sum.inr e)) hx hx'
  legs_cover := by
    rintro (l | l)
    · obtain ⟨s, hs⟩ := (D.join c hc).legs_cover l
      exact ⟨Sum.inl s, List.mem_map.mpr ⟨l, hs, rfl⟩⟩
    · obtain ⟨y, hy⟩ := D.legs_cover l
      exact ⟨Sum.inr y, List.mem_map.mpr ⟨l, hy, rfl⟩⟩
  linked_leg v := v.elim

variable (π : Equiv.Perm D.L)

/-- The gluing of the leg `x` to the coloured end of the chord of `π x`. -/
def kernelEmb : D.L ↪ (chordKernel D hc).L where
  toFun x := (Sum.inr (π x) : D.L ⊕ D.L)
  inj' _ _ h := π.injective (Sum.inr_injective h)

theorem matching_kernelEmb_inl (x : D.L) :
    matching (kernelEmb D hc π) (Sum.inl x) = Sum.inr (Sum.inr (π x)) :=
  rfl

theorem matching_kernelEmb_inr_inr (z : D.L) :
    matching (kernelEmb D hc π) (Sum.inr (Sum.inr z)) = Sum.inl (π.symm z) := by
  have h := matching_inr_apply (kernelEmb D hc π) (π.symm z)
  have h2 : kernelEmb D hc π (π.symm z) = Sum.inr z := congrArg Sum.inr (π.apply_symm_apply z)
  rwa [h2] at h

theorem matching_kernelEmb_inr_inl (z : D.L) :
    matching (kernelEmb D hc π) (Sum.inr (Sum.inl z)) = Sum.inr (Sum.inl z) :=
  matching_inr_of_not_exists _ (by rintro ⟨l, hl⟩; exact Sum.inr_ne_inl hl)

/-- The leg that replaces `x` after the gluing: the end on the skeleton of the chord of `π x`. -/
def kernelLegEquiv :
    D.L ≃ {y : D.L ⊕ (chordKernel D hc).L // matching (kernelEmb D hc π) y = y} :=
  Equiv.ofBijective
    (fun x => ⟨Sum.inr (Sum.inl (π x)), matching_kernelEmb_inr_inl D hc π (π x)⟩) (by
    constructor
    · intro a b h
      exact π.injective (Sum.inl_injective (Sum.inr_injective (congrArg Subtype.val h)))
    · rintro ⟨l | i | j, hy⟩
      · exact absurd hy (by rw [matching_kernelEmb_inl]; exact Sum.inr_ne_inl)
      · exact ⟨π.symm i, Subtype.ext (by
          change (Sum.inr (Sum.inl (π (π.symm i))) : D.L ⊕ (chordKernel D hc).L) = _
          rw [π.apply_symm_apply])⟩
      · exact absurd hy (by rw [matching_kernelEmb_inr_inr]; exact Sum.inl_ne_inr))

theorem kernelLegEquiv_apply (x : D.L) :
    (kernelLegEquiv D hc π x).1 = Sum.inr (Sum.inl (π x)) :=
  rfl

/-- A half-edge of the diagram is joined to the half-edge that replaces it. -/
theorem reach_kernelLegEquiv (a : HalfEdge D.V D.L) :
    (D.graph.sum (chordKernel D hc).graph).Reach (matching (kernelEmb D hc π))
      (glueIncl (matching (kernelEmb D hc π))
        (halfEdgeEquiv (Equiv.sumEmpty D.V Empty).symm (kernelLegEquiv D hc π) a))
      (sumEquiv D.V (chordKernel D hc).V D.L (chordKernel D hc).L (Sum.inl a)) := by
  rcases a with ⟨v, i⟩ | l
  · exact Reach.refl _ _ _
  · have h1 : (D.graph.sum (chordKernel D hc).graph).pair (Sum.inr (Sum.inr (Sum.inl (π l))))
        = Sum.inr (Sum.inr (Sum.inr (π l))) :=
      sum_pair_inr D.graph (chordKernel D hc).graph (Sum.inr (Sum.inl (π l)))
    have h2 : legMap (V := D.V ⊕ (chordKernel D hc).V) (matching (kernelEmb D hc π))
        (Sum.inr (Sum.inr (Sum.inr (π l)))) = Sum.inr (Sum.inl l) := by
      rw [legMap_inr, matching_kernelEmb_inr_inr, π.symm_apply_apply]
    have s1 := reach_pair (D.graph.sum (chordKernel D hc).graph)
      (matching (kernelEmb D hc π)) (Sum.inr (Sum.inr (Sum.inl (π l))))
    rw [h1] at s1
    have s2 := reach_legMap (D.graph.sum (chordKernel D hc).graph)
      (matching (kernelEmb D hc π)) (Sum.inr (Sum.inr (Sum.inr (π l))))
    rw [h2] at s2
    exact s1.trans s2

/-- Gluing into the kernel gives the graph of the diagram. -/
theorem glue_kernelEmb
    (h : (D.graph.sum (chordKernel D hc).graph).GlueValid (matching (kernelEmb D hc π))) :
    (D.graph.sum (chordKernel D hc).graph).glue (matching (kernelEmb D hc π)) h
      = D.graph.map
          (halfEdgeEquiv (Equiv.sumEmpty D.V Empty).symm (kernelLegEquiv D hc π)) := by
  have hm := matching_matching (kernelEmb D hc π)
  refine glue_eq_map_of_reach _ hm h D.graph _ fun a => ?_
  refine (reach_kernelLegEquiv D hc π a).trans (Reach.trans ?_
    ((reach_kernelLegEquiv D hc π (D.graph.pair a)).symm hm))
  have h1 := reach_pair (D.graph.sum (chordKernel D hc).graph) (matching (kernelEmb D hc π))
    (sumEquiv D.V (chordKernel D hc).V D.L (chordKernel D hc).L (Sum.inl a))
  rwa [sum_pair_inl] at h1

/-- Every such gluing gives a diagram. -/
theorem glueAdmissible_kernelEmb :
    D.forgetColours.GlueAdmissible (chordKernel D hc) (kernelEmb D hc π) := by
  have hm := matching_matching (kernelEmb D hc π)
  have hv := (D.graph.sum (chordKernel D hc).graph).glueValid_of_involutive hm
  refine ⟨hv, ?_, ?_⟩
  · refine (glueProper_iff_reach _ hm).mpr ?_
    rintro (l | i | j)
    · exact ⟨_, legMap_glueIncl _ _, (reach_kernelLegEquiv D hc π (Sum.inr l)).symm hm⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl i)),
        congrArg Sum.inr (matching_kernelEmb_inr_inl D hc π i), Reach.refl _ _ _⟩
    · refine ⟨Sum.inr (Sum.inr (Sum.inl j)),
        congrArg Sum.inr (matching_kernelEmb_inr_inl D hc π j), ?_⟩
      have h1 : (D.graph.sum (chordKernel D hc).graph).pair (Sum.inr (Sum.inr (Sum.inr j)))
          = Sum.inr (Sum.inr (Sum.inl j)) :=
        sum_pair_inr D.graph (chordKernel D hc).graph (Sum.inr (Sum.inr j))
      have s1 := reach_pair (D.graph.sum (chordKernel D hc).graph)
        (matching (kernelEmb D hc π)) (Sum.inr (Sum.inr (Sum.inr j)))
      rwa [h1] at s1
  · change ∀ v : D.V ⊕ Empty, ∃ l, ((D.graph.sum (chordKernel D hc).graph).glue
      (matching (kernelEmb D hc π)) hv).Linked (Sum.inl v) (Sum.inr l)
    rw [glue_kernelEmb D hc π hv]
    exact (forall_exists_linked_map_iff D.graph _ _).mpr D.linked_leg

variable (h : D.forgetColours.GlueAdmissible (chordKernel D hc) (kernelEmb D hc π))

/-- After the gluing no coloured leg is left. -/
theorem numLegs_inr_glueInto_kernelEmb (y : Y) :
    (D.forgetColours.glueInto (chordKernel D hc) (kernelEmb D hc π) h).numLegs (Sum.inr y) = 0 := by
  refine List.length_eq_zero_iff.mpr (List.filterMap_eq_nil_iff.mpr fun l hl => ?_)
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hl
  refine dif_neg fun hz => ?_
  exact Sum.inl_ne_inr ((matching_kernelEmb_inr_inr D hc π z).symm.trans hz)

/-- The glued diagram is the diagram with its legs moved by `π⁻¹` and joined. -/
theorem iso_glueInto_kernelEmb (κ : S → SiteKind) :
    TangleDiagram.Iso κ ((D.join c hc).permLegs π.symm)
      ((D.forgetColours.glueInto (chordKernel D hc) (kernelEmb D hc π) h).skeletonPart
        (numLegs_inr_glueInto_kernelEmb D hc π h)) := by
  refine ⟨(Equiv.sumEmpty D.V Empty).symm, kernelLegEquiv D hc π, glue_kernelEmb D hc π h.fst,
    fun s => SiteKind.SameLegs.of_eq _ ?_⟩
  change (((D.join c hc).legs s).map Sum.inl).filterMap _ =
    (((D.join c hc).legs s).map π.symm).map (kernelLegEquiv D hc π)
  refine Eq.trans (List.filterMap_map (f := (Sum.inl : D.L → D.L ⊕ D.L))) ?_
  refine Eq.trans ?_ List.map_map.symm
  refine List.filterMap_eq_map_iff_forall_eq_some.mpr fun z _ => ?_
  refine (dif_pos (matching_kernelEmb_inr_inl D hc π z)).trans (congrArg some (Subtype.ext ?_))
  change _ = (kernelLegEquiv D hc π (π.symm z)).1
  rw [kernelLegEquiv_apply, π.apply_symm_apply]
  rfl

omit h in
open Classical in
/-- **Gluing a diagram into its chord kernel**: the sum, over the permutations of the legs that
keep their colours, of the joined diagram with its legs moved. -/
theorem skeletonPart_joinSum_chordKernel (k : Type*) [CommRing k] (κ : S → SiteKind) :
    TangleSpace.skeletonPart k (Sum.elim κ fun _ : Y => SiteKind.asterisk)
        (fun _ => Or.inl rfl)
        (D.joinSum k (Sum.elim κ fun _ : Y => SiteKind.asterisk) (chordKernel D hc)) =
      ∑ π : {π : Equiv.Perm D.L // ∀ x, D.site (π x) = D.site x},
        TangleSpace.of k κ ((D.join c hc).permLegs π.1.symm) := by
  unfold TangleDiagram.joinSum
  rw [map_sum]
  symm
  refine Fintype.sum_of_injective
    (fun π : {π : Equiv.Perm D.L // ∀ x, D.site (π x) = D.site x} => kernelEmb D hc π.1)
    (fun p q e => Subtype.ext (Equiv.ext fun x =>
      Sum.inr_injective (DFunLike.congr_fun e x))) _ _ (fun φ hφ => ?_) fun p => ?_
  · refine (congrArg _ (dif_neg ?_)).trans (map_zero _)
    rintro ⟨hmem, -⟩
    refine hφ ?_
    have hl : ∀ x, ∃ z, φ x = Sum.inr z ∧ D.site z = D.site x := fun x => by
      obtain ⟨z, hz, e⟩ := List.mem_map.mp (hmem _ x (D.mem_legs_site x))
      exact ⟨z, e.symm, D.site_eq_of_mem hz⟩
    choose f hf hsite using hl
    have hinj : Function.Injective f := fun a b e => φ.injective (by rw [hf, hf, e])
    exact ⟨⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hsite⟩,
      DFunLike.ext _ _ fun x => (hf x).symm⟩
  · have hadm := glueAdmissible_kernelEmb D hc p.1
    have hmem : ∀ y, ∀ l ∈ D.legs y,
        kernelEmb D hc p.1 l ∈ (chordKernel D hc).legs (Sum.inr y) := fun y l hl => by
      refine List.mem_map.mpr ⟨p.1 l, ?_, rfl⟩
      have e := D.mem_legs_site (p.1 l)
      rwa [p.2, D.site_eq_of_mem hl] at e
    rw [dif_pos ⟨hmem, hadm⟩, TangleSpace.skeletonPart_of,
      dif_pos (numLegs_inr_glueInto_kernelEmb D hc p.1 hadm)]
    exact (TangleSpace.of_iso (iso_glueInto_kernelEmb D hc p.1 hadm κ)).symm

end FiniteTypeFoundations

end
