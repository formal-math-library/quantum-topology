import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingLinks
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.WickSubstantial

/-!
# Gluing in two steps into a substantial series

A series without struts between colours that are kept or glued has, glued to any series, no
struts between the kept ones. So gluing any product into a substantial series can be done in two
steps.

## Main results

* `DiagramSpace.isSubstantial_glue_left`, `JacobiSeries.pairing_mem_substantial_left`.
* `JacobiSeries.pairing_sum_left`: two steps, for a substantial first series.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

variable {k : Type u} [CommRing k] {C C' D E G H S : Type}

namespace DiagramSpace

/-- A glued diagram has no struts between the colours between which and to glued colours the first
one has none. -/
theorem isSubstantial_glue_left {V W L M : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] {T : Set C}
    {c : L → C ⊕ S} {d : M → C' ⊕ S} {G : Diagram V L} {H : Diagram W M}
    (hG : IsSubstantial (Sum.inl '' T ∪ Set.range Sum.inr) G c) (φ : ColourBijection c d) :
    IsSubstantial (Sum.inl '' T)
      ((G.sum H).glue φ.matching ((G.sum H).glueValid_of_involutive φ.matching_matching))
      φ.colour := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy ⟨⟨p, hpT, hp⟩, ⟨q, hqT, hq⟩⟩
  rcases x with a | b
  swap
  · exact Sum.inl_ne_inr hp
  rcases y with a₂ | b
  swap
  · exact Sum.inl_ne_inr hq
  simp only [ColourBijection.colour, Sum.inl.injEq] at hp hq
  have hcol : ∀ a' : L, ∀ h, ∀ r ∈ T, r = (c a').getLeft h → c a' ∈ Sum.inl '' T := fun a' h r hr e =>
    ⟨r, hr, by rw [e, Sum.inl_getLeft]⟩
  have ha := hcol a _ p hpT hp
  have ha₂ := hcol a₂ _ q hqT hq
  have hend : (G.sum H).glueEnd φ.matching (Sum.inr (Sum.inl a)) = Sum.inr (Sum.inl a₂) := by
    have h := congrArg (Diagram.glueIncl φ.matching) hxy
    rwa [Diagram.glueIncl_glue_pair] at h
  have hfix : Diagram.legMap φ.matching (Sum.inr (Sum.inl a) : HalfEdge (V ⊕ W) (L ⊕ M)) =
      Sum.inr (Sum.inl a) := congrArg Sum.inr hx
  have hpair : (G.sum H).pair (Sum.inr (Sum.inl a)) =
      Diagram.sumEquiv V W L M (Sum.inl (G.pair (Sum.inr a))) := by
    rw [← Diagram.sum_pair_inl]
    rfl
  have hj := Diagram.Joined.of_pair_eq (m := φ.matching) hpair
  have hbnd : ∀ z : HalfEdge (V ⊕ W) (L ⊕ M), Diagram.legMap φ.matching z = z →
      z ≠ Sum.inr (Sum.inl a) → (G.sum H).Joined φ.matching (Sum.inr (Sum.inl a)) z →
      z = Sum.inr (Sum.inl a₂) := fun z hz hne hj => by
    rw [← hend, (G.sum H).glueEnd_eq_of_joined φ.matching_matching hfix hz hne hj]
  rcases hga : G.pair (Sum.inr a) with ⟨v, i⟩ | a'
  · rw [hga, Diagram.sumEquiv_inl_inl] at hj
    exact Sum.inl_ne_inr (hbnd _ rfl Sum.inl_ne_inr hj)
  · rw [hga, Diagram.sumEquiv_inl_inr] at hj
    have hne : a' ≠ a := fun h => G.pair_ne (Sum.inr a) (hga.trans (congrArg Sum.inr h))
    have ha' : ¬ (c a').isRight := fun h => by
      obtain ⟨z, hz⟩ := Sum.isRight_iff.mp h
      exact hG a a' hga ⟨Or.inl ha, Or.inr ⟨z, hz.symm⟩⟩
    have := hbnd _ (by simp [Diagram.legMap, ColourBijection.matching, ha'])
      (by simpa using hne) hj
    simp only [Sum.inr.injEq, Sum.inl.injEq] at this
    exact hG a a' hga ⟨Or.inl ha, Or.inl (this ▸ ha₂)⟩

/-- The pairing keeps this kind of substantiality. -/
theorem pairing_mem_substantialPart_left {T : Set C} {x : DiagramSpace k (C ⊕ S)}
    (hx : x ∈ substantialPart k (Sum.inl '' T ∪ Set.range Sum.inr))
    (y : DiagramSpace k (C' ⊕ S)) :
    pairing k C C' S x y ∈ substantialPart k (Sum.inl '' T) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, m, G, c, hG, rfl⟩ := hx
    induction mem_substantialPart_empty y using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n', m', H, d, -, rfl⟩ := hy
      rw [pairing_of_of]
      exact Submodule.sum_mem _ fun φ _ => Submodule.smul_mem _ _
        (of_mem_substantialPart (isSubstantial_glue_left hG φ))
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha

end DiagramSpace

namespace JacobiSeries

/-- The pairing of series keeps this kind of substantiality. -/
theorem pairing_mem_substantial_left {T : Set C} {x : JacobiSeries k (C ⊕ S)}
    (hx : x ∈ substantial k (Sum.inl '' T ∪ Set.range Sum.inr)) (y : JacobiSeries k (C' ⊕ S)) :
    pairing k C C' S x y ∈ substantial k (Sum.inl '' T) := by
  rw [mem_substantial] at hx ⊢
  intro n
  rw [component_pairing]
  exact DiagramSpace.degreeProj_mem_substantialPart (Submodule.sum_mem _ fun i _ =>
    Submodule.sum_mem _ fun j _ => DiagramSpace.pairing_mem_substantialPart_left (hx i) _) n

/-- **Gluing two sets of colours in two steps into a substantial series.** -/
theorem pairing_sum_left {Y : JacobiSeries k (C ⊕ (G ⊕ H))}
    (hY : Y ∈ substantial k (Set.range Sum.inr)) (X : JacobiSeries k (D ⊕ G))
    (Z : JacobiSeries k (E ⊕ H)) :
    pairing k C (D ⊕ E) (G ⊕ H) Y
        (recolour k (Sum.map Sum.inl Sum.inl) X * recolour k (Sum.map Sum.inr Sum.inr) Z) =
      recolour k lastColours (pairing k D (C ⊕ E) G X
        (recolour k stepColours
          (pairing k (C ⊕ G) E H (recolour k (Equiv.sumAssoc C G H).symm Y) Z))) := by
  set Y' := recolour k (Equiv.sumAssoc C G H).symm Y with hY'def
  have hYT : Y' ∈ substantial k
      (Sum.inl '' Set.range (Sum.inr : G → C ⊕ G) ∪ Set.range Sum.inr) :=
    recolour_mem_substantial _ (by rintro (c | g | h) hm <;> simp at hm ⊢) hY
  have hY' : Y' ∈ substantial k (Set.range Sum.inr) :=
    substantial_anti Set.subset_union_right hYT
  have hstep : stepColours ⁻¹' Set.range (Sum.inr : G → (C ⊕ E) ⊕ G) ⊆
      Sum.inl '' Set.range (Sum.inr : G → C ⊕ G) := by
    rintro ((c | g) | e) ⟨b, hb⟩ <;> simp [stepColours] at hb ⊢
  set W := recolour k stepColours (pairing k (C ⊕ G) E H Y' Z)
  have hW : W ∈ substantial k (Set.range Sum.inr) :=
    recolour_mem_substantial _ hstep (pairing_mem_substantial_left hYT Z)
  refine GradedCompletion.ext fun n => ?_
  set M := 4 * (4 * n + 1) + 1 with hM
  have hn : 4 * n < M := by omega
  have hc : ∀ {A B : Type} (f : A → B) (x : JacobiSeries k A),
      GradedCompletion.component _ n (recolour k f x) =
        DiagramSpace.recolour k f (GradedCompletion.component _ n x) := fun f x => by
    rw [recolour, GradedCompletion.component_map]
  have hWM : DiagramSpace.recolour k stepColours (DiagramSpace.pairing k (C ⊕ G) E H
      (truncation Y' M) (truncation Z M)) ∈ DiagramSpace.substantialPart k (Set.range Sum.inr) :=
    DiagramSpace.recolour_mem_substantialPart _ hstep
      (DiagramSpace.pairing_mem_substantialPart_left (truncation_mem_substantialPart hYT M) _)
  rw [component_pairing_of_lt _ hY hn, truncation_mul,
    DiagramSpace.degreeProj_pairing_right hn (truncation_mem_substantialPart hY M),
    truncation_recolour, truncation_recolour (Sum.map Sum.inr Sum.inr), DiagramSpace.pairing_sum,
    DiagramSpace.degreeProj_recolour, hc,
    component_pairing_of_lt_right X hW (show 4 * n < 4 * n + 1 by omega),
    truncation_recolour stepColours, truncation_pairing Z hY' (Nat.lt_succ_self (4 * (4 * n + 1))),
    ← DiagramSpace.degreeTrunc_recolour]
  refine congrArg (DiagramSpace.recolour k lastColours) ?_
  rw [show DiagramSpace.recolour k (Equiv.sumAssoc C G H).symm (truncation Y M) = truncation Y' M
      from (truncation_recolour _ _ _).symm,
    DiagramSpace.pairing_comm (truncation X M), DiagramSpace.pairing_comm (truncation X (4 * n + 1)),
    DiagramSpace.degreeProj_recolour, DiagramSpace.degreeProj_recolour,
    DiagramSpace.degreeProj_pairing_left (Nat.lt_succ_self _) hWM,
    ← degreeTrunc_truncation X (show 4 * n + 1 ≤ M by omega),
    DiagramSpace.degreeProj_pairing_right (Nat.lt_succ_self _) hWM]

end JacobiSeries

end FiniteTypeFoundations

end
