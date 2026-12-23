/-
Forgetting how surfaces lie in the cylinder is bijective on their classes.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.Records
import Canon.Lemmas.BarNatan.EmbeddedLocal.StarModule

/-!
# Classes of surfaces and of their records

The classes of the surfaces between two curves in the cylinder form a handle theory.  If the class
of a surface goes to that of its record in `Cob³/l`, then every class in `Cob³/l` comes from exactly
one class of surfaces.

Every record arises from disks by attaching tubes, and by `4Tu` it is enough to attach those tubes
that a surface can have.  So the map is onto.  Surfaces closed off by lids, with handles on one
component, generate the classes of surfaces.  There are as many of them as `Cob³/l` has coordinates
over the polynomials, so the map is injective.

## Main results

* `RefinedNotions.EmbeddedLocal.bijective_of_isUnderlying`
-/

open Set Function FurtherNotions FurtherNotions.AnnularCobordism

noncomputable section

namespace RefinedNotions.EmbeddedLocal

open BarNatan BarNatan.Cobordism BarNatan.CylinderCobordism BarNatan.Underlying
open ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {hb : StrictMono fun i => (b i).arg}
  {hS : IsSmoothing (range b) S} {hS' : IsSmoothing (range b) S'}

/-- **Classes of surfaces and of their records.**  Let `G` take the class of a surface to that of
its record, and a handle on the component of the base point to an operator.  If a line leads from
each point of a surface to this component, then `G` is bijective. -/
theorem bijective_of_isUnderlying {V : Type*} [AddCommGroup V] (T : HandleTheory (range b) S' S V)
    {G : V →+ (Cob3l.of (smoothing hb hS) ⟶ Cob3l.of (smoothing hb hS'))}
    (hG : ∀ {W X}, W.dots = ∅ → IsUnderlying hb hS hS' W.surface X → G (T.cls W) = Cob3l.homMk X)
    {H : (Cob3l.of (smoothing hb hS) ⟶ Cob3l.of (smoothing hb hS')) →+
      (Cob3l.of (smoothing hb hS) ⟶ Cob3l.of (smoothing hb hS'))}
    (hH : ∀ v, G (T.handle v) = H (G v)) (hV : ∀ v, v ∈ AddSubgroup.closure (range T.cls))
    {s : Port (smoothing hb hS) (smoothing hb hS')}
    (hs : ∀ W : DecoratedCobordism (range b) S' S,
      T.base ∈ component W.surface (edge hb hS hS' s))
    (hL : ∀ W : DecoratedCobordism (range b) S' S, W.dots = ∅ →
      ∀ r ∈ W.surface ∩ interior solidCylinder, ∃ m f,
        IsBaseLine (interior solidCylinder) T.base W.surface m f ∧ f (lastPoint m) = r)
    (X₀ : DecoratedCobordism (range b) S' S) : Bijective G := by
  obtain ⟨ι, A, D, x, E, h1, h2, h3, h4, h5, h6, h7⟩ := T.exists_lidded X₀
  have hA : IsCobordism (range b) S' S A := h5 ∅ ▸ (E ∅).isCobordism
  have hE : (E ∅).dots = ∅ := (h6 ∅).trans (image_empty x)
  obtain ⟨Y, hY⟩ := exists_isUnderlying hb hS hS' hA
  obtain ⟨hYc, hYg, hYr⟩ := disks_of_contractibleSpace hY hA fun K hK => (h3 K hK).1
  have hYX : Y ∈ records hb hS hS' := ⟨hYc, E ∅, hE, (h5 ∅).symm ▸ hY⟩
  -- a function of cobordisms is zero on all stars if it is zero on the records of surfaces
  have key : ∀ {M : Type} [AddCommGroup M] (f : Cobordism (smoothing hb hS) (smoothing hb hS') → M),
      (∀ C p q r t, f (attach C p q) + f (attach C r t) = f (attach C p r) + f (attach C q t)) →
      (∀ X ∈ records hb hS hS', f X = 0) → ∀ C, IsStar s C → f C = 0 := fun f hf h0 C hC =>
    hC.eq_zero hf h0 (fun X hX => attach_mem_records_of_rel hX (X.rel.refl s))
      (fun X hX x => eqvGen_attach_mem_records hL hs hX x) hYX hYc hYg hYr
  have hsurj : Surjective G := by
    have h8 : Cob3l.starSpan s ≤ AddSubgroup.toIntSubmodule G.range := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨C, hC, rfl⟩
      refine (QuotientAddGroup.eq_zero_iff _).1 (key (fun C =>
        (QuotientAddGroup.mk (Cob3l.homMk C) : _ ⧸ G.range)) (fun C p q r t => ?_) ?_ C hC)
      · rw [← QuotientAddGroup.mk_add, Cob3l.homMk_attach, QuotientAddGroup.mk_add]
      · rintro X ⟨-, W, hW, hX⟩
        exact (QuotientAddGroup.eq_zero_iff _).2 ⟨T.cls W, hG hW hX⟩
    exact fun f => h8 (Cob3l.starSpan_eq_top s ▸ Submodule.mem_top)
  have hHs : ∀ C, IsStar s C → H (Cob3l.homMk C) = Cob3l.homMk (C.attach s s) := fun C hC => by
    refine sub_eq_zero.1 (key (fun C => H (Cob3l.homMk C) - Cob3l.homMk (C.attach s s))
      (fun C p q r t => ?_) ?_ C hC)
    · rw [sub_add_sub_comm, sub_add_sub_comm, ← map_add, ← map_add, Cob3l.homMk_attach C p q,
        attach_attach C p q, attach_attach C r t, attach_attach C p r, attach_attach C q t,
        Cob3l.homMk_attach (C.attach s s) p q]
    · rintro X ⟨-, W, hW, hX⟩
      obtain ⟨N, hN, hc, hNX⟩ := exists_handle T (hs W) hW hX
      rw [← hG hN hNX, hc, hH, hG hW hX, sub_self]
  -- one port on each component of the surface of lids
  have hmem := fun y => component_edge_mem_pieces hb hS (hS' := hS') hA y
  have hport : ∀ i, ∃ y, D i ⊆ component A (edge hb hS hS' y) := fun i => by
    have hi := h2 i (h4 i)
    obtain ⟨y, hy⟩ := (exists_eq_component_edge_or hb hS hA ⟨x i, hi, rfl⟩).resolve_right
      (closedPieces_eq_empty hA hY hYc ▸ notMem_empty _)
    exact ⟨y, hy ▸ (h1 i).subset_connectedComponentIn (h4 i) (h2 i)⟩
  choose y hy using hport
  have hyi : ∀ i j, component A (edge hb hS hS' (y i)) = component A (edge hb hS hS' (y j)) →
      i = j := fun i j h => (h3 _ (hmem (y i))).2.unique (hy i) (h ▸ hy j)
  obtain ⟨i₀, hi₀, -⟩ := (h3 _ (hmem s)).2
  have hi₀' := eq_of_mem_pieces (hmem s) (hmem (y i₀)) (hi₀ (h4 i₀)) (hy i₀ (h4 i₀))
  have : Finite ι := by
    have := locallyConnectedSpace_of_isCobordism hA
    have := (finite_pieces hA.2.2.1).to_subtype
    exact Finite.of_injective (fun i => (⟨_, hmem (y i)⟩ : pieces A)) fun i j h =>
      hyi i j (congrArg Subtype.val h)
  obtain ⟨ψ, hψ, hψX⟩ := Cob3l.exists_surjective_addMonoidHom (y := y) (i₀ := i₀)
    (hYr _ _ ((hY.rel_iff _ _).2 hi₀'))
    (fun i j h => hyi i j ((hY.rel_iff _ _).1 (Y.rel_of_onCircle h))) hHs
  refine ⟨injective_of_surjective_of_closure (J := {t : Set ι // i₀ ∉ t}) (h := T.handle)
    (v := fun t => T.cls (E t)) hsurj ?_ hψ fun u => by rw [hH, hψX], hsurj⟩
  refine fun u => (AddSubgroup.closure_le _).2 ?_ (hV u)
  rintro _ ⟨X, rfl⟩
  refine (AddSubgroup.closure_le _).2 ?_ (h7 X)
  rintro _ ⟨t, n, rfl⟩
  by_cases ht : i₀ ∈ t
  · refine AddSubgroup.subset_closure ⟨⟨t \ {i₀}, fun h => h.2 rfl⟩, n + 1, ?_⟩
    rw [iterate_succ_apply, T.cls_eq_handle_of_base (W := E t) (W' := E (t \ {i₀})) (p := x i₀)]
    · rw [h5, h5]
    · rw [h6, h6, ← image_insert_eq, insert_sdiff_singleton, insert_eq_of_mem ht]
    · rw [h6]
      rintro ⟨i, hi, hix⟩
      exact hi.2 (hyi i i₀ (eq_of_mem_pieces (hmem _) (hmem _) (hy i (h4 i))
        (hix ▸ hy i₀ (h4 i₀))))
    · have h8 := hs (E t)
      rw [h5] at h8 ⊢
      exact component_edge_eq hA h8 ▸ hi₀ (h4 i₀)
  · exact AddSubgroup.subset_closure ⟨⟨t, ht⟩, n, rfl⟩

end RefinedNotions.EmbeddedLocal
