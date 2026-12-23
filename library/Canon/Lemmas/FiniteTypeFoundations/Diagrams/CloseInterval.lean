import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ClosingKernel

/-!
# Closing the only interval among circles

On a skeleton with circles and one interval the legs of the interval may be rotated: by STU the
cost is the sum of the link relators at the circles, and these vanish as a leg may be carried
round a circle. So closing this interval is one to one, as for a single line.

## Main results

* `FiniteTypeFoundations.linkRelator_eq_zero_of_circle`: link relators at a circle vanish.
* `FiniteTypeFoundations.closeStrands_injective_of_circles`: closing the interval is one to one.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.TangleDiagram Jacobi.TangleSpace

/-- Leaving out entries keeps rotations. -/
theorem isRotated_filterMap {α β : Type*} (g : α → Option β) {l l' : List α}
    (h : l.IsRotated l') : (l.filterMap g).IsRotated (l'.filterMap g) := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.filterMap_append]
  conv_lhs => rw [← List.take_append_drop (n % l.length) l, List.filterMap_append]
  exact List.isRotated_append

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] {κ κ' : S → SiteKind} {s : S}

/-- **A link relator at a circle vanishes**, whatever the leg. -/
theorem linkRelator_eq_zero_of_circle (hs : κ s = SiteKind.circle) (D : TangleDiagram S)
    (ℓ : D.L) : linkRelator (k := k) κ s D ℓ = 0 := by
  obtain ⟨E, a, ha, h⟩ := exists_linkRelator_eq (k := k) κ s D ℓ
  obtain ⟨u, w, huw⟩ := List.append_of_mem ha
  have hperm : (a :: (w ++ u)).Perm (E.legs s) := by
    rw [huw, ← List.cons_append]
    exact List.perm_append_comm
  have hperm' : ((w ++ u) ++ [a]).Perm (E.legs s) :=
    (List.perm_append_singleton a _).trans hperm
  have hr : (a :: (w ++ u)).IsRotated (E.legs s) := by
    rw [huw, ← List.cons_append]
    exact List.isRotated_append
  have hr' : ((w ++ u) ++ [a]).IsRotated (E.legs s) :=
    List.isRotated_append.trans hr
  have h1 : of k κ (E.setLegs s (a :: (w ++ u))) = of k κ E :=
    of_iso (Iso.setLegs_of_isRotated E hs hperm hr)
  have h2 : of k κ (E.setLegs s ((w ++ u) ++ [a])) = of k κ E :=
    of_iso (Iso.setLegs_of_isRotated E hs hperm' hr')
  have hlink := linkRelator_setLegs_append_singleton (k := k) (Or.inr hs) E hperm
  rw [h1, h2, sub_self] at hlink
  rw [← h, ← hlink]
  -- moving the leg round the circle does not change the relator
  unfold linkRelator
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv : v.1 ∈ (E.setLegs s ((w ++ u) ++ [a])).legs s ↔ v.1 ∈ E.legs s := by
    rw [setLegs_legs_self E hperm']
    exact hperm'.mem_iff
  by_cases hm : v.1 ∈ E.legs s
  · rw [if_pos hm]
    refine Eq.trans ?_ (if_pos (hv.mpr hm)).symm
    have hlegs : (E.fuse v.1 a v.2).legs s = (E.legs s).filterMap (E.keepLeg a) := rfl
    refine Eq.trans ?_ (congrArg (of k κ) (setLegs_fuse E s hperm' v.1 a v.2)).symm
    refine (of_iso (Iso.setLegs_of_isRotated (E.fuse v.1 a v.2) hs ?_ ?_)).symm
    · rw [hlegs]
      exact hperm'.filterMap _
    · rw [hlegs]
      exact isRotated_filterMap _ hr'
  · rw [if_neg hm]
    exact (if_neg (mt hv.mp hm)).symm

variable [Invertible (2 : k)]

/-- Diagrams that are identified when the interval is closed have one class before. -/
theorem of_eq_of_iso_closed (hs : κ s = SiteKind.interval) (hs' : κ' s = SiteKind.circle)
    (ho : ∀ t, t ≠ s → κ t = SiteKind.circle ∧ κ' t = SiteKind.circle) {D E : TangleDiagram S}
    (h : Iso κ' D E) : of k κ E = of k κ D := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  obtain ⟨n, hn⟩ : (E.legs s).IsRotated ((D.legs s).map g) := by
    have := hlegs s
    rw [hs'] at this
    exact this
  have hperm : ((E.legs s).rotate n).Perm (E.legs s) := List.rotate_perm _ n
  have hrot := of_setLegs_rotate_sub_mem (k := k) (Or.inl hs) ⊥
    (fun D t ℓ ht => (Submodule.mem_bot k).mpr (linkRelator_eq_zero_of_circle (ho t ht).1 D ℓ))
    E (List.Perm.refl _) n
  rw [Submodule.mem_bot, sub_eq_zero, setLegs_self] at hrot
  rw [hrot]
  refine of_iso (k := k) (show Iso κ D (E.setLegs s ((E.legs s).rotate n)) from
    ⟨f, g, hgraph, fun t => ?_⟩)
  by_cases ht : t = s
  · subst ht
    change (κ t).SameLegs ((E.setLegs t ((E.legs t).rotate n)).legs t) ((D.legs t).map g)
    rw [setLegs_legs_self E hperm, hn, hs]
    rfl
  · change (κ t).SameLegs ((E.setLegs s ((E.legs s).rotate n)).legs t) ((D.legs t).map g)
    rw [setLegs_legs_of_ne E _ ht, (ho t ht).1, ← (ho t ht).2]
    exact hlegs t

/-- **Closing the only interval among circles is one to one.** -/
theorem closeStrands_injective_of_circles (hs : κ s = SiteKind.interval)
    (hs' : κ' s = SiteKind.circle)
    (ho : ∀ t, t ≠ s → κ t = SiteKind.circle ∧ κ' t = SiteKind.circle)
    (h : ∀ t, κ' t = κ t ∨ (κ t = SiteKind.interval ∧ κ' t = SiteKind.circle)) :
    Function.Injective (closeStrands k κ κ' h) := by
  have hline : ∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.circle := fun t => by
    by_cases ht : t = s
    · exact Or.inl (ht ▸ hs)
    · exact Or.inr (ho t ht).1
  have hcircle : ∀ t, κ' t = SiteKind.circle := fun t => by
    by_cases ht : t = s
    · exact ht ▸ hs'
    · exact (ho t ht).2
  let cut : TangleSpace k κ' →ₗ[k] TangleSpace k κ :=
    lift (fun D => of k κ D)
      (fun _ _ hDE => of_eq_of_iso_closed hs hs' ho hDE)
      (fun D v _ _ hij => of_swapSlots D v hij)
      (fun D _ _ hD hvw => of_ihx D hD hvw)
      (fun D t _ _ _ _ hpq _ hl => of_stu D hpq (hline t) hl)
      (fun _ t _ ht _ => absurd ((hcircle t).symm.trans ht) (by simp))
  refine Function.LeftInverse.injective (g := cut) fun x => ?_
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    rw [closeStrands_of]
    exact lift_of _ _ _ _ _ _ D
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

end FiniteTypeFoundations

end
