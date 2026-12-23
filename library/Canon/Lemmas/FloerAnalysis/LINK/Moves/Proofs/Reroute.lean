/-
One axis of a placed diagram is rerouted.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Exchange
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.RoundFamilies
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Successor

/-!
# Rerouting one axis

In a placed diagram with axes off a system which is null in the closed side, one axis may be
replaced by any other axis off the system and the other axes of its side: the family of the
system and rounds about the other axes misses both, and the exchange of families keeps the diagram
placed.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_reroute_lower`: a lower axis is rerouted.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_reroute_upper`: an upper axis is rerouted.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open Canon

noncomputable section

namespace FloerAnalysis.Link

open MOV

variable {M : Canon.ClosedOrientedManifold 3} {k : ℕ}

namespace LinkPointed.IsPlacedFor

variable {r : ℕ} {P : LinkPointed k} {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r}
  {U : Set M.carrier} {e : P.D.Surface → M.carrier}

/-- **Rerouting a lower axis.**  It becomes any axis off the others and off a system null in the
closed side, after moves which change the lower circles only. -/
theorem exists_reroute_lower (h : P.IsPlacedFor L comp U e)
    {G : Fin P.D.genus → Circle → P.D.Surface} (hG : IsSystem ∅ G)
    (hGnull : ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure U ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (G j u))
    {ξ : Fin k → ℂ → P.D.Surface}
    (hξ : IsAxes P.z P.w ((⋃ j, range (P.D.lower j)) ∪ ⋃ j, range (G j)) ξ) {i : Fin k}
    {ζ : ℂ → P.D.Surface} (hζ : IsAxes P.z P.w (⋃ j, range (G j)) (update ξ i ζ)) :
    ∃ (a : Fin P.D.d → Circle → P.D.Surface) (ha : INV.IsPointedFamily P.D.w a)
      (hx : HeegaardFloer.CurveFamily.Crosses a P.D.upper),
      LeadsTo ⟨k, P, comp⟩ ⟨k, P.withFamilies ha (INV.isPointedFamily_upper P.D) hx, comp⟩ ∧
      (P.withFamilies ha (INV.isPointedFamily_upper P.D) hx).IsPlacedFor L comp U e ∧
      IsAxes P.z P.w (⋃ j, range (a j)) ξ ∧ IsAxes P.z P.w (⋃ j, range (a j)) (update ξ i ζ) := by
  obtain ⟨a, ha, hξa, hζa, hnull⟩ := exists_rerouteFamily P h.isEmbedding.continuous
    (fun x => frontier_subset_closure (h.range_eq.le (mem_range_self x))) hG hGnull
    (hξ.mono subset_union_right) hζ fun _ => Or.inr rfl
  have hAa : Disjoint (axisSet ξ ∪ axisSet (update ξ i ζ)) (⋃ j, range (a j)) :=
    disjoint_union_left.2 ⟨disjoint_iUnion_left.2 hξa.avoids, disjoint_iUnion_left.2 hζa.avoids⟩
  obtain ⟨a', ha', hx, hiso, hξ', hleads, hplaced⟩ := h.exists_exchange_lower ha
    (fun m => disjoint_left.1 hAa (Or.inl (mem_iUnion.2 ⟨m, -1, ⟨-1, by norm_num, by simp⟩,
      hξa.left m⟩))) hnull
    ⟨hξ.isDisc, hξ.left, hξ.right, hξ.disjoint, fun m =>
      disjoint_union_right.2 ⟨(disjoint_union_right.1 (hξ.avoids m)).1, hξa.avoids m⟩⟩
    (hξa.isCompact_axisSet.union hζa.isCompact_axisSet).isClosed hAa
  refine ⟨a', ha', hx, hleads, hplaced, hξ', ⟨hζ.isDisc, hζ.left, hζ.right, hζ.disjoint, fun m =>
    (disjoint_of_isotopy hiso).mono_left (fun q hq => ?_)⟩⟩
  exact Or.inr (Or.inr (mem_iUnion.2 ⟨m, hq⟩))

/-- **Rerouting an upper axis.**  It becomes any axis off the others and off a system null outside
the side, after moves which change the upper circles only. -/
theorem exists_reroute_upper (h : P.IsPlacedFor L comp U e)
    {G : Fin P.D.genus → Circle → P.D.Surface} (hG : IsSystem ∅ G)
    (hGnull : ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Uᶜ ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (G j u))
    {π : Equiv.Perm (Fin k)} {η : Fin k → ℂ → P.D.Surface}
    (hη : IsAxes P.w (P.z ∘ π) ((⋃ j, range (P.D.upper j)) ∪ ⋃ j, range (G j)) η) {i : Fin k}
    {ζ : ℂ → P.D.Surface} (hζ : IsAxes P.w (P.z ∘ π) (⋃ j, range (G j)) (update η i ζ)) :
    ∃ (b : Fin P.D.d → Circle → P.D.Surface) (hb : INV.IsPointedFamily P.D.w b)
      (hx : HeegaardFloer.CurveFamily.Crosses P.D.lower b),
      LeadsTo ⟨k, P, comp⟩ ⟨k, P.withFamilies (INV.isPointedFamily_lower P.D) hb hx, comp⟩ ∧
      (P.withFamilies (INV.isPointedFamily_lower P.D) hb hx).IsPlacedFor L comp U e ∧
      IsAxes P.w (P.z ∘ π) (⋃ j, range (b j)) η ∧
      IsAxes P.w (P.z ∘ π) (⋃ j, range (b j)) (update η i ζ) := by
  obtain ⟨b, hb, hηb, hζb, hnull⟩ := exists_rerouteFamily P h.isEmbedding.continuous
    (U := Uᶜ) (fun x hx => (h.mark_mem_closure_sdiff x).2 hx) hG hGnull
    (hη.mono subset_union_right) hζ fun _ => Or.inl rfl
  have hAb : Disjoint (axisSet η ∪ axisSet (update η i ζ)) (⋃ j, range (b j)) :=
    disjoint_union_left.2 ⟨disjoint_iUnion_left.2 hηb.avoids, disjoint_iUnion_left.2 hζb.avoids⟩
  obtain ⟨b', hb', hx, hiso, hη', hleads, hplaced⟩ := h.exists_exchange_upper hb
    (fun m => disjoint_left.1 hAb (Or.inl (mem_iUnion.2 ⟨π.symm m, 1, ⟨1, by norm_num, by simp⟩,
      by simpa using hηb.right (π.symm m)⟩))) hnull
    ⟨hη.isDisc, hη.left, hη.right, hη.disjoint, fun m =>
      disjoint_union_right.2 ⟨(disjoint_union_right.1 (hη.avoids m)).1, hηb.avoids m⟩⟩
    (hηb.isCompact_axisSet.union hζb.isCompact_axisSet).isClosed hAb
  refine ⟨b', hb', hx, hleads, hplaced, hη', ⟨hζ.isDisc, hζ.left, hζ.right, hζ.disjoint, fun m =>
    (disjoint_of_isotopy hiso).mono_left (fun q hq => ?_)⟩⟩
  exact Or.inr (Or.inr (mem_iUnion.2 ⟨m, hq⟩))

end LinkPointed.IsPlacedFor

end FloerAnalysis.Link

end
