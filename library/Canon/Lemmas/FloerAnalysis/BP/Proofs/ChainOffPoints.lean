/-
A chain of steps of circles pushed off further points that lie near the basepoints along paths.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.LowerExchange

/-!
# Chains of steps off further points

A chain of isotopies and handleslides between two pointed families misses a neighbourhood of the
basepoints.  When each of some further points is joined to a basepoint by a connected set off both
families and off the other marked points, a diffeomorphism which fixes both families and the
basepoints carries points of this neighbourhood to all further points.  So it carries the chain
to one between the same families off all marked points.

## Main results

* `FloerAnalysis.BP.exists_chain_off_neighbourhood_points`, `FloerAnalysis.BP.exists_chain_off_points`.
-/

open Set Function Relation Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

open INV (IsFamilyStepOff)

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {k d : ℕ} {w : Fin k → S} {γ γ' : Fin d → Circle → S}

/-- **Chains off a neighbourhood of further points.**  If each further point is in one connected
set with some basepoint, off both families and off the other marked points, two families joined by
steps are joined by steps off an open set that holds all further points. -/
theorem exists_chain_off_neighbourhood_points {ι : Type*} [Finite ι] {z : ι → S}
    (hγ : ∀ l, Continuous (γ l)) (hγ' : ∀ l, Continuous (γ' l))
    (h : ReflTransGen (IsFamilyStepOff w ∅) γ γ') (hzw : ∀ i, z i ∉ range w)
    (hC : ∀ i, ∃ (m : Fin k) (C : Set S), IsPreconnected C ∧ z i ∈ C ∧ w m ∈ C ∧
      Disjoint C ((⋃ l, range (γ l)) ∪ ⋃ l, range (γ' l)) ∧
      C ∩ (range w ∪ range z) ⊆ {z i, w m}) :
    ∃ N : Set S, IsOpen N ∧ range z ⊆ N ∧ ReflTransGen (IsFamilyStepOff w N) γ γ' := by
  classical
  cases nonempty_fintype ι
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨N, hN, hwN, hchain⟩ := exists_chain_off_neighbourhood h
  set Γ : Set S := (⋃ l, range (γ l)) ∪ ⋃ l, range (γ' l)
  have hΓ : IsClosed Γ :=
    (isClosed_iUnion_of_finite fun l => (isCompact_range (hγ l)).isClosed).union
      (isClosed_iUnion_of_finite fun l => (isCompact_range (hγ' l)).isClosed)
  suffices key : ∀ s : Finset ι, ∃ E : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ n, E (w n) = w n) ∧ (∀ x ∈ Γ, E x = x) ∧ ∀ i ∈ s, z i ∈ E '' N by
    obtain ⟨E, hEw, hEΓ, hEz⟩ := key Finset.univ
    refine ⟨E '' N, E.toHomeomorph.isOpenMap N hN,
      range_subset_iff.2 fun i => hEz i (Finset.mem_univ i), ?_⟩
    have hmap : ReflTransGen (IsFamilyStepOff w (E '' N)) (fun l => E ∘ γ l)
        fun l => E ∘ γ' l :=
      ReflTransGen.lift (p := IsFamilyStepOff w (E '' N))
        (fun c : Fin d → Circle → S => fun l => E ∘ c l)
        (fun c c' hs => familyStepOff_map E hEw Subset.rfl hs) _ _ hchain
    rwa [show (fun l => E ∘ γ l) = γ from funext fun l => funext fun u =>
        hEΓ _ (Or.inl (mem_iUnion.2 ⟨l, u, rfl⟩)),
      show (fun l => E ∘ γ' l) = γ' from funext fun l => funext fun u =>
        hEΓ _ (Or.inr (mem_iUnion.2 ⟨l, u, rfl⟩))] at hmap
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ _ => rfl, by simp⟩
  | insert a s _ ih =>
    obtain ⟨E, hEw, hEΓ, hEz⟩ := ih
    obtain ⟨m, C, hCp, hza, hwC, hCΓ, hCm⟩ := hC a
    -- the region in which the point moves
    set G : Set S := (range w ∪ range z) \ {z a, w m}
    have hG : G.Finite := ((finite_range w).union (finite_range z)).sdiff
    set R : Set S := connectedComponentIn (Γ ∪ G)ᶜ (z a)
    have hCR : C ⊆ R := hCp.subset_connectedComponentIn hza fun x hx hx' => hx'.elim
      (disjoint_left.1 hCΓ hx) fun hxG => hxG.2 (hCm ⟨hx, hxG.1⟩)
    have hRsub : R ⊆ (Γ ∪ G)ᶜ := connectedComponentIn_subset _ _
    have hRo : IsOpen R := ((hΓ.union hG.isClosed).isOpen_compl).connectedComponentIn
    set F : Set S := range w ∪ (range z \ {z a})
    have hF : F.Finite := (finite_range w).union (finite_range z).sdiff
    have hwm : w m ∈ R ∩ E '' N := ⟨hCR hwC, w m, hwN ⟨m, rfl⟩, hEw m⟩
    obtain ⟨y, -, hy⟩ := exists_injective_in_open (hRo.inter (E.toHomeomorph.isOpenMap N hN))
      hwm ((finite_range w).union (finite_range z)) (Fin 1)
    obtain ⟨e, he, hefix, heF, -, -⟩ :=
      Manifold.exists_diffeomorph_apply_eq_of_finite (I := 𝓘(ℝ, ℂ))
        (by rw [Complex.finrank_real_complex]; norm_num) hRo isPreconnected_connectedComponentIn
        (fun _ _ => BoundarylessManifold.isInteriorPoint) hF (a := y 0) (b := z a)
        ⟨(hy 0).1.1, fun hy' => (hy 0).2 (hy'.imp_right fun h => h.1)⟩
        ⟨hCR hza, fun hz' => hz'.elim (hzw a) fun h => h.2 rfl⟩
    refine ⟨E.trans e, fun n => ?_, fun x hx => ?_, fun i hi => ?_⟩
    · show e (E (w n)) = w n
      rw [hEw, heF _ (Or.inl ⟨n, rfl⟩)]
    · show e (E x) = x
      rw [hEΓ x hx, hefix x fun hR => hRsub hR (Or.inl hx)]
    · by_cases hia : z i = z a
      · obtain ⟨q, hq, hqy⟩ := (hy 0).1.2
        exact ⟨q, hq, (congrArg e hqy).trans (he.trans hia.symm)⟩
      · obtain ⟨q, hq, hqe⟩ := hEz i ((Finset.mem_insert.1 hi).resolve_left fun h => hia (h ▸ rfl))
        exact ⟨q, hq, (congrArg e hqe).trans (heF _ (Or.inr ⟨⟨i, rfl⟩, hia⟩))⟩

/-- **Chains off further points.**  If each further point is in one connected set with some
basepoint, off both families and off the other marked points, two families joined by steps are
joined by steps off all further points. -/
theorem exists_chain_off_points {ι : Type*} [Finite ι] {z : ι → S}
    (hγ : ∀ l, Continuous (γ l)) (hγ' : ∀ l, Continuous (γ' l))
    (h : ReflTransGen (IsFamilyStepOff w ∅) γ γ') (hzw : ∀ i, z i ∉ range w)
    (hC : ∀ i, ∃ (m : Fin k) (C : Set S), IsPreconnected C ∧ z i ∈ C ∧ w m ∈ C ∧
      Disjoint C ((⋃ l, range (γ l)) ∪ ⋃ l, range (γ' l)) ∧
      C ∩ (range w ∪ range z) ⊆ {z i, w m}) :
    ReflTransGen (IsFamilyStepOff w (range z)) γ γ' :=
  let ⟨_, _, hzN, hc⟩ := exists_chain_off_neighbourhood_points hγ hγ' h hzw hC
  ReflTransGen.mono (fun _ _ => IsFamilyStepOff.mono hzN) _ _ hc

end FloerAnalysis.BP

end
