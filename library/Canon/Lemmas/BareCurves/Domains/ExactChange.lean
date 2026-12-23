/-
Bare maps that tend to a given one exactly tend to it, off a larger finite set.
-/
import Canon.Lemmas.BareCurves.Domains.Reparametrisation
import Canon.Lemmas.BareCurves.Value.Parts

/-!
# Convergence of bare maps and exact convergence

When bare maps tend to `u` the complex structures of their domains tend to that of `u`.  Off small
neighbourhoods of some more points they become equal to it after a small change of the parameter.

## Main results

* `SkeinCount.BareMap.exists_eventually_isExactOff`: the change of the parameter.
* `SkeinCount.BareMap.exists_map_approach_le`: what holds for all bare maps that exactly tend to `u`
  holds for all that tend to `u`.
-/

open BareCurves Filter Set Topology
open TopologicalSpace (Opens)
open scoped ContDiff Manifold

noncomputable section

namespace SkeinCount.BareMap

variable {X : Type} [TopologicalSpace X] {L : Set X} (u : BareMap L)

/-- Points near a point are near its image, too. -/
theorem exists_isOpen_diagonal {U : Set (u.carrier × X)} (hU : IsOpen U)
    (hu : ∀ p, (p, u.toFun p) ∈ U) :
    ∃ N : Set (u.carrier × u.carrier), IsOpen N ∧ (∀ p, (p, p) ∈ N) ∧
      ∃ U₁ : Set (u.carrier × X), IsOpen U₁ ∧ (∀ p, (p, u.toFun p) ∈ U₁) ∧
        ∀ p p' x, (p, p') ∈ N → (p', x) ∈ U₁ → (p, x) ∈ U := by
  obtain ⟨N, hN, hNd, U₁, hU₁, hu₁, h⟩ : ∃ N : Set (u.carrier × u.carrier), IsOpen N ∧
      (∀ p, (p, p) ∈ N) ∧ ∃ U₁ : Set (u.carrier × X), IsOpen U₁ ∧ (∀ p, (p, u.toFun p) ∈ U₁) ∧
        ∀ p' ∈ (univ : Set u.carrier), ∀ p x, (p, p') ∈ N → (p', x) ∈ U₁ → (p, x) ∈ U := by
    refine isCompact_univ.induction_on ?_ ?_ ?_ fun p _ => ?_
    · exact ⟨univ, isOpen_univ, fun _ => trivial, univ, isOpen_univ, fun _ => trivial, by simp⟩
    · rintro s t hst ⟨N, hN, hNd, U₁, hU₁, hu₁, h⟩
      exact ⟨N, hN, hNd, U₁, hU₁, hu₁, fun p' hp' => h p' (hst hp')⟩
    · rintro s t ⟨N, hN, hNd, U₁, hU₁, hu₁, h⟩ ⟨N', hN', hNd', U₁', hU₁', hu₁', h'⟩
      refine ⟨N ∩ N', hN.inter hN', fun p => ⟨hNd p, hNd' p⟩, U₁ ∩ U₁', hU₁.inter hU₁',
        fun p => ⟨hu₁ p, hu₁' p⟩, fun p' hp' p x hp hx => ?_⟩
      exact hp'.elim (fun hp' => h p' hp' p x hp.1 hx.1) fun hp' => h' p' hp' p x hp.2 hx.2
    · obtain ⟨A, B, hA, hB, hpA, hpB, hAB⟩ := isOpen_prod_iff.1 hU p (u.toFun p) (hu p)
      obtain ⟨C, hC, hCc, hCA⟩ := exists_mem_nhds_isClosed_subset
        ((hA.inter (hB.preimage u.continuous_toFun)).mem_nhds ⟨hpA, hpB⟩)
      refine ⟨C, mem_nhdsWithin_of_mem_nhds hC, univ ×ˢ Cᶜ ∪ A ×ˢ univ,
        (isOpen_univ.prod hCc.isOpen_compl).union (hA.prod isOpen_univ), fun q => ?_,
        Cᶜ ×ˢ univ ∪ univ ×ˢ B, (hCc.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod hB),
        fun q => ?_, fun p' hp' q x hq hx => hAB ⟨?_, ?_⟩⟩
      · by_cases hq : q ∈ C
        exacts [Or.inr ⟨(hCA hq).1, trivial⟩, Or.inl ⟨trivial, hq⟩]
      · by_cases hq : q ∈ C
        exacts [Or.inr ⟨trivial, (hCA hq).2⟩, Or.inl ⟨hq, trivial⟩]
      · exact (hq.resolve_left fun h => h.2 hp').1
      · exact (hx.resolve_left fun h => h.1 hp').2
  exact ⟨N, hN, hNd, U₁, hU₁, hu₁, fun p p' x => h p' trivial p x⟩

/-- **Convergence becomes exact** after a small change of the parameter, off small neighbourhoods of
some more points, which avoid a given finite set. -/
theorem exists_eventually_isExactOff (P A : Finset u.carrier) :
    ∃ Q : Finset u.carrier, P ⊆ Q ∧ (∀ p ∈ A, p ∈ Q → p ∈ P) ∧ ∀ W, IsOpen W → ↑Q ⊆ W →
      ∀ U : Set (u.carrier × X), IsOpen U → (∀ p, (p, u.toFun p) ∈ U) →
        ∀ N : Set (u.carrier × u.carrier), IsOpen N → (∀ p, (p, p) ∈ N) → ∀ᶠ q in u.approach P,
          ∃ ψ : u.carrier → q.1.carrier, IsExactOff W U ψ ∧
            ∀ p ∉ W, ∃ p', (p', p) ∈ N ∧ ψ p' = q.2 p := by
  classical
  obtain ⟨Q, hQA, hQ⟩ := exists_holomorphic_reparametrisation A
  refine ⟨P ∪ Q, Finset.subset_union_left, fun p hp hpQ => (Finset.mem_union.1 hpQ).resolve_right
    fun h => Finset.disjoint_left.1 hQA h hp, fun W hW hPW U hU hu N hN hNd => ?_⟩
  obtain ⟨W₁, hW₁, hPW₁, hW₁W⟩ := normal_exists_closure_subset
    (P ∪ Q).finite_toSet.isClosed hW hPW
  obtain ⟨N₁, hN₁, hN₁d, U₁, hU₁, hu₁, hNU⟩ := u.exists_isOpen_diagonal hU hu
  have hN₂ : IsOpen (W ×ˢ (univ : Set u.carrier) ∪ univ ×ˢ (closure W₁)ᶜ) :=
    (hW.prod isOpen_univ).union (isOpen_univ.prod isClosed_closure.isOpen_compl)
  obtain ⟨δ, hδ, h⟩ := hQ W hW ((Finset.coe_subset.2 Finset.subset_union_right).trans hPW)
    (N ∩ N₁ ∩ (W ×ˢ univ ∪ univ ×ˢ (closure W₁)ᶜ)) ((hN.inter hN₁).inter hN₂) fun p =>
      ⟨⟨hNd p, hN₁d p⟩, by
        by_cases hp : p ∈ W
        exacts [Or.inl ⟨hp, trivial⟩, Or.inr ⟨trivial, fun h => hp (hW₁W h)⟩]⟩
  filter_upwards [eventually_isCloseOff hW₁ ((Finset.coe_subset.2 Finset.subset_union_left).trans
    hPW₁) hU₁ hu₁ hδ] with q hq
  obtain ⟨⟨O, hWO, hψ, hψδ⟩, h1, h2⟩ := hq
  obtain ⟨ρ, V, hWV, hρ, hρN, hWρ, hV⟩ := h q.1.carrier q.2 O hψ hψδ
  have hρW {p : u.carrier} (hp : p ∉ W) : ρ p ∉ W₁ := fun h =>
    ((hρN p (hWV hp)).2.resolve_left fun h' => hp h'.1).2 (subset_closure h)
  refine ⟨fun p => q.2 (ρ p), ⟨⟨⟨V ∩ ρ ⁻¹' O, hρ.isOpen_inter_preimage V.isOpen O.isOpen⟩,
    fun p hp => ⟨hWV hp, hWO (hρW hp)⟩, hV _ (fun p hp => hp.1) fun p hp => hp.2⟩,
      fun p hp => ?_, fun y hy => ?_⟩, fun p hp => ?_⟩
  · exact hNU p (ρ p) _ (hρN p (hWV hp)).1.2 (h1 _ (hρW hp))
  · by_cases hy' : y ∈ q.2 '' W₁ᶜ
    · obtain ⟨s, hs, rfl⟩ := hy'
      by_cases hsW : s ∈ W
      · exact ⟨s, hsW, hNU s s _ (hN₁d s) (h1 s hs)⟩
      · obtain ⟨p, hp, rfl⟩ := hWρ hsW
        exact ⟨p, by_contra fun h => hy ⟨p, h, rfl⟩, hNU p _ _ (hρN p hp).1.2 (h1 _ hs)⟩
    · obtain ⟨p, hp, hpy⟩ := h2 y hy'
      exact ⟨p, hW₁W (subset_closure hp), hNU p p _ (hN₁d p) hpy⟩
  · obtain ⟨p', hp', rfl⟩ := hWρ hp
    exact ⟨p', (hρN p' hp').1.1, rfl⟩

/-- **What holds for all bare maps that exactly tend to `u`** off some finite set, whatever the set,
holds for all that tend to `u`. -/
theorem exists_map_approach_le (P : Finset u.carrier) : ∃ Q : Finset u.carrier, P ⊆ Q ∧
    (u.approach P).map Sigma.fst ≤ (u.exactApproach Q).map Sigma.fst := by
  obtain ⟨Q, hPQ, -, h⟩ := u.exists_eventually_isExactOff P ∅
  refine ⟨Q, hPQ, fun M hM => ?_⟩
  obtain ⟨⟨W, U⟩, ⟨⟨hW, hQW⟩, hU, huU⟩, hM⟩ := (hasBasis_approach u Q).mem_iff.1 hM
  exact (h W hW hQW U hU huU univ isOpen_univ fun _ => trivial).mono fun q ⟨ψ, hψ, _⟩ =>
    hM (a := ⟨q.1, ψ⟩) hψ

end SkeinCount.BareMap

end
