/-
Chains of lifted edges along a path.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Boundary
import Canon.Bridge.Proofs.TorusTheorem.Homology.Deck

/-!
# Chains of edges along a path

Two vertices in the carriers of the ends of a path in a covered polyhedron are joined by a chain
of edges, each inside the carrier of a point of the path. A deck transformation moves carriers as
it moves points.

## Main results

* `TorusTheorem.carrier_smul`: carriers of moved points.
* `TorusTheorem.exists_edgeChain`: the chain.
-/

open Set Topology Geometry Filter
open Canon (openFace)
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

attribute [local instance] pointOrder

open Canon.SphereTheorem (IsCoveredPolyhedron liftedFaces)

variable {M T E : Type*} [TopologicalSpace M] [TopologicalSpace T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}
  (h : IsCoveredPolyhedron p K K ρ coord) (hfull : ρ '' K.space = univ)

include h hfull

/-- The carrier of a moved point is the moved carrier. -/
theorem carrier_smul (δ : Canon.deckTransformations p) (z : T) :
    carrier p K ρ (δ • z) = (carrier p K ρ z).image (δ • ·) := by
  obtain ⟨s, hs, σ, hσ, y, hy, rfl⟩ := h.exists_lift_through (z := z) (hfull ▸ mem_univ (p z))
  rw [carrier_eq h hs hσ hy, Finset.image_image]
  exact carrier_eq h hs (isSimplexLift_deck δ hσ) hy

/-- **The chain along a path**: vertices of the carriers of the ends are the ends of a chain of
edges, each inside the carrier of a point of the path. -/
theorem exists_edgeChain {x y : T} (γ : Path x y) {u v : LiftedCell p K ρ 0}
    (hu : u.1 ⊆ carrier p K ρ x) (hv : v.1 ⊆ carrier p K ρ y) :
    ∃ s : LiftedCell p K ρ 1 →₀ ℚ,
      Finsupp.linearCombination ℚ (cellFace p K ρ coord 0) s =
        Finsupp.single v 1 - Finsupp.single u 1 ∧
      ∀ e ∈ s.support, ∃ l, e.1 ⊆ carrier p K ρ (γ l) := by
  set c := coord ∘ p with hc
  let L := Finsupp.linearCombination ℚ (cellFace p K ρ coord 0)
  let R : LiftedCell p K ρ 0 → LiftedCell p K ρ 0 → Prop := fun a b => ∃ s,
    L s = Finsupp.single b 1 - Finsupp.single a 1 ∧
      ∀ e ∈ s.support, ∃ l, e.1 ⊆ carrier p K ρ (γ l)
  have trans : ∀ {a b d}, R a b → R b d → R a d := by
    rintro a b d ⟨s, hs, hs'⟩ ⟨t, ht, ht'⟩
    refine ⟨s + t, by rw [map_add, hs, ht]; abel, fun e he => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_add he) with he | he
    exacts [hs' e he, ht' e he]
  -- two vertices in one carrier
  have step : ∀ (l) (a b : LiftedCell p K ρ 0), a.1 ⊆ carrier p K ρ (γ l) →
      b.1 ⊆ carrier p K ρ (γ l) → R a b := by
    intro l a b ha hb
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 a.2.2
    obtain ⟨w', hw'⟩ := Finset.card_eq_one.1 b.2.2
    rcases eq_or_ne a b with rfl | hab
    · exact ⟨0, by simp, by simp⟩
    have hne : w ≠ w' := fun e => hab (Subtype.ext (by rw [hw, hw', e]))
    have hsub : ({w, w'} : Finset T) ⊆ carrier p K ρ (γ l) := by
      rw [hw] at ha; rw [hw'] at hb
      exact Finset.insert_subset (ha (Finset.mem_singleton_self w)) hb
    let e : LiftedCell p K ρ 1 := ⟨{w, w'}, IsCoveredPolyhedron.down_closed
      (carrier_mem h hfull _) hsub (Finset.insert_nonempty _ _), Finset.card_pair hne⟩
    have hcne : c w ≠ c w' := fun e' => hne (h.injOn_coord e.2.1 (by simp [e]) (by simp [e]) e')
    have hea : cellErase e (v := w') (by simp [e]) = a := Subtype.ext (by
      show ({w, w'} : Finset T).erase w' = a.1
      rw [hw, Finset.pair_comm, Finset.erase_insert (by simpa using hne.symm)])
    have heb : cellErase e (v := w) (by simp [e]) = b := Subtype.ext (by
      show ({w, w'} : Finset T).erase w = b.1
      rw [hw', Finset.erase_insert (by simpa using hne)])
    refine ⟨Finsupp.single e (vertexSign c e.1 w), ?_, fun e' he' => ⟨l, ?_⟩⟩
    · rw [Finsupp.linearCombination_single]
      have hatt : e.1.attach = {⟨w, by simp [e]⟩, ⟨w', by simp [e]⟩} := by
        ext ⟨z, hz⟩
        simp [e, Subtype.ext_iff, eq_comm]
      rw [cellFace, hatt, Finset.sum_pair (by simpa [Subtype.ext_iff] using hne), hea, heb,
        smul_add, Finsupp.smul_single, Finsupp.smul_single, sub_eq_add_neg, ← Finsupp.single_neg]
      have hsw : vertexSign c e.1 w' = -vertexSign c e.1 w := by
        show vertexSign c {w, w'} w' = -vertexSign c {w, w'} w
        rw [vertexSign_pair hcne]
      rw [hsw, smul_eq_mul, smul_eq_mul, mul_neg, vertexSign_mul_self]
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset he')]
      exact hsub
  -- one class along the path
  have hm : ∀ l, ∃ a : LiftedCell p K ρ 0, a.1 ⊆ carrier p K ρ (γ l) := fun l => by
    obtain ⟨w, hw⟩ := carrier_nonempty h hfull (γ l)
    exact ⟨⟨{w}, IsCoveredPolyhedron.down_closed (carrier_mem h hfull _)
      (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w), Finset.card_singleton w⟩,
      Finset.singleton_subset_iff.2 hw⟩
  choose m hm using hm
  have hl : IsLocallyConstant fun l => R u (m l) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun l => by
      filter_upwards [(γ.continuous.tendsto l).eventually
        (eventually_carrier_subset h hfull (γ l))] with l' hl'
      exact propext ⟨fun e => trans e (step l' _ _ (hm l') ((hm l).trans hl')),
        fun e => trans e (step l' _ _ ((hm l).trans hl') (hm l'))⟩
  have h0 : R u (m 0) := step 0 u (m 0) (by rwa [γ.source]) (hm 0)
  have h1 : R u (m 1) := (hl.apply_eq_of_preconnectedSpace 0 1) ▸ h0
  exact trans h1 (step 1 (m 1) v (hm 1) (by rwa [γ.target]))

end TorusTheorem
