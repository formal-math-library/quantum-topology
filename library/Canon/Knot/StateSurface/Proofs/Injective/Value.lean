import Canon.Knot.StateSurface.Proofs.Injective.Labels
import Canon.Other.Proofs.Lemmas.Knot.ComplementConnected
import Canon.Other.Proofs.Lemmas.Topology.EdgeLoop
import Canon.Other.Proofs.Lemmas.Topology.EdgeLoopValue
import Canon.Other.Proofs.Lemmas.Topology.GraphCoverLoops

/-!
# Values of paths in the complement of a link with a drawing

Labels of the faces that satisfy Dehn's relation give values of the paths in space less the link:
`1` on paths seen from above, and quotients of the labels on paths below the plane off the bands
and on paths between the arcs of a box.

## Main results

* `SkeinStructure.StateSurface.Drawing.exists_pathValue`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  {G : Type} [Group G]

/-- Values of the paths in space less the link that follow labels of the faces. -/
structure IsPathValue (d : Drawing L F V) (R : Fin C.numCrossings × Fin 4 → G) (φ : ℝ × ℝ → G)
    (Φ : ∀ {a b : L.toPeriodOne.complement}, Quotient a b → G) : Prop where
  mul : ∀ {a b c : L.toPeriodOne.complement} (p : Quotient a b) (q : Quotient b c),
    Φ (p.trans q) = Φ q * Φ p
  upper_eq : ∀ {a b : L.toPeriodOne.complement} (p : Path a b),
    range p ⊆ L.toPeriodOne.upperRegion → Φ (cls p) = 1
  below_eq : ∀ {a b : L.toPeriodOne.complement} (p : Path a b), a ∈ L.toPeriodOne.upperRegion →
    b ∈ L.toPeriodOne.upperRegion → (∀ t, (p t : EuclideanSpace ℝ (Fin 3)) ∈ d.below) →
    Φ (cls p) = d.belowLabel R φ b * (d.belowLabel R φ a)⁻¹
  between_eq : ∀ c {a b : L.toPeriodOne.complement} (p : Path a b),
    a ∈ L.toPeriodOne.upperRegion → b ∈ L.toPeriodOne.upperRegion →
    (∀ t, (p t : EuclideanSpace ℝ (Fin 3)) ∈ d.between c) →
    Φ (cls p) = d.bridgeLabel c R b * (d.bridgeLabel c R a)⁻¹

/-- Labels of the faces with Dehn's relation have values of paths. -/
theorem exists_pathValue (d : Drawing L F V) {R : Fin C.numCrossings × Fin 4 → G}
    {φ : ℝ × ℝ → G} (hφ : V.IsFaceLabel R φ)
    (hdehn : ∀ c, R (c, 2) * (R (c, 1))⁻¹ = R (c, 3) * (R (c, 0))⁻¹) :
    ∃ Φ : ∀ {a b : L.toPeriodOne.complement}, Quotient a b → G, d.IsPathValue R φ Φ := by
  have : LocallyPathConnectedSpace ↥L.toPeriodOne.complement :=
    L.toPeriodOne.isCompact_image.isClosed.isOpen_compl.locallyPathConnectedSpace
  have : PathConnectedSpace ↥L.toPeriodOne.complement :=
    isPathConnected_iff_pathConnectedSpace.1 L.toPeriodOne.isPathConnected_complement
  let N : Option (Option (Fin C.numCrossings)) → Set ↥L.toPeriodOne.complement := fun k =>
    match k with
    | none => L.toPeriodOne.upperRegion
    | some none => Subtype.val ⁻¹' d.below
    | some (some c) => Subtype.val ⁻¹' d.between c
  let f : Option (Option (Fin C.numCrossings)) → ↥L.toPeriodOne.complement → G := fun k =>
    match k with
    | none => fun _ => 1
    | some none => fun r => d.belowLabel R φ r
    | some (some c) => fun r => d.bridgeLabel c R r
  have hN : ∀ k, IsOpen (N k)
    | none => L.toPeriodOne.isOpen_upperRegion
    | some none => isOpen_below.preimage continuous_subtype_val
    | some (some c) => isOpen_between.preimage continuous_subtype_val
  have hcov : ∀ q, ∃ k, q ∈ N k := fun q => by
    rcases d.mem_cover (p := q.1) (Knot.Link.image_toPeriodOne L ▸ q.2) with h | h | ⟨c, h⟩
    exacts [⟨none, h⟩, ⟨some none, h⟩, ⟨some (some c), h⟩]
  have hval : ∀ {q : ↥L.toPeriodOne.complement} {P : EuclideanSpace ℝ (Fin 3) → Prop},
      (∀ᶠ r in 𝓝 (q : EuclideanSpace ℝ (Fin 3)), P r) →
      ∀ᶠ r : ↥L.toPeriodOne.complement in 𝓝[L.toPeriodOne.upperRegion] q, P r.1 := fun h =>
    nhdsWithin_le_nhds (continuous_subtype_val.continuousAt.eventually h)
  have hfree : ∀ k q, q ∈ N k → q ∈ L.toPeriodOne.upperRegion →
      ∀ᶠ r in 𝓝[L.toPeriodOne.upperRegion] q, f k r = f k q := by
    rintro (_ | _ | c) q hq hu
    · exact Eventually.of_forall fun r => rfl
    · exact hval (eventually_belowLabel_of_upper hφ hq hu)
    · exact hval (eventually_bridgeLabel hq hu)
  have hmixed : ∀ c q, q ∈ N (some none) → q ∈ N (some (some c)) →
      ∃ g, ∀ᶠ r in 𝓝[L.toPeriodOne.upperRegion] q,
        (f (some none) r)⁻¹ * f (some (some c)) r = g := by
    intro c q h h'
    obtain ⟨k, hk⟩ := eventually_belowLabel_of_between hφ hdehn h h'
    refine ⟨k⁻¹, ?_⟩
    filter_upwards [hval hk, self_mem_nhdsWithin] with r hr hru
    simp only [f, hr hru, mul_inv_rev, inv_mul_cancel_right]
  have hf : ∀ k l, ∀ q ∈ N k ∩ N l,
      ∃ g, ∀ᶠ r in 𝓝[L.toPeriodOne.upperRegion] q, (f k r)⁻¹ * f l r = g := by
    intro k l q hq
    by_cases hu : q ∈ L.toPeriodOne.upperRegion
    · refine ⟨(f k q)⁻¹ * f l q, ?_⟩
      filter_upwards [hfree k q hq.1 hu, hfree l q hq.2 hu] with r h1 h2
      rw [h1, h2]
    · rcases k with _ | _ | c <;> rcases l with _ | _ | c'
      all_goals try exact absurd hq.1 hu
      all_goals try exact absurd hq.2 hu
      · exact ⟨1, Eventually.of_forall fun r => inv_mul_cancel _⟩
      · exact hmixed c' q hq.1 hq.2
      · obtain ⟨g, hg⟩ := hmixed c q hq.2 hq.1
        refine ⟨g⁻¹, ?_⟩
        filter_upwards [hg] with r hr
        rw [← hr, mul_inv_rev, inv_inv]
      · obtain rfl := eq_of_mem_aboveBox hq.1.1 hq.2.1
        exact ⟨1, Eventually.of_forall fun r => inv_mul_cancel _⟩
  have hU := L.toPeriodOne.isSimplyConnected_upperRegion
  obtain ⟨x₀, hx₀⟩ := hU.nonempty
  obtain ⟨ψ, hψ⟩ := Canon.exists_hom_of_cut hN hcov hU.isPathConnected
    L.toPeriodOne.dense_upperRegion none rfl f (fun _ => rfl) hf hx₀
  obtain ⟨Φ, hΦ, hloop⟩ := Canon.exists_pathValue_of_edgeLoops hU.isPathConnected hx₀ ψ
  refine ⟨Φ, hΦ, fun p hp => ?_, fun p ha hb hp => ?_, fun c _ _ p ha hb hp => ?_⟩
  · obtain ⟨γ, hγ, e⟩ := hloop p (hp ⟨0, p.source⟩) (hp ⟨1, p.target⟩)
    refine e.trans ?_
    rw [Canon.IsEdgeLoop.eq_one hU (hγ.mono hp) hU ((inter_self _).symm ▸
      (⟨p, fun t => hp ⟨t, rfl⟩⟩ : JoinedIn L.toPeriodOne.upperRegion _ _)), map_one]
  · obtain ⟨γ, hγ, e⟩ := hloop p ha hb
    exact e.trans (hψ (some none) _ _ γ (hγ.mono (range_subset_iff.2 hp)))
  · obtain ⟨γ, hγ, e⟩ := hloop p ha hb
    exact e.trans (hψ (some (some c)) _ _ γ (hγ.mono (range_subset_iff.2 hp)))

/-- The value of a reversed path is inverse. -/
theorem IsPathValue.symm {d : Drawing L F V} {R : Fin C.numCrossings × Fin 4 → G} {φ : ℝ × ℝ → G}
    {Φ : ∀ {a b : L.toPeriodOne.complement}, Quotient a b → G} (h : d.IsPathValue R φ Φ)
    {a b : L.toPeriodOne.complement} (p : Quotient a b) : Φ p.symm = (Φ p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h.mul, Path.Homotopic.Quotient.trans_symm,
    Canon.value_refl_eq_one h.mul]

end SkeinStructure.StateSurface.Drawing
