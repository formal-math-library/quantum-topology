/-
Points of unordered tuples can be followed.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.OpenCount
import Canon.Lemmas.SymmetricProduct.CompactFamily

/-!
# Following the points of a family of tuples

Over a compact connected set of parameters each point of a continuous family of unordered tuples can
be followed to any other parameter, also where points of the tuple meet.

## Main result

* `SymmetricProductSpace.exists_isPreconnected_points`: the connected set of points.
-/

open Filter Set Topology

namespace SymmetricProductSpace

/-- **The points of a family of tuples can be followed** over a compact connected set `K`, inside of
an open set `U` if none of them leaves it. -/
theorem exists_isPreconnected_points {E S : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace S] [T2Space S] {d : ℕ} {q : E → SymmetricProductSpace S d} {K : Set E}
    (hK : IsCompact K) (hK' : IsPreconnected K) (hq : ContinuousOn q K) {U : Set S} (hU : IsOpen U)
    (hqU : ∀ ζ ∈ K, ∀ p ∈ points (q ζ), p ∈ closure U → p ∈ U) {ζ₀ ζ₁ : E} (h₀ : ζ₀ ∈ K)
    (h₁ : ζ₁ ∈ K) {p : S} (hp : p ∈ points (q ζ₀)) (hpU : p ∈ U) :
    ∃ C ⊆ {x : E × S | x.1 ∈ K ∧ x.2 ∈ points (q x.1) ∧ x.2 ∈ U}, IsPreconnected C ∧
      (ζ₀, p) ∈ C ∧ ∃ p', (ζ₁, p') ∈ C := by
  set Z : Set (E × S) := {x | x.1 ∈ K ∧ x.2 ∈ points (q x.1) ∧ x.2 ∈ U} with hZ
  have hZ' : CompactSpace Z := by
    have h1 : Z = {x | x.1 ∈ K ∧ x.2 ∈ points (q x.1)} ∩ univ ×ˢ closure U := by
      ext x
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, trivial, subset_closure h.2.2⟩,
        fun h => ⟨h.1.1, h.1.2, hqU _ h.1.1 _ h.1.2 h.2.2⟩⟩
    rw [h1]
    exact isCompact_iff_compactSpace.1 ((isCompact_setOf_mem_points hK hq).inter_right
      (isClosed_univ.prod isClosed_closure))
  have hp' : (ζ₀, p) ∈ Z := ⟨h₀, hp, hpU⟩
  refine ⟨connectedComponentIn Z (ζ₀, p), connectedComponentIn_subset _ _,
    isPreconnected_connectedComponentIn, mem_connectedComponentIn hp', ?_⟩
  by_contra! h2
  -- an open and closed set without points over `ζ₁`
  obtain ⟨s, hs, hps, hsU⟩ : ∃ s : Set Z, IsClopen s ∧ (⟨(ζ₀, p), hp'⟩ : Z) ∈ s ∧
      ∀ x ∈ s, x.1.1 ≠ ζ₁ := by
    let I := {s : Set Z // IsClopen s ∧ (⟨(ζ₀, p), hp'⟩ : Z) ∈ s}
    have : Nonempty I := ⟨⟨univ, isClopen_univ, trivial⟩⟩
    obtain ⟨s, hs⟩ := exists_subset_nhds_of_compactSpace (V := fun s : I => s.1)
      (fun s t => ⟨⟨s.1 ∩ t.1, s.2.1.inter t.2.1, s.2.2, t.2.2⟩, inter_subset_left,
        inter_subset_right⟩) (fun s => s.2.1.1) (U := {x | x.1.1 ≠ ζ₁}) fun x hx => by
        refine (isOpen_ne.preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds
          fun hx1 => h2 x.1.2 ?_
        rw [← connectedComponent_eq_iInter_isClopen] at hx
        rw [connectedComponentIn_eq_image hp']
        exact ⟨x, hx, Prod.ext hx1 rfl⟩
    exact ⟨s.1, s.2.1, s.2.2, hs⟩
  -- its parameters are open and closed in `K`
  have h3 : IsClopen {x : K | ∃ y ∈ s, y.1.1 = x} := by
    refine ⟨?_, isOpen_iff_mem_nhds.2 ?_⟩
    · have h4 : IsClosed ((fun y : Z => y.1.1) '' s) := (hs.1.isCompact.image
        (continuous_fst.comp continuous_subtype_val)).isClosed
      exact h4.preimage continuous_subtype_val
    · rintro ⟨_, hx⟩ ⟨⟨⟨ζ, y⟩, hy⟩, hys, rfl⟩
      obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hs.2
      obtain ⟨O₁, O₂, hO₁, hO₂, h5, h6, h7⟩ := isOpen_prod_iff.1 hO ζ y hys
      have h8 : ∀ᶠ ζ' in 𝓝[K] ζ, ∃ p' ∈ points (q ζ'), p' ∈ O₂ ∩ U := (hq ζ hx).eventually
        ((FloerAnalysis.Bubble.isOpen_setOf_exists_mem (hO₂.inter hU)).mem_nhds
          ⟨y, hy.2.1, h6, hy.2.2⟩)
      rw [nhdsWithin_eq_map_subtype_coe hx, eventually_map] at h8
      filter_upwards [h8, (hO₁.preimage continuous_subtype_val).mem_nhds h5] with x hx' hx''
      obtain ⟨p', hp1, hp2⟩ := hx'
      exact ⟨⟨(x, p'), x.2, hp1, hp2.2⟩, h7 ⟨hx'', hp2.1⟩, rfl⟩
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.1 hK'
  obtain ⟨y, hy, hy'⟩ : (⟨ζ₁, h₁⟩ : K) ∈ {x : K | ∃ y ∈ s, y.1.1 = x} := by
    rw [h3.eq_univ ⟨⟨ζ₀, h₀⟩, _, hps, rfl⟩]
    trivial
  exact hsU y hy hy'

end SymmetricProductSpace
