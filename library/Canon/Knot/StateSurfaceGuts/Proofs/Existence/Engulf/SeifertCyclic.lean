/-
Cyclic words in the Seifert components of a fibred submanifold.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Count.SeifertCircle
import Canon.Knot.StateSurfaceGuts.Proofs.Model.NoMonogonGaps

/-!
# The words of a Seifert component are cyclic

A Seifert component of a fibred submanifold has a fibre on a boundary circle of an essential
annulus of its frontier, or of a parabolic annulus when it is the whole manifold.  The word of
this circle is non-trivial, so the words of the loops of the component are powers of one element.

Route: Futer–Kalfagianni–Purcell, the proof of Proposition 4.18.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_word_mem_zpowers_of_isSeifertPiece`.
-/

open Set Topology Manifold3 Subgroup
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- A component of a fibred submanifold has a loop in a fibre with a non-trivial word, when it is
a Seifert piece. -/
theorem exists_loop_of_seifert_component (hX : IsPared P) (hm : 0 < m) (hk : ∀ i, 2 ≤ D.sides i)
    {C : Set X} (hC : IsFibredSubmanifold P C) {x : X} (hx : x ∈ C)
    (S : SeifertFibration ↥(connectedComponentIn C x))
    (hS : ∀ a b : ↥(connectedComponentIn C x), S.fibres.r a b → ((a : X) ∈ P → (b : X) ∈ P) ∧
      ((a : X) ∈ frontier (connectedComponentIn C x) →
        (b : X) ∈ frontier (connectedComponentIn C x)) ∧
      ((a : X) ∈ TopManifold.boundary 3 X → (b : X) ∈ TopManifold.boundary 3 X)) :
    ∃ y : ↥(connectedComponentIn C x), ∃ δ : Path y y, (∀ t, S.fibres.r y (δ t)) ∧
      D.word (δ.map continuous_subtype_val) ≠ 1 := by
  have := hX.connectedSpace
  have := hX.isManifold.pathConnectedSpace
  have := TopManifold.IsTopologicalManifold.locallyPathConnectedSpace hX.isManifold
  obtain ⟨hcl, -, -, 𝒜, h𝒜, hdis, hfr⟩ := hC
  rcases (frontier (connectedComponentIn C x)).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · have e : connectedComponentIn C x = univ :=
      ((frontier_eq_empty_iff.1 he).resolve_left
        (Nonempty.ne_empty ⟨x, mem_connectedComponentIn hx⟩))
    revert S hS
    rw [e]
    exact fun S hS => exists_loop_of_seifert_univ hX
      ⟨_, D.slab_gapArc_mem_parabolic ⟨0, hm⟩ ⟨0, two_pos.trans_le (hk _)⟩ 0 0⟩ S hS
  have hWcl : IsClosed (connectedComponentIn C x) := isClosed_component hcl x
  have hfrC : frontier (connectedComponentIn C x) ⊆ frontier C := by
    rintro y hy
    have hyW := hWcl.frontier_subset hy
    refine ⟨subset_closure (connectedComponentIn_subset C x hyW), fun hi => hy.2 ?_⟩
    refine interior_maximal ?_ isOpen_interior.connectedComponentIn (mem_connectedComponentIn hi)
    rw [connectedComponentIn_eq hyW]
    exact connectedComponentIn_mono y interior_subset
  obtain ⟨A, hA, hyA⟩ := mem_iUnion₂.1 (hfr ▸ hfrC hy)
  have hAC : A ⊆ C := fun a ha => hcl.frontier_subset (hfr ▸ mem_iUnion₂.2 ⟨A, hA, ha⟩)
  have hAW : A ⊆ connectedComponentIn C x := subset_component_of_mem
    (isPreconnected_of_isEssentialAnnulus (h𝒜 A hA)) hAC hyA (hWcl.frontier_subset hy)
  have hAfr : A ⊆ frontier (connectedComponentIn C x) := fun a ha =>
    ⟨subset_closure (hAW ha), fun hi => (hfr ▸ mem_iUnion₂.2 ⟨A, hA, ha⟩ : a ∈ frontier C).2
      (interior_mono (connectedComponentIn_subset C x) hi)⟩
  obtain ⟨y₁, -, -, h⟩ :=
    exists_loop_of_annulus (D := D) hX S hS h𝒜 hdis (hfrC.trans hfr.subset) hA hAfr hAW
  exact ⟨y₁, h⟩

/-- **A Seifert component of a fibred submanifold has cyclic words.** -/
theorem exists_word_mem_zpowers_of_isSeifertPiece (hX : IsPared P) (hm : 0 < m)
    (hk : ∀ i, 2 ≤ D.sides i) {C : Set X} (hC : IsFibredSubmanifold P C) {x : X} (hx : x ∈ C)
    (hS : IsSeifertPiece P (connectedComponentIn C x)) :
    ∃ g, ∀ γ : Path x x, (∀ t, γ t ∈ connectedComponentIn C x) → D.word γ ∈ zpowers g := by
  obtain ⟨S, hS⟩ := hS
  obtain ⟨y, δ, hδ, hw⟩ := exists_loop_of_seifert_component hX hm hk hC hx S hS
  obtain ⟨⟨g, hg⟩, -⟩ := exists_word_mem_zpowers_of_seifertFibration S
    ⟨Subtype.val, continuous_subtype_val⟩ δ hδ hw
  obtain ⟨-, -, _, -, -⟩ := S.isOrientableManifold
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) ↥(connectedComponentIn C x)
  have := Subtype.connectedSpace (isConnected_connectedComponentIn_iff.2 hx)
  have := pathConnectedSpace_iff_connectedSpace.2 this
  let x₀ : ↥(connectedComponentIn C x) := ⟨x, mem_connectedComponentIn hx⟩
  let a := PathConnectedSpace.somePath x₀ y
  let w := D.word (a.map continuous_subtype_val)
  refine ⟨w * g * w⁻¹, fun γ hγ => ?_⟩
  let γ' : Path x₀ x₀ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  obtain ⟨n, hn⟩ := mem_zpowers_iff.1 (hg ((a.symm.trans γ').trans a))
  refine mem_zpowers_iff.2 ⟨n, ?_⟩
  rw [conj_zpow, hn, Path.map_trans, Path.map_trans, word_trans, word_trans,
    word_congr (γ := a.symm.map _) (γ' := (a.map continuous_subtype_val).symm) fun t => rfl,
    word_symm, word_congr (γ := γ'.map _) (γ' := γ) fun t => rfl]
  simp only [w]
  group

end SkeinStructure.Guts.DiscSystem

end
