/-
A bounded piece has no cut of the planes over its boundary for the trivial subgroup.
-/
import Canon.Bridge.Proofs.AnnulusLemma.Parts
import Canon.Bridge.Proofs.AnnulusLemma.Rim
import Canon.Bridge.Proofs.TorusTheorem.Homology.Polyhedron
import Canon.Bridge.Proofs.TorusTheorem.Homology.TrivialCut

/-!
# A bounded piece has no cut

For a compact connected orientable irreducible 3-manifold with non-empty boundary the only cuts of
the pieces over the boundary for the trivial subgroup are the trivial ones.

## Main results

* `AnnulusLemma.eq_empty_or_univ_of_isBoundedPiece`
* `AnnulusLemma.eq_empty_or_univ_of_collars`: nor has the boundary outside the core of a band and
  an injective region with collared rim.
-/

open Set Function Topology
open Canon (Piece manifoldBoundary)
open scoped Manifold

noncomputable section

namespace AnnulusLemma

open TorusTheorem (IsCut IsBoundedPiece)

/-- **A bounded piece has no cut**: a set of pieces over the boundary that separates two pieces
after finitely many translations only is empty or everything. -/
theorem eq_empty_or_univ_of_isBoundedPiece {X : Type} [TopologicalSpace X] (hX : IsBoundedPiece X)
    (x₀ : X) (S : Set (Piece x₀ (manifoldBoundary 3 X)))
    (hS : IsCut (⊥ : Subgroup (FundamentalGroup X x₀)) S) : S = ∅ ∨ S = univ := by
  obtain ⟨_, _, T, _, p, κ, _, K, ρ, coord, hP, -⟩ :=
    TorusTheorem.exists_isLiftedPiece hX (fun _ : Unit => univ) (fun _ => isOpen_univ)
      (iUnion_const _)
  obtain ⟨w₀, rfl⟩ := hP.universal.surjective x₀
  exact hP.trivial_cut w₀ S hS

/-- **The parts of the boundary of a bounded piece have no cut**: the boundary outside the core of
an injective band and an injective region `R` with rim collared by injective bands. -/
theorem eq_empty_or_univ_of_collars {X : Type} [TopologicalSpace X] (hX : IsBoundedPiece X)
    (η : Circle × ℝ → X) (hη : IsEmbedding η) (hηB : range η ⊆ manifoldBoundary 3 X)
    (hηo : IsOpen (Subtype.val ⁻¹' range η : Set (manifoldBoundary 3 X)))
    (hηinj : Injective (FundamentalGroup.map (⟨η, hη.continuous⟩ : C(Circle × ℝ, X)) (1, 0)))
    {R Rp D : Set X} (hD : D = manifoldBoundary 3 X \ (R ∪ η '' {z | z.2 = 0}))
    (hRc : IsCompact R) (hRRp : R ⊆ Rp) (hRpB : Rp ⊆ manifoldBoundary 3 X)
    (hRpo : IsOpen (Subtype.val ⁻¹' Rp : Set (manifoldBoundary 3 X)))
    (hdisj : Disjoint (range η) Rp)
    (hinj : ∀ y : Rp, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Rp, X)) y))
    {κ : Type*} {c : κ → Circle × ℝ → X} (hc : ∀ i, IsEmbedding (c i))
    (hcRp : ∀ i, range (c i) ⊆ Rp)
    (hco : ∀ i, IsOpen (Subtype.val ⁻¹' range (c i) : Set (manifoldBoundary 3 X)))
    (hcinj : ∀ i, Injective (FundamentalGroup.map (⟨c i, (hc i).continuous⟩ : C(Circle × ℝ, X))
      (1, 0)))
    (hcR : ∀ i z, c i z ∈ R ↔ z.2 ≤ 0)
    (hcov : ∀ x ∈ R, (∃ i, x ∈ range (c i)) ∨
      ∃ V, IsOpen V ∧ x ∈ V ∧ V ∩ manifoldBoundary 3 X ⊆ R)
    (hRpc : ∀ y ∈ Rp, y ∈ R ∨ ∃ i, y ∈ range (c i))
    (hrim : ∀ y ∈ Rp, ∃ i, (connectedComponentIn Rp y ∩ range (c i)).Nonempty)
    {x₀ : X} (S : Set (Piece x₀ D)) (hS : IsCut (⊥ : Subgroup (FundamentalGroup X x₀)) S) :
    S = ∅ ∨ S = univ := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have hDB : D ⊆ manifoldBoundary 3 X := hD ▸ sdiff_subset
  have hDR : Disjoint D R := disjoint_left.2 fun z hz hR => (hD ▸ hz).2 (Or.inl hR)
  have hcD : ∀ i z, 0 < z.2 → c i z ∈ D := fun i z hz => hD ▸
    ⟨hRpB (hcRp i (mem_range_self z)), fun h => h.elim (fun hR => hz.not_ge ((hcR i z).1 hR))
      fun he => hdisj.le_bot ⟨image_subset_range _ _ he, hcRp i (mem_range_self z)⟩⟩
  refine eq_empty_or_univ_of_band hX.isOrientableManifold.1 η hη hηB hηo hηinj hD hRc hRRp hRpB
    hRpo hdisj hinj (fun y hy => ?_) (hasInfiniteLoops_of_collars hc hcinj hcR hcRp hDR hcD hRpc)
    (exists_nhds_joinedIn_of_collars hc hco hcR hDB hDR hcD hcov (hRRp.trans hRpB))
    (eq_empty_or_univ_of_isBoundedPiece hX x₀) S hS
  obtain ⟨i, hi⟩ := hrim y hy
  exact nonempty_component_inter_of_collars (fun i => (hc i).continuous) hcRp hcD hi

end AnnulusLemma

end
