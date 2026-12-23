/-
The values round the boundary of the potential between two lines.
-/
import Canon.Bridge.Proofs.AnnulusLemma.BandLift
import Canon.Bridge.Proofs.AnnulusLemma.SideLabels
import Canon.Bridge.Proofs.AnnulusLemma.EdgeChain
import Canon.Bridge.Proofs.AnnulusLemma.Star
import Canon.Bridge.Proofs.TorusTheorem.Homology.InteriorPotential

/-!
# The boundary values between two lines

Let a lifted piece be fine at the core of a band and at a path in a region `R` of the boundary from
a point to its translate by a power `k` of the translation `δ` of a lift of the band. The vertices
near the two lines are the line vertices. The value which a potential leaves at the triangles of
the boundary is locally constant at the points with no line vertex in their carrier, which include
the points outside the middle of the band and outside `R` and all points of the other lifts.

## Main definitions

* `AnnulusLemma.IsLineSetting`: the setting.
* `AnnulusLemma.lineVertices`: the vertices near the lines.
* `AnnulusLemma.middle`: the middle half of a band.
-/

open Set Topology Geometry Filter
open Canon (manifoldBoundary)
open scoped Manifold Classical

noncomputable section

namespace AnnulusLemma

open TorusTheorem (IsLiftedPiece LiftedCell carrier cellCofaces)
open Canon.SphereTheorem (liftedFaces outside)

attribute [local instance] TorusTheorem.pointOrder

/-- The middle half of a band. -/
def middle {M : Type} (η : Circle × ℝ → M) : Set M :=
  η '' {z | |z.2| < 1 / 2}

/-- The middle of a band is in the band. -/
theorem middle_subset_range {M : Type} (η : Circle × ℝ → M) : middle η ⊆ range η :=
  image_subset_range _ _

/-- The vertices of the carriers of the line of a lifted band and of the translates of a path. -/
def lineVertices {M T E : Type} [TopologicalSpace M] [TopologicalSpace T] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : T → M) (K : SimplicialComplex ℝ E) (ρ : E → M) (L : C(ℝ × ℝ, T))
    (δ : Canon.deckTransformations p) (k : ℤ) {y₀ : T} (γ : Path y₀ ((δ ^ k) • y₀)) : Set T :=
  {v | (∃ s, v ∈ carrier p K ρ (L (s, 0))) ∨ ∃ (j : ℤ) (u : _),
    v ∈ carrier p K ρ (((δ ^ k) ^ j) • γ u)}

variable {M T E : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}
  {η : Circle × ℝ → M} {L : C(ℝ × ℝ, T)} {δ : Canon.deckTransformations p} {k : ℤ}
  {R Rp D : Set M} {y₀ : T} {γ : Path y₀ ((δ ^ k) • y₀)}

/-- A lifted piece that is fine at the core of a band with lift `L`, moved along by `δ`, and at a
path in `R` from a point to its translate by `δ ^ k`; `Rp` is a neighbourhood of `R` in the
boundary off the band and `D` is the boundary outside `R` and the core. -/
structure IsLineSetting (p : T → M) (K : SimplicialComplex ℝ E) (ρ : E → M) (coord : M → E)
    (η : Circle × ℝ → M) (L : C(ℝ × ℝ, T)) (δ : Canon.deckTransformations p) (k : ℤ)
    (R Rp D : Set M) {y₀ : T} (γ : Path y₀ ((δ ^ k) • y₀)) : Prop where
  piece : IsLiftedPiece p K ρ coord
  isEmbedding : IsEmbedding η
  band_subset : range η ⊆ manifoldBoundary 3 M
  isOpen_band : IsOpen (Subtype.val ⁻¹' range η : Set (manifoldBoundary 3 M))
  injective_map : ∀ c, Function.Injective
    (FundamentalGroup.map (⟨η, isEmbedding.continuous⟩ : C(Circle × ℝ, M)) c)
  lift : ∀ z, p (L z) = η (bandCover z)
  deck : ∀ z, δ • L z = L (z.1 + 2 * Real.pi, z.2)
  ne_zero : k ≠ 0
  isCompact_region : IsCompact R
  region_subset : R ⊆ Rp
  nbhd_subset : Rp ⊆ manifoldBoundary 3 M
  isOpen_nbhd : IsOpen (Subtype.val ⁻¹' Rp : Set (manifoldBoundary 3 M))
  disjoint : Disjoint (range η) Rp
  eq_diff : D = manifoldBoundary 3 M \ (R ∪ η '' {z | z.2 = 0})
  path_mem : ∀ u, p (γ u) ∈ R
  fine_band : ∀ (s : ℝ) (a : Finset T) (x : T), a ∈ liftedFaces p K ρ →
    (∃ v ∈ a, v ∈ carrier p K ρ (L (s, 0))) → carrier p K ρ x ⊆ a →
    p x ∈ manifoldBoundary 3 M → p x ∈ middle η
  fine_path : ∀ u (a : Finset T) (x : T), a ∈ liftedFaces p K ρ →
    (∃ v ∈ a, v ∈ carrier p K ρ (γ u)) → carrier p K ρ x ⊆ a →
    p x ∈ manifoldBoundary 3 M → p x ∈ R

variable [FiniteDimensional ℝ E] (hS : IsLineSetting p K ρ coord η L δ k R Rp D γ)
include hS

namespace IsLineSetting

omit [FiniteDimensional ℝ E] in
/-- The band is in the region outside `R` off its core. -/
theorem mem_region_iff (z : Circle × ℝ) : η z ∈ D ↔ z.2 ≠ 0 := by
  rw [hS.eq_diff]
  refine ⟨fun h e => h.2 (Or.inr ⟨z, e, rfl⟩), fun h => ⟨hS.band_subset (mem_range_self z), ?_⟩⟩
  rintro (hR | ⟨z', hz', e⟩)
  · exact hS.disjoint.le_bot ⟨mem_range_self z, hS.region_subset hR⟩
  · exact h (hS.isEmbedding.injective e ▸ hz')

omit [FiniteDimensional ℝ E] in
/-- Points over the boundary lie over the outside. -/
theorem mem_outside {x : T} (hx : p x ∈ manifoldBoundary 3 M) : p x ∈ outside K ρ :=
  hS.piece.outside_eq.symm ▸ hx

/-- The carriers over the boundary have closed simplices over it. -/
theorem mem_boundary_of_carrier {x y : T} (hx : p x ∈ manifoldBoundary 3 M)
    (hy : carrier p K ρ y ⊆ carrier p K ρ x) : p y ∈ manifoldBoundary 3 M := by
  obtain ⟨t, ht, q, hq⟩ := TorusTheorem.exists_boundaryCell hS.piece.covered hS.piece.image_space
    (hS.mem_outside hx)
  exact hS.piece.outside_eq ▸ TorusTheorem.mem_outside_of_carrier_subset hS.piece.covered
    hS.piece.image_space (Finset.card_eq_one.2 ⟨q, by
      ext x; rw [TorusTheorem.mem_cellCofaces, hq, Finset.mem_singleton]⟩) (hy.trans ht)

/-- Two points over the boundary with a common vertex are joined through the closed simplices
there. -/
theorem joinedIn_of_common_vertex {A : Set M} {z x v : T} (hz : p z ∈ manifoldBoundary 3 M)
    (hx : p x ∈ manifoldBoundary 3 M) (hvz : v ∈ carrier p K ρ z) (hvx : v ∈ carrier p K ρ x)
    (hA : ∀ (a : Finset T) (y : T), a ∈ liftedFaces p K ρ → v ∈ a → carrier p K ρ y ⊆ a →
      p y ∈ manifoldBoundary 3 M → p y ∈ A) : JoinedIn (p ⁻¹' A) z x := by
  have hc := fun w => TorusTheorem.carrier_mem hS.piece.covered hS.piece.image_space w
  have hv : ∀ {w}, v ∈ carrier p K ρ w → carrier p K ρ v ⊆ carrier p K ρ w := fun {w} hw => by
    rw [TorusTheorem.carrier_vertex hS.piece.covered (hc w) hw]
    exact Finset.singleton_subset_iff.2 hw
  have key : ∀ {w}, p w ∈ manifoldBoundary 3 M → v ∈ carrier p K ρ w →
      JoinedIn (p ⁻¹' A) w v := fun {w} hw hvw =>
    ((TorusTheorem.isPathConnected_setOf_carrier_subset hS.piece.covered hS.piece.image_space
      (hc w)).joinedIn w (Finset.Subset.refl _) v (hv hvw)).mono fun y hy =>
        hA _ y (hc w) hvw hy (hS.mem_boundary_of_carrier hw hy)
  exact (key hz hvz).trans (key hx hvx).symm

/-- A line vertex in the carrier of a boundary point puts it on the lift of the band through the
line or on the part of the region through the path. -/
theorem mem_of_lineVertex {x v : T} (hx : p x ∈ manifoldBoundary 3 M)
    (hvx : v ∈ carrier p K ρ x) (hv : v ∈ lineVertices p K ρ L δ k γ) :
    (p x ∈ middle η ∧ x ∈ range L) ∨ (p x ∈ R ∧ JoinedIn (p ⁻¹' Rp) y₀ x) := by
  have hc := TorusTheorem.carrier_mem hS.piece.covered hS.piece.image_space x
  rcases hv with ⟨s, hs⟩ | ⟨j, u, hu⟩
  · refine Or.inl ⟨hS.fine_band s _ x hc ⟨v, hvx, hs⟩ subset_rfl hx, ?_⟩
    have hz : p (L (s, 0)) ∈ manifoldBoundary 3 M := by
      rw [hS.lift]; exact hS.band_subset (mem_range_self _)
    exact mem_range_bandLift hS.piece.universal hS.isEmbedding hS.lift
      (z := (s, 0)) (hS.joinedIn_of_common_vertex hz hx hs hvx fun a y ha hva hy hyB =>
        middle_subset_range η (hS.fine_band s a y ha ⟨v, hva, hs⟩ hy hyB))
  · set ε := (δ ^ k) ^ j with hε
    rw [TorusTheorem.carrier_smul hS.piece.covered hS.piece.image_space] at hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hu
    have hpε : ∀ y : T, p (ε⁻¹ • y) = p y := fun y => (ε⁻¹).2 y
    have hvx' : v' ∈ carrier p K ρ (ε⁻¹ • x) := by
      rw [TorusTheorem.carrier_smul hS.piece.covered hS.piece.image_space]
      exact Finset.mem_image.2 ⟨ε • v', hvx, inv_smul_smul ε v'⟩
    have hxR : p (ε⁻¹ • x) ∈ R := hS.fine_path u _ _
      (TorusTheorem.carrier_mem hS.piece.covered hS.piece.image_space _) ⟨v', hvx', hv'⟩ subset_rfl
      (hpε x ▸ hx)
    refine Or.inr ⟨hpε x ▸ hxR, ?_⟩
    have hj : JoinedIn (p ⁻¹' Rp) (γ u) (ε⁻¹ • x) := hS.joinedIn_of_common_vertex
      (hS.nbhd_subset (hS.region_subset (hS.path_mem u))) (hpε x ▸ hx) hv' hvx'
      fun a y ha hva hy hyB => hS.region_subset (hS.fine_path u a y ha ⟨v', hva, hv'⟩ hy hyB)
    have hγ : ∀ u, JoinedIn (p ⁻¹' Rp) y₀ (γ u) := fun u =>
      ⟨(γ.subpath 0 u).cast γ.source.symm rfl, fun w => hS.region_subset (hS.path_mem _)⟩
    have hper : JoinedIn (p ⁻¹' Rp) y₀ (ε • y₀) := joinedIn_zpow_smul (by simpa using hγ 1) j
    simpa using hper.trans (joinedIn_smul ε ((hγ u).trans hj))

end IsLineSetting

end AnnulusLemma
