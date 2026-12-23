/-
The maps of an interaction inside a diagram depend on the arcs of the diagram alone.
-/
import Canon.ClarkMorrisonWalker.StepMap

/-!
# Interactions and the regions of a diagram

The surfaces of the chain maps are abstract, so the map of an interaction does not depend on the
regions in which the pieces of the diagram lie: planar arc diagrams with the same arcs have the
same maps.

## Main results

* `ClarkMorrisonWalker.isKinkMap_iff_of_arcs`, `ClarkMorrisonWalker.isActMap_iff_of_arcs`.
-/

open BarNatan CategoryTheory Sum
open BarNatan.OrientedTangleDiagram (strand kink)

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool} {s₀ : List Bool}

/-- The regions of a planar arc diagram with the given arcs, and those on the left of its closed
arcs. -/
abbrev ArcRegions (A : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0) :
    Type :=
  (x : (n : ℕ) × {r : (ArcEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0 →
      Fin n) × (Option (Fin (d + 1)) → Fin n) × (Fin A.loops → Sym2 (Fin n)) //
        A.IsRegions n r.1 r.2.1 r.2.2}) ×
    {left : Fin A.loops → Fin x.1 //
      (∀ l, left l ∈ x.2.1.2.2 l) ∧ A.IsOrientedBy (withActiveString s₀ ss) []}

variable {A : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0}

/-- The planar arc diagram with these regions. -/
abbrev ArcRegions.code (x : ArcRegions (ss := ss) (s₀ := s₀) A) :
    OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [] :=
  ⟨⟨A, x.1⟩, x.2⟩

variable (x x' : ArcRegions (ss := ss) (s₀ := s₀) A) {L L' : OrientedTangleDiagram s₀}
  (T : ∀ j, OrientedTangleDiagram (ss j)) {m m' n n' : ℕ}
  {J : x.code.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (x.code.SeamLoop (withActive L T))) ≃ x.code.SeamLoop (withActive L T)}
  {hJ : x.code.IsRegionGluing (withActive L T) J}
  {J' : x'.code.PieceRegion (withActive L T) → Fin m'}
  {hJ' : x'.code.IsRegionGluing (withActive L T) J'}
  {K : x.code.PieceRegion (withActive L' T) → Fin n}
  {κ : Fin (Fintype.card (x.code.SeamLoop (withActive L' T))) ≃ x.code.SeamLoop (withActive L' T)}
  {hK : x.code.IsRegionGluing (withActive L' T) K}
  {K' : x'.code.PieceRegion (withActive L' T) → Fin n'}
  {hK' : x'.code.IsRegionGluing (withActive L' T) K'}
  {s : Fin (∑ j, (withActive L T j).numCrossings) → Bool}
  {t : Fin (∑ j, (withActive L' T j).numCrossings) → Bool}

/-- The strands through the marked points do not depend on the regions. -/
theorem isAtMarkedPoint_iff_of_arcs (u z) :
    IsAtMarkedPoint x.code T J ν hJ u z ↔ IsAtMarkedPoint x'.code T J' ν hJ' u z := by
  rcases u with u | u <;> exact Iff.rfl

/-- The joins of an interaction do not depend on the regions. -/
theorem actJoin_eq_of_arcs :
    ActJoin x.code T J ν hJ K κ hK = ActJoin x'.code T J' ν hJ' K' κ hK' := by
  funext join p q
  refine propext (or_congr ?_ Iff.rfl)
  exact exists_congr fun u => exists_congr fun v => exists_congr fun z => and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr (isAtMarkedPoint_iff_of_arcs x x' T u z)
      (isAtMarkedPoint_iff_of_arcs x x' T v z)))

/-- The seams of an interaction do not depend on the regions. -/
theorem actMate_eq_of_arcs :
    actMate x.code T J ν hJ K κ hK (a := s) (a' := t) =
      actMate x'.code T J' ν hJ' K' κ hK' (a := s) (a' := t) := by
  funext mate m
  rcases m with m | m <;> rfl

variable (z : stateObject R ω (x.code.composite (withActive L T) J ν hJ) s ⟶
  stateObject R ω (x.code.composite (withActive L' T) K κ hK) t)

/-- The entries of a birth, a death or a saddle do not depend on the regions. -/
theorem isActEntry_iff_of_arcs (allowed : LocalComponents R L L') :
    IsActEntry x.code T J ν hJ K κ hK allowed s t z ↔
      IsActEntry x'.code T J' ν hJ' K' κ hK' allowed s t z := by
  unfold IsActEntry
  rw [actJoin_eq_of_arcs x x' T (J' := J') (hJ' := hJ') (K' := K') (hK' := hK')]
  simp only [actMate_eq_of_arcs x x' T (J' := J') (hJ' := hJ') (K' := K') (hK' := hK')]
  exact Iff.rfl

/-- The surfaces of a third move do not depend on the regions. -/
theorem moveSurface_iff_of_arcs :
    (IsSeamSurface x.code T J ν hJ K κ hK s t z ↔
        IsSeamSurface x'.code T J' ν hJ' K' κ hK' s t z) ∧
      (IsDiscSurface x.code T J ν hJ K κ hK s t z ↔
        IsDiscSurface x'.code T J' ν hJ' K' κ hK' s t z) := by
  unfold IsSeamSurface IsDiscSurface
  rw [actJoin_eq_of_arcs x x' T (J' := J') (hJ' := hJ') (K' := K') (hK' := hK')]
  simp only [actMate_eq_of_arcs x x' T (J' := J') (hJ' := hJ') (K' := K') (hK' := hK')]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The same for all states. -/
theorem moveSurface_eq_of_arcs :
    IsSeamSurface (R := R) (ω := ω) x.code T J ν hJ K κ hK =
        IsSeamSurface x'.code T J' ν hJ' K' κ hK' ∧
      IsDiscSurface (R := R) (ω := ω) x.code T J ν hJ K κ hK =
        IsDiscSurface x'.code T J' ν hJ' K' κ hK' :=
  ⟨funext fun _ => funext fun _ => funext fun z => propext (moveSurface_iff_of_arcs x x' T z).1,
    funext fun _ => funext fun _ => funext fun z => propext (moveSurface_iff_of_arcs x x' T z).2⟩

section

variable {J : x.code.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (x.code.SeamLoop (withActive L T))) ≃ x.code.SeamLoop (withActive L T)}
  {hJ : x.code.IsRegionGluing (withActive L T) J}
  {J' : x'.code.PieceRegion (withActive L T) → Fin m'}
  {hJ' : x'.code.IsRegionGluing (withActive L T) J'}
  {K : x.code.PieceRegion (withActive L' T) → Fin n}
  {κ : Fin (Fintype.card (x.code.SeamLoop (withActive L' T))) ≃ x.code.SeamLoop (withActive L' T)}
  {hK : x.code.IsRegionGluing (withActive L' T) K}
  {K' : x'.code.PieceRegion (withActive L' T) → Fin n'}
  {hK' : x'.code.IsRegionGluing (withActive L' T) K'}

/-- The maps that add a curl depend on the arcs of the diagram alone, not on its regions. -/
theorem isKinkMap_iff_of_arcs (b a : Bool) {A : ArcDiagram (Fin (d + 1))
      (fun j => (withActiveString [a, !a] ss j).length) 0}
    (x x' : ArcRegions (ss := ss) (s₀ := [a, !a]) A)
    {J : x.code.PieceRegion (withActive (strand a) T) → Fin m} {ν} {hJ}
    {J' : x'.code.PieceRegion (withActive (strand a) T) → Fin m'} {hJ'}
    {K : x.code.PieceRegion (withActive (kink b a) T) → Fin n} {κ} {hK}
    {K' : x'.code.PieceRegion (withActive (kink b a) T) → Fin n'} {hK'}
    (φ : recordComplex R ω (x.code.composite (withActive (strand a) T) J ν hJ) ⟶
      recordComplex R ω (x.code.composite (withActive (kink b a) T) K κ hK)) :
    IsKinkMap (D := x.code) (J := J) (ν := ν) (hJ := hJ) (J' := K) (ν' := κ) (hJ' := hK) b a φ ↔
      IsKinkMap (D := x'.code) (J := J') (ν := ν) (hJ := hJ') (J' := K') (ν' := κ) (hJ' := hK')
        b a φ := by
  simp only [IsKinkMap, actJoin_eq_of_arcs x x' T (J' := J') (hJ' := hJ') (K' := K') (hK' := hK'),
    actMate_eq_of_arcs x x' T (J' := J') (hJ' := hJ') (K' := K') (hK' := hK')]
  exact Iff.rfl

/-- **The maps of an interaction depend on the arcs of the diagram alone**, not on its regions. -/
theorem isActMap_iff_of_arcs (σ : LocalStep L L')
    (φ : recordComplex R ω (x.code.composite (withActive L T) J ν hJ) ⟶
      recordComplex R ω (x.code.composite (withActive L' T) K κ hK)) :
    IsActMap (D := x.code) T σ φ ↔
      IsActMap (D := x'.code) (X := x'.code.composite (withActive L T) J' ν hJ')
        (Y := x'.code.composite (withActive L' T) K' κ hK') T (.interaction σ) φ := by
  cases σ with
  | r1 b a =>
    simp only [IsActMap, IsKinkMap,
      actJoin_eq_of_arcs x x' T (J := K) (J' := K') (hJ' := hK') (K' := J') (hK' := hJ'),
      actMate_eq_of_arcs x x' T (J := K) (J' := K') (hJ' := hK') (K' := J') (hK' := hJ')]
    exact Iff.rfl
  | r1Inv b a => exact and_congr_right fun _ => isKinkMap_iff_of_arcs T b a x x' φ
  | r2 a c =>
    simp only [IsActMap, IsBigonMap,
      actJoin_eq_of_arcs x x' T (J := K) (J' := K') (hJ' := hK') (K' := J') (hK' := hJ'),
      actMate_eq_of_arcs x x' T (J := K) (J' := K') (hJ' := hK') (K' := J') (hK' := hJ')]
    exact Iff.rfl
  | r2Inv a c =>
    simp only [IsActMap, IsBigonMap,
      actJoin_eq_of_arcs x x' T (J' := J') (hJ' := hJ') (K' := K') (hK' := hK'),
      actMate_eq_of_arcs x x' T (J' := J') (hJ' := hJ') (K' := K') (hK' := hK')]
    exact Iff.rfl
  | r3 h a b c =>
    obtain ⟨h₁, h₂⟩ := moveSurface_eq_of_arcs (R := R) (ω := ω) x x' T (J := J) (ν := ν)
      (hJ := hJ) (J' := J') (hJ' := hJ') (K := K) (κ := κ) (hK := hK) (K' := K') (hK' := hK')
    simp only [IsActMap, IsThirdMoveMap, IsThirdMoveEntry, IsMinimalMultiple, h₁, h₂]
    exact Iff.rfl
  | r3Inv h a b c =>
    obtain ⟨h₁, h₂⟩ := moveSurface_eq_of_arcs (R := R) (ω := ω) x x' T (J := K) (ν := κ)
      (hJ := hK) (J' := K') (hJ' := hK') (K := J) (κ := ν) (hK := hJ) (K' := J') (hK' := hJ')
    simp only [IsActMap, IsThirdMoveMap, IsThirdMoveEntry, IsMinimalMultiple, h₁, h₂]
    exact Iff.rfl
  | birth b | death b | saddle b =>
    exact and_congr Iff.rfl (forall_congr' fun s => forall_congr' fun t =>
      isActEntry_iff_of_arcs x x' T _ _)

end

end ClarkMorrisonWalker
