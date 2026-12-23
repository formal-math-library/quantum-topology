import Canon.DerivedGeometry.ArtinStack
import Canon.Lemmas.DerivedGeometry.ArtinStack.Levels
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineIntersections

/-!
# Artin stacks with affine diagonal

Over a stack with affine diagonal every affine is affine, so the affines smooth of some level are
those with smooth base changes, whatever the level.  The Artin stacks with affine diagonal are those
of level `1`.

## Main results

* `DerivedGeometry.Prestack.isSmoothOfLevel_iff_isSmoothPoint`: smooth affines.
* `DerivedGeometry.Prestack.isArtinStack_iff`: Artin stacks.
* `DerivedGeometry.Prestack.IsArtinStack.isSmoothOver_iff`: affines smooth over an Artin stack.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- **Over a stack with affine diagonal** an affine is smooth of any level exactly when its base
changes to affines are affine and smooth. -/
theorem isSmoothOfLevel_iff_isSmoothPoint (hd : HasAffineDiagonal Y.proj) {n : ℕ}
    {y : Y.points _⦋0⦌} : IsSmoothOfLevel n Y.obj y ↔ IsSmoothPoint Y y :=
  isSmoothOfLevel_iff_of_isAffineMorphism Y.property (FurtherNotions.isAffineMorphism_forget hd y)

/-- A stack is Artin of level `1` when its diagonal is affine and it has a smooth atlas. -/
theorem isArtinOfLevel_one_iff : IsArtinOfLevel 1 Y.obj ↔ HasAffineDiagonal Y.proj ∧
    ∃ (ι : Type (u + 1)) (_ : Small.{u} ι) (v : ι → Y.points _⦋0⦌), IsSmoothAtlas Y v := by
  constructor
  · rintro ⟨hd, ι, hι, v, hv, hs⟩
    exact ⟨hd, ι, hι, v, fun i => (isSmoothOfLevel_iff_isSmoothPoint hd).1 (hv i), hs⟩
  · rintro ⟨hd, ι, hι, v, hv, hs⟩
    exact ⟨hd, ι, hι, v, fun i => (isSmoothOfLevel_iff_isSmoothPoint hd).2 (hv i), hs⟩

/-- **Artin stacks with affine diagonal** are the Artin stacks of level `1`. -/
theorem isArtinStack_iff : IsArtinStack Y ↔ IsHigherArtinStack Y ∧ HasAffineDiagonal Y.proj := by
  refine ⟨fun h => ⟨⟨h.1, 1, isArtinOfLevel_one_iff.2 h.2⟩, h.2.1⟩, ?_⟩
  rintro ⟨⟨hY, n, hn⟩, hd⟩
  refine ⟨hY, hd, ?_⟩
  cases n with
  | zero =>
    have := animatedAlgebras.quasicategory k
    have := (Y.property : leftFibrations Y.proj).innerFibration
    have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
    obtain ⟨c, hc⟩ := hn
    refine ⟨PUnit, inferInstance, fun _ => c,
      fun _ => isSmoothPoint_of_isHomInitial Y hc.isHomInitial, fun y p => ?_⟩
    obtain ⟨e⟩ := hc.nonempty_edge y
    refine ⟨PUnit.unit, y, SSet.Edge.id y, e, p, ?_⟩
    rw [show pointMap (animatedAlgebras.piZero k) Y.proj (SSet.Edge.id y) = 𝟙 _ by
      rw [pointMap, SSet.Edge.map_id]
      exact nerve.homEquiv_id _]
    rfl
  | succ n =>
    obtain ⟨-, ι, hι, v, hv, hs⟩ := hn
    exact ⟨ι, hι, v, fun i => (isSmoothOfLevel_iff_isSmoothPoint hd).1 (hv i), hs⟩

/-- An affine whose base changes to affines are affine and smooth is smooth over a derived stack:
affine base changes have level `0`. -/
theorem IsSmoothPoint.isSmoothOver (hY : IsDerivedStack Y.obj) {y : Y.points _⦋0⦌}
    (hy : IsSmoothPoint Y y) : IsSmoothOver Y y := by
  refine ⟨.inl hY, 0, fun z => ?_, IsAffineMorphismWith.isSmoothOfLevel Y.property hy 1⟩
  obtain ⟨w, hw, -⟩ := hy.exists_initial z
  exact ⟨w, hw⟩

/-- **The affines smooth over an Artin stack with affine diagonal** are those with smooth base
changes. -/
theorem IsArtinStack.isSmoothOver_iff (h : IsArtinStack Y) {y : Y.points _⦋0⦌} :
    IsSmoothOver Y y ↔ IsSmoothPoint Y y := by
  refine ⟨?_, IsSmoothPoint.isSmoothOver h.1⟩
  rintro ⟨-, n, -, hy⟩
  exact (isSmoothOfLevel_iff_isSmoothPoint (n := n + 1) h.2.1).1 hy

end DerivedGeometry.Prestack
