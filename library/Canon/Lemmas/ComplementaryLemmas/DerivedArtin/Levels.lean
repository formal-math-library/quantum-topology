import Canon.AlgebraicGeometry.Prestack.ArtinStack
import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.BaseChange
import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.DiagonalDescent
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.ArtinStack.AffineDiagonal
import Canon.Lemmas.DerivedGeometry.ArtinStack.DerivedSchemes
import Canon.Lemmas.DerivedGeometry.ArtinStack.LevelIndependence
import Canon.Lemmas.DerivedGeometry.SmoothPoints.AffineOpens
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineStack

/-!
# The levels of Artin stacks

The derived stacks that are `m`-Artin for some `m` are the Artin stacks of the library, whose levels
start from the affine schemes.  In particular affine schemes are `m`-Artin for every `m`.

## Main results

* `ComplementaryLemmas.DerivedArtin.isArtin_of_isArtinOfLevel`,
  `ComplementaryLemmas.DerivedArtin.IsArtin.isArtinOfLevel`: the two ways of counting levels.
* `ComplementaryLemmas.DerivedArtin.exists_isArtin_iff`: Artin stacks.
* `ComplementaryLemmas.DerivedArtin.isArtin_of_isStronglyInitial`: affine schemes.
* `ComplementaryLemmas.DerivedArtin.isArtin_one_of_isScheme`: schemes.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack ComplementaryLemmas.DerivedScheme

noncomputable section

namespace ComplementaryLemmas.DerivedArtin

variable {k : Type u} [CommRing k] {Y : Prestack k}

theorem IsArtin.isDerivedStack {m : ℕ} (h : IsArtin m Y) : IsDerivedStack Y.obj := by
  cases m with
  | zero => exact h.1
  | succ m => exact h.1

/-- An affine scheme is the disjoint union of one affine scheme. -/
theorem isDisjointAtlas_of_isStronglyInitial {y : AffineOver Y.obj} (hy : IsStronglyInitial y) :
    IsDisjointAtlas Y fun _ : PUnit.{u + 1} => y :=
  ⟨⟨fun _ => AffineOpenPoints.isAffineOpenPoint_of_isStronglyInitial hy,
    fun x _ => ⟨⟨⟩, hy.nonempty_edge x⟩⟩, fun _ _ _ _ _ => .inl rfl⟩

variable [Algebra ℚ k]

/-- **Stacks of level `n` of the library are `n`-Artin.** -/
theorem isArtin_of_isArtinOfLevel (n : ℕ) : ∀ {Y : Prestack k}, IsDerivedStack Y.obj →
    IsArtinOfLevel n Y.obj → IsArtin n Y := by
  induction n with
  | zero => exact fun hY ⟨y, hy⟩ => ⟨hY, PUnit, _, isDisjointAtlas_of_isStronglyInitial hy⟩
  | succ n ih =>
    intro Y hY h
    obtain ⟨hd, ι, hι, v, hv, hs⟩ := id h
    refine ⟨hY, fun z =>
      ih (FurtherNotions.isDerivedStack_baseChange hY (isDerivedStack_pairs hY) _ z) ?_,
      ι, hι, v, fun i => (Prestack.isSmoothOver_iff hY h).2 (hv i), hs⟩
    obtain ⟨p, rfl⟩ : ∃ p, (pairsIso Y).hom.app _ p = z :=
      ⟨(pairsIso Y).inv.app _ z, ConcreteCategory.congr_hom
        (NatTrans.congr_app (pairsIso Y).inv_hom_id (op ⦋0⦌)) z⟩
    obtain ⟨Φ, hΦ⟩ := exists_isEquivalence_baseChange_diagonal Y p
    exact isArtinOfLevel_of_isEquivalence n (leftFibrations_diagonalFibre Y.property p)
      (baseChange _ _).property Φ hΦ (hd p)

/-- **`m`-Artin stacks have level `m + 2`** in the library. -/
theorem IsArtin.isArtinOfLevel (m : ℕ) : ∀ {Y : Prestack k}, IsArtin m Y →
    IsArtinOfLevel (m + 2) Y.obj := by
  induction m with
  | zero =>
    rintro Y ⟨hY, ι, y, ⟨hy, hc⟩, -⟩
    choose P hP h using hy
    exact Prestack.isArtinOfLevel_two_of_affineOpens hY (P := fun i : ULift.{u + 1} ι => P i.down)
      (fun i => hP i.down) (fun i => ⟨_, (h i.down).choose_spec⟩) fun x hx =>
        ⟨⟨_⟩, (hP _).mem_of_edge (hc x hx).choose_spec.some ((vertex_mem_fullSubcomplex_iff _).1
          (h _).choose)⟩
  | succ m ih =>
    rintro Y ⟨hY, hd, ι, hι, v, hv, hs⟩
    have := animatedAlgebras.quasicategory k
    have := quasicategory_of_leftFibrations hY.1
    have hd' : ∀ p, IsArtinOfLevel (m + 2) (diagonalFibre Y.obj p) := fun p =>
      have ⟨Φ, hΦ⟩ := exists_isEquivalence_baseChange_diagonal Y p
      (isArtinOfLevel_iff_of_isEquivalence _ (leftFibrations_diagonalFibre hY.1 p)
        (baseChange _ _).property Φ hΦ).2 (ih (hd _))
    refine ⟨hd', ι, hι, v, fun i z w hw => ?_, hs⟩
    obtain ⟨-, n, hn, h⟩ := hv i
    obtain ⟨p, Φ, hΦ⟩ := exists_isEquivalence_diagonalFibre_fibreProduct hY.1 (v i) z
    have hl := leftFibrations_fibreProduct hY.1 (v i) z
    exact h z w ((IsArtinOfLevel.isSmoothOfLevel_iff hl (isArtinOfLevel_of_isEquivalence _
      (leftFibrations_diagonalFibre hY.1 p) hl Φ hΦ (hd' p)) (hn z)).1 hw)

/-- **The derived stacks that are `m`-Artin for some `m`** are the Artin stacks of the library. -/
theorem exists_isArtin_iff : (∃ m, IsArtin m Y) ↔ Prestack.IsHigherArtinStack Y :=
  ⟨fun ⟨m, h⟩ => ⟨h.isDerivedStack, m + 2, h.isArtinOfLevel⟩,
    fun ⟨hY, n, h⟩ => ⟨n, isArtin_of_isArtinOfLevel n hY h⟩⟩

/-- **Affine schemes are `m`-Artin** for every `m`. -/
theorem isArtin_of_isStronglyInitial (m : ℕ) {y : AffineOver Y.obj} (hy : IsStronglyInitial y) :
    IsArtin m Y :=
  isArtin_of_isArtinOfLevel m (FurtherNotions.isDerivedStack_of_isStronglyInitial Y.property hy)
    (IsArtinOfLevel.mono (m := 0) Y.property ⟨y, hy⟩ (Nat.zero_le m))

/-- **Schemes are `1`-Artin.**  They are separated, so their diagonal is affine. -/
theorem isArtin_one_of_isScheme (h : IsScheme Y) : IsArtin 1 Y := by
  obtain ⟨hY, hs, ι, y, hy, hc⟩ := h
  have hd : HasAffineDiagonal Y.proj := fun z => (hs.exists_initial z).imp fun _ h => h.1
  refine isArtin_of_isArtinOfLevel 1 hY (isArtinOfLevel_one_iff.2 ⟨hd, ULift.{u + 1} ι,
    inferInstance, fun i => y i.down, fun i => isSmoothPoint_of_isAffineOpenPoint
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hd (hy i.down), fun x p => ?_⟩)
  obtain ⟨z, e, hz, he⟩ := exists_edge_field_point x p
  obtain ⟨i, ⟨d⟩⟩ := hc z hz
  exact ⟨⟨i⟩, z, e, d, he ▸ rfl⟩

end ComplementaryLemmas.DerivedArtin
