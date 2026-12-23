/-
A split whose surface is two halves joined by each strand.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Defs
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.CircleHalves
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.SplitType
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.Chain

/-!
# A surface of two halves

The surface of the split along two copies of a surface is two halves of one type, with the odd
circles on one and the even circles on the other, so each strand of the first piece joins them.
A set in the first piece is injective with some strands filled when what dies there of its group
dies with the circles of these strands that lie in the set.

## Main definitions

* `CyclicSurgery.Split.IsFilledInjective`: injectivity with strands filled.
* `CyclicSurgery.Split.DoubledHalves`: the two halves.
* `CyclicSurgery.Split.DoubledHalves.InjectiveAt`, `CyclicSurgery.Split.DoubledHalves.HasRoom`,
  `CyclicSurgery.Split.DoubledHalves.IsAsphericalAt`: what is kept while the strands are filled.

## Main results

* `CyclicSurgery.Split.DoubledHalves.annulusHalves`
* `CyclicSurgery.Split.DoubledHalves.isPathConnected_tubedAt`
* `CyclicSurgery.Split.DoubledHalves.injectiveAt_empty`
-/

open Set Function Topology FundamentalGroup
open Manifold3.CyclicSurgery.Tower

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] (S : Split M)

/-- What dies of a set in the first piece with the strands `L` filled dies with their circles in
the set. -/
def IsFilledInjective {A : Set M} (hA : A ⊆ S.pieceOne) (L : Finset ℕ) : Prop :=
  ∀ x : A, (S.circleKernel (Set.inclusion hA x) (filledCircles L)).comap
      (FundamentalGroup.map ⟨Set.inclusion hA, continuous_inclusion hA⟩ x) ≤
    S.circleKernel x (filledCircles L)

/-- The surface is two halves of one type, with the odd circles on the first. -/
structure DoubledHalves where
  /-- The halves, the first at `true`. -/
  half : Bool → Set M
  /-- Their genus. -/
  genus : ℕ
  isClosed : ∀ b, IsClosed (half b)
  isPathConnected : ∀ b, IsPathConnected (half b)
  disjoint : Disjoint (half true) (half false)
  union : half true ∪ half false = S.surface
  circle_mem : ∀ k u, S.circle k u ∈ half (decide (Odd k))
  isOfType : ∀ b, Surface.IsOfType (half b) genus S.num 0
  not_isPlanarAt_iff : ∀ b (y : half b), ¬ Surface.IsPlanarAt y ↔ ∃ k u, S.circle k u = y

namespace DoubledHalves

variable {S} (H : S.DoubledHalves)

theorem half_subset_surface (b : Bool) : H.half b ⊆ S.surface := by
  cases b
  exacts [H.union ▸ subset_union_right, H.union ▸ subset_union_left]

theorem half_subset (b : Bool) : H.half b ⊆ S.pieceOne :=
  (H.half_subset_surface b).trans inter_subset_left

/-- A circle with a point in a half has the parity of the half. -/
theorem decide_odd_eq {b : Bool} {l : ℕ} {u : Circle} (h : S.circle l u ∈ H.half b) :
    decide (Odd l) = b := by
  have h' := H.circle_mem l u
  cases b <;> cases hd : decide (Odd l) <;> rw [hd] at h' <;>
    first | rfl | exact absurd h (disjoint_left.1 H.disjoint h') |
      exact absurd h' (disjoint_left.1 H.disjoint h)

/-- The ends of a strand lie one in each half. -/
theorem annulusHalves (i : ℕ) :
    S.AnnulusHalves (2 * i + 1) (H.half true) (H.half false) (2 * i + 1) (2 * i + 1 + 1) where
  ends := .inl ⟨rfl, rfl⟩
  union_eq := H.union
  disjoint := H.disjoint
  isClosed_left := H.isClosed true
  isClosed_right := H.isClosed false
  isPathConnected_left := H.isPathConnected true
  isPathConnected_right := H.isPathConnected false
  circle_left u := by simpa [odd_two_mul_add_one] using H.circle_mem (2 * i + 1) u
  circle_right u := by simpa [parity_simps] using H.circle_mem (2 * i + 1 + 1) u

include H in
/-- A strand of the first piece joins the halves. -/
theorem isPathConnected_tubedAt (i : ℕ) : IsPathConnected (S.tubedAt (2 * i + 1)) :=
  (H.annulusHalves i).isPathConnected_tubedAt

/-- Both halves are injective with the strands `L` filled. -/
def InjectiveAt (L : Finset ℕ) : Prop :=
  ∀ b, S.IsFilledInjective (H.half_subset b) L

/-- A strand is left outside `L`, and two of them if the halves are planar. -/
def HasRoom (L : Finset ℕ) : Prop :=
  ∃ j < S.num, j ∉ L ∧ (H.genus ≠ 0 ∨ ∃ j' < S.num, j' ∉ L ∧ j' ≠ j)

/-- The circle of the strand `i` is aspherical in the first piece with the strands `L` filled. -/
def IsAsphericalAt (L : Finset ℕ) (i : ℕ) : Prop :=
  ∀ (x : H.half true) (f : C(Circle, H.half true)), (∀ u, (f u : M) = S.circle (2 * i + 1) u) →
    ∀ c, RepresentsLoop c f →
      IsAsphericalRelator (QuotientGroup.mk' (S.circleKernel (Set.inclusion (H.half_subset true) x)
        (filledCircles L)) (FundamentalGroup.map
          ⟨Set.inclusion (H.half_subset true), continuous_inclusion _⟩ x c))

theorem HasRoom.mono {L L' : Finset ℕ} (h : L' ⊆ L) (hroom : H.HasRoom L) : H.HasRoom L' := by
  obtain ⟨j, hj, hjL, hj'⟩ := hroom
  exact ⟨j, hj, fun hm => hjL (h hm), hj'.imp_right fun ⟨j', h1, h2, h3⟩ =>
    ⟨j', h1, fun hm => h2 (h hm), h3⟩⟩

/-- With no strand filled the halves are injective in the first piece as they are in the
manifold. -/
theorem injectiveAt_empty (hinj : ∀ b (x : H.half b), Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(H.half b, M)) x)) :
    H.InjectiveAt ∅ := by
  intro b x d hd
  have hbot : S.circleKernel (Set.inclusion (H.half_subset b) x) (filledCircles ∅) = ⊥ := by
    refine le_bot_iff.1 (Subgroup.normalClosure_le_normal ?_)
    rintro _ ⟨k, hk, -⟩
    simp [filledCircles] at hk
  rw [hbot, Subgroup.mem_comap, Subgroup.mem_bot] at hd
  obtain rfl : d = 1 := hinj b x <| by
    rw [map_one, show (⟨Subtype.val, continuous_subtype_val⟩ : C(H.half b, M)) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S.pieceOne, M)).comp
        ⟨Set.inclusion (H.half_subset b), continuous_inclusion _⟩ from rfl,
      map_comp_apply, hd]
    exact map_one _
  exact one_mem _

end DoubledHalves

end CyclicSurgery.Split

end
