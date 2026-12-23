/-
The product on the Khovanov homology of separated links.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Split.Interchange
import Canon.Lasagna.KhovanovTheory.Proofs.Split.SidePair
import Canon.Lemmas.Lasagna.GlTwo.Ball.Carried

/-!
# The product of separated links

The product read in a pair of charts on the two sides of a plane does not depend on the pair or on
the plane, and cobordisms on the two sides of a plane act on the two factors.

## Main definitions and results

* `Lasagna.GlTwo.SidePair.map_mul`: cobordisms on the two sides act on the factors.
* `Lasagna.GlTwo.SidePair.mul_eq`: all pairs give one product.
* `Lasagna.GlTwo.splitMul`: the product; `splitMul_eq`, `map_splitMul`.
-/

noncomputable section

open BarNatan Set
open scoped Manifold TensorProduct

namespace Lasagna.GlTwo

variable (so : StateOrders) (k : Type) [Field k] [Module.Flat ℤ k] {L L' K K' : SpaceLink}
  {h : IsSeparated L K} {h' : IsSeparated L' K'} {a b n : ℤ}

namespace SidePair

variable {c c' : ℝ}

/-- **Cobordisms on the two sides act on the factors**, in pairs of charts of one plane. -/
theorem map_mul (P : SidePair L K h c) (P' : SidePair L' K' h' c)
    {S : Knot.LinkCobordism L.2 L'.2} {S' : Knot.LinkCobordism K.2 K'.2}
    {T : Knot.LinkCobordism (L.join K h).2 (L'.join K' h').2} (hS : ∀ p ∈ S.carrier, p.1 0 < c)
    (hS' : ∀ p ∈ S'.carrier, c < p.1 0) (hT : IsUnionOf T S S') (hn : a + b = n)
    (x : (khovanovSpace so k).space L a) (y : (khovanovSpace so k).space K b) :
    (khovanovSpace so k).map T n (P.mul so k hn x y) =
      P'.mul so k hn ((khovanovSpace so k).map S a x) ((khovanovSpace so k).map S' b y) := by
  refine (chartEquiv so k P'.chart n).injective ?_
  rw [chartEquiv_map so k P.chart P'.chart, chartEquiv_mul, chartEquiv_mul,
    chartEquiv_map so k P.left P'.left, chartEquiv_map so k P.right P'.right]
  obtain ⟨h₁, h₂, h₃⟩ := P.isUnionOf_carried P' hS hS' hT
  exact DrawnRecord.productCommutes_union so k P.union P'.union P.isLeftOf P'.isLeftOf h₁ h₂ h₃
    a b n hn _ _

/-- Pairs of one plane give one product. -/
theorem mul_eq_of_plane (P P' : SidePair L K h c) (hn : a + b = n)
    (x : (khovanovSpace so k).space L a) (y : (khovanovSpace so k).space K b) :
    P.mul so k hn x y = P'.mul so k hn x y := by
  have hT := isUnionOf_cylinder (L := L) (K := K) h.disjoint
  have hL : ∀ z ∈ L.2.carrier, z 0 < c := fun z hz =>
    (ends_subset (L' := ⟨_, P.left.record.link⟩) (P := fun x => x 0 < c) P.left_lt).1 z hz
  have hK : ∀ z ∈ K.2.carrier, c < z 0 := fun z hz =>
    (ends_subset (L' := ⟨_, P.right.record.link⟩) (P := fun x => c < x 0) P.right_gt).1 z hz
  have := P.map_mul so k P' (T := Knot.LinkCobordism.cylinder (L.join K h).2)
    (S := Knot.LinkCobordism.cylinder L.2) (S' := Knot.LinkCobordism.cylinder K.2)
    (fun p hp => hL _ hp) (fun p hp => hK _ hp) hT hn x y
  rwa [(khovanovSpace so k).map_cylinder' (L.join K h),
    (khovanovSpace so k).map_cylinder' L, (khovanovSpace so k).map_cylinder' K] at this

/-- **All pairs of charts give one product**, whatever plane separates. -/
theorem mul_eq (P : SidePair L K h c) (P' : SidePair L K h c') (hn : a + b = n)
    (x : (khovanovSpace so k).space L a) (y : (khovanovSpace so k).space K b) :
    P.mul so k hn x y = P'.mul so k hn x y := by
  have hL : ∀ {e}, (Q : SidePair L K h e) → ∀ z ∈ L.2.carrier, z 0 < e := fun Q z hz =>
    (ends_subset (L' := ⟨_, Q.left.record.link⟩) (P := fun x => x 0 < _) Q.left_lt).1 z hz
  have hK : ∀ {e}, (Q : SidePair L K h e) → ∀ z ∈ K.2.carrier, e < z 0 := fun Q z hz =>
    (ends_subset (L' := ⟨_, Q.right.record.link⟩) (P := fun x => _ < x 0) Q.right_gt).1 z hz
  -- charts whose tracks avoid the strip between the two planes
  obtain ⟨d, hd, -⟩ := Chart.exists_lt (L := L) (c := min c c')
    (fun z hz => lt_min (hL P z hz) (hL P' z hz)) 0
  obtain ⟨e, he, -⟩ := Chart.exists_gt (L := K) (c := max c c')
    (fun z hz => max_lt (hK P z hz) (hK P' z hz)) 0
  obtain ⟨Q, hQ, hQ'⟩ := exists_of_charts (h := h) (c := c) d e
    (fun p hp => (hd p hp).trans_le (min_le_left _ _))
    (fun p hp => (le_max_left c c').trans_lt (he p hp))
  refine (P.mul_eq_of_plane so k Q hn x y).trans ?_
  refine Eq.trans ?_ (mul_eq_of_plane so k
    ⟨Q.left, Q.right, fun p hp => ?_, fun p hp => ?_, Q.diagram, Q.union, Q.isLeftOf, Q.joined,
      Q.isUnion⟩ P' hn x y)
  · rfl
  · rw [hQ] at hp; exact (hd p hp).trans_le (min_le_right _ _)
  · rw [hQ'] at hp; exact (le_max_right c c').trans_lt (he p hp)

end SidePair

/-- The product of the classes of two separated links. -/
def splitMul (h : IsSeparated L K) (hn : a + b = n) :
    (khovanovSpace so k).space L a →ₗ[k] (khovanovSpace so k).space K b →ₗ[k]
      (khovanovSpace so k).space (L.join K h) n :=
  (SidePair.exists_of_lt (h := h) h.choose_spec.1 h.choose_spec.2).some.mul so k hn

/-- The product is read in any pair of charts. -/
theorem splitMul_eq {c : ℝ} (P : SidePair L K h c) (hn : a + b = n)
    (x : (khovanovSpace so k).space L a) (y : (khovanovSpace so k).space K b) :
    splitMul so k h hn x y = P.mul so k hn x y :=
  SidePair.mul_eq so k _ P hn x y

/-- **Cobordisms on the two sides of a plane act on the two factors.** -/
theorem map_splitMul {c : ℝ} {S : Knot.LinkCobordism L.2 L'.2}
    {S' : Knot.LinkCobordism K.2 K'.2} {T : Knot.LinkCobordism (L.join K h).2 (L'.join K' h').2}
    (hS : ∀ p ∈ S.carrier, p.1 0 < c) (hS' : ∀ p ∈ S'.carrier, c < p.1 0) (hT : IsUnionOf T S S')
    (hn : a + b = n) (x : (khovanovSpace so k).space L a) (y : (khovanovSpace so k).space K b) :
    (khovanovSpace so k).map T n (splitMul so k h hn x y) =
      splitMul so k h' hn ((khovanovSpace so k).map S a x) ((khovanovSpace so k).map S' b y) := by
  have hL := ends_subset (P := fun x => x 0 < c) hS
  have hK := ends_subset (P := fun x => c < x 0) hS'
  obtain ⟨P⟩ := SidePair.exists_of_lt (h := h) hL.1 hK.1
  obtain ⟨P'⟩ := SidePair.exists_of_lt (h := h') hL.2 hK.2
  rw [splitMul_eq so k P, splitMul_eq so k P']
  exact P.map_mul so k P' hS hS' hT hn x y

end Lasagna.GlTwo

end
