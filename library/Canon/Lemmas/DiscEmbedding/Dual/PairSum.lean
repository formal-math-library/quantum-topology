/-
Signed numbers of pairs over parts of two surfaces.
-/
import Canon.Lemmas.DiscEmbedding.Dual.CrossingCount
import Canon.Lemmas.DiscEmbedding.Dual.SignChart
import Canon.Lemmas.DiscEmbedding.BoundaryCollar.Shrink
import Canon.Lemmas.DiscEmbedding.GeneralData
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.SelfIntersectionSign
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.SelfIntersection
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Signed numbers of pairs over parts of two surfaces

The intersection number is cut along parts of the sources: parts can be removed, exchanged and
renamed.  The counts of discs, read through the squeeze of the plane onto the open disc, are the
counts over the open disc.

## Main definitions and results

* `DiscEmbedding.pairSum`: the signed number of pairs over two parts.
* `DiscEmbedding.intersectionNumber_self`: a surface has with itself twice its self-intersection
  number.
-/

open Set Function Metric Module Manifold
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B}
  {oN : Manifold.Orientation IN N} {f f' : A → N} {g : B → N} {X X' : Set A} {Y : Set B}

/-- The signed number of the pairs over `X` and `Y`. -/
def pairSum (oA : Manifold.Orientation IA A) (oB : Manifold.Orientation IB B)
    (oN : Manifold.Orientation IN N) (f : A → N) (g : B → N) (X : Set A) (Y : Set B) : ℤ :=
  ∑ᶠ p ∈ X ×ˢ Y, intersectionSign oA oB oN f g p.1 p.2

/-- Over everything it is the intersection number. -/
theorem pairSum_univ : pairSum oA oB oN f g univ univ = intersectionNumber oA oB oN f g := by
  rw [pairSum, univ_prod_univ, finsum_mem_univ]
  rfl

/-- For two surfaces the order of a pair does not matter. -/
theorem intersectionSign_comm [FiniteDimensional ℝ EN] (h : Even (finrank ℝ EA * finrank ℝ EB))
    (f : A → N) (g : B → N) (a : A) (b : B) :
    intersectionSign oB oA oN g f b a = intersectionSign oA oB oN f g a b := by
  rw [intersectionSign_swap oA oB oN f g a b, h.neg_one_pow, one_mul]

/-- The order of two surfaces does not matter. -/
theorem pairSum_swap [FiniteDimensional ℝ EN] (h : Even (finrank ℝ EA * finrank ℝ EB)) :
    pairSum oB oA oN g f Y X = pairSum oA oB oN f g X Y := by
  refine finsum_mem_eq_of_bijOn Prod.swap ⟨fun p hp => ⟨hp.2, hp.1⟩,
    Prod.swap_injective.injOn, fun p hp => ⟨p.swap, ⟨hp.2, hp.1⟩, p.swap_swap⟩⟩ fun p _ => ?_
  exact intersectionSign_comm h f g p.2 p.1

/-- Only the pairs with signs count. -/
theorem pairSum_congr (h : ∀ a, ∀ b ∈ Y, intersectionSign oA oB oN f g a b ≠ 0 →
    (a ∈ X ↔ a ∈ X')) : pairSum oA oB oN f g X Y = pairSum oA oB oN f g X' Y := by
  refine finsum_mem_inter_support_eq' _ _ _ fun p hp => ?_
  simp only [mem_prod]
  exact ⟨fun hX => ⟨(h _ _ hX.2 hp).1 hX.1, hX.2⟩, fun hX => ⟨(h _ _ hX.2 hp).2 hX.1, hX.2⟩⟩

/-- No pairs, no sum. -/
theorem pairSum_eq_zero (h : ∀ a ∈ X, ∀ b ∈ Y, f a ≠ g b) :
    pairSum oA oB oN f g X Y = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun _ hp =>
    intersectionSign_of_ne (h _ hp.1 _ hp.2)

/-- Two disjoint parts add. -/
theorem pairSum_union (hd : Disjoint X X')
    (hX : {p : A × B | p ∈ X ×ˢ Y ∧ intersectionSign oA oB oN f g p.1 p.2 ≠ 0}.Finite)
    (hX' : {p : A × B | p ∈ X' ×ˢ Y ∧ intersectionSign oA oB oN f g p.1 p.2 ≠ 0}.Finite) :
    pairSum oA oB oN f g (X ∪ X') Y =
      pairSum oA oB oN f g X Y + pairSum oA oB oN f g X' Y := by
  rw [pairSum, union_prod]
  exact finsum_mem_union'
    (Disjoint.set_prod_left hd Y Y)
    (hX.subset fun p hp => ⟨hp.1, hp.2⟩) (hX'.subset fun p hp => ⟨hp.1, hp.2⟩)

/-- A point with at most one partner of nonzero sign contributes that sign. -/
theorem pairSum_singleton {a : A} {b : B}
    (h : ∀ b' ∈ Y, intersectionSign oA oB oN f g a b' ≠ 0 → b' = b) (hb : b ∈ Y) :
    pairSum oA oB oN f g {a} Y = intersectionSign oA oB oN f g a b := by
  rw [← finsum_mem_singleton (f := fun p : A × B => intersectionSign oA oB oN f g p.1 p.2)
    (a := (a, b))]
  refine finsum_mem_inter_support_eq' _ _ _ fun p hp => ?_
  simp only [mem_prod, mem_singleton_iff]
  refine ⟨fun ⟨h1, h2⟩ => Prod.ext h1 (h _ h2 ?_), fun he => by simp [he, hb]⟩
  rw [← h1]
  exact hp

/-- Removing one point. -/
theorem pairSum_diff_singleton {a : A} (ha : a ∈ X)
    (hX : {p : A × B | p ∈ X ×ˢ Y ∧ intersectionSign oA oB oN f g p.1 p.2 ≠ 0}.Finite) :
    pairSum oA oB oN f g (X \ {a}) Y =
      pairSum oA oB oN f g X Y - pairSum oA oB oN f g {a} Y := by
  have h := pairSum_union (oA := oA) (oB := oB) (oN := oN) (f := f) (g := g) (X := X \ {a})
    (X' := {a}) (Y := Y) disjoint_sdiff_left
    (hX.subset fun p hp => ⟨⟨hp.1.1.1, hp.1.2⟩, hp.2⟩)
    (hX.subset fun p hp => ⟨⟨(show p.1 = a from hp.1.1) ▸ ha, hp.1.2⟩, hp.2⟩)
  rw [sdiff_union_of_subset (singleton_subset_iff.2 ha)] at h
  omega

/-- Removing a part in which only the point `a` has signs. -/
theorem pairSum_diff {a : A} {C : Set A} (ha : a ∈ X) (haC : a ∈ C)
    (hC : ∀ a' ∈ C, ∀ b ∈ Y, intersectionSign oA oB oN f g a' b ≠ 0 → a' = a)
    (hX : {p : A × B | p ∈ X ×ˢ Y ∧ intersectionSign oA oB oN f g p.1 p.2 ≠ 0}.Finite) :
    pairSum oA oB oN f g (X \ C) Y =
      pairSum oA oB oN f g X Y - pairSum oA oB oN f g {a} Y := by
  rw [← pairSum_diff_singleton ha hX]
  refine pairSum_congr fun a' b hb hs => ⟨fun h => ⟨h.1, fun he => h.2 ?_⟩,
    fun h => ⟨h.1, fun hC' => h.2 (hC a' hC' b hb hs)⟩⟩
  rw [mem_singleton_iff.1 he]
  exact haC

variable {EA' : Type*} [NormedAddCommGroup EA'] [NormedSpace ℝ EA'] [FiniteDimensional ℝ EA']
  {HA' : Type*} [TopologicalSpace HA'] {IA' : ModelWithCorners ℝ EA' HA'}
  {A' : Type*} [TopologicalSpace A'] [ChartedSpace HA' A'] [IsManifold IA' 1 A']

/-- Renaming the first source, up to one sign. -/
theorem pairSum_rename {oA' : Manifold.Orientation IA' A'} {f₁ : A' → N} {φ : A' → A}
    {X₁ : Set A'} (ε : ℤ) (hφ : BijOn φ X₁ X)
    (h : ∀ a ∈ X₁, ∀ b ∈ Y, intersectionSign oA' oB oN f₁ g a b =
      ε * intersectionSign oA oB oN f g (φ a) b) :
    pairSum oA' oB oN f₁ g X₁ Y = ε * pairSum oA oB oN f g X Y := by
  rw [pairSum, pairSum, mul_finsum_mem]
  refine finsum_mem_eq_of_bijOn (fun p => (φ p.1, p.2)) ⟨fun p hp => ⟨hφ.mapsTo hp.1, hp.2⟩,
    fun p hp q hq he => Prod.ext (hφ.injOn hp.1 hq.1 (congrArg Prod.fst he))
      (congrArg (fun z : A × B => z.2) he), fun p hp => ?_⟩ fun p hp => h _ hp.1 _ hp.2
  obtain ⟨a, ha, he⟩ := hφ.surjOn hp.1
  exact ⟨(a, p.2), ⟨ha, hp.2⟩, Prod.ext he rfl⟩

/-- A point paired with itself has sign zero. -/
theorem intersectionSign_diag [Nontrivial EA] (f : A → N) (a : A) :
    intersectionSign oA oA oN f f a a = 0 := by
  refine intersectionSign_of_not_bijective fun hb => ?_
  obtain ⟨u, hu⟩ := exists_ne (0 : EA)
  have h0 : sumDeriv IA IA IN f f a a (u, -u) = sumDeriv IA IA IN f f a a 0 := by
    rw [sumDeriv_apply, map_zero]
    rw [show (show EN from mfderiv IA IN f a (-u)) = -(show EN from mfderiv IA IN f a u) from
      map_neg (mfderiv IA IN f a) u, add_neg_cancel]
  exact hu (congrArg Prod.fst (hb.1 h0))

/-- **A surface with itself**: twice the self-intersection number. -/
theorem intersectionNumber_self [FiniteDimensional ℝ EN] (hA : finrank ℝ EA = 2) (g : A → N) :
    intersectionNumber oA oA oN g g = 2 * selfIntersectionNumber oA oN g := by
  classical
  have : Nontrivial EA := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h := two_dvd_finsum_intersectionSign_pair hA oA oN g
  rw [show intersectionNumber oA oA oN g g = ∑ᶠ p : A × A,
      if p.1 = p.2 then 0 else intersectionSign oA oA oN g g p.1 p.2 from
    finsum_congr fun p => by
      split_ifs with he
      · rw [he, intersectionSign_diag]
      · rfl]
  rw [selfIntersectionNumber, Int.mul_ediv_cancel' h]

/-- The sign of a pair through the squeeze is that of the pair on the open disc. -/
theorem intersectionSign_comp_univUnitBall [FiniteDimensional ℝ EN] {f : Plane → N} {u : Plane}
    {b : B}
    (hf : MDifferentiableAt (𝓡 2) IN f (OpenPartialHomeomorph.univUnitBall u))
    (hg : MDifferentiableAt IB IN g b) :
    intersectionSign (Manifold.Orientation.euclidean 2) oB oN
        (f ∘ OpenPartialHomeomorph.univUnitBall) g u b =
      intersectionSign (Manifold.Orientation.euclidean 2) oB oN f g
        (OpenPartialHomeomorph.univUnitBall u) b :=
  intersectionSign_comp (g := g) (τ := id) oN (preservesAt_univUnitBall u) (oB.preservesAt_id b)
    ((OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable one_ne_zero
      u).mdifferentiableAt mdifferentiableAt_id hf hg

/-- The squeeze is a bijection of the plane with the open disc. -/
theorem bijOn_univUnitBall : BijOn (OpenPartialHomeomorph.univUnitBall :
    OpenPartialHomeomorph Plane Plane) univ (ball 0 1) := by
  have h := (OpenPartialHomeomorph.univUnitBall (E := Plane)).bijOn
  rwa [OpenPartialHomeomorph.univUnitBall_source, OpenPartialHomeomorph.univUnitBall_target]
    at h

/-- A count of a disc through the squeeze is the count over the open disc. -/
theorem intersectionNumber_comp_univUnitBall [FiniteDimensional ℝ EN] {f : Plane → N}
    (hf : ∀ x ∈ ball (0 : Plane) 1, MDifferentiableAt (𝓡 2) IN f x)
    (hg : ∀ b, MDifferentiableAt IB IN g b) :
    intersectionNumber (Manifold.Orientation.euclidean 2) oB oN
        (f ∘ OpenPartialHomeomorph.univUnitBall) g =
      pairSum (Manifold.Orientation.euclidean 2) oB oN f g (ball 0 1) univ := by
  rw [← pairSum_univ, pairSum_rename 1 bijOn_univUnitBall fun a _ b _ => by
    rw [one_mul, intersectionSign_comp_univUnitBall
      (hf _ (bijOn_univUnitBall.mapsTo (mem_univ a))) (hg b)], one_mul]

/-- A count of two discs through the squeeze is the count over the open discs. -/
theorem intersectionNumber_comp_comp_univUnitBall [FiniteDimensional ℝ EN] {f g : Plane → N}
    (hf : ∀ x ∈ ball (0 : Plane) 1, MDifferentiableAt (𝓡 2) IN f x)
    (hg : ∀ x ∈ ball (0 : Plane) 1, MDifferentiableAt (𝓡 2) IN g x) :
    intersectionNumber (Manifold.Orientation.euclidean 2) (Manifold.Orientation.euclidean 2) oN
        (f ∘ OpenPartialHomeomorph.univUnitBall) (g ∘ OpenPartialHomeomorph.univUnitBall) =
      pairSum (Manifold.Orientation.euclidean 2) (Manifold.Orientation.euclidean 2) oN f g
        (ball 0 1) (ball 0 1) := by
  set oE := Manifold.Orientation.euclidean 2
  set U : Plane → Plane := ⇑(OpenPartialHomeomorph.univUnitBall :
    OpenPartialHomeomorph Plane Plane)
  have hgU : ∀ b, MDifferentiableAt (𝓡 2) IN (g ∘ U) b := fun b =>
    (hg _ (bijOn_univUnitBall.mapsTo (mem_univ b))).comp b
      ((OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable one_ne_zero
        b).mdifferentiableAt
  have he : Even (finrank ℝ Plane * finrank ℝ Plane) := ⟨2, by simp⟩
  rw [intersectionNumber_comp_univUnitBall hf hgU, ← pairSum_swap he,
    pairSum_rename (f := g) (g := f) (X := ball 0 1) 1 bijOn_univUnitBall fun a _ b hb => by
      rw [one_mul, intersectionSign_comp_univUnitBall (hg _ (bijOn_univUnitBall.mapsTo
        (mem_univ a))) (hf b hb)], one_mul, pairSum_swap he]

end DiscEmbedding
