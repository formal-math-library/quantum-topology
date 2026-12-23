/-
Deformations put together from the parts of the collar, of the bulk insertions and of the coupons.
-/
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Fitting
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Lines
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.PushOff
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.ShrinkMap

/-!
# Deformations in three stages

A network is deformed into its triangulation in three stages: the collar is pushed off, the fields
of the bulk insertions are moved to their places, and the coupons are shrunk to points.

## Main definitions

* `DefectTQFT.FRS.threefold`: the deformation.
* `DefectTQFT.FRS.Network.IsCouponFamily`: disjoint balls around the coupons.

## Main results

* `DefectTQFT.FRS.Network.IsCouponFamily.isShrinking`: the deformation shrinks the coupons.
* `DefectTQFT.FRS.Network.IsCouponFamily.exists_track`: those on the boundary go along the collar.
-/

open CategoryTheory MonoidalCategory Set Filter Metric Function
open RibbonGraphB (unitSquare)
open scoped Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section Threefold

variable {X : Type*} {u M S : ℝ → X → X} {s : ℝ} {x : X}

/-- The deformation put together: the collar is pushed off, the insertions are moved, the coupons
are shrunk. -/
def threefold (u M S : ℝ → X → X) (s : ℝ) (x : X) : X :=
  if s ≤ 1 / 3 then u (3 * s) x else
    if s ≤ 2 / 3 then M (3 * s - 1) (u 1 x) else M 1 (u 1 (S (3 * s - 2) x))

theorem threefold_of_le (hs : s ≤ 1 / 3) : threefold u M S s x = u (3 * s) x :=
  if_pos hs

theorem threefold_of_mem (hM : ∀ x, M 0 x = x) (hs : s ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    threefold u M S s x = M (3 * s - 1) (u 1 x) := by
  rcases hs.1.eq_or_lt with rfl | h
  · rw [threefold_of_le le_rfl]
    norm_num [hM]
  · rw [threefold, if_neg (not_le.2 h), if_pos hs.2]

theorem threefold_of_ge (hS : ∀ x, S 0 x = x) (hs : 2 / 3 ≤ s) :
    threefold u M S s x = M 1 (u 1 (S (3 * s - 2) x)) := by
  rcases hs.eq_or_lt with rfl | h
  · norm_num [threefold, hS]
  · rw [threefold, if_neg (not_le.2 (by linarith)), if_neg (not_le.2 h)]

theorem threefold_one : threefold u M S 1 x = M 1 (u 1 (S 1 x)) := by
  norm_num [threefold]

variable [TopologicalSpace X] {Y : Set X}

/-- The stages fit together. -/
theorem continuousOn_threefold (hY : IsClosed Y) (hu : ContinuousOn (uncurry u) (Icc 0 1 ×ˢ Y))
    (hM : ContinuousOn (uncurry M) (Icc 0 1 ×ˢ univ)) (hM0 : ∀ x, M 0 x = x)
    (hS : ContinuousOn (uncurry S) (Icc 0 1 ×ˢ univ)) (hS0 : ∀ x, S 0 x = x)
    (hSY : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (S s) Y Y) :
    ContinuousOn (uncurry (threefold u M S)) (Icc 0 1 ×ˢ Y) := by
  have h1 : Icc (0 : ℝ) 1 ×ˢ Y =
      Icc 0 (1 / 3) ×ˢ Y ∪ (Icc (1 / 3) (2 / 3) ×ˢ Y ∪ Icc (2 / 3) 1 ×ˢ Y) := by
    rw [← union_prod, ← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hu1 : ContinuousOn (u 1) Y :=
    hu.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hI, hx⟩
  have hM1 : Continuous (M 1) :=
    continuousOn_univ.1 (hM.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hI, hx⟩)
  rw [h1]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_Icc.prod hY) (isClosed_Icc.prod hY)) (isClosed_Icc.prod hY)
    ((isClosed_Icc.prod hY).union (isClosed_Icc.prod hY))
  · refine (hu.comp (f := fun p : ℝ × X => (3 * p.1, p.2)) (by fun_prop) fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩).congr fun p hp => ?_
    exact threefold_of_le hp.1.2
  · refine (hM.comp (f := fun p : ℝ × X => (3 * p.1 - 1, u 1 p.2)) ((by fun_prop :
      ContinuousOn (fun p : ℝ × X => 3 * p.1 - 1) _).prodMk (hu1.comp continuousOn_snd
        fun p hp => hp.2)) fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩).congr fun p hp => ?_
    exact threefold_of_mem hM0 hp.1
  · have h2 : MapsTo (fun p : ℝ × X => (3 * p.1 - 2, p.2)) (Icc (2 / 3) 1 ×ˢ Y)
        (Icc 0 1 ×ˢ univ) := fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
    refine (hM1.comp_continuousOn (hu1.comp (hS.comp (by fun_prop) h2)
      fun p hp => hSY _ (h2 hp).1 hp.2)).congr fun p hp => ?_
    exact threefold_of_ge hS0 hp.1.1

end Threefold

namespace Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {d : X.carrier → ℝ} {π : X.carrier → X.carrier}

/-- Disjoint balls around the coupons, each with a point `a` to which the coupon is to be shrunk. -/
structure IsCouponFamily (N : Network X) (d : X.carrier → ℝ) (π : X.carrier → X.carrier)
    (G : Fin N.graph.coupons → ℝ × ℝ → X.carrier) (R : Fin N.graph.coupons → ℝ)
    (a : Fin N.graph.coupons → ℝ × ℝ) : Prop where
  isBallFamily : IsBallFamily G R
  norm_le : ∀ c, ‖a c‖ ≤ 1
  image : ∀ c, G c '' closedBall 0 1 = N.plaque c '' unitSquare
  /-- The balls of inner coupons are beyond the collar. -/
  inner : ∀ c, ¬ N.IsOuter c → ∀ q ∈ closedBall 0 (R c), 1 < d (G c q)
  /-- The line of depth `1` is straight in the balls of coupons on the boundary. -/
  outer : ∀ c, N.IsOuter c → (a c).1 = 0 ∧
    ∀ q ∈ closedBall 0 (R c), (d (G c q) = 1 ↔ q.1 = 0) ∧ (d (G c q) < 1 ↔ 0 < q.1)
  /-- A coupon on the boundary is shrunk to a point over its place. -/
  place : ∀ c y, ((∃ y' : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt),
      N.kind c = .boundaryVertex y' ∧ y = y'.1) ∨
      ∃ b, N.kind c = .boundaryField b ∧ y = X.bdryPt b) → π (G c (a c)) = y

namespace IsCouponFamily

variable {G : Fin N.graph.coupons → ℝ × ℝ → X.carrier} {R : Fin N.graph.coupons → ℝ}
  {a : Fin N.graph.coupons → ℝ × ℝ} {u M : ℝ → X.carrier → X.carrier} {s : ℝ} {x : X.carrier}
  (h : N.IsCouponFamily d π G R a)

include h

/-- In the ball of a coupon on the boundary the depth is measured by the first coordinate, and this
is multiplied by a nonnegative number when the coupon is shrunk. -/
theorem exists_fst_eq {c : Fin N.graph.coupons} (hc : N.IsOuter c) (hs : s ∈ Icc (0 : ℝ) 1)
    (q : ℝ × ℝ) : ∃ t : ℝ, 0 ≤ t ∧ (shrinkBall (a c) (R c) s q).1 = t * q.1 ∧
      (s < 1 ∨ 1 < ‖q‖ → 0 < t) :=
  exists_apply_shrinkBall (h.isBallFamily.one_lt c) hs (ℓ := LinearMap.fst ℝ ℝ ℝ)
    (h.outer c hc).1 q

/-- Shrinking the coupons does not lead into the collar. -/
theorem one_le_depth (hs : s ∈ Icc (0 : ℝ) 1) (hx : 1 ≤ d x) : 1 ≤ d (shrinkMap G R a s x) := by
  rcases IsBallFamily.shrinkMap_cases (G := G) (R := R) x with ⟨c, q, hq, rfl⟩ | hx'
  · have hq' := h.isBallFamily.shrinkMap_mem h.norm_le hs hq
    rw [h.isBallFamily.shrinkMap_apply hq]
    by_cases hc : N.IsOuter c
    · obtain ⟨t, ht, h1, -⟩ := h.exists_fst_eq hc hs q
      rw [← not_lt, ((h.outer c hc).2 _ hq').2, h1]
      rw [← not_lt, ((h.outer c hc).2 q hq).2] at hx
      exact not_lt.2 (mul_nonpos_of_nonneg_of_nonpos ht (not_lt.1 hx))
    · exact (h.inner c hc _ hq').le
  · rwa [IsBallFamily.shrinkMap_of_notMem hx']

/-- Shrinking the coupons keeps the line of depth `1`. -/
theorem depth_eq_one (hs : s ∈ Icc (0 : ℝ) 1) (hx : d x = 1) : d (shrinkMap G R a s x) = 1 := by
  rcases IsBallFamily.shrinkMap_cases (G := G) (R := R) x with ⟨c, q, hq, rfl⟩ | hx'
  · rw [h.isBallFamily.shrinkMap_apply hq]
    by_cases hc : N.IsOuter c
    · obtain ⟨t, ht, h1, -⟩ := h.exists_fst_eq hc hs q
      rw [((h.outer c hc).2 _ (h.isBallFamily.shrinkMap_mem h.norm_le hs hq)).1, h1,
        ((h.outer c hc).2 q hq).1.1 hx, mul_zero]
    · exact absurd hx (h.inner c hc q hq).ne'
  · rwa [IsBallFamily.shrinkMap_of_notMem hx']

/-- The part beyond the collar is covered when the coupons are shrunk. -/
theorem exists_shrinkMap_eq {z : X.carrier} (hz : 1 ≤ d z) :
    ∃ x, 1 ≤ d x ∧ (d z = 1 → d x = 1) ∧ shrinkMap G R a 1 x = z := by
  have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨x, rfl⟩ := h.isBallFamily.surjective_shrinkMap (a := a) hI z
  rcases IsBallFamily.shrinkMap_cases (G := G) (R := R) x with ⟨c, q, hq, rfl⟩ | hx'
  · rw [h.isBallFamily.shrinkMap_apply hq] at hz ⊢
    have hq' := h.isBallFamily.shrinkMap_mem h.norm_le hI hq
    rcases le_or_gt ‖q‖ 1 with h1 | h1
    · refine ⟨_, hz, id, ?_⟩
      rw [h.isBallFamily.shrinkMap_apply hq', shrinkBall_one (h.isBallFamily.one_lt c) h1,
        shrinkBall_self]
    by_cases hc : N.IsOuter c
    · obtain ⟨t, -, h2, ht⟩ := h.exists_fst_eq hc hI q
      replace ht := ht (.inr h1)
      refine ⟨G c q, ?_, ?_, h.isBallFamily.shrinkMap_apply hq⟩
      · rw [← not_lt, ((h.outer c hc).2 _ hq').2, h2] at hz
        rw [← not_lt, ((h.outer c hc).2 q hq).2]
        exact fun h3 => hz (mul_pos ht h3)
      · rw [((h.outer c hc).2 _ hq').1, h2, ((h.outer c hc).2 q hq).1]
        exact fun h3 => (mul_eq_zero.1 h3).resolve_left ht.ne'
    · exact ⟨G c q, (h.inner c hc q hq).le, fun h3 => absurd h3 (h.inner c hc _ hq').ne',
        h.isBallFamily.shrinkMap_apply hq⟩
  · rw [IsBallFamily.shrinkMap_of_notMem hx'] at hz ⊢
    exact ⟨x, hz, id, IsBallFamily.shrinkMap_of_notMem hx'⟩

/-- **The deformation** shrinks the coupons. -/
theorem isShrinking (hd : IsCollar d π) (hu : ContinuousOn (uncurry u) (Icc 0 1 ×ˢ {x | 1 ≤ d x}))
    (hu0 : ∀ x, 1 ≤ d x → u 0 x = x) (hui : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (u s) {x | 1 ≤ d x})
    (hus : SurjOn (u 1) {x | 1 ≤ d x} univ) (hub : ∀ x, d x = 1 → u 1 x = π x)
    (hM : ContinuousOn (uncurry M) (Icc 0 1 ×ˢ univ)) (hM0 : ∀ x, M 0 x = x)
    (hMb : ∀ s ∈ Icc (0 : ℝ) 1, Bijective (M s))
    (hMd : ∀ x ∈ (𝓡∂ 2).boundary X.carrier, M 1 x = x) :
    N.IsShrinking d (threefold u M (shrinkMap G R a)) := by
  have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hS0 := h.isBallFamily.shrinkMap_zero (a := a)
  refine ⟨continuousOn_threefold (isClosed_le continuous_const hd.1.contMDiff.continuous) hu hM hM0
    (h.isBallFamily.continuousOn_shrinkMap h.norm_le) hS0 fun s hs x => h.one_le_depth hs,
    fun x hx => ?_, fun s hs x hx y hy hxy => ?_, fun x _ => ?_, ?_, fun x y hx hy => ?_⟩
  · rw [threefold_of_le (by norm_num), mul_zero, hu0 x hx]
  · rcases le_total s (1 / 3) with h1 | h1
    · rw [threefold_of_le h1, threefold_of_le h1] at hxy
      exact hui _ ⟨by linarith [hs.1], by linarith⟩ hx hy hxy
    rcases le_total s (2 / 3) with h2 | h2
    · rw [threefold_of_mem hM0 ⟨h1, h2⟩, threefold_of_mem hM0 ⟨h1, h2⟩] at hxy
      exact hui 1 hI hx hy ((hMb _ ⟨by linarith, by linarith⟩).injective hxy)
    · have hs' : 3 * s - 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
      rw [threefold_of_ge hS0 h2, threefold_of_ge hS0 h2] at hxy
      refine ((h.isBallFamily.shrinkMap_eq_iff h.norm_le hs').1 (hui 1 hI (h.one_le_depth hs' hx)
        (h.one_le_depth hs' hy) ((hMb 1 hI).injective hxy))).resolve_right fun h3 => ?_
      linarith [hs.2, h3.1]
  · obtain ⟨y, rfl⟩ := (hMb 1 hI).surjective x
    obtain ⟨z, hz, rfl⟩ := hus (mem_univ y)
    obtain ⟨w, hw, -, rfl⟩ := h.exists_shrinkMap_eq hz
    exact ⟨w, hw, threefold_one⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := h.depth_eq_one hI hx
      have h2 := (hd.2.2.2.2.mapsTo (show d _ ≤ 1 from h1.le)).1
      rwa [threefold_one, hub _ h1, hMd _ h2]
    · intro hy
      obtain ⟨z, -, hz⟩ := hd.2.2.2.2.surjOn (mk_mem_prod hy (right_mem_Icc.2 zero_le_one))
      obtain ⟨rfl, hz1⟩ := Prod.mk.inj hz
      obtain ⟨x, hx, h1, rfl⟩ := h.exists_shrinkMap_eq hz1.ge
      exact ⟨x, h1 hz1, by rw [threefold_one, hub _ hz1, hMd _ hy]⟩
  · rw [threefold_one, threefold_one, (hMb 1 hI).injective.eq_iff,
      (hui 1 hI).eq_iff (h.one_le_depth hI hx) (h.one_le_depth hI hy),
      h.isBallFamily.shrinkMap_eq_iff h.norm_le hI]
    simp only [true_and, h.image]

/-- **The coupons on the boundary** go along the collar to their places. -/
theorem exists_track (hd : IsCollar d π)
    (hub : ∀ x, d x = 1 → u 1 x = π x ∧ ∀ s ∈ Icc (0 : ℝ) 1, u s x ∈ collarLine d π (π x))
    (hM0 : ∀ x, M 0 x = x) (hMd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ (𝓡∂ 2).boundary X.carrier, M s x = x)
    {c : Fin N.graph.coupons} {y : X.carrier}
    (hy : (∃ y' : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt),
      N.kind c = .boundaryVertex y' ∧ y = y'.1) ∨
      ∃ b, N.kind c = .boundaryField b ∧ y = X.bdryPt b) :
    ∃ x ∈ N.plaque c '' unitSquare, d x = 1 ∧ threefold u M (shrinkMap G R a) 1 x = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, threefold u M (shrinkMap G R a) s x ∈ collarLine d π y := by
  have hc : N.IsOuter c := hy.imp (fun ⟨y', h1, _⟩ => ⟨y', h1⟩) fun ⟨b, h1, _⟩ => ⟨b, h1⟩
  have ha := mem_closedBall_zero_iff.2 (h.norm_le c)
  have haR := closedBall_subset_closedBall (h.isBallFamily.one_lt c).le ha
  have hx : d (G c (a c)) = 1 := ((h.outer c hc).2 _ haR).1.2 (h.outer c hc).1
  have hfix (s : ℝ) : shrinkMap G R a s (G c (a c)) = G c (a c) := by
    rw [h.isBallFamily.shrinkMap_apply haR, shrinkBall_self]
  obtain ⟨hu1, hu⟩ := hub _ hx
  have hyb := (hd.2.2.2.2.mapsTo (show d _ ≤ 1 from hx.le)).1
  rw [h.place c y hy] at hu1 hu hyb
  have hS0 := h.isBallFamily.shrinkMap_zero (a := a)
  have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨G c (a c), h.image c ▸ mem_image_of_mem _ ha, hx, ?_, fun s hs => ?_⟩
  · rw [threefold_one, hfix, hu1, hMd 1 hI y hyb]
  rcases le_total s (1 / 3) with h1 | h1
  · exact threefold_of_le h1 ▸ hu _ ⟨by linarith [hs.1], by linarith⟩
  rcases le_total s (2 / 3) with h2 | h2
  · rw [threefold_of_mem hM0 ⟨h1, h2⟩, hu1, hMd _ ⟨by linarith, by linarith⟩ y hyb]
    exact hu1 ▸ hu 1 hI
  · rw [threefold_of_ge hS0 h2, hfix, hu1, hMd 1 hI y hyb]
    exact hu1 ▸ hu 1 hI

end IsCouponFamily

end Network

end DefectTQFT.FRS

end
