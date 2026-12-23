/-
The lifts of a horoball neighbourhood of a cusp are countably many horoballs, centred at the
images of one point at infinity.
-/
import Canon.Hyperbolic.CompactCore
import Canon.Hyperbolic.SimplexSign
import Canon.Lemmas.Hyperbolic.CuspBasisHoroballs
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.HoroballColumn
import Canon.Lemmas.Hyperbolic.HoroballNest
import Canon.Lemmas.Hyperbolic.IdealMoebius

/-!
# The lifts of a horoball neighbourhood of a cusp

Let `N` be the open horoball neighbourhood of a cusp of a complete hyperbolic 3-manifold `X`, the
image in `X` of a horoball `B` of hyperbolic space, and let `Γ` be the group of covering
transformations.  The horoballs with image `N` are the translates of `B` under `Γ`.  They are
countably many, and when `X` is oriented their points at infinity are the images under `Γ` of the
point at infinity of `B`.

## Main results

* `frequently_mem_horoball_iff`: the horoball with coordinate `g` has one point at infinity, `g ∞`.
* `proj_image_horoball_eq_iff`: the horoballs that project to the neighbourhood.
* `countable_lifts`: there are countably many of them.
* `setOf_infinity_lifts`: their points at infinity.
-/

open Filter Matrix Set

open scoped OnePoint MatrixGroups

namespace Checks.HoroballLifts

open Hyperbolic Hyperbolic.CompleteStructure

/-- Points of the horoball with coordinate `g` come arbitrarily near to one point at infinity
only, the image of `∞` under the Möbius transformation `g`. -/
theorem frequently_mem_horoball_iff (g : SL(2, ℂ)) (w : OnePoint ℂ) :
    (∃ᶠ p in idealNhds w, p ∈ horoball g) ↔ w = SpecialLinearGroup.toGL g • ∞ := by
  have key : ∀ v : OnePoint ℂ, (∃ᶠ p in idealNhds v, 1 < p.t) ↔ v = ∞ := by
    intro v
    constructor
    · intro h
      induction v using OnePoint.rec with
      | infty => rfl
      | coe b =>
        have h1 := (continuous_snd.tendsto _).comp
          (tendsto_idealNhds_coe_iff.1 (tendsto_id : Tendsto id (idealNhds (b : OnePoint ℂ)) _))
        exact absurd (h1.eventually (gt_mem_nhds one_pos)) fun h2 =>
          h (h2.mono fun p hp => not_lt.2 (le_of_lt hp))
    · rintro rfl
      have h1 : Tendsto (fun n : ℕ => UpperHalfSpace.mk 0 (n + 2) (by positivity)) atTop
          (idealNhds ∞) :=
        tendsto_idealNhds_infty_of_t
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      refine h1.frequently (Eventually.frequently (Eventually.of_forall fun n => ?_))
      change (1 : ℝ) < n + 2
      linarith [n.cast_nonneg (α := ℝ)]
  have hinv : SpecialLinearGroup.toGL g⁻¹ • w = ∞ ↔ w = SpecialLinearGroup.toGL g • ∞ := by
    rw [map_inv, inv_smul_eq_iff]
  rw [← hinv, ← key]
  constructor
  · intro h
    refine (tendsto_smul_idealNhds g⁻¹ w).frequently (h.mono ?_)
    rintro _ ⟨p, hp, rfl⟩
    change 1 < (g⁻¹ • g • p).t
    rwa [inv_smul_smul]
  · intro h
    have h1 := tendsto_smul_idealNhds g (SpecialLinearGroup.toGL g⁻¹ • w)
    rw [map_inv, smul_inv_smul] at h1
    rw [map_inv] at h
    exact h1.frequently (h.mono fun p hp => ⟨p, hp, rfl⟩)

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {B : S.CuspBasis k}
  {g : Fin k → SL(2, ℂ)}

/-- Two translates of the horoball of a cusp under the group are equal or disjoint. -/
theorem image_horoball_eq_or_disjoint (hg : B.IsHoroballSystem g) (i : Fin k) (γ δ : S.Γ) :
    γ.1 '' horoball (g i) = δ.1 '' horoball (g i) ∨
      Disjoint (γ.1 '' horoball (g i)) (δ.1 '' horoball (g i)) := by
  rw [or_iff_not_imp_right, not_disjoint_iff]
  rintro ⟨_, ⟨p, hp, rfl⟩, q, hq, hqp⟩
  obtain ⟨a, b, -, hm, hl⟩ := hg.1 i
  have hpq : (δ.1⁻¹ * γ.1) p = q := δ.1.injective ((δ.1.apply_symm_apply _).trans hqp.symm)
  have hle : horoball (g i) ⊆ closedHoroball (g i) :=
    image_mono fun (r : UpperHalfSpace) (hr : 1 < r.t) => hr.le
  have hcl := (hg.2.1 i i _ (mul_mem (inv_mem δ.2) γ.2) ⟨q, ⟨p, hle hp, hpq⟩, hle hq⟩).2
  have h := image_horoball_of_mem_closure hm hl hcl
  conv_rhs => rw [← h, image_image]
  exact image_congr fun r _ => (δ.1.apply_symm_apply _).symm

/-- **The horoballs over the neighbourhood of a cusp.**  A horoball projects onto the horoball
neighbourhood of the `i`-th cusp exactly when an element of the group carries the `i`-th horoball
of the system to it. -/
theorem proj_image_horoball_eq_iff (hg : B.IsHoroballSystem g) (i : Fin k) (h : SL(2, ℂ)) :
    S.proj '' horoball h = S.horoballNeighbourhood hg i ↔
      ∃ γ ∈ S.Γ, γ '' horoball (g i) = horoball h := by
  have htrans : ∀ γ ∈ S.Γ, ∀ C : Set UpperHalfSpace, S.proj '' (γ '' C) = S.proj '' C :=
    fun γ hγ C => by
      rw [image_image]
      exact image_congr fun p _ => S.proj_apply_of_mem hγ p
  constructor
  · intro hN
    -- the horoball lies in one translate
    have hconn : IsPreconnected (horoball h) := isPreconnected_image_smul_setOf_lt_t h zero_le_one
    obtain ⟨γ, hγ⟩ := IsPreconnected.exists_subset_of_subset_iUnion hconn (horoball_nonempty h)
      (U := fun γ : S.Γ => γ.1 '' horoball (g i))
      (fun γ => γ.1.toHomeomorph.isOpenMap _ (isOpen_horoball (g i)))
      (image_horoball_eq_or_disjoint hg i) fun p hp => by
        obtain ⟨q, hq, hqp⟩ := hN.le (mem_image_of_mem S.proj hp)
        obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hqp
        exact mem_iUnion.2 ⟨⟨γ, hγ⟩, q, hq, rfl⟩
    refine ⟨γ.1, γ.2, (hγ.antisymm ?_).symm⟩
    -- moved back, it is a horoball about the same point at infinity
    obtain ⟨h', hh'⟩ := exists_image_horoball γ.1⁻¹ h
    have hback : γ.1 '' horoball h' = horoball h := by
      rw [← hh', image_image]
      exact (image_congr fun p _ => γ.1.apply_symm_apply p).trans (image_id' _)
    have hsub : horoball h' ⊆ horoball (g i) := by
      rwa [← hback, image_subset_image_iff γ.1.injective] at hγ
    set A := (g i)⁻¹ * h' with hA
    have hlevel : horoball h' =
        (fun p : UpperHalfSpace => g i • p) '' {p | p.t ∈ Ioi (Complex.normSq (A 0 0))} := by
      change _ = (fun p : UpperHalfSpace => g i • p) '' {p | Complex.normSq (A 0 0) < p.t}
      rw [← image_smul_setOf_one_lt_t A (lower_left_eq_zero_of_horoball_subset hsub), image_image]
      refine image_congr fun p _ => ?_
      rw [hA, mul_smul, smul_inv_smul]
    -- its points over the neighbourhood make up the whole horoball of the cusp
    rw [← hback]
    refine image_mono fun p hp => ?_
    obtain ⟨q, hq, hqp⟩ : S.proj p ∈ S.proj '' horoball h' := by
      rw [← htrans _ γ.2, hback, hN]
      exact mem_image_of_mem _ hp
    obtain ⟨δ, hδ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hqp
    have hle : horoball (g i) ⊆ closedHoroball (g i) :=
      image_mono fun (r : UpperHalfSpace) (hr : 1 < r.t) => hr.le
    obtain ⟨a, b, -, hm, hl⟩ := hg.1 i
    have hcl := (hg.2.1 i i δ hδ ⟨δ q, ⟨q, hle (hsub hq), rfl⟩, hle hp⟩).2
    rw [hlevel, ← image_smul_setOf_t_mem_of_mem_closure hm hl hcl, ← hlevel]
    exact mem_image_of_mem _ hq
  · rintro ⟨γ, hγ, he⟩
    rw [← he, htrans γ hγ]
    rfl

/-- **There are countably many lifts** of the horoball neighbourhood of a cusp. -/
theorem countable_lifts (hg : B.IsHoroballSystem g) (i : Fin k) :
    {C | (∃ h, C = horoball h) ∧ S.proj '' C = S.horoballNeighbourhood hg i}.Countable := by
  refine PairwiseDisjoint.countable_of_isOpen (s := id) ?_ ?_ ?_
  · rintro _ ⟨⟨h, rfl⟩, hh⟩ _ ⟨⟨h', rfl⟩, hh'⟩ hne
    obtain ⟨γ, hγ, e⟩ := (proj_image_horoball_eq_iff hg i h).1 hh
    obtain ⟨γ', hγ', e'⟩ := (proj_image_horoball_eq_iff hg i h').1 hh'
    rw [← e, ← e'] at hne ⊢
    exact (image_horoball_eq_or_disjoint hg i ⟨γ, hγ⟩ ⟨γ', hγ'⟩).resolve_left hne
  · rintro _ ⟨⟨h, rfl⟩, -⟩
    exact isOpen_horoball h
  · rintro _ ⟨⟨h, rfl⟩, -⟩
    exact horoball_nonempty h

/-- **The points at infinity of the lifts.**  If `X` is oriented, the horoballs over the
neighbourhood of the `i`-th cusp are centred at the images under the group of the point at infinity
of the `i`-th horoball of the system. -/
theorem setOf_infinity_lifts (hS : S.IsOriented) (hg : B.IsHoroballSystem g) (i : Fin k) :
    {w | ∃ h, S.proj '' horoball h = S.horoballNeighbourhood hg i ∧
        ∃ᶠ p in idealNhds w, p ∈ horoball h} =
      {w | ∃ A, moebius A ∈ S.Γ ∧
        w = SpecialLinearGroup.toGL A • SpecialLinearGroup.toGL (g i) • (∞ : OnePoint ℂ)} := by
  ext w
  constructor
  · rintro ⟨h, hh, hw⟩
    obtain ⟨γ, hγ, e⟩ := (proj_image_horoball_eq_iff hg i h).1 hh
    obtain ⟨A, rfl⟩ := hS hγ
    rw [← e, moebius_image_horoball, frequently_mem_horoball_iff, map_mul, mul_smul] at hw
    exact ⟨A, hγ, hw⟩
  · rintro ⟨A, hA, rfl⟩
    refine ⟨A * g i, (proj_image_horoball_eq_iff hg i _).2 ⟨_, hA, moebius_image_horoball A _⟩, ?_⟩
    rw [frequently_mem_horoball_iff, map_mul, mul_smul]

end Checks.HoroballLifts
