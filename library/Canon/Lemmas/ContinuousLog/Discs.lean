/-
Continuous logarithms on surfaces without small discs.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Separation.Lemmas

/-!
# Logarithms and discs

A function on a surface has a logarithm off some discs. If it has zeros in smaller discs only and
does not turn round the origin on their boundaries, then it has a logarithm off these.

## Main definition

* `ContinuousLog.IsLogDisc C O`: a closed disc and its interior.

## Main result

* `ContinuousLog.HasLogOn.of_discs`: smaller discs.
-/

open Complex Filter Metric Set Topology

namespace ContinuousLog

variable {X : Type*} [TopologicalSpace X] {f : X → ℂ} {K : Set X}

/-- A function without zeros on a closed set `C` without an open set `O` has a logarithm if it has
one near the boundary of `O`, and all functions without zeros on `C` have logarithms. -/
theorem HasLogOn.of_diff [NormalSpace X] {B C O : Set X} (hC : IsClosed C) (hO : IsOpen O)
    (hB : IsClosed B) (hOB : O ⊆ B) (hBC : B ⊆ C) (hf : ContinuousOn f (C \ O))
    (h0 : ∀ p ∈ C \ O, f p ≠ 0) (h : HasLogOn f (B \ O)) (hlog : ∀ g : X → ℂ, ContinuousOn g C →
      (∀ p ∈ C, g p ≠ 0) → HasLogOn g C) : HasLogOn f (C \ O) := by
  classical
  obtain ⟨ℓ, hℓ, h⟩ := h
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq (hB.sdiff hO) ⟨_, hℓ.domRestrict⟩
  replace hL (p) (hp : p ∈ B \ O) : L p = ℓ p := DFunLike.congr_fun hL ⟨p, hp⟩
  let g (p : X) : ℂ := if p ∈ B then exp (L p) else f p
  have hg : EqOn f g (C \ O) := fun p hp => by
    by_cases hpB : p ∈ B
    · rw [h p ⟨hpB, hp.2⟩, ← hL p ⟨hpB, hp.2⟩]
      exact (if_pos hpB).symm
    · exact (if_neg hpB).symm
  have hCB : C = C \ O ∪ B := by
    ext p
    have h1 := @hOB p
    have h2 := @hBC p
    simp only [mem_union, Set.mem_sdiff]
    tauto
  refine ((hlog g ?_ fun p hp => ?_).mono sdiff_subset).congr hg
  · rw [hCB]
    exact ContinuousOn.union_of_isClosed (hf.congr hg.symm) ((by fun_prop : Continuous fun p =>
      exp (L p)).continuousOn.congr fun p hp => if_pos hp) (hC.sdiff hO) hB
  · by_cases hpB : p ∈ B
    · exact (if_pos hpB).trans_ne (exp_ne_zero _)
    · exact (if_neg hpB).trans_ne (h0 p ⟨hp, fun h => hpB (hOB h)⟩)

/-- The set `C` is closed, like a closed disc with the interior `O`: functions without zeros have
logarithms, and the boundary is connected. -/
structure IsLogDisc (C O : Set X) : Prop where
  isClosed : IsClosed C
  isOpen : IsOpen O
  subset : O ⊆ C
  isPreconnected : IsPreconnected (C \ O)
  hasLogOn (f : X → ℂ) : ContinuousOn f C → (∀ p ∈ C, f p ≠ 0) → HasLogOn f C

/-- Closed discs in coordinates. -/
theorem isLogDisc_image [T2Space X] {κ : OpenPartialHomeomorph X ℂ} {w : ℂ} {r : ℝ}
    (hw : closedBall w r ⊆ κ.target) :
    IsLogDisc (κ.symm '' closedBall w r) (κ.symm '' ball w r) where
  isClosed := ((isCompact_closedBall w r).image_of_continuousOn
    (κ.symm.continuousOn.mono hw)).isClosed
  isOpen := κ.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hw)
  subset := image_mono ball_subset_closedBall
  isPreconnected := by
    rw [← (κ.symm.injOn.mono hw).image_sdiff_subset ball_subset_closedBall, closedBall_sdiff_ball]
    exact (isPreconnected_sphere (by simp [rank_real_complex]) w r).image _
      (κ.symm.continuousOn.mono (sphere_subset_closedBall.trans hw))
  hasLogOn f hf h0 := by
    have h1 : ContinuousOn κ (κ.symm '' closedBall w r) := κ.continuousOn.mono (by
      rintro _ ⟨z, hz, rfl⟩
      exact κ.map_target (hw hz))
    have h2 : HasLogOn (fun z => f (κ.symm z)) (closedBall w r) := hasLogOn_of_isCompact_convex
      (isCompact_closedBall w r) (convex_closedBall w r) (hf.comp (κ.symm.continuousOn.mono hw)
        fun z hz => mem_image_of_mem _ hz) fun z hz => h0 _ (mem_image_of_mem _ hz)
    refine (h2.comp h1 ?_).congr ?_ <;>
    · rintro _ ⟨z, hz, rfl⟩
      simp only [κ.right_inv (hw hz), hz]

/-- Small discs about a point of a surface. -/
theorem exists_isLogDisc [T2Space X] [ChartedSpace ℂ X] {p : X} {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ C O, p ∈ O ∧ C ⊆ U ∧ IsLogDisc C O := by
  have h1 : (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' U ∈ 𝓝 (chartAt ℂ p p) :=
    inter_mem (chart_target_mem_nhds ℂ p) ((chartAt ℂ p).symm.continuousAt
      (mem_chart_target ℂ p) (by simpa using hU))
  obtain ⟨r, hr, h2⟩ := nhds_basis_closedBall.mem_iff.1 h1
  exact ⟨(chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) r, (chartAt ℂ p).symm '' ball _ r,
    ⟨_, mem_ball_self hr, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩,
    image_subset_iff.2 fun _ h => (h2 h).2, isLogDisc_image fun _ h => (h2 h).1⟩

/-- Logarithms on a set and on finitely many others which do not meet. -/
theorem HasLogOn.union_biUnion {ι : Type*} {s : Finset ι} {C : ι → Set X} (h : HasLogOn f K)
    (hK : IsClosed K) (hC : ∀ i ∈ s, IsClosed (C i)) (hf : ∀ i ∈ s, HasLogOn f (C i))
    (hc : ∀ i ∈ s, IsPreconnected (K ∩ C i)) (hd : (s : Set ι).PairwiseDisjoint C) :
    HasLogOn f (K ∪ ⋃ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp, Finset.coe_insert] at hC hf hc hd
    have h1 := ih hC.2 hf.2 hc.2 (hd.subset (subset_insert _ _))
    have h2 : (K ∪ ⋃ j ∈ s, C j) ∩ C i = K ∩ C i := by
      rw [union_inter_distrib_right, union_eq_left]
      rintro p ⟨h3, h4⟩
      obtain ⟨j, hj, h5⟩ := mem_iUnion₂.1 h3
      exact (disjoint_left.1 (hd (mem_insert_of_mem _ hj) (mem_insert _ _)
        (ne_of_mem_of_not_mem hj hi)) h5 h4).elim
    have h3 : IsClosed (⋃ j ∈ s, C j) := s.finite_toSet.isClosed_biUnion hC.2
    refine (HasLogOn.union (hK.union h3) hC.1 ?_ h1 hf.1).mono ?_
    · rw [h2]
      exact hc.1
    · simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
      rw [union_comm (C i), ← union_assoc]

/-- **Smaller discs.** Off finitely many discs the function `f` has a logarithm. It has zeros in
smaller discs only and does not turn round the origin on their boundaries. Then it has a logarithm
off these. -/
theorem HasLogOn.of_discs [NormalSpace X] {A B : Type*} [Finite A] [Finite B] {C O : A → Set X}
    {D U : B → Set X} (hC : ∀ a, IsLogDisc (C a) (O a)) (hD : ∀ b, IsLogDisc (D b) (U b))
    (hCd : Pairwise (Function.onFun Disjoint C)) (hDd : Pairwise (Function.onFun Disjoint D))
    (hDO : ∀ b, ∃ a, D b ⊆ O a) (hK : IsClosed K) (hCK : ∀ a, C a ⊆ K)
    (hf : ContinuousOn f (K \ ⋃ b, U b)) (h0 : ∀ p ∈ K \ ⋃ b, U b, f p ≠ 0)
    (hU : ∀ b, HasLogOn f (D b \ U b)) (h : HasLogOn f (K \ ⋃ a, O a)) :
    HasLogOn f (K \ ⋃ b, U b) := by
  classical
  cases nonempty_fintype A
  cases nonempty_fintype B
  have hUo : IsOpen (⋃ b, U b) := isOpen_iUnion fun b => (hD b).isOpen
  have hOo : IsOpen (⋃ a, O a) := isOpen_iUnion fun a => (hC a).isOpen
  -- the small discs in a large one
  have h1 (a : A) : C a \ ⋃ b, U b = C a \ ⋃ b ∈ Finset.univ.filter (D · ⊆ O a), U b := by
    ext p
    refine and_congr_right fun hp => not_congr ?_
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    refine exists_congr fun b => ⟨fun hb => ⟨?_, hb⟩, And.right⟩
    obtain ⟨a', ha'⟩ := hDO b
    obtain rfl | h2 := eq_or_ne a a'
    · exact ha'
    · exact (disjoint_left.1 (hCd h2) hp ((hC a').subset (ha' ((hD b).subset hb)))).elim
  have h2 (a : A) : HasLogOn f (C a \ ⋃ b, U b) := by
    set s := Finset.univ.filter (D · ⊆ O a)
    have h3 : C a \ ⋃ b ∈ s, U b ⊆ K \ ⋃ b, U b := h1 a ▸ sdiff_subset_sdiff_left (hCK a)
    have h4 : (⋃ b ∈ s, D b) \ ⋃ b ∈ s, U b ⊆ ∅ ∪ ⋃ b ∈ s, D b \ U b := by
      rintro p ⟨hp, hp'⟩
      obtain ⟨b, hb, hp⟩ := mem_iUnion₂.1 hp
      exact .inr (mem_iUnion₂.2 ⟨b, hb, hp, fun h => hp' (mem_iUnion₂.2 ⟨b, hb, h⟩)⟩)
    have h5 : HasLogOn f (∅ ∪ ⋃ b ∈ s, D b \ U b) :=
      HasLogOn.union_biUnion ⟨0, continuousOn_empty _, by simp⟩ isClosed_empty
        (fun b _ => (hD b).isClosed.sdiff (hD b).isOpen) (fun b _ => hU b)
        (fun b _ => by rw [empty_inter]; exact isPreconnected_empty)
        fun b _ b' _ h => (hDd h).mono sdiff_subset sdiff_subset
    rw [h1]
    exact HasLogOn.of_diff (hC a).isClosed (isOpen_biUnion fun b _ => (hD b).isOpen)
      (s.finite_toSet.isClosed_biUnion fun b _ => (hD b).isClosed)
      (iUnion₂_mono fun b _ => (hD b).subset)
      (iUnion₂_subset fun b hb => (Finset.mem_filter.1 hb).2.trans (hC a).subset) (hf.mono h3)
      (fun p hp => h0 p (h3 hp)) (h5.mono h4) (hC a).hasLogOn
  -- the union of all parts
  refine (h.union_biUnion (s := Finset.univ) (C := fun a => C a \ ⋃ b, U b) (hK.sdiff hOo)
    (fun a _ => (hC a).isClosed.sdiff hUo) (fun a _ => h2 a) (fun a _ => ?_)
    fun a _ a' _ h => (hCd h).mono sdiff_subset sdiff_subset).mono fun p hp => ?_
  · convert (hC a).isPreconnected using 1
    ext p
    refine ⟨fun h => ⟨h.2.1, fun h3 => h.1.2 (mem_iUnion.2 ⟨a, h3⟩)⟩, fun h =>
      ⟨⟨hCK a h.1, fun h3 => ?_⟩, h.1, fun h3 => ?_⟩⟩
    · obtain ⟨a', h3⟩ := mem_iUnion.1 h3
      obtain rfl | h4 := eq_or_ne a a'
      · exact h.2 h3
      · exact disjoint_left.1 (hCd h4) h.1 ((hC a').subset h3)
    · obtain ⟨b, hb⟩ := mem_iUnion.1 h3
      obtain ⟨a', ha'⟩ := hDO b
      have h5 := ha' ((hD b).subset hb)
      obtain rfl | h4 := eq_or_ne a a'
      · exact h.2 h5
      · exact disjoint_left.1 (hCd h4) h.1 ((hC a').subset h5)
  · by_cases h3 : p ∈ ⋃ a, O a
    · obtain ⟨a, ha⟩ := mem_iUnion.1 h3
      exact .inr (mem_iUnion₂.2 ⟨a, Finset.mem_univ a, (hC a).subset ha, hp.2⟩)
    · exact .inl ⟨hp.1, h3⟩

/-- Disjoint small discs about the points of a finite set. -/
theorem exists_pairwise_disjoint_isLogDisc [T2Space X] [ChartedSpace ℂ X] {A : Set X}
    (hA : A.Finite) {P : X → Set X → Set X → Prop} (hP : ∀ p ∈ A, ∀ U ∈ 𝓝 p, ∃ C O, p ∈ O ∧ C ⊆ U ∧
      IsLogDisc C O ∧ P p C O) :
    ∃ C O : A → Set X, (∀ p, p.1 ∈ O p ∧ IsLogDisc (C p) (O p) ∧ P p (C p) (O p)) ∧
      Pairwise (Function.onFun Disjoint C) := by
  obtain ⟨U, hU, hd⟩ := hA.t2_separation
  choose C O h1 h2 h3 h4 using fun p : A => hP p p.2 _ ((hU p).2.mem_nhds (hU p).1)
  exact ⟨C, O, fun p => ⟨h1 p, h3 p, h4 p⟩, fun p q h => (hd p.2 q.2 (Subtype.coe_ne_coe.2 h)).mono
    (h2 p) (h2 q)⟩

end ContinuousLog
