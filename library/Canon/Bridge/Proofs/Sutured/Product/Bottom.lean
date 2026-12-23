/-
A product structure of a sutured manifold whose bottom map is smooth and standard near the edges.
-/
import Canon.Bridge.Proofs.Sutured.Product.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph

/-!
# The bottom of a product structure

The bottom map `R₊ → R₋` of a product structure straight on the annuli is made the reflection
`(z, t) ↦ (z, -t)` near the edges by inserting collars, and then, as the restriction of an
involution of the closed surface `∂M`, a local diffeomorphism away from the edges by a motion
supported off them.  Both changes are isotopies that fix the edges, so they extend over the
product without changing the top and the sides.

## Main results

* `Sutured.SuturedManifold.HasProductStructure.exists_homeomorph_standard`
-/

open scoped Manifold ContDiff
open Set Filter Function
open Topology

noncomputable section

namespace Sutured

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- The reflection of the line, made the identity far out. -/
def negPos (t : ℝ) : ℝ := t - 2 * t * max 0 (min 1 (2 - |t| / 5))

theorem continuous_negPos : Continuous negPos := by
  unfold negPos
  fun_prop

theorem negPos_of_abs_le {t : ℝ} (h : |t| ≤ 5) : negPos t = -t := by
  rw [negPos, min_eq_left (by linarith), max_eq_right zero_le_one]
  ring

theorem negPos_of_le {t : ℝ} (h : 10 ≤ |t|) : negPos t = t := by
  rw [negPos, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero, sub_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

namespace SuturedManifold

theorem rMinus_subset_boundary : γ.rMinus ⊆ (𝓡∂ 3).boundary M := fun _ h =>
  γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr h)))

/-- An edge point of `R₊` in the boundary. -/
theorem edge_mem_rPlus (i : Fin γ.numAnnuli) (z : Circle) :
    γ.collar i (z, 1) ∈ γ.rPlus :=
  (γ.mem_rPlus_iff i _).2 le_rfl

/-- **Collars inserted at the two rims.**  A homeomorphism of `R₊` onto `R₋` that carries every
edge point to the opposite one belongs to a family of bijections of the same kind from it to one
that reflects the collars up to four. -/
theorem exists_collarInsertion (β : γ.rPlus ≃ₜ γ.rMinus)
    (hβ : ∀ i z, (β ⟨_, γ.edge_mem_rPlus i z⟩ : M) = γ.collar i (z, -1)) :
    ∃ F : Icc (0 : ℝ) 3 → γ.rPlus → γ.rMinus,
      Continuous (fun p : Icc (0 : ℝ) 3 × γ.rPlus => F p.1 p.2) ∧ (∀ a, Bijective (F a)) ∧
      (∀ x, F ⟨0, by norm_num⟩ x = β x) ∧
      (∀ a i z, (F a ⟨_, γ.edge_mem_rPlus i z⟩ : M) = γ.collar i (z, -1)) ∧
      ∀ (x : γ.rPlus) i z t, (x : M) = γ.collar i (z, t) → t ≤ 4 →
        (F ⟨3, by norm_num⟩ x : M) = γ.collar i (z, -t) := by
  let gP : Icc (0 : ℝ) 3 → ℝ → ℝ := fun a t => max (unshiftPos a t) (min t 1)
  let gM : Icc (0 : ℝ) 3 → ℝ → ℝ := fun a t => -shiftPos a (-t)
  have hgP : Continuous (uncurry gP) :=
    (continuousOn_unshiftPos.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      fun p => ⟨⟨lt_of_lt_of_le (by norm_num) p.1.2.1, lt_of_le_of_lt p.1.2.2 (by norm_num)⟩,
        mem_univ _⟩).max (continuous_snd.min continuous_const)
  have hgM : Continuous (uncurry gM) := (continuous_shiftPos.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.neg)).neg
  have hgPK : ∀ a t, 7 ≤ |t| → gP a t = t := fun a t ht => by
    show max _ _ = t
    rw [unshiftPos_of_le a.2.1 (a.2.2.trans_lt (by norm_num)) ht]
    exact max_eq_left (min_le_left _ _)
  have hgMK : ∀ a t, 7 ≤ |t| → gM a t = t := fun a t ht => by
    show -shiftPos _ _ = t
    rw [shiftPos_of_le (by rwa [abs_neg]), neg_neg]
  have hgP1 : ∀ (a : Icc (0 : ℝ) 3) {t : ℝ}, 1 ≤ t → 1 ≤ gP a t ∧
      (1 + (a : ℝ) ≤ t → gP a t = unshiftPos a t) ∧ (t ≤ 1 + (a : ℝ) → gP a t = 1) := by
    intro a t ht
    have ha6 : (a : ℝ) < 6 := a.2.2.trans_lt (by norm_num)
    show 1 ≤ max _ _ ∧ (_ → max _ _ = _) ∧ (_ → max _ _ = (1 : ℝ))
    rw [min_eq_right ht]
    refine ⟨le_max_right _ _, fun h => max_eq_left ((one_le_unshiftPos_iff a.2.1 ha6).2 h),
      fun h => max_eq_right ?_⟩
    have h' := (strictMono_shiftPos a.2.1 ha6).le_iff_le (a := unshiftPos a t) (b := 1)
    rw [shiftPos_unshiftPos a.2.1 ha6, shiftPos_one] at h'
    exact h'.1 h
  -- points of `R₊` pulled out and of `R₋` pushed in
  have hPmem : ∀ a (x : γ.rPlus),
      (γ.collarLift (gP a) (γ.rPlusToBoundary x) : M) ∈ γ.rPlus := by
    intro a x
    by_cases hy : ∃ i, γ.rPlusToBoundary x ∈ range (γ.collarToBoundary i)
    · obtain ⟨i, ⟨z, t⟩, h⟩ := hy
      rw [← h, collarLift_apply, collarToBoundary_mem_rPlus_iff]
      exact (hgP1 a ((γ.collarToBoundary_mem_rPlus_iff i z t).1 (h ▸ x.2))).1
    · push Not at hy
      rw [γ.collarLift_of_notMem _ hy]
      exact x.2
  let toB : γ.rMinus → (𝓡∂ 3).boundary M := fun y => ⟨y, γ.rMinus_subset_boundary y.2⟩
  have hMmem : ∀ a (y : γ.rMinus), (γ.collarLift (gM a) (toB y) : M) ∈ γ.rMinus := by
    intro a y
    by_cases hy : ∃ i, toB y ∈ range (γ.collarToBoundary i)
    · obtain ⟨i, ⟨z, t⟩, h⟩ := hy
      have ht : t ≤ -1 := (γ.collarToBoundary_mem_rMinus_iff i z t).1 (h ▸ y.2)
      rw [← h, collarLift_apply, collarToBoundary_mem_rMinus_iff]
      show -shiftPos _ _ ≤ -1
      linarith [(one_add_le_shiftPos_iff a.2.1 (a.2.2.trans_lt (by norm_num))).2
        (show 1 ≤ -t by linarith), a.2.1]
    · push Not at hy
      rw [γ.collarLift_of_notMem _ hy]
      exact y.2
  have hnmem : ∀ (x : γ.rPlus), γ.edgeDist (γ.rPlusToBoundary x) ≤ 3 →
      (γ.collarLift negPos (γ.rPlusToBoundary x) : M) ∈ γ.rMinus := fun x hx => by
    obtain ⟨i, z, h⟩ := γ.exists_eq_collarToBoundary (y := γ.rPlusToBoundary x) x.2
      (hx.trans_lt (by norm_num))
    have h0 := γ.edgeDist_nonneg (γ.rPlusToBoundary x)
    rw [h, collarLift_apply, collarToBoundary_mem_rMinus_iff,
      negPos_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    linarith
  let inner : Icc (0 : ℝ) 3 → γ.rPlus → γ.rPlus := fun a x => ⟨_, hPmem a x⟩
  let outer : Icc (0 : ℝ) 3 → γ.rMinus → γ.rMinus := fun a y => ⟨_, hMmem a y⟩
  let F : Icc (0 : ℝ) 3 → γ.rPlus → γ.rMinus := fun a x =>
    if h : γ.edgeDist (γ.rPlusToBoundary x) ≤ a then
      ⟨γ.collarLift negPos (γ.rPlusToBoundary x), hnmem x (h.trans a.2.2)⟩
    else outer a (β (inner a x))
  have hval : ∀ (y : γ.rMinus) {i : Fin γ.numAnnuli} {z : Circle} {t : ℝ},
      (y : M) = γ.collar i (z, t) → toB y = γ.collarToBoundary i (z, t) :=
    fun y {_ _ _} h => Subtype.ext h
  have houter : ∀ a (y : γ.rMinus) {i z t}, (y : M) = γ.collar i (z, t) →
      (outer a y : M) = γ.collar i (z, gM a t) := fun a y {i z t} h => by
    show ((γ.collarLift _ _ : (𝓡∂ 3).boundary M) : M) = _
    rw [hval y h, collarLift_apply]
    rfl
  have hband : ∀ (a : Icc (0 : ℝ) 3) (x : γ.rPlus) {i z t}, (x : M) = γ.collar i (z, t) → t ≤ 1 + (a : ℝ) →
      (F a x : M) = γ.collar i (z, -t) := by
    intro a x i z t hx hta
    have ht : 1 ≤ t := (γ.mem_rPlus_iff i (z, t)).1 (hx ▸ x.2)
    have hb : γ.rPlusToBoundary x = γ.collarToBoundary i (z, t) := Subtype.ext hx
    have hd : γ.edgeDist (γ.rPlusToBoundary x) ≤ a := by
      rw [hb, edgeDist_apply, abs_of_nonneg (sub_nonneg.2 ht)]
      exact (min_le_left _ _).trans (by linarith)
    simp only [F, dif_pos hd]
    rw [hb, collarLift_apply, negPos_of_abs_le (abs_le.2 ⟨by linarith, by linarith [a.2.2]⟩)]
    rfl
  have hrim : ∀ (a : Icc (0 : ℝ) 3) (x : γ.rPlus), γ.edgeDist (γ.rPlusToBoundary x) = a →
      (F a x : M) = outer a (β (inner a x)) := by
    intro a x hd
    obtain ⟨i, z, hx⟩ := γ.exists_eq_collarToBoundary (y := γ.rPlusToBoundary x) x.2
      (hd ▸ a.2.2.trans_lt (by norm_num))
    rw [hd] at hx
    have hxM : (x : M) = γ.collar i (z, 1 + (a : ℝ)) := congrArg Subtype.val hx
    have hin : inner a x = ⟨_, γ.edge_mem_rPlus i z⟩ := Subtype.ext (by
      show ((γ.collarLift _ _ : (𝓡∂ 3).boundary M) : M) = _
      rw [hx, collarLift_apply, (hgP1 a (by linarith [a.2.1])).2.2 le_rfl]
      rfl)
    rw [hband a x hxM le_rfl, hin, houter a _ (hβ i z)]
    show _ = γ.collar i (z, -shiftPos a (- -1))
    rw [neg_neg, shiftPos_one]
  have hFc : Continuous fun p : Icc (0 : ℝ) 3 × γ.rPlus => F p.1 p.2 := by
    refine Continuous.subtype_mk ?_ fun p : Icc (0 : ℝ) 3 × γ.rPlus => (F p.1 p.2).2
    have h1 : Continuous fun p : Icc (0 : ℝ) 3 × γ.rPlus =>
        (γ.collarLift negPos (γ.rPlusToBoundary p.2) : M) :=
      continuous_subtype_val.comp ((γ.continuous_collarLift (Y := Unit) (G := fun _ => negPos)
        (continuous_negPos.comp continuous_snd) (K := 10) fun _ _ h => negPos_of_le h).comp
        ((continuous_const (y := ())).prodMk
          (γ.continuous_rPlusToBoundary.comp continuous_snd)))
    have hin : Continuous fun p : Icc (0 : ℝ) 3 × γ.rPlus => inner p.1 p.2 :=
      (continuous_subtype_val.comp ((γ.continuous_collarLift hgP hgPK).comp
        (continuous_id.prodMap γ.continuous_rPlusToBoundary))).subtype_mk _
    have hβin : Continuous fun p : Icc (0 : ℝ) 3 × γ.rPlus => toB (β (inner p.1 p.2)) :=
      (continuous_subtype_val.comp (β.continuous.comp hin)).subtype_mk _
    have h2 : Continuous fun p : Icc (0 : ℝ) 3 × γ.rPlus =>
        (outer p.1 (β (inner p.1 p.2)) : M) := by
      have h := continuous_subtype_val.comp
        ((γ.continuous_collarLift hgM hgMK).comp (continuous_fst.prodMk hβin))
      exact h
    refine (Continuous.if_le h1 h2
      (γ.continuous_edgeDist.comp (γ.continuous_rPlusToBoundary.comp continuous_snd))
      (continuous_subtype_val.comp continuous_fst) fun p hp => ?_).congr fun p => ?_
    · have hp' : γ.edgeDist (γ.rPlusToBoundary p.2) = p.1 := hp
      rw [← hrim p.1 p.2 hp']
      simp only [F, dif_pos hp'.le]
    · simp only [F, comp_apply]
      split_ifs <;> rfl
  have hedge : ∀ a i z, (F a ⟨_, γ.edge_mem_rPlus i z⟩ : M) = γ.collar i (z, -1) :=
    fun a i z => hband a _ rfl (by linarith [a.2.1])
  refine ⟨F, hFc, fun a => ?_, fun x => ?_, hedge, fun x i z t hx ht => hband _ x hx (by
    show t ≤ 1 + (3 : ℝ)
    linarith)⟩
  · have ha6 : (a : ℝ) < 6 := a.2.2.trans_lt (by norm_num)
    -- outside the band the value is outside the band
    have hout : ∀ x : γ.rPlus, ¬ γ.edgeDist (γ.rPlusToBoundary x) ≤ a →
        ∀ i z t, (F a x : M) = γ.collar i (z, t) → t < -1 - (a : ℝ) := by
      intro x hx i z t h
      simp only [F, dif_neg hx] at h
      by_cases hy : ∃ j, toB (β (inner a x)) ∈ range (γ.collarToBoundary j)
      · obtain ⟨j, ⟨z', s⟩, hs⟩ := hy
        have hs' : (β (inner a x) : M) = γ.collar j (z', s) := (congrArg Subtype.val hs).symm
        rw [houter a _ hs'] at h
        obtain ⟨rfl, hp⟩ : j = i ∧ ((z', gM a s) : Circle × ℝ) = (z, t) :=
          γ.eq_of_collarToBoundary_eq (Subtype.ext h)
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
        have hs1 : s ≤ -1 := (γ.mem_rMinus_iff j (z', s)).1 (hs' ▸ (β _).2)
        rcases hs1.eq_or_lt with rfl | hs1
        · have he : inner a x = ⟨_, γ.edge_mem_rPlus j z'⟩ :=
            β.injective (Subtype.ext (hs'.trans (hβ j z').symm))
          exfalso
          by_cases hy' : ∃ k, γ.rPlusToBoundary x ∈ range (γ.collarToBoundary k)
          · obtain ⟨k, ⟨w, r⟩, hr⟩ := hy'
            have hr1 : 1 ≤ r := (γ.collarToBoundary_mem_rPlus_iff k w r).1 (hr ▸ x.2)
            have := congrArg Subtype.val he
            change ((γ.collarLift _ _ : (𝓡∂ 3).boundary M) : M) = γ.collar j (z', 1) at this
            rw [← hr, collarLift_apply] at this
            obtain ⟨-, hp⟩ := γ.eq_of_collarToBoundary_eq
              (Subtype.ext this : γ.collarToBoundary k (w, gP a r) = γ.collarToBoundary j (z', 1))
            have hr' : gP a r = 1 := (Prod.ext_iff.1 hp).2
            rw [← hr, edgeDist_apply, abs_of_nonneg (sub_nonneg.2 hr1)] at hx
            have hge : 1 + (a : ℝ) < r := by
              by_contra h'
              exact hx ((min_le_left _ _).trans (by linarith))
            rw [(hgP1 a hr1).2.1 hge.le] at hr'
            have := congrArg (shiftPos a) hr'
            rw [shiftPos_unshiftPos a.2.1 ha6, shiftPos_one] at this
            linarith
          · push Not at hy'
            have := congrArg Subtype.val he
            change ((γ.collarLift _ _ : (𝓡∂ 3).boundary M) : M) = γ.collar j (z', 1) at this
            rw [γ.collarLift_of_notMem _ hy'] at this
            exact hy' j ⟨(z', 1), Subtype.ext this.symm⟩
        · show -shiftPos a (-s) < -1 - (a : ℝ)
          have := strictMono_shiftPos a.2.1 ha6 (show 1 < -s by linarith)
          rw [shiftPos_one] at this
          linarith
      · push Not at hy
        change ((γ.collarLift _ _ : (𝓡∂ 3).boundary M) : M) = _ at h
        rw [γ.collarLift_of_notMem _ hy] at h
        exact absurd ⟨(z, t), Subtype.ext h.symm⟩ (hy i)
    have hinner : ∀ x y : γ.rPlus, ¬ γ.edgeDist (γ.rPlusToBoundary x) ≤ a →
        ¬ γ.edgeDist (γ.rPlusToBoundary y) ≤ a → inner a x = inner a y → x = y := by
      intro x y hx hy h
      have hback : ∀ u : γ.rPlus, ¬ γ.edgeDist (γ.rPlusToBoundary u) ≤ a →
          γ.collarLift (shiftPos a) (γ.collarLift (gP a) (γ.rPlusToBoundary u)) =
            γ.rPlusToBoundary u := fun u hu => by
        rw [collarLift_collarLift, γ.collarLift_eq_self]
        intro i z t ht
        have ht1 : 1 ≤ t := (γ.collarToBoundary_mem_rPlus_iff i z t).1 (ht ▸ u.2)
        rw [← ht, edgeDist_apply, abs_of_nonneg (sub_nonneg.2 ht1)] at hu
        have hge : 1 + (a : ℝ) ≤ t := by
          by_contra h'
          exact hu ((min_le_left _ _).trans (by linarith))
        rw [(hgP1 a ht1).2.1 hge, shiftPos_unshiftPos a.2.1 ha6]
      have h' : γ.collarLift (gP a) (γ.rPlusToBoundary x) =
          γ.collarLift (gP a) (γ.rPlusToBoundary y) :=
        Subtype.ext (congrArg (fun u : γ.rPlus => (u : M)) h)
      have h'' := congrArg (γ.collarLift (shiftPos a)) h'
      rw [hback x hx, hback y hy] at h''
      exact Subtype.ext (congrArg Subtype.val h'' :)
    have houtinj : Injective (outer a) := by
      intro u v h
      have h' : γ.collarLift (gM a) (toB u) = γ.collarLift (gM a) (toB v) :=
        Subtype.ext (congrArg (fun y : γ.rMinus => (y : M)) h)
      have h'' := congrArg (γ.collarLift fun t => -unshiftPos a (-t)) h'
      have hid : ∀ w : (𝓡∂ 3).boundary M,
          γ.collarLift (fun t => -unshiftPos a (-gM a t)) w = w := fun w =>
        γ.collarLift_eq_self fun _ _ t _ => by
          show -unshiftPos a (- -shiftPos a (-t)) = t
          rw [neg_neg, unshiftPos_shiftPos a.2.1 ha6, neg_neg]
      rw [collarLift_collarLift, collarLift_collarLift, hid, hid] at h''
      exact Subtype.ext (congrArg Subtype.val h'' :)
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · have hM : (F a x : M) = F a y := congrArg Subtype.val h
      by_cases hx : γ.edgeDist (γ.rPlusToBoundary x) ≤ a <;>
        by_cases hy : γ.edgeDist (γ.rPlusToBoundary y) ≤ a
      · obtain ⟨i, z, hxz⟩ := γ.exists_eq_collarToBoundary (y := γ.rPlusToBoundary x) x.2
          (hx.trans a.2.2 |>.trans_lt (by norm_num))
        obtain ⟨j, w, hyw⟩ := γ.exists_eq_collarToBoundary (y := γ.rPlusToBoundary y) y.2
          (hy.trans a.2.2 |>.trans_lt (by norm_num))
        rw [hband a x (congrArg Subtype.val hxz) (by linarith),
          hband a y (congrArg Subtype.val hyw) (by linarith)] at hM
        obtain ⟨rfl, hp⟩ := γ.eq_of_collarToBoundary_eq
          (Subtype.ext hM : γ.collarToBoundary i (z, _) = γ.collarToBoundary j (w, _))
        obtain ⟨rfl, hp⟩ := Prod.ext_iff.1 hp
        refine Subtype.ext (congrArg Subtype.val (hxz.trans (Eq.trans ?_ hyw.symm)) :)
        rw [neg_injective hp]
      · obtain ⟨i, z, hxz⟩ := γ.exists_eq_collarToBoundary (y := γ.rPlusToBoundary x) x.2
          (hx.trans a.2.2 |>.trans_lt (by norm_num))
        rw [hband a x (congrArg Subtype.val hxz) (by linarith)] at hM
        linarith [hout y hy i z _ hM.symm]
      · obtain ⟨i, z, hyz⟩ := γ.exists_eq_collarToBoundary (y := γ.rPlusToBoundary y) y.2
          (hy.trans a.2.2 |>.trans_lt (by norm_num))
        rw [hband a y (congrArg Subtype.val hyz) (by linarith)] at hM
        linarith [hout x hx i z _ hM]
      · simp only [F, dif_neg hx, dif_neg hy] at h
        exact hinner x y hx hy (β.injective (houtinj h))
    · by_cases hb : ∃ i z t, (y : M) = γ.collar i (z, t) ∧ -1 - (a : ℝ) ≤ t
      · obtain ⟨i, z, t, hy, ht⟩ := hb
        have ht1 : t ≤ -1 := (γ.mem_rMinus_iff i (z, t)).1 (hy ▸ y.2)
        refine ⟨⟨γ.collar i (z, -t), (γ.mem_rPlus_iff i _).2 (show 1 ≤ -t by linarith)⟩,
          Subtype.ext ?_⟩
        rw [hband a _ rfl (show -t ≤ 1 + (a : ℝ) by linarith), neg_neg, hy]
      · push Not at hb
        -- pull back along the two shifts
        have hy' : (γ.collarLift (fun t => -unshiftPos a (-t)) (toB y) : M) ∈ γ.rMinus := by
          by_cases hr : ∃ j, toB y ∈ range (γ.collarToBoundary j)
          · obtain ⟨j, ⟨z, t⟩, h⟩ := hr
            have := hb j z t (congrArg Subtype.val h).symm
            rw [← h, collarLift_apply, collarToBoundary_mem_rMinus_iff]
            linarith [(one_le_unshiftPos_iff a.2.1 ha6).2
              (show 1 + (a : ℝ) ≤ -t by linarith)]
          · push Not at hr
            rw [γ.collarLift_of_notMem _ hr]
            exact y.2
        set u : γ.rPlus := β.symm ⟨_, hy'⟩ with hu
        have hsmem : (γ.collarLift (shiftPos a) (γ.rPlusToBoundary u) : M) ∈ γ.rPlus := by
          by_cases hr : ∃ j, γ.rPlusToBoundary u ∈ range (γ.collarToBoundary j)
          · obtain ⟨j, ⟨z, t⟩, h⟩ := hr
            have ht : 1 ≤ t := (γ.collarToBoundary_mem_rPlus_iff j z t).1 (h ▸ u.2)
            rw [← h, collarLift_apply, collarToBoundary_mem_rPlus_iff]
            linarith [(one_add_le_shiftPos_iff a.2.1 ha6).2 ht, a.2.1]
          · push Not at hr
            rw [γ.collarLift_of_notMem _ hr]
            exact u.2
        refine ⟨⟨_, hsmem⟩, ?_⟩
        have hin : inner a ⟨_, hsmem⟩ = u := Subtype.ext (by
          show ((γ.collarLift _ (γ.collarLift _ _) : (𝓡∂ 3).boundary M) : M) = _
          rw [collarLift_collarLift, γ.collarLift_eq_self]
          · rfl
          · intro j z t h
            have ht : 1 ≤ t := (γ.collarToBoundary_mem_rPlus_iff j z t).1 (h ▸ u.2)
            have hs := (one_add_le_shiftPos_iff a.2.1 ha6).2 ht
            rw [(hgP1 a (by linarith [a.2.1])).2.1 hs, unshiftPos_shiftPos a.2.1 ha6])
        have hfin : outer a (β u) = y := Subtype.ext (by
          rw [hu, β.apply_symm_apply]
          show ((γ.collarLift (gM a) (toB ⟨_, hy'⟩) : (𝓡∂ 3).boundary M) : M) = _
          rw [show toB ⟨_, hy'⟩ = γ.collarLift (fun t => -unshiftPos a (-t)) (toB y) from
            Subtype.ext rfl, collarLift_collarLift, γ.collarLift_eq_self]
          · intro j z t _
            show -shiftPos a (- -unshiftPos a (-t)) = t
            rw [neg_neg, shiftPos_unshiftPos a.2.1 ha6, neg_neg])
        by_cases hd : γ.edgeDist (γ.rPlusToBoundary ⟨_, hsmem⟩) ≤ a
        · rcases hd.eq_or_lt with hd | hd
          · exact Subtype.ext ((hrim a _ hd).trans (by rw [hin, hfin]))
          · exfalso
            obtain ⟨i, z, hz⟩ := γ.exists_eq_collarToBoundary
              (y := γ.rPlusToBoundary ⟨_, hsmem⟩) hsmem (hd.trans_le a.2.2 |>.trans (by norm_num))
            have h' := congrArg (γ.collarLift (unshiftPos a)) hz
            change γ.collarLift _ (γ.collarLift _ _) = _ at h'
            rw [collarLift_collarLift, collarLift_apply,
              γ.collarLift_eq_self fun _ _ t _ => unshiftPos_shiftPos a.2.1 ha6 t] at h'
            have := (γ.collarToBoundary_mem_rPlus_iff i z _).1
              (show (γ.collarToBoundary i (z, _) : M) ∈ γ.rPlus by rw [← h']; exact u.2)
            linarith [(one_le_unshiftPos_iff a.2.1 ha6).1 this]
        · simp only [F, dif_neg hd]
          rw [hin, hfin]
  · set zero : Icc (0 : ℝ) 3 := ⟨0, by norm_num⟩
    refine Subtype.ext ?_
    by_cases hd : γ.edgeDist (γ.rPlusToBoundary x) ≤ (zero : ℝ)
    · obtain ⟨i, z, hz⟩ := γ.exists_eq_collarToBoundary (y := γ.rPlusToBoundary x) x.2
        (hd.trans_lt (by norm_num))
      rw [le_antisymm hd (γ.edgeDist_nonneg _), show (1 : ℝ) + (zero : ℝ) = 1 from add_zero 1] at hz
      have hxM : (x : M) = γ.collar i (z, 1) := congrArg Subtype.val hz
      rw [hband zero x hxM (by simp [zero]), show x = ⟨_, γ.edge_mem_rPlus i z⟩ from
        Subtype.ext hxM, hβ]
    · simp only [F, dif_neg hd]
      show ((γ.collarLift _ _ : (𝓡∂ 3).boundary M) : M) = _
      have hin : inner zero x = x := Subtype.ext (by
        show ((γ.collarLift _ _ : (𝓡∂ 3).boundary M) : M) = _
        rw [γ.collarLift_eq_self]
        · rfl
        · intro i z t h
          have ht : 1 ≤ t := (γ.collarToBoundary_mem_rPlus_iff i z t).1 (h ▸ x.2)
          rw [(hgP1 zero ht).2.1 (by simp [zero, ht])]
          simpa [zero, shiftPos_zero] using unshiftPos_shiftPos (a := 0) le_rfl (by norm_num) t)
      rw [hin, γ.collarLift_eq_self]
      intro i z t _
      show -shiftPos (0 : ℝ) (-t) = t
      rw [shiftPos_zero, neg_neg]

/-- **A product structure with smooth standard bottom.**  A sutured manifold with a product
structure has a homeomorphism from `R₊ × [-1, 1]` that is the identity on the top, straight on the
sides, and on the bottom a map `ψ` of `∂M` that carries `R₊` onto `R₋`, reflects the collars up to
three and is a local diffeomorphism on `R₊` off the annuli. -/
theorem HasProductStructure.exists_homeomorph_standard (hγ : γ.HasProductStructure) :
    ∃ (e : γ.rPlus × HeightInterval ≃ₜ M)
      (ψ : (𝓡∂ 3).boundary M ≃ₜ (𝓡∂ 3).boundary M),
      (∀ x, e (x, ⟨1, by norm_num⟩) = x) ∧
      (∀ x, e (x, ⟨-1, by norm_num⟩) = ψ (γ.rPlusToBoundary x)) ∧
      (∀ i z (x : γ.rPlus) (τ : HeightInterval), (x : M) = γ.collar i (z, 1) →
        e (x, τ) = γ.collar i (z, riseInv τ)) ∧
      (∀ y : (𝓡∂ 3).boundary M, (ψ y : M) ∈ γ.rMinus ↔ (y : M) ∈ γ.rPlus) ∧
      (∀ i z t, 1 ≤ t → t ≤ 3 →
        ψ (γ.collarToBoundary i (z, t)) = γ.collarToBoundary i (z, -t)) ∧
      ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rPlus → (y : M) ∉ γ.annuli →
        IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ψ y := by
  classical
  have hT : γ.tori = ∅ := hγ.1
  obtain ⟨e₀, htop, hbot, hside⟩ := hγ.exists_homeomorph_sides
  have : CompactSpace γ.rPlus := isCompact_iff_compactSpace.1 γ.isClosed_rPlus.isCompact
  have : CompactSpace γ.rMinus := isCompact_iff_compactSpace.1 γ.isClosed_rMinus.isCompact
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  set bot : HeightInterval := ⟨-1, by norm_num⟩
  have hbotmem : ∀ x : γ.rPlus, e₀ (x, bot) ∈ γ.rMinus := fun x =>
    hbot ▸ mem_image_of_mem e₀ (show ((x, bot) : γ.rPlus × HeightInterval).2.1 = -1 from rfl)
  let βf : γ.rPlus → γ.rMinus := fun x => ⟨_, hbotmem x⟩
  have hβb : Bijective βf := ⟨fun x y h => congrArg Prod.fst
    (e₀.injective (congrArg Subtype.val h) : ((x, bot) : γ.rPlus × HeightInterval) = (y, bot)),
    fun y => by
      obtain ⟨⟨x, τ⟩, hτ, hy⟩ := hbot.symm.subset y.2
      obtain rfl : τ = bot := Subtype.ext hτ
      exact ⟨x, Subtype.ext hy⟩⟩
  have hβc : Continuous βf :=
    (e₀.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  let β : γ.rPlus ≃ₜ γ.rMinus :=
    (show Continuous (Equiv.ofBijective βf hβb) from hβc).homeoOfEquivCompactToT2
  obtain ⟨F, hFc, hFb, hF0, hFe, hF3⟩ := γ.exists_collarInsertion β fun i z => by
    show e₀ (_, bot) = _
    rw [hside i z _ bot rfl, show ((bot : HeightInterval) : ℝ) = -1 from rfl, riseInv_neg_one]
  set three : Icc (0 : ℝ) 3 := ⟨3, by norm_num⟩
  let β₃ : γ.rPlus ≃ₜ γ.rMinus :=
    (show Continuous (Equiv.ofBijective _ (hFb three)) from
      hFc.comp ((continuous_const (y := three)).prodMk continuous_id)).homeoOfEquivCompactToT2
  have hβ₃ : ∀ x, β₃ x = F three x := fun _ => rfl
  -- the involution of the boundary
  let B := (𝓡∂ 3).boundary M
  let b : B → B := fun y =>
    if h : (y : M) ∈ γ.rPlus then ⟨β₃ ⟨y, h⟩, γ.rMinus_subset_boundary (β₃ _).2⟩
    else if h' : (y : M) ∈ γ.rMinus then
      ⟨β₃.symm ⟨y, h'⟩, γ.rPlus_subset_boundary (β₃.symm _).2⟩
    else γ.collarLift negPos y
  have hband : ∀ i z {t : ℝ}, |t| ≤ 4 →
      b (γ.collarToBoundary i (z, t)) = γ.collarToBoundary i (z, -t) := by
    intro i z t ht
    obtain ⟨ht0, ht1⟩ := abs_le.1 ht
    by_cases h : (γ.collarToBoundary i (z, t) : M) ∈ γ.rPlus
    · simp only [b, dif_pos h]
      exact Subtype.ext (hF3 ⟨_, h⟩ i z t rfl ht1)
    by_cases h' : (γ.collarToBoundary i (z, t) : M) ∈ γ.rMinus
    · simp only [b, dif_neg h, dif_pos h']
      have ht2 : t ≤ -1 := (γ.collarToBoundary_mem_rMinus_iff i z t).1 h'
      have hm : γ.collar i (z, -t) ∈ γ.rPlus :=
        (γ.mem_rPlus_iff i _).2 (show 1 ≤ -t by linarith)
      have := hF3 ⟨_, hm⟩ i z (-t) rfl (by linarith)
      rw [neg_neg, ← hβ₃] at this
      have e : β₃.symm ⟨_, h'⟩ = ⟨_, hm⟩ := by
        rw [β₃.symm_apply_eq]
        exact Subtype.ext this.symm
      refine Subtype.ext ?_
      show (β₃.symm ⟨_, h'⟩ : M) = _
      rw [e]
      rfl
    · simp only [b, dif_neg h, dif_neg h']
      rw [collarLift_apply, negPos_of_abs_le (by linarith)]
  have hann : ∀ {y : B}, (y : M) ∈ γ.annuli →
      ∃ i z t, |t| ≤ 1 ∧ y = γ.collarToBoundary i (z, t) := fun {y} hy => by
    obtain ⟨i, ⟨z, t⟩, ht, h⟩ := mem_iUnion.1 hy
    exact ⟨i, z, t, abs_le.2 ht, Subtype.ext h.symm⟩
  have hcases : ∀ y : B, (y : M) ∈ γ.rPlus ∨ (y : M) ∈ γ.rMinus ∨ (y : M) ∈ γ.annuli := by
    intro y
    have h := γ.boundary_eq.subset y.2
    rw [hT, union_empty] at h
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨i, p, hp, hpy⟩ := mem_iUnion.1 h
      exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, p, ⟨hp.1.le, hp.2.le⟩, hpy⟩))
  have hbP : ∀ y : B, (y : M) ∈ γ.rPlus → (b y : M) ∈ γ.rMinus := fun y h => by
    simp only [b, dif_pos h]
    exact (β₃ _).2
  have hbM : ∀ y : B, (y : M) ∈ γ.rMinus → (b y : M) ∈ γ.rPlus := fun y h => by
    simp only [b, dif_neg (fun h' => disjoint_left.1 γ.disjoint_rPlus_rMinus h' h), dif_pos h]
    exact (β₃.symm _).2
  have hbinv : Involutive b := by
    intro y
    rcases hcases y with h | h | h
    · have h' := hbP y h
      have hn : (b y : M) ∉ γ.rPlus := fun h'' => disjoint_left.1 γ.disjoint_rPlus_rMinus h'' h'
      refine Subtype.ext ?_
      conv_lhs => simp only [b, dif_pos h]
      have e : (b y : M) = β₃ ⟨y, h⟩ := by simp only [b, dif_pos h]
      rw [dif_neg (show ¬ (β₃ ⟨y, h⟩ : M) ∈ γ.rPlus from e ▸ hn), dif_pos (β₃ ⟨y, h⟩).2]
      simp
    · have h0 : (y : M) ∉ γ.rPlus := fun h'' => disjoint_left.1 γ.disjoint_rPlus_rMinus h'' h
      refine Subtype.ext ?_
      conv_lhs => simp only [b, dif_neg h0, dif_pos h]
      rw [dif_pos (β₃.symm ⟨y, h⟩).2]
      simp
    · obtain ⟨i, z, t, ht, rfl⟩ := hann h
      rw [hband i z (by linarith), hband i z (by rw [abs_neg]; linarith), neg_neg]
  have hcl : ∀ {S : Set M}, IsClosed S → IsClosed ((Subtype.val : B → M) ⁻¹' S) :=
    fun hS => hS.preimage continuous_subtype_val
  have hannc : IsClosed γ.annuli := isClosed_iUnion_of_finite fun i =>
    ((show IsCompact {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} from by
      convert (isCompact_univ (X := Circle)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) using 1
      ext p
      simp).image (γ.collar i).contMDiff.continuous).isClosed
  have hbc : Continuous b := by
    have h1 : ContinuousOn b ((Subtype.val : B → M) ⁻¹' γ.rPlus) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((continuous_subtype_val.comp (β₃.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          fun y : (Subtype.val : B → M) ⁻¹' γ.rPlus => y.2))).subtype_mk
            fun _ => γ.rMinus_subset_boundary (β₃ _).2).congr fun y => ?_
      simp only [domRestrict_apply, b, dif_pos (show (y.1 : M) ∈ γ.rPlus from y.2)]
      rfl
    have h2 : ContinuousOn b ((Subtype.val : B → M) ⁻¹' γ.rMinus) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((continuous_subtype_val.comp (β₃.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          fun y : (Subtype.val : B → M) ⁻¹' γ.rMinus => y.2))).subtype_mk
            fun _ => γ.rPlus_subset_boundary (β₃.symm _).2).congr fun y => ?_
      simp only [domRestrict_apply, b, dif_neg (fun h' => disjoint_left.1 γ.disjoint_rPlus_rMinus h'
        (show (y.1 : M) ∈ γ.rMinus from y.2)), dif_pos (show (y.1 : M) ∈ γ.rMinus from y.2)]
      rfl
    have h3 : ContinuousOn b ((Subtype.val : B → M) ⁻¹' γ.annuli) :=
      ((γ.continuous_collarLift (Y := Unit) (G := fun _ => negPos)
        (continuous_negPos.comp continuous_snd) (K := 10) fun _ _ h => negPos_of_le h).comp
        ((continuous_const (y := ())).prodMk continuous_id)).continuousOn.congr fun y hy => by
          obtain ⟨i, z, t, ht, rfl⟩ := hann hy
          rw [hband i z (by linarith)]
          show _ = γ.collarLift negPos (γ.collarToBoundary i (z, t))
          rw [collarLift_apply, negPos_of_abs_le (by linarith)]
    have h12 := h1.union_of_isClosed h2 (hcl γ.isClosed_rPlus) (hcl γ.isClosed_rMinus)
    have := h12.union_of_isClosed h3 ((hcl γ.isClosed_rPlus).union (hcl γ.isClosed_rMinus))
      (hcl hannc)
    rw [← continuousOn_univ]
    refine this.mono fun y _ => ?_
    rcases hcases y with h | h | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
  let bh : B ≃ₜ B := ⟨hbinv.toPerm, hbc, hbc⟩
  have hbh : ∀ y, bh y = b y := fun _ => rfl
  -- smoothing off the edges
  have hbandreg : ∀ i z {t : ℝ}, |t| < 4 →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ bh (γ.collarToBoundary i (z, t)) := by
    intro i z t ht
    have hneg : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map id fun s : ℝ => -s) ((z, t) : Circle × ℝ) :=
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph z).prodMap
        ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph t)
    refine (γ.isLocalDiffeomorph_collarToBoundary i (z, t)).of_comp_right
      ((hneg.comp (K := 𝓡 2) (P := B)
        (γ.isLocalDiffeomorph_collarToBoundary i (z, -t))).congr_of_eventuallyEq ?_)
    filter_upwards [((isOpen_lt continuous_abs continuous_const).preimage
      continuous_snd).mem_nhds (show ((z, t) : Circle × ℝ) ∈ Prod.snd ⁻¹' {s : ℝ | |s| < 4}
        from ht)] with q hq
    exact hband i q.1 (le_of_lt (show |q.2| < 4 from hq))
  set K : Set B := ⋃ i, γ.collarToBoundary i '' (univ ×ˢ Icc (-(7 / 2)) (7 / 2))
  set C : Set B := Subtype.val ⁻¹' γ.rPlus ∩ {y | 5 / 2 ≤ γ.edgeDist y}
  set U : Set B := (Subtype.val ⁻¹' γ.rMinus ∪ Subtype.val ⁻¹' γ.annuli ∪
    {y | γ.edgeDist y ≤ 2})ᶜ
  have hUo : IsOpen U := (((hcl γ.isClosed_rMinus).union (hcl hannc)).union
    (isClosed_le γ.continuous_edgeDist continuous_const)).isOpen_compl
  have hUP : ∀ y ∈ U, (y : M) ∈ γ.rPlus := fun y hy => (hcases y).resolve_right fun h =>
    hy (Or.inl h)
  have hCU : C ⊆ U := by
    rintro y ⟨hyP, hyd⟩ ((h | h) | h)
    · exact disjoint_left.1 γ.disjoint_rPlus_rMinus hyP h
    · obtain ⟨i, z, t, ht, rfl⟩ := hann h
      have h1 : 1 ≤ t := (γ.collarToBoundary_mem_rPlus_iff i z t).1 hyP
      obtain rfl : t = 1 := le_antisymm ((le_abs_self t).trans ht) h1
      rw [mem_ofPred_eq, edgeDist_apply] at hyd
      norm_num at hyd
    · exact absurd (le_trans (show 5 / 2 ≤ γ.edgeDist y from hyd) (show γ.edgeDist y ≤ 2 from h))
        (by norm_num)
  obtain ⟨T, hTc, hTb, hT0, hTU, hTd⟩ := Canon.exists_motion_localDiffeomorphAt (J := 𝓡 2) bh
    (K := K) (C := C) (U := U) (γ.isClosed_collarPart _) (fun y hy => by
      obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hy
      exact hbandreg i z (lt_of_le_of_lt (abs_le.2 ht) (by norm_num)))
    ((hcl γ.isClosed_rPlus).inter
      (isClosed_le continuous_const γ.continuous_edgeDist)).isCompact
    (fun y hy => by
      obtain ⟨φ, hφ⟩ := Canon.exists_complexChart y
      exact ⟨{ toPartialEquiv := φ.toPartialEquiv.restr U
               open_source := (φ.toOpenPartialHomeomorph.restrOpen U hUo).open_source
               open_target := (φ.toOpenPartialHomeomorph.restrOpen U hUo).open_target
               contMDiffOn_toFun := φ.contMDiffOn_toFun.mono inter_subset_left
               contMDiffOn_invFun := φ.contMDiffOn_invFun.mono inter_subset_left },
        ⟨hφ, hCU hy⟩, fun _ h => h.2⟩)
    (fun y _ => Canon.exists_complexChart (bh y))
  have hTP : ∀ s y, (T s y : M) ∈ γ.rPlus ↔ (y : M) ∈ γ.rPlus := by
    intro s y
    by_cases hy : y ∈ U
    · have h : T s y ∈ U := by
        by_contra h
        exact h (((hTb s).1 (hTU s _ h)).symm ▸ hy)
      exact iff_of_true (hUP _ h) (hUP _ hy)
    · rw [hTU s y hy]
  have hTfix : ∀ s i z t, 1 ≤ t → t ≤ 3 →
      T s (γ.collarToBoundary i (z, t)) = γ.collarToBoundary i (z, t) := fun s i z t h1 h3 =>
    hTU s _ fun h => h (Or.inr (show γ.edgeDist _ ≤ 2 by
      rw [edgeDist_apply, abs_of_nonneg (sub_nonneg.2 h1)]
      exact (min_le_left _ _).trans (by linarith)))
  let TP : unitInterval → γ.rPlus → γ.rPlus := fun s x =>
    ⟨T s (γ.rPlusToBoundary x), (hTP s _).2 x.2⟩
  have hTPb : ∀ s, Bijective (TP s) := fun s => by
    refine ⟨fun x y h => Subtype.ext (congrArg Subtype.val ((hTb s).1
      (Subtype.ext (congrArg (fun u : γ.rPlus => (u : M)) h))) :), fun y => ?_⟩
    obtain ⟨u, hu⟩ := (hTb s).2 (γ.rPlusToBoundary y)
    have hup : (u : M) ∈ γ.rPlus := (hTP s u).1 (hu ▸ y.2)
    exact ⟨⟨u, hup⟩, Subtype.ext (congrArg Subtype.val hu :)⟩
  -- the change of the product
  let s' : HeightInterval → unitInterval := fun τ => halfHeight ⟨-τ, by linarith [τ.2.2], by linarith [τ.2.1]⟩
  let a' : HeightInterval → Icc (0 : ℝ) 3 := fun τ =>
    ⟨3 * (s' τ : ℝ), by linarith [(s' τ).2.1], by linarith [(s' τ).2.2]⟩
  let G : γ.rPlus × HeightInterval → γ.rPlus × HeightInterval := fun p =>
    (β.symm (F (a' p.2) (TP (s' p.2) p.1)), p.2)
  have hs'c : Continuous s' :=
    continuous_halfHeight.comp (continuous_subtype_val.neg.subtype_mk _)
  have hGc : Continuous G := by
    have ha'c : Continuous a' :=
      (continuous_const.mul (continuous_subtype_val.comp hs'c)).subtype_mk _
    have hTPc : Continuous fun p : γ.rPlus × HeightInterval => TP (s' p.2) p.1 :=
      (continuous_subtype_val.comp (hTc.comp ((hs'c.comp continuous_snd).prodMk
        (γ.continuous_rPlusToBoundary.comp continuous_fst)))).subtype_mk _
    exact (β.symm.continuous.comp
      (hFc.comp ((ha'c.comp continuous_snd).prodMk hTPc))).prodMk continuous_snd
  have hGb : Bijective G := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp only [G] at h1 h2
      rw [h2] at h1
      exact Prod.ext ((hTPb _).1 ((hFb _).1 (β.symm.injective h1))) h2
    · obtain ⟨u, hu⟩ := (hFb (a' q.2)).2 (β q.1)
      obtain ⟨v, hv⟩ := (hTPb (s' q.2)).2 u
      refine ⟨(v, q.2), Prod.ext ?_ rfl⟩
      simp only [G, hv, hu, β.symm_apply_apply]
  let Gh : γ.rPlus × HeightInterval ≃ₜ γ.rPlus × HeightInterval :=
    (show Continuous (Equiv.ofBijective G hGb) from hGc).homeoOfEquivCompactToT2
  have hGval : ∀ p, Gh p = G p := fun _ => rfl
  set top : HeightInterval := ⟨1, by norm_num⟩
  let ψf : B → B := bh ∘ T 1
  have hψc : Continuous ψf := bh.continuous.comp (hTc.comp (continuous_const.prodMk continuous_id))
  let ψ : B ≃ₜ B := (show Continuous (Equiv.ofBijective ψf (bh.bijective.comp (hTb 1))) from
    hψc).homeoOfEquivCompactToT2
  have hψv : ∀ y, ψ y = b (T 1 y) := fun _ => rfl
  refine ⟨Gh.trans e₀, ψ, fun x => ?_, fun x => ?_, fun i z x τ hx => ?_, fun y => ?_,
    fun i z t h1 h3 => ?_, fun y hy hA => ?_⟩
  · have hs : s' top = 0 := Subtype.ext (by show (-(1 : ℝ) + 1) / 2 = 0; norm_num)
    have ha : a' top = ⟨0, by norm_num⟩ := Subtype.ext (by
      show 3 * (s' top : ℝ) = 0
      rw [hs]
      simp)
    have hT : TP (s' top) x = x := Subtype.ext (by
      show ((T (s' top) _ : B) : M) = x
      rw [hs, hT0]
      rfl)
    rw [Homeomorph.trans_apply, hGval]
    simp only [G]
    rw [hT, ha, hF0, β.symm_apply_apply, htop]
  · have hs : s' ⟨-1, by norm_num⟩ = 1 := Subtype.ext (by show (- -(1 : ℝ) + 1) / 2 = 1; norm_num)
    have ha : a' ⟨-1, by norm_num⟩ = three := Subtype.ext (by
      show 3 * (s' _ : ℝ) = 3
      rw [hs]
      simp)
    rw [Homeomorph.trans_apply, hGval]
    simp only [G]
    rw [hs, ha]
    set u := β.symm (F three (TP 1 x))
    have hu : (β u : M) = F three (TP 1 x) := by rw [β.apply_symm_apply]
    show e₀ (u, bot) = (b (T 1 (γ.rPlusToBoundary x)) : M)
    simp only [b, dif_pos ((hTP 1 (γ.rPlusToBoundary x)).2 x.2)]
    exact hu
  · have hT : TP (s' τ) x = ⟨_, γ.edge_mem_rPlus i z⟩ := Subtype.ext (by
      show ((T (s' τ) _ : B) : M) = _
      rw [show γ.rPlusToBoundary x = γ.collarToBoundary i (z, 1) from Subtype.ext hx,
        hTfix _ i z 1 le_rfl (by norm_num)]
      rfl)
    have hG : G (x, τ) = (x, τ) := by
      refine Prod.ext ?_ rfl
      show β.symm (F (a' τ) (TP (s' τ) x)) = x
      rw [hT, β.symm_apply_eq]
      refine Subtype.ext ((hFe _ i z).trans ?_)
      show _ = e₀ (x, bot)
      rw [hside i z x bot hx, show ((bot : HeightInterval) : ℝ) = -1 from rfl, riseInv_neg_one]
    rw [Homeomorph.trans_apply, hGval, hG, hside i z x τ hx]
  · rw [hψv, ← hTP 1 y]
    refine ⟨fun h => ?_, hbP _⟩
    have := hbM _ h
    rwa [hbinv] at this
  · rw [hψv, hTfix 1 i z t h1 h3, hband i z (abs_le.2 ⟨by linarith, by linarith⟩)]
  · refine hTd y ?_
    by_cases hd : 5 / 2 ≤ γ.edgeDist y
    · exact Or.inr ⟨hy, hd⟩
    · obtain ⟨i, z, hz⟩ := γ.exists_eq_collarToBoundary hy (lt_trans (not_le.1 hd) (by norm_num))
      refine Or.inl (mem_iUnion.2 ⟨i, (z, 1 + γ.edgeDist y), ⟨mem_univ _, ?_, ?_⟩, hz.symm⟩)
      · linarith [γ.edgeDist_nonneg y]
      · linarith [not_le.1 hd]

end SuturedManifold

end Sutured
