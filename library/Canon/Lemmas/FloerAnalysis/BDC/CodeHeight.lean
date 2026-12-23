/-
Heights above the lower circles orient the ends of a cell code.
-/
import Canon.HeegaardFloer.Hat
import Canon.Lemmas.FloerAnalysis.BDC.CodeOrientation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local signs from heights above the lower circles

Let a height function be given near each lower circle of a cell code, zero exactly on the circle
and with both signs near each of its points.  An end on a lower circle gets the sign of the
height in the corner to its left, an end on an upper circle the sign `+1` if the parameter
increases along it.  The strip of an arc shows that these signs orient the ends of the code, and
the sign of a crossing is the sign with which the height increases along the upper circle.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, proof of
Corollary 1.2, where intersection numbers of circles are sums of local signs.

## Main results

* `FloerAnalysis.BDC.exists_endOrientation_of_heights`.
-/

noncomputable section

open Set Metric Filter Topology Function HeegaardFloer
open scoped unitInterval Real

namespace FloerAnalysis.BDC

variable {X : Type*} [TopologicalSpace X]

/-- The value of a unit of the integers in the real numbers squares to one. -/
theorem units_mul_self (e : ℤˣ) : ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or e with h | h <;> simp [h]

/-- A real unit that makes a nonzero number positive is determined by it. -/
theorem units_eq_of_mul_pos {e e' : ℤˣ} {x : ℝ} (h : 0 < ((e : ℤ) : ℝ) * x)
    (h' : 0 < ((e' : ℤ) : ℝ) * x) : e = e' := by
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    rcases Int.units_eq_one_or e' with rfl | rfl <;> simp at h h' ⊢ <;> linarith

/-- Two units of which one makes a number positive and the other negative are opposite. -/
theorem units_eq_neg_of_mul_neg {e e' : ℤˣ} {x : ℝ} (h : 0 < ((e : ℤ) : ℝ) * x)
    (h' : ((e' : ℤ) : ℝ) * x < 0) : e' = -e :=
  units_eq_of_mul_pos (x := -x) (by linarith)
    (by rw [Units.val_neg, Int.cast_neg]; linarith)

/-- A continuous function without zeros on a preconnected set keeps its sign. -/
theorem mul_pos_of_isPreconnected {T : Set X} (hT : IsPreconnected T) {f : X → ℝ}
    (hf : ContinuousOn f T) (h0 : ∀ x ∈ T, f x ≠ 0) {e : ℝ} {x y : X} (hx : x ∈ T) (hy : y ∈ T)
    (h : 0 < e * f x) : 0 < e * f y := by
  by_contra hy'
  push Not at hy'
  obtain ⟨z, hz, hz'⟩ := hT.intermediate_value hy hx (continuousOn_const.mul hf) ⟨hy', h.le⟩
  exact h0 z hz ((mul_eq_zero.1 hz').resolve_left (left_ne_zero_of_mul h.ne'))

/-- A function that changes sign at a point of the real axis of a chart, and vanishes near it
only on that axis, has opposite signs on the two half discs. -/
theorem exists_halfDisc_sign (c : OpenPartialHomeomorph X ℂ) (htar : c.target = ball 0 1)
    {W : Set X} (hW : IsOpen W) (hq : c.symm 0 ∈ W) {f : X → ℝ} (hf : ContinuousOn f W)
    (hzero : ∀ᶠ z in 𝓝 (0 : ℂ), (f (c.symm z) = 0 ↔ z.im = 0))
    (hsign : ∀ N ∈ 𝓝 (c.symm 0), (∃ x ∈ N, 0 < f x) ∧ ∃ x ∈ N, f x < 0) :
    ∃ κ : ℤˣ, ∀ᶠ z in 𝓝 (0 : ℂ), c.symm z ∈ W ∧
      (z.im ≠ 0 → 0 < ((κ : ℤ) : ℝ) * z.im * f (c.symm z)) := by
  have h0 : (0 : ℂ) ∈ c.target := htar ▸ mem_ball_self one_pos
  have hmem : ∀ᶠ z in 𝓝 (0 : ℂ), c.symm z ∈ W ∧ z ∈ c.target :=
    ((c.continuousAt_symm h0).eventually_mem (hW.mem_nhds hq)).and (c.open_target.eventually_mem h0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hmem.and hzero)
  set F : ℂ → ℝ := fun z => f (c.symm z)
  have hcF : ContinuousOn F (ball 0 r) := hf.comp
    (c.continuousOn_symm.mono fun z hz => (hball z hz).1.2) fun z hz => (hball z hz).1.1
  let T : ℝ → Set ℂ := fun e => ball 0 r ∩ {z | 0 < e * z.im}
  have hT : ∀ e : ℝ, IsPreconnected (T e) := fun e =>
    ((convex_ball 0 r).inter (convex_halfSpace_gt
      (IsLinearMap.mk (fun x y => by simp [mul_add]) fun t x => by simp [mul_left_comm]) 0)
      ).isPreconnected
  have hkeep : ∀ {e s : ℝ} {z z' : ℂ}, z ∈ T e → z' ∈ T e → 0 < s * F z → 0 < s * F z' :=
    fun {e s z z'} hz hz' h => mul_pos_of_isPreconnected (hT e)
      (hcF.mono inter_subset_left) (fun w hw h0 => by
        have h1 : 0 < e * w.im := hw.2
        rw [(hball w hw.1).2.1 h0, mul_zero] at h1
        exact lt_irrefl _ h1) hz hz' h
  -- a point at which the function has either sign
  have hnb : c.symm '' ball 0 r ∈ 𝓝 (c.symm 0) :=
    (c.isOpen_image_symm_of_subset_target isOpen_ball fun z hz => (hball z hz).1.2).mem_nhds
      (mem_image_of_mem _ (mem_ball_self hr))
  obtain ⟨⟨_, ⟨zp, hzp, rfl⟩, hp⟩, _, ⟨zn, hzn, rfl⟩, hn⟩ := hsign _ hnb
  have hne : ∀ {z}, z ∈ ball (0 : ℂ) r → F z ≠ 0 → z.im ≠ 0 := fun {z} hz h h0 =>
    h ((hball z hz).2.2 h0)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℤˣ, 0 < ((κ : ℤ) : ℝ) * zp.im := by
    rcases lt_or_gt_of_ne (hne hzp hp.ne') with h | h
    exacts [⟨-1, by simpa using h⟩, ⟨1, by simpa using h⟩]
  refine ⟨κ, Metric.eventually_nhds_iff_ball.2
    ⟨r, hr, fun z hz => ⟨(hball z hz).1.1, fun hz0 => ?_⟩⟩⟩
  have hzn' : zn.im ≠ 0 := hne hzn hn.ne
  have hop : ((κ : ℤ) : ℝ) * zn.im < 0 := by
    by_contra hc
    push Not at hc
    have h1 : zn ∈ T κ := ⟨hzn, lt_of_le_of_ne hc (Ne.symm (mul_ne_zero (by simp) hzn'))⟩
    have h2 := hkeep (s := 1) (show zp ∈ T κ from ⟨hzp, hκ⟩) h1 (by linarith [hp])
    linarith [hn]
  rcases lt_or_gt_of_ne (mul_ne_zero (by simp : ((κ : ℤ) : ℝ) ≠ 0) hz0) with h | h
  · have h2 := hkeep (e := -(κ : ℤ)) (s := -1) (z := zn) (z' := z)
      ⟨hzn, show 0 < -((κ : ℤ) : ℝ) * zn.im by linarith⟩
      ⟨hz, show 0 < -((κ : ℤ) : ℝ) * z.im by linarith⟩ (by linarith [hn])
    exact mul_pos_of_neg_of_neg h (by linarith)
  · have h2 := hkeep (s := 1) (show zp ∈ T κ from ⟨hzp, hκ⟩) (show z ∈ T κ from ⟨hz, h⟩)
      (by linarith [hp])
    exact mul_pos h (by linarith)

/-- An injective closed curve on the imaginary axis of a chart runs through the centre in one of
the two directions. -/
theorem exists_direction (c : OpenPartialHomeomorph X ℂ) (htar : c.target = ball 0 1)
    (γ : C(Circle, X)) (hγ : Injective γ) {t : ℝ} (ht : γ (Circle.exp t) = c.symm 0)
    (himag : ∀ z ∈ ball (0 : ℂ) 1, c.symm z ∈ range γ → z.re = 0) :
    ∃ τ : ℤˣ, ∀ᶠ u in 𝓝 t, γ (Circle.exp u) ∈ c.source ∧
      (u ≠ t → 0 < ((τ : ℤ) : ℝ) * (u - t) * (c (γ (Circle.exp u))).im) := by
  have h0 : (0 : ℂ) ∈ c.target := htar ▸ mem_ball_self one_pos
  have hsrc : ∀ᶠ u in 𝓝 t, γ (Circle.exp u) ∈ c.source :=
    (γ.continuous.comp Circle.exp.continuous).continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds (by rw [comp_apply, ht]; exact c.map_target h0))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hsrc.and (ball_mem_nhds t Real.pi_pos))
  have hIoo : ∀ u, u ∈ Ioo (t - δ) (t + δ) → u ∈ ball t δ := fun u hu => by
    rwa [Real.ball_eq_Ioo]
  let G : ℝ → ℝ := fun u => (c (γ (Circle.exp u))).im
  have hGc : ContinuousOn G (Ioo (t - δ) (t + δ)) :=
    Complex.continuous_im.comp_continuousOn (c.continuousOn.comp
      (γ.continuous.comp Circle.exp.continuous).continuousOn fun u hu => (hball u (hIoo u hu)).1)
  have hGi : InjOn G (Ioo (t - δ) (t + δ)) := by
    intro u hu v hv huv
    have hu' := hball u (hIoo u hu)
    have hv' := hball v (hIoo v hv)
    have hre : ∀ {w}, γ (Circle.exp w) ∈ c.source → (c (γ (Circle.exp w))).re = 0 := fun {w} hw =>
      himag _ (htar ▸ c.map_source hw) (by rw [c.left_inv hw]; exact mem_range_self _)
    have he := hγ (c.injOn hu'.1 hv'.1 (Complex.ext ((hre hu'.1).trans (hre hv'.1).symm) huv))
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
    have h1 := abs_lt.1 (Real.dist_eq u t ▸ mem_ball.1 hu'.2)
    have h2 := abs_lt.1 (Real.dist_eq v t ▸ mem_ball.1 hv'.2)
    have h3 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h4 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
    obtain rfl : n = 0 := by
      have : n < 1 := by exact_mod_cast h3
      have : -1 < n := by exact_mod_cast h4
      omega
    simpa using hn
  have htI : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hGt : G t = 0 := by simp [G, ht, c.right_inv h0]
  have hnhds : Ioo (t - δ) (t + δ) ∈ 𝓝 t := Ioo_mem_nhds htI.1 htI.2
  rcases hGc.strictMonoOn_of_injOn_Ioo (by linarith) hGi with hm | hm
  · refine ⟨1, Filter.Eventually.mono hnhds fun u hu =>
      ⟨(hball u (hIoo u hu)).1, fun hne => ?_⟩⟩
    change 0 < ((1 : ℤ) : ℝ) * (u - t) * G u
    rw [Int.cast_one, one_mul]
    rcases lt_or_gt_of_ne hne with h | h
    · exact mul_pos_of_neg_of_neg (by linarith) (hGt ▸ hm hu htI h)
    · exact mul_pos (by linarith) (hGt ▸ hm htI hu h)
  · refine ⟨-1, Filter.Eventually.mono hnhds fun u hu =>
      ⟨(hball u (hIoo u hu)).1, fun hne => ?_⟩⟩
    change 0 < ((-1 : ℤ) : ℝ) * (u - t) * G u
    rw [Int.cast_neg, Int.cast_one]
    rcases lt_or_gt_of_ne hne with h | h
    · have := hGt ▸ hm hu htI h
      nlinarith
    · have := hGt ▸ hm htI hu h
      nlinarith

/-- An arc in a union of two closed sets that avoids their intersection inside stays in the one
that it meets. -/
theorem arc_mem {Y : Type*} [TopologicalSpace Y] {A : ℝ → Y} (hA : ContinuousOn A (Icc 0 1))
    {C D : Set Y} (hC : IsClosed C) (hD : IsClosed D)
    (hin : ∀ t ∈ Ioo (0 : ℝ) 1, A t ∈ C ∪ D ∧ ¬(A t ∈ C ∧ A t ∈ D)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (h₀ : A t₀ ∈ C) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : A t ∈ C := by
  have hsub : ∀ t ∈ Ioo (0 : ℝ) 1, A t ∈ C := by
    intro t ht
    by_contra hn
    obtain ⟨K, hK, hKe⟩ := continuousOn_iff_isClosed.1 (hA.mono Ioo_subset_Icc_self) C hC
    obtain ⟨L, hL, hLe⟩ := continuousOn_iff_isClosed.1 (hA.mono Ioo_subset_Icc_self) D hD
    have hK' : ∀ u ∈ Ioo (0 : ℝ) 1, (u ∈ K ↔ A u ∈ C) := fun u hu =>
      ⟨fun h => (hKe.symm.subset (show u ∈ K ∩ Ioo (0 : ℝ) 1 from ⟨h, hu⟩)).1,
        fun h => (hKe.subset (show u ∈ A ⁻¹' C ∩ Ioo (0 : ℝ) 1 from ⟨h, hu⟩)).1⟩
    have hL' : ∀ u ∈ Ioo (0 : ℝ) 1, (u ∈ L ↔ A u ∈ D) := fun u hu =>
      ⟨fun h => (hLe.symm.subset (show u ∈ L ∩ Ioo (0 : ℝ) 1 from ⟨h, hu⟩)).1,
        fun h => (hLe.subset (show u ∈ A ⁻¹' D ∩ Ioo (0 : ℝ) 1 from ⟨h, hu⟩)).1⟩
    obtain ⟨u, hu, huK, huL⟩ := isPreconnected_closed_iff.1 isPreconnected_Ioo K L hK hL
      (fun u hu => ((hin u hu).1).imp (hK' u hu).2 (hL' u hu).2) ⟨t₀, ht₀, (hK' _ ht₀).2 h₀⟩
      ⟨t, ht, (hL' t ht).2 ((hin t ht).1.resolve_left hn)⟩
    exact (hin u hu).2 ⟨(hK' u hu).1 huK, (hL' u hu).1 huL⟩
  rw [← closure_Ioo (zero_ne_one' ℝ)] at ht hA
  exact closure_minimal (image_subset_iff.2 hsub) hC (hA.image_closure (mem_image_of_mem A ht))

section Code

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {S : Set Y} {g m : ℕ}

/-- The quarters `0` and `1` of the disc lie in the upper half plane, the quarters `2` and `3` in
the lower one. -/
theorem sector_im_pos {j : ZMod 4} {z : ℂ} (hz : z ∈ sector j) :
    ((j = 0 ∨ j = 1) → 0 < z.im) ∧ ((j = 2 ∨ j = 3) → z.im < 0) := by
  obtain ⟨-, hre, him⟩ := hz
  constructor <;> rintro (rfl | rfl) <;>
    simp [show ZMod.val (1 : ZMod 4) = 1 from rfl, show ZMod.val (2 : ZMod 4) = 2 from rfl,
      show ZMod.val (3 : ZMod 4) = 3 from rfl, pow_succ, mul_comm] at hre him <;>
    linarith

/-- **Heights above the lower circles orient a code.**  With heights near the lower circles that
vanish exactly on them and change sign there, the ends of a cell code have signs which orient
them, and along an upper circle the height increases at a crossing exactly for the sign `+1`. -/
theorem exists_endOrientation_of_heights (α β : Fin g → C(Circle, S)) (hβi : ∀ j, Injective (β j))
    {a b : Fin g × Circle → Y} (ha : ∀ x, a x = (α x.1 x.2 : Y)) (hb : ∀ x, b x = (β x.1 x.2 : Y))
    (hαd : Pairwise fun i i' => Disjoint (range (α i)) (range (α i')))
    (hβd : Pairwise fun i i' => Disjoint (range (β i)) (range (β i')))
    {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
    {P : Finset (Fin m × ZMod 4)} (hcode : IsCellCode S a b w edge circ P)
    (W : Fin g → Set S) (ht : Fin g → S → ℝ) (hW : ∀ i, IsOpen (W i))
    (hc : ∀ i, ContinuousOn (ht i) (W i)) (hmem : ∀ i, range (α i) ⊆ W i)
    (hzero : ∀ i, ∀ z ∈ W i, ht i z = 0 ↔ z ∈ range (α i))
    (hsign : ∀ i, ∀ z ∈ range (α i), ∀ N ∈ 𝓝 z, (∃ x ∈ N, 0 < ht i x) ∧ ∃ x ∈ N, ht i x < 0) :
    ∃ (s : Fin m × ZMod 4 → ℤˣ) (q : Fin m → S), IsEndOrientation edge s ∧ Injective q ∧
      (∀ x : S, x ∈ range q ↔ ∃ i j, x ∈ range (α i) ∧ x ∈ range (β j)) ∧
      (∀ p, q p ∈ range (α (circ (p, false))) ∧ q p ∈ range (β (circ (p, true)))) ∧
      ∀ p t, β (circ (p, true)) (Circle.exp t) = q p → ∀ᶠ u in 𝓝 t, u ≠ t →
        β (circ (p, true)) (Circle.exp u) ∈ W (circ (p, false)) ∧
          0 < ((crossingSign s p : ℤ) : ℝ) * (u - t) *
            ht (circ (p, false)) (β (circ (p, true)) (Circle.exp u)) := by
  obtain ⟨pt, c, ⟨hinj, hpt⟩, hcirc, hchart, -, hedge, -⟩ := hcode
  let q : Fin m → S := fun p => (c p).symm 0
  have hq : ∀ p, (q p : Y) = pt p := fun p => (hchart p).2.1
  have hqinj : Injective q := fun p p' h => hinj (by rw [← hq, ← hq, h])
  have hra : ∀ x : S, (x : Y) ∈ range a ↔ ∃ i, x ∈ range (α i) := fun x => by
    simp only [mem_range, Prod.exists, ha, Subtype.coe_inj]
  have hrb : ∀ x : S, (x : Y) ∈ range b ↔ ∃ j, x ∈ range (β j) := fun x => by
    simp only [mem_range, Prod.exists, hb, Subtype.coe_inj]
  have hqmem : ∀ p, q p ∈ range (α (circ (p, false))) ∧ q p ∈ range (β (circ (p, true))) :=
    fun p => ⟨(hcirc p).1.imp fun u hu => Subtype.ext ((ha _).symm.trans (hu.trans (hq p).symm)),
      (hcirc p).2.imp fun u hu => Subtype.ext ((hb _).symm.trans (hu.trans (hq p).symm))⟩
  have hqrange : ∀ x : S, x ∈ range q ↔ ∃ i j, x ∈ range (α i) ∧ x ∈ range (β j) := fun x => by
    refine ⟨fun ⟨p, hp⟩ => ⟨_, _, hp ▸ (hqmem p).1, hp ▸ (hqmem p).2⟩, fun ⟨i, j, hi, hj⟩ => ?_⟩
    obtain ⟨p, hp⟩ := (hpt x).2 ⟨(hra x).2 ⟨i, hi⟩, (hrb x).2 ⟨j, hj⟩⟩
    exact ⟨p, Subtype.ext ((hq p).trans hp)⟩
  have hclA : ∀ i, IsClosed (range (α i)) := fun i => (isCompact_range (α i).continuous).isClosed
  have hclB : ∀ j, IsClosed (range (β j)) := fun j => (isCompact_range (β j).continuous).isClosed
  -- near a crossing the only lower circle is that of the code
  have honly : ∀ p, ∀ᶠ z in 𝓝 (0 : ℂ), (c p).symm z ∈ W (circ (p, false)) ∧ z ∈ ball (0 : ℂ) 1 ∧
      ∀ i, (c p).symm z ∈ range (α i) → i = circ (p, false) := by
    intro p
    have h0 : (0 : ℂ) ∈ (c p).target := (hchart p).1 ▸ mem_ball_self one_pos
    refine (((c p).continuousAt_symm h0).eventually_mem
      ((hW _).mem_nhds (hmem _ (hqmem p).1))).and
      ((Metric.isOpen_ball.eventually_mem (mem_ball_self one_pos)).and
        (eventually_all.2 fun i => ?_))
    rcases eq_or_ne i (circ (p, false)) with rfl | hne
    · exact Eventually.of_forall fun _ _ => rfl
    · exact (((c p).continuousAt_symm h0).eventually_mem ((hclA i).isOpen_compl.mem_nhds
        fun h => disjoint_left.1 (hαd hne) h (hqmem p).1)).mono fun z hz h => absurd h hz
  -- the local signs
  have hκ : ∀ p, ∃ κ : ℤˣ, ∀ᶠ z in 𝓝 (0 : ℂ), (c p).symm z ∈ W (circ (p, false)) ∧
      (z.im ≠ 0 → 0 < ((κ : ℤ) : ℝ) * z.im * ht (circ (p, false)) ((c p).symm z)) := fun p =>
    exists_halfDisc_sign (c p) (hchart p).1 (hW _) (hmem _ (hqmem p).1) (hc _)
      ((honly p).mono fun z hz => by
        rw [hzero _ _ hz.1, ← ((hchart p).2.2 z hz.2.1).1, hra]
        exact ⟨fun h => ⟨_, h⟩, fun ⟨i, hi⟩ => hz.2.2 i hi ▸ hi⟩)
      (hsign _ _ (hqmem p).1)
  choose κ hκ using hκ
  have hpar : ∀ p, ∃ t, β (circ (p, true)) (Circle.exp t) = q p := fun p => by
    obtain ⟨u, hu⟩ := (hqmem p).2
    obtain ⟨t, ht⟩ := Circle.exp_surjective u
    exact ⟨t, by rw [ht, hu]⟩
  choose T hT using hpar
  choose τ hτ using fun p => exists_direction (c p) (hchart p).1 (β (circ (p, true))) (hβi _) (hT p)
    fun z hz h => ((hchart p).2.2 z hz).2.1 ((hrb _).2 ⟨_, h⟩)
  have hτall : ∀ p t, β (circ (p, true)) (Circle.exp t) = q p → ∀ᶠ u in 𝓝 t,
      β (circ (p, true)) (Circle.exp u) ∈ (c p).source ∧ (u ≠ t →
        0 < ((τ p : ℤ) : ℝ) * (u - t) * (c p (β (circ (p, true)) (Circle.exp u))).im) := by
    intro p t hpt'
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hβi _ ((hT p).trans hpt'.symm))
    have hsh : Tendsto (fun u : ℝ => u + n * (2 * π)) (𝓝 t) (𝓝 (T p)) := by
      rw [hn]
      exact (continuous_id.add continuous_const).tendsto' t _ rfl
    filter_upwards [hsh.eventually (hτ p)] with u hu
    rw [Circle.periodic_exp.int_mul n u] at hu
    exact ⟨hu.1, fun hne => by
      have := hu.2 fun e => hne (by rw [hn] at e; linarith)
      rwa [hn, add_sub_add_right_eq_sub] at this⟩
  let s : Fin m × ZMod 4 → ℤˣ := fun d => ![κ d.1, τ d.1, -κ d.1, -τ d.1] d.2
  have hopp : ∀ p j, s (p, j + 2) = -s (p, j) := fun p j => by
    fin_cases j <;> simp [s] <;> rfl
  -- lower arcs
  have hlow : ∀ d : Fin m × ZMod 4, (d.2 = 0 ∨ d.2 = 2) →
      ((edge d).2 = 0 ∨ (edge d).2 = 2) ∧ s (edge d) = -s d := by
    intro d hd
    obtain ⟨-, -, h, hh, h00, h10, hmid, ⟨ε, hε, hεr⟩, ⟨ε', hε', hεr'⟩, hstrip⟩ := hedge d
    set i := circ (d.1, false)
    have hA : ContinuousOn (fun t => h t 0) (Icc 0 1) :=
      hh.comp (continuousOn_id.prodMk continuousOn_const) fun t ht =>
        ⟨ht, left_mem_Icc.2 zero_le_one⟩
    let C : Set Y := Subtype.val '' range (α i)
    let D : Set Y := (⋃ i' ∈ ({i}ᶜ : Set (Fin g)), Subtype.val '' range (α i')) ∪ range b
    have hclI : ∀ i, IsClosed (Subtype.val '' range (α i) : Set Y) := fun i =>
      ((isCompact_range (α i).continuous).image continuous_subtype_val).isClosed
    have hD : IsClosed D := by
      refine ((toFinite _).isClosed_biUnion fun i' _ => hclI i').union ?_
      rw [show b = fun x => (β x.1 x.2 : Y) from funext hb]
      exact (isCompact_range (continuous_subtype_val.comp (continuous_prod_of_discrete_left.2
        fun j => (β j).continuous))).isClosed
    have hin : ∀ t ∈ Ioo (0 : ℝ) 1, h t 0 ∈ C ∪ D ∧ ¬(h t 0 ∈ C ∧ h t 0 ∈ D) := by
      intro t ht'
      obtain ⟨hab, hnp⟩ := hmid t ht'
      constructor
      · rcases hab with ⟨⟨i', u⟩, hu⟩ | hb'
        · rcases eq_or_ne i' i with rfl | hne
          · exact Or.inl ⟨_, mem_range_self u, (ha _).symm.trans hu⟩
          · exact Or.inr (Or.inl (mem_biUnion hne ⟨_, mem_range_self u, (ha _).symm.trans hu⟩))
        · exact Or.inr (Or.inr hb')
      · rintro ⟨⟨x, hx, hxe⟩, hD'⟩
        rcases hD' with hD' | hb'
        · obtain ⟨i', hi', y, hy, hye⟩ := mem_iUnion₂.1 hD'
          exact disjoint_left.1 (hαd (Ne.symm hi')) hx
            ((Subtype.ext (hye.trans hxe.symm) : y = x) ▸ hy)
        · exact hnp ((hpt _).2 ⟨hxe ▸ (hra x).2 ⟨i, hx⟩, hb'⟩)
    -- the first point of the arc is on the circle
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), h t 0 ∈ C := by
      have hlim : Tendsto (fun t => h t 0) (𝓝[>] 0) (𝓝 (pt d.1)) := by
        rw [← h00]
        exact (hA 0 (left_mem_Icc.2 zero_le_one)).mono_left
          (nhdsWithin_mono _ Ioo_subset_Icc_self |>.trans_eq' (nhdsWithin_Ioo_eq_nhdsGT one_pos))
      have hO : ∀ᶠ y in 𝓝 (pt d.1), ∀ i', i' ≠ i → y ∉ Subtype.val '' range (α i') :=
        eventually_all.2 fun i' => by
          rcases eq_or_ne i' i with rfl | hne
          · exact Eventually.of_forall fun y h => absurd rfl h
          · refine ((hclI i').isOpen_compl.eventually_mem ?_).mono fun y hy _ => hy
            rintro ⟨x, hx, hxe⟩
            rw [← hq] at hxe
            exact disjoint_left.1 (hαd hne) (Subtype.ext hxe ▸ hx) (hqmem d.1).1
      filter_upwards [hlim.eventually hO, Ioo_mem_nhdsGT hε] with t ht1 ht2
      obtain ⟨r, hr, hrt⟩ := hεr t ht2
      have hz : (r : ℂ) * Complex.I ^ d.2.val ∈ ball (0 : ℂ) 1 := by
        simp [abs_of_pos hr.1, hr.2]
      have him : ((r : ℂ) * Complex.I ^ d.2.val).im = 0 := by
        rcases hd with e | e <;> simp [e, show ZMod.val (2 : ZMod 4) = 2 from rfl]
      obtain ⟨i', hi'⟩ := (hra _).1 (((hchart d.1).2.2 _ hz).1.2 him)
      rcases eq_or_ne i' i with rfl | hne
      · exact ⟨_, hi', hrt.symm⟩
      · exact absurd ⟨_, hi', hrt.symm⟩ (ht1 i' hne)
    obtain ⟨t₀, ht₀C, ht₀⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
    have hC : ∀ t ∈ Icc (0 : ℝ) 1, h t 0 ∈ C := fun t ht' =>
      arc_mem hA (hclI i) hD hin ht₀ ht₀C ht'
    -- the end of the arc
    obtain ⟨x₁, hx₁, hx₁e⟩ := hC 1 (right_mem_Icc.2 zero_le_one)
    obtain rfl : x₁ = q (edge d).1 := Subtype.ext (hx₁e.trans (h10.trans (hq _).symm))
    have hi' : circ ((edge d).1, false) = i := by
      by_contra hne
      exact disjoint_left.1 (hαd hne) (hqmem _).1 hx₁
    have hlast : (edge d).2 = 0 ∨ (edge d).2 = 2 := by
      obtain ⟨t, ht1, ht2⟩ : ∃ t, t ∈ Ioo (max 0 (1 - ε')) 1 ∧ True :=
        ⟨_, ⟨left_lt_add_div_two.2 (max_lt one_pos (by linarith)),
          add_div_two_lt_right.2 (max_lt one_pos (by linarith))⟩, trivial⟩
      obtain ⟨r, hr, hrt⟩ := hεr' t ⟨(le_max_right _ _).trans_lt ht1.1, ht1.2⟩
      have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_left _ _).trans_lt ht1.1, ht1.2⟩
      have hz : (r : ℂ) * Complex.I ^ (edge d).2.val ∈ ball (0 : ℂ) 1 := by
        simp [abs_of_pos hr.1, hr.2]
      by_contra hne
      have hre : ((r : ℂ) * Complex.I ^ (edge d).2.val).re = 0 := by
        revert hne
        generalize (edge d).2 = j
        intro hne
        rcases (show ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) j with
          rfl | rfl | rfl | rfl
        · exact absurd (Or.inl rfl) hne
        · simp [show ZMod.val (1 : ZMod 4) = 1 from rfl]
        · exact absurd (Or.inr rfl) hne
        · simp [show ZMod.val (3 : ZMod 4) = 3 from rfl, pow_succ]
      obtain ⟨x, hx, hxe⟩ := hC t (Ioo_subset_Icc_self htI)
      exact (hmid t htI).2 ((hpt _).2 ⟨hxe ▸ (hra x).2 ⟨i, hx⟩,
        hrt ▸ ((hchart _).2.2 _ hz).2.2 hre⟩)
    refine ⟨hlast, ?_⟩
    -- the sign of the height in the strip
    have hS : ∀ x : I × I, h x.1 x.2 ∈ S := fun x => by
      rcases (x.2.2.1).eq_or_lt with h0 | h0
      · obtain ⟨y, -, hy⟩ := hC x.1 x.1.2
        exact h0 ▸ hy ▸ y.2
      · exact ((hstrip x.2 ⟨h0, x.2.2.2⟩).2.2 x.1 x.1.2).1
    let H : C(I × I, S) := ⟨fun x => ⟨h x.1 x.2, hS x⟩,
      (hh.comp_continuous (f := fun x : I × I => ((x.1 : ℝ), (x.2 : ℝ))) (by fun_prop)
        fun x => ⟨x.1.2, x.2.2⟩).subtype_mk _⟩
    have hHC : ∀ t : I, H (t, 0) ∈ range (α i) := fun t => by
      obtain ⟨y, hy, hye⟩ := hC t t.2
      exact (Subtype.ext hye : y = H (t, 0)) ▸ hy
    obtain ⟨U, V, -, hVo, hUs, hV0, hUV⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_singleton (x := (0 : I))) ((hW i).preimage H.continuous)
      (by rintro ⟨t, x⟩ ⟨-, rfl⟩; exact hmem i (hHC t))
    have hUV' : ∀ t, ∀ x ∈ V, H (t, x) ∈ W i := fun t x hx => hUV ⟨hUs (mem_univ t), hx⟩
    obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hVo 0 (hV0 rfl)
    let Z : Set (I × I) := univ ×ˢ {x : I | (x : ℝ) ∈ Ioo 0 δ}
    have hZ : IsPreconnected Z := by
      refine isPreconnected_univ.prod ?_
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have : (Subtype.val '' {x : I | (x : ℝ) ∈ Ioo 0 δ}) = Icc 0 1 ∩ Ioo 0 δ :=
        Subtype.image_preimage_coe (Icc (0 : ℝ) 1) (Ioo 0 δ)
      rw [this]
      exact ((convex_Icc _ _).inter (convex_Ioo _ _)).isPreconnected
    have hZV : ∀ x ∈ Z, H x ∈ W i := fun x hx => hUV' x.1 x.2 (hδV (by
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
        abs_of_pos hx.2.1]
      exact hx.2.2))
    have hZ0 : ∀ x ∈ Z, ht i (H x) ≠ 0 := fun x hx h0 =>
      ((hstrip x.2 ⟨hx.2.1, x.2.2.2⟩).2.2 x.1 x.1.2).2
        (Or.inl ((hra (H x)).2 ⟨i, (hzero i _ (hZV x hx)).1 h0⟩))
    have hZc : ContinuousOn (fun x => ht i (H x)) Z := (hc i).comp H.continuous.continuousOn hZV
    -- the two ends of the strip
    have hendsign : ∀ (t : I) (e : Fin m × ZMod 4) (j : ZMod 4), H (t, 0) = q e.1 →
        circ (e.1, false) = i → (∀ x : I, 0 < (x : ℝ) → h t x ∈ cornerSet (c e.1) j) →
        ∀ sg : ℤˣ, (∀ z ∈ sector j, 0 < ((sg : ℤ) : ℝ) * ((κ e.1 : ℤ) : ℝ) * z.im) →
        ∀ x ∈ Z, 0 < ((sg : ℤ) : ℝ) * ht i (H x) := by
      intro t e j ht0 hei hcor sg hsg
      have hlim : Tendsto (fun x : I => H (t, x)) (𝓝[>] 0) (𝓝 (q e.1)) := by
        rw [← ht0]
        exact ((H.continuous.comp (by fun_prop : Continuous fun x : I => (t, x))).tendsto
          0).mono_left nhdsWithin_le_nhds
      have hsrc : q e.1 ∈ (c e.1).source :=
        (c e.1).map_target ((hchart e.1).1 ▸ mem_ball_self one_pos)
      have hz : Tendsto (fun x : I => c e.1 (H (t, x))) (𝓝[>] 0) (𝓝 0) := by
        have h1 := ((c e.1).continuousAt hsrc).tendsto.comp hlim
        rwa [(c e.1).right_inv ((hchart e.1).1 ▸ mem_ball_self one_pos)] at h1
      have : (𝓝[>] (0 : I)).NeBot :=
        nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
      obtain ⟨x, ⟨hxκ, hxδ⟩, hx0⟩ := (((hz.eventually (hκ e.1)).and
        ((continuous_subtype_val.tendsto' (0 : I) (0 : ℝ) rfl).eventually (eventually_lt_nhds hδ)
          |>.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
      have hx0' : 0 < (x : ℝ) := hx0
      obtain ⟨z, hzj, hze⟩ := hcor x hx0'
      have hzt : z ∈ (c e.1).target := by
        rw [(hchart e.1).1, mem_ball_zero_iff]
        exact hzj.1
      have hzx : (c e.1).symm z = H (t, x) := Subtype.ext hze
      rw [← hzx, (c e.1).right_inv hzt, hzx] at hxκ
      rw [hei] at hxκ
      have h1 := hxκ.2 (by
        intro h0; have := hsg z hzj; simp [h0] at this)
      have h2 : 0 < ((sg : ℤ) : ℝ) * ht i (H (t, x)) := by
        have h3 := mul_pos h1 (hsg z hzj)
        rw [show ((κ e.1 : ℤ) : ℝ) * z.im * ht i (H (t, x)) *
          (((sg : ℤ) : ℝ) * ((κ e.1 : ℤ) : ℝ) * z.im) =
          (((κ e.1 : ℤ) : ℝ) * ((κ e.1 : ℤ) : ℝ)) * (z.im * z.im) *
            (((sg : ℤ) : ℝ) * ht i (H (t, x))) by ring, units_mul_self, one_mul] at h3
        exact (mul_pos_iff_of_pos_left (mul_self_pos.2 fun h0 => by simp [h0] at h3)).1 h3
      exact fun y hy => mul_pos_of_isPreconnected hZ hZc hZ0
        (show (t, x) ∈ Z from ⟨trivial, hx0', hxδ⟩) hy h2
    have hs0 := hendsign 0 d d.2 (Subtype.ext (h00.trans (hq _).symm)) rfl
      (fun x hx => (hstrip x ⟨hx, x.2.2⟩).1) (s d) (fun z hz => by
        obtain ⟨p, j⟩ := d
        rcases hd with rfl | rfl
        · have := (sector_im_pos hz).1 (Or.inl rfl)
          simpa [s, units_mul_self] using this
        · have := (sector_im_pos hz).2 (Or.inl rfl)
          simpa [s, units_mul_self] using this)
    have hs1 := hendsign 1 (edge d) ((edge d).2 - 1) (Subtype.ext (h10.trans (hq _).symm)) hi'
      (fun x hx => (hstrip x ⟨hx, x.2.2⟩).2.1) (-s (edge d)) (fun z hz => by
        generalize edge d = e at hz hlast ⊢
        obtain ⟨p, j⟩ := e
        rcases hlast with rfl | rfl
        · have := (sector_im_pos hz).2 (Or.inr rfl)
          simpa [s, units_mul_self] using this
        · have := (sector_im_pos hz).1 (Or.inr rfl)
          simpa [s, units_mul_self] using this)
    obtain ⟨x, hx⟩ : Z.Nonempty := by
      refine ⟨((0 : I), ⟨min (δ / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩),
        trivial, lt_min (by linarith) one_pos, (min_le_left _ _).trans_lt (by linarith)⟩
    rw [← neg_neg (s (edge d)), units_eq_of_mul_pos (hs1 x hx) (hs0 x hx)]
  -- upper arcs
  have hup : ∀ d : Fin m × ZMod 4, (d.2 = 1 ∨ d.2 = 3) → s (edge d) = -s d := by
    intro d hd
    obtain ⟨hinv, hne, h, hh, h00, h10, hmid, ⟨ε, hε, hεr⟩, ⟨ε', hε', hεr'⟩, -⟩ := hedge d
    have hd' : (edge d).2 = 1 ∨ (edge d).2 = 3 := by
      rcases (show ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) (edge d).2 with
        e | e | e | e
      · have := (hlow (edge d) (Or.inl e)).1
        rw [hinv] at this
        rcases hd with e' | e' <;> rw [e'] at this <;> exact absurd this (by decide)
      · exact Or.inl e
      · have := (hlow (edge d) (Or.inr e)).1
        rw [hinv] at this
        rcases hd with e' | e' <;> rw [e'] at this <;> exact absurd this (by decide)
      · exact Or.inr e
    set j := circ (d.1, true)
    have hA : ContinuousOn (fun t => h t 0) (Icc 0 1) :=
      hh.comp (continuousOn_id.prodMk continuousOn_const) fun t ht =>
        ⟨ht, left_mem_Icc.2 zero_le_one⟩
    let C : Set Y := Subtype.val '' range (β j)
    let D : Set Y := (⋃ j' ∈ ({j}ᶜ : Set (Fin g)), Subtype.val '' range (β j')) ∪ range a
    have hclJ : ∀ j, IsClosed (Subtype.val '' range (β j) : Set Y) := fun j =>
      ((isCompact_range (β j).continuous).image continuous_subtype_val).isClosed
    have hD : IsClosed D := by
      refine ((toFinite _).isClosed_biUnion fun j' _ => hclJ j').union ?_
      rw [show a = fun x => (α x.1 x.2 : Y) from funext ha]
      exact (isCompact_range (continuous_subtype_val.comp (continuous_prod_of_discrete_left.2
        fun i => (α i).continuous))).isClosed
    have hin : ∀ t ∈ Ioo (0 : ℝ) 1, h t 0 ∈ C ∪ D ∧ ¬(h t 0 ∈ C ∧ h t 0 ∈ D) := by
      intro t ht'
      obtain ⟨hab, hnp⟩ := hmid t ht'
      constructor
      · rcases hab with ha' | ⟨⟨j', u⟩, hu⟩
        · exact Or.inr (Or.inr ha')
        · rcases eq_or_ne j' j with rfl | hne'
          · exact Or.inl ⟨_, mem_range_self u, (hb _).symm.trans hu⟩
          · exact Or.inr (Or.inl (mem_biUnion hne' ⟨_, mem_range_self u, (hb _).symm.trans hu⟩))
      · rintro ⟨⟨x, hx, hxe⟩, hD' | ha'⟩
        · obtain ⟨j', hj', y, hy, hye⟩ := mem_iUnion₂.1 hD'
          exact disjoint_left.1 (hβd (Ne.symm hj')) hx
            ((Subtype.ext (hye.trans hxe.symm) : y = x) ▸ hy)
        · exact hnp ((hpt _).2 ⟨ha', hxe ▸ (hrb x).2 ⟨j, hx⟩⟩)
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), h t 0 ∈ C := by
      have hlim : Tendsto (fun t => h t 0) (𝓝[>] 0) (𝓝 (pt d.1)) := by
        rw [← h00]
        exact (hA 0 (left_mem_Icc.2 zero_le_one)).mono_left
          (nhdsWithin_mono _ Ioo_subset_Icc_self |>.trans_eq' (nhdsWithin_Ioo_eq_nhdsGT one_pos))
      have hO : ∀ᶠ y in 𝓝 (pt d.1), ∀ j', j' ≠ j → y ∉ Subtype.val '' range (β j') :=
        eventually_all.2 fun j' => by
          rcases eq_or_ne j' j with rfl | hne'
          · exact Eventually.of_forall fun y h => absurd rfl h
          · refine ((hclJ j').isOpen_compl.eventually_mem ?_).mono fun y hy _ => hy
            rintro ⟨x, hx, hxe⟩
            rw [← hq] at hxe
            exact disjoint_left.1 (hβd hne') (Subtype.ext hxe ▸ hx) (hqmem d.1).2
      filter_upwards [hlim.eventually hO, Ioo_mem_nhdsGT hε] with t ht1 ht2
      obtain ⟨r, hr, hrt⟩ := hεr t ht2
      have hz : (r : ℂ) * Complex.I ^ d.2.val ∈ ball (0 : ℂ) 1 := by
        simp [abs_of_pos hr.1, hr.2]
      have hre : ((r : ℂ) * Complex.I ^ d.2.val).re = 0 := by
        rcases hd with e | e <;> simp [e, show ZMod.val (1 : ZMod 4) = 1 from rfl,
          show ZMod.val (3 : ZMod 4) = 3 from rfl, pow_succ]
      obtain ⟨j', hj'⟩ := (hrb _).1 (((hchart d.1).2.2 _ hz).2.2 hre)
      rcases eq_or_ne j' j with rfl | hne'
      · exact ⟨_, hj', hrt.symm⟩
      · exact absurd ⟨_, hj', hrt.symm⟩ (ht1 j' hne')
    obtain ⟨t₀, ht₀C, ht₀⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
    have hC : ∀ t ∈ Icc (0 : ℝ) 1, h t 0 ∈ C := fun t ht' =>
      arc_mem hA (hclJ j) hD hin ht₀ ht₀C ht'
    -- the parameter along the arc
    choose k hk using fun t : I => show ∃ z, (β j z : Y) = h t 0 from by
      obtain ⟨_, ⟨z, rfl⟩, he⟩ := hC t t.2
      exact ⟨z, he⟩
    have hkc : Continuous k := by
      have he : IsEmbedding fun z => (β j z : Y) :=
        ((continuous_subtype_val.comp (β j).continuous).isClosedEmbedding
          (Subtype.val_injective.comp (hβi j))).isEmbedding
      rw [he.continuous_iff, show (fun z => (β j z : Y)) ∘ k = fun t : I => h t 0 from funext hk]
      exact hA.comp_continuous continuous_subtype_val fun t => t.2
    obtain ⟨L, hL, hL0⟩ := Circle.isCoveringMap_exp.exists_path_lifts ⟨k, hkc⟩ (T d.1) (hβi j
      (Subtype.ext ((hk 0).trans (h00.trans ((hq _).symm.trans
        (congrArg Subtype.val (hT d.1)).symm)))))
    have hLk : ∀ t : I, β j (Circle.exp (L t)) = β j (k t) := fun t =>
      congrArg (β j) (congrFun hL t)
    have hLh : ∀ t : I, (β j (Circle.exp (L t)) : Y) = h t 0 := fun t => by rw [hLk, hk]
    have hL1 : β j (Circle.exp (L 1)) = q (edge d).1 :=
      Subtype.ext ((hLh 1).trans (h10.trans (hq _).symm))
    have hj' : circ ((edge d).1, true) = j := by
      by_contra hne'
      exact disjoint_left.1 (hβd hne') (hqmem _).2 (hL1 ▸ mem_range_self _)
    -- at either end the parameter moves in the direction of the sign
    have hlocal : ∀ (e : Fin m × ZMod 4) (t₁ : I), (e.2 = 1 ∨ e.2 = 3) →
        circ (e.1, true) = j → β j (Circle.exp (L t₁)) = q e.1 →
        ∀ᶠ t in 𝓝 t₁, t ∈ {t : I | (t : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ ∃ r ∈ Ioo (0 : ℝ) 1,
            h t 0 = (((c e.1).symm (r * Complex.I ^ e.2.val) : S) : Y)} →
          0 < ((s e : ℤ) : ℝ) * (L t - L t₁) := by
      intro e t₁ he hej h1
      have h2 := hτall e.1 (L t₁) (by rw [hej]; exact h1)
      filter_upwards [(L.continuous.tendsto t₁).eventually h2] with t ht'
      rintro ⟨htI, r, hr, hrt⟩
      rw [hej] at ht'
      set z := (r : ℂ) * Complex.I ^ e.2.val
      have hz : z ∈ (c e.1).target := by
        rw [(hchart e.1).1]
        simp [z, abs_of_pos hr.1, hr.2]
      have heq : (c e.1).symm z = β j (Circle.exp (L t)) :=
        Subtype.ext (hrt.symm.trans (hLh t).symm)
      have hneL : L t ≠ L t₁ := fun e' => by
        rw [e', h1] at heq
        exact (hmid t htI).2 ⟨e.1, by rw [hrt, heq, hq]⟩
      have h3 := ht'.2 hneL
      rw [← heq, (c e.1).right_inv hz] at h3
      obtain ⟨p, i⟩ := e
      rcases he with rfl | rfl
      · simp [z, show ZMod.val (1 : ZMod 4) = 1 from rfl] at h3
        change 0 < ((τ p : ℤ) : ℝ) * (L t - L t₁)
        exact (mul_pos_iff_of_pos_right hr.1).1 h3
      · simp [z, show ZMod.val (3 : ZMod 4) = 3 from rfl, pow_succ] at h3
        change 0 < (((-τ p : ℤˣ) : ℤ) : ℝ) * (L t - L t₁)
        rw [Units.val_neg, Int.cast_neg]
        nlinarith [hr.1]
    set e₀ : ℝ := ((s d : ℤ) : ℝ)
    have hsq : e₀ * e₀ = 1 := units_mul_self _
    have hne0 : (0 : I) < 1 := zero_lt_one
    have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hne0⟩
    have : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hne0⟩
    -- the parameter avoids those of the crossings inside
    have hav : ∀ (t : I) (u : ℝ), (t : ℝ) ∈ Ioo (0 : ℝ) 1 → (∃ p, β j (Circle.exp u) = q p) →
        L t - u ≠ 0 := fun t u ht' ⟨p, hp⟩ h0 => by
      rw [sub_eq_zero] at h0
      exact (hmid t ht').2 ⟨p, by rw [← hLh, h0, hp, hq]⟩
    let J : Set I := {t | (t : ℝ) ∈ Ioo (0 : ℝ) 1}
    have hJ : IsPreconnected J := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have : (Subtype.val '' J) = Icc 0 1 ∩ Ioo (0 : ℝ) 1 :=
        Subtype.image_preimage_coe (Icc (0 : ℝ) 1) (Ioo 0 1)
      rw [this]
      exact ((convex_Icc _ _).inter (convex_Ioo _ _)).isPreconnected
    have hJ0 : ∀ᶠ t in 𝓝[>] (0 : I), t ∈ J ∧ (t : ℝ) < ε := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((continuous_subtype_val.tendsto' (0 : I) (0 : ℝ) rfl).eventually
          (eventually_lt_nhds (lt_min one_pos hε)))] with t ht1 ht2
      exact ⟨⟨ht1, ht2.trans_le (min_le_left _ _)⟩, ht2.trans_le (min_le_right _ _)⟩
    have hJ1 : ∀ᶠ t in 𝓝[<] (1 : I), t ∈ J ∧ 1 - ε' < (t : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((continuous_subtype_val.tendsto' (1 : I) (1 : ℝ) rfl).eventually
          (eventually_gt_nhds (max_lt one_pos (by linarith : 1 - ε' < 1))))] with t ht1 ht2
      exact ⟨⟨(le_max_left _ _).trans_lt ht2, ht1⟩, (le_max_right _ _).trans_lt ht2⟩
    obtain ⟨t, ⟨htJ, htε⟩, ht0⟩ := (hJ0.and ((hlocal d 0 hd rfl
      (Subtype.ext ((hLh 0).trans (h00.trans (hq _).symm)))).filter_mono nhdsWithin_le_nhds)).exists
    replace ht0 := ht0 ⟨htJ, hεr t ⟨htJ.1, htε⟩⟩
    have hpos : ∀ t' ∈ J, 0 < e₀ * (L t' - L 0) := fun t' ht' =>
      mul_pos_of_isPreconnected hJ (L.continuous.sub continuous_const).continuousOn
        (fun u hu => hav u _ hu ⟨d.1, by rw [hL0]; exact hT d.1⟩) htJ ht' ht0
    obtain ⟨t', ⟨ht'J, ht'ε⟩, ht1⟩ := (hJ1.and ((hlocal (edge d) 1 hd' hj' hL1).filter_mono
      nhdsWithin_le_nhds)).exists
    replace ht1 := ht1 ⟨ht'J, hεr' t' ⟨ht'ε, ht'J.2⟩⟩
    have hle : 0 ≤ e₀ * (L 1 - L 0) :=
      ge_of_tendsto (((continuous_const.mul (L.continuous.sub continuous_const)).tendsto
          (1 : I)).mono_left nhdsWithin_le_nhds) (hJ1.mono fun u hu => (hpos u hu.1).le)
    rcases hle.eq_or_lt with h0 | hlt
    · exfalso
      have h01 : L 1 = L 0 := by
        have := (mul_eq_zero.1 h0.symm).resolve_left (left_ne_zero_of_mul_eq_one hsq)
        linarith
      rw [h01] at ht1 hL1
      have hp : (edge d).1 = d.1 := hqinj (by rw [← hL1, hL0]; exact hT d.1)
      have hse : s (edge d) = s d := units_eq_of_mul_pos ht1 (hpos t' ht'J)
      have hflip : ∀ p, s (p, 3) = -s (p, 1) := fun p => rfl
      apply hne
      refine Prod.ext hp ?_
      obtain ⟨p, i⟩ := d
      rcases hd with rfl | rfl <;> rcases hd' with e | e <;> rw [e]
      · rw [show edge (p, 1) = (p, 3) from Prod.ext hp e, hflip] at hse
        exact absurd hse (by rcases Int.units_eq_one_or (s (p, 1)) with u | u <;> simp [u])
      · rw [show edge (p, 3) = (p, 1) from Prod.ext hp e, hflip] at hse
        exact absurd hse (by rcases Int.units_eq_one_or (s (p, 1)) with u | u <;> simp [u])
    · -- the parameter stays before the end
      rw [units_eq_neg_of_mul_neg (x := L t' - L 1) (e := s (edge d)) (e' := s d) ht1 ?_, neg_neg]
      by_contra hge
      push Not at hge
      have hgt : 0 < e₀ * (L t' - L 1) :=
        lt_of_le_of_ne hge (Ne.symm (mul_ne_zero (left_ne_zero_of_mul_eq_one hsq)
          (hav t' _ ht'J ⟨_, hL1⟩)))
      have hall : ∀ u ∈ J, 0 < e₀ * (L u - L 1) := fun u hu =>
        mul_pos_of_isPreconnected hJ (L.continuous.sub continuous_const).continuousOn
          (fun v hv => hav v _ hv ⟨_, hL1⟩) ht'J hu hgt
      have := ge_of_tendsto (((continuous_const.mul (L.continuous.sub continuous_const)).tendsto
          (0 : I)).mono_left nhdsWithin_le_nhds) (hJ0.mono fun u hu => (hall u hu.1).le)
      change 0 ≤ e₀ * (L 0 - L 1) at this
      linarith
  refine ⟨s, q, ⟨fun d => ?_, hopp⟩, hqinj, hqrange, hqmem, fun p t hpt' => ?_⟩
  · rcases (show ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) d.2 with e | e | e | e
    exacts [(hlow d (Or.inl e)).2, hup d (Or.inl e), (hlow d (Or.inr e)).2, hup d (Or.inr e)]
  -- the height along the upper circle
  have h0 : (0 : ℂ) ∈ (c p).target := (hchart p).1 ▸ mem_ball_self one_pos
  have hz : Tendsto (fun u => c p (β (circ (p, true)) (Circle.exp u))) (𝓝 t) (𝓝 0) := by
    have h1 := ((c p).continuousAt ((c p).map_target h0)).tendsto.comp
      (((β _).continuous.comp Circle.exp.continuous).tendsto' t _ hpt')
    rwa [(c p).right_inv h0] at h1
  filter_upwards [hτall p t hpt', hz.eventually (hκ p)] with u hu hu' hne
  rw [(c p).left_inv hu.1] at hu'
  have h1 := hu.2 hne
  have him : (c p (β (circ (p, true)) (Circle.exp u))).im ≠ 0 := fun e => by simp [e] at h1
  have h2 := mul_pos h1 (hu'.2 him)
  refine ⟨hu'.1, ?_⟩
  show 0 < (((κ p * τ p : ℤˣ) : ℤ) : ℝ) * (u - t) * _
  rw [Units.val_mul, Int.cast_mul]
  exact (mul_pos_iff_of_pos_right (mul_self_pos.2 him)).1 (lt_of_lt_of_eq h2 (by ring))

end Code

end FloerAnalysis.BDC
