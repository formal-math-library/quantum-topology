/-
Spanning arcs of an annulus and their lifts to the strip.
-/
import Canon.Lemmas.Jordan.PushAcross
import Canon.Lemmas.Skein.Punctured.Planar
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Skein.Punctured.Crossing

/-!
# Spanning arcs

A spanning arc of the closed annulus runs from one circle to the other.  It has a lift to the
strip, and if this lies over more than one unit interval between whole numbers then some spanning
arc disjoint from it has a lift over one unit less: between two translates of the lift a path
crosses the strip by Janiszewski's theorem, and its projection is injective because a path joining
two points one whole number apart could be repeated into a path across every spanning arc.

## Main definitions

* `SkeinStructure.Guts.IsSpanningArc`: spanning arcs.
* `SkeinStructure.Guts.IsTurnLift`: lifts of their angles, counted in turns.

## Main results

* `SkeinStructure.Guts.exists_turnLift`: lifts exist.
* `SkeinStructure.Guts.exists_disjoint_spanning`: the disjoint arc over a shorter interval.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A spanning arc of the closed annulus: an embedded arc from the circle at height zero to the
circle at height one that meets them at its ends only. -/
structure IsSpanningArc (u : C(I, Circle × I)) : Prop where
  isEmbedding : IsEmbedding u
  zero_iff : ∀ s, (u s).2 = 0 ↔ s = 0
  one_iff : ∀ s, (u s).2 = 1 ↔ s = 1

/-- The function `θ` lifts the angle of `u`, counted in turns. -/
def IsTurnLift (u : C(I, Circle × I)) (θ : C(I, ℝ)) : Prop :=
  ∀ s, Circle.exp (2 * Real.pi * θ s) = (u s).1

/-- The angle of an arc lifts. -/
theorem exists_turnLift (u : C(I, Circle × I)) : ∃ θ, IsTurnLift u θ := by
  let g : C(ℝ, Circle) := ⟨fun x => (u (projIcc 0 1 zero_le_one x)).1,
    continuous_fst.comp (u.continuous.comp continuous_projIcc)⟩
  obtain ⟨x₀, hx₀⟩ := Circle.exp_surjective (g 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0 x₀ hx₀
  refine ⟨⟨fun s => F s / (2 * Real.pi), by fun_prop⟩, fun s => ?_⟩
  show Circle.exp (2 * Real.pi * (F s / (2 * Real.pi))) = _
  rw [mul_div_cancel₀ _ (by positivity), show Circle.exp (F s) = g s from congrFun hF s]
  exact congrArg (fun t => (u t).1) (projIcc_val _ s)

/-- Two turn counts have one angle when they differ by a whole number. -/
theorem exp_turn_eq_iff {x y : ℝ} :
    Circle.exp (2 * Real.pi * x) = Circle.exp (2 * Real.pi * y) ↔ ∃ j : ℤ, x = y + j := by
  rw [Circle.exp_eq_exp]
  constructor <;> rintro ⟨j, hj⟩ <;> refine ⟨j, ?_⟩
  · refine mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) ?_
    linear_combination hj
  · rw [hj]
    ring

/-- The point of the lift moved by `j` turns. -/
private def liftPoint (u : C(I, Circle × I)) (θ : C(I, ℝ)) (j : ℤ) (s : I) : ℂ :=
  ⟨θ s + j, (u s).2⟩

private theorem continuous_liftPoint (u : C(I, Circle × I)) (θ : C(I, ℝ)) (j : ℤ) :
    Continuous (liftPoint u θ j) := by
  have : liftPoint u θ j = fun s => (((θ s + j : ℝ)) : ℂ) + ((u s).2 : ℝ) * Complex.I := by
    funext s
    apply Complex.ext <;> simp [liftPoint]
  rw [this]
  fun_prop

/-- Along a horizontal and a vertical detour two points stay connected. -/
private theorem mem_component_detour {S : Set ℂ} {x₀ L : ℝ}
    (h1 : ∀ x ∈ uIcc x₀ L, (⟨x, -1⟩ : ℂ) ∈ S) (h2 : ∀ y ∈ Icc (-1 : ℝ) 2, (⟨L, y⟩ : ℂ) ∈ S)
    (h3 : ∀ x ∈ uIcc x₀ L, (⟨x, 2⟩ : ℂ) ∈ S) :
    (⟨x₀, 2⟩ : ℂ) ∈ connectedComponentIn S ⟨x₀, -1⟩ := by
  have hcx : ∀ y : ℝ, Continuous fun x : ℝ => (⟨x, y⟩ : ℂ) := fun y => by
    simpa [Complex.mk_eq_add_mul_I] using
      (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + y * Complex.I)
  have hcy : Continuous fun y : ℝ => (⟨L, y⟩ : ℂ) := by
    simpa [Complex.mk_eq_add_mul_I] using
      (by fun_prop : Continuous fun y : ℝ => (L : ℂ) + y * Complex.I)
  set A := (fun x : ℝ => (⟨x, -1⟩ : ℂ)) '' uIcc x₀ L
  set B := (fun y : ℝ => (⟨L, y⟩ : ℂ)) '' Icc (-1) 2
  set E := (fun x : ℝ => (⟨x, 2⟩ : ℂ)) '' uIcc x₀ L
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have hM : (2 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hA : IsPreconnected A := isPreconnected_uIcc.image _ (hcx _).continuousOn
  have hB : IsPreconnected B := isPreconnected_Icc.image _ hcy.continuousOn
  have hE : IsPreconnected E := isPreconnected_uIcc.image _ (hcx _).continuousOn
  have hLA : (⟨L, -1⟩ : ℂ) ∈ A := ⟨L, right_mem_uIcc, rfl⟩
  have hLB : (⟨L, -1⟩ : ℂ) ∈ B := ⟨-1, hm, rfl⟩
  have hLB' : (⟨L, 2⟩ : ℂ) ∈ B := ⟨2, hM, rfl⟩
  have hLE : (⟨L, 2⟩ : ℂ) ∈ E := ⟨L, right_mem_uIcc, rfl⟩
  have hconn : IsPreconnected (A ∪ B ∪ E) :=
    (hA.union _ hLA hLB hB).union _ (Or.inr hLB') hLE hE
  refine hconn.subset_connectedComponentIn (Or.inl (Or.inl ⟨x₀, left_mem_uIcc, rfl⟩)) ?_
    (Or.inr ⟨x₀, left_mem_uIcc, rfl⟩)
  rintro w ((⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨x, hx, rfl⟩)
  exacts [h1 x hx, h2 y hy, h3 x hx]

/-- A point of the strip near the origin lies in a large ball. -/
private theorem mem_ball_of_abs {R x y : ℝ} (hx : |x| + 3 < R) (hy : |y| ≤ 2) :
    (⟨x, y⟩ : ℂ) ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  show |x| + |y| < R
  exact (add_le_add le_rfl (hy.trans (by norm_num))).trans_lt hx

/-- A path crossing the strip over an interval, off all translates of a lift. -/
private theorem exists_strip_path {u : C(I, Circle × I)} (hu : IsSpanningArc u) {θ : C(I, ℝ)}
    (hθ : IsTurnLift u θ) {a : ℤ} {n : ℕ} (hn : 1 ≤ n)
    (hr : ∀ s, θ s ∈ Ioo (a : ℝ) (a + n + 1)) :
    ∃ c : ℝ → ℂ, ContinuousOn c (Icc 0 1) ∧ InjOn c (Icc 0 1) ∧ (c 0).im = 0 ∧ (c 1).im = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (c t).re ∈ Ioo (a : ℝ) (a + n) ∧ (c t).im ∈ Icc (0 : ℝ) 1 ∧
        ((c t).im = 0 → t = 0) ∧ ((c t).im = 1 → t = 1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ (j : ℤ) (s : I), c t ≠ liftPoint u θ j s := by
  set k₁ : Set ℂ := ⋃ i : Fin (n + 2), range (liftPoint u θ i)
  set k₂ : Set ℂ := ⋃ i : Fin (n + 2), range (liftPoint u θ (-((i : ℕ) + 1)))
  set R : ℝ := |(a : ℝ)| + 3 * n + 10
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set box₁ : Set ℂ := Icc ((a : ℝ) + n) R ×ℂ Icc 0 1
  set box₂ : Set ℂ := Icc (-R) (a : ℝ) ×ℂ Icc 0 1
  set K₁ : Set ℂ := k₁ ∪ box₁ ∪ sphere 0 R
  set K₂ : Set ℂ := k₂ ∪ box₂ ∪ sphere 0 R
  have hRpos : 0 < R := by positivity
  have hk : ∀ j : ℤ, IsCompact (range (liftPoint u θ j)) := fun j =>
    isCompact_range (continuous_liftPoint u θ j)
  have hK₁ : IsCompact K₁ := ((isCompact_iUnion fun i => hk _).union
    (isCompact_Icc.reProdIm isCompact_Icc)).union (isCompact_sphere _ _)
  have hK₂ : IsCompact K₂ := ((isCompact_iUnion fun i => hk _).union
    (isCompact_Icc.reProdIm isCompact_Icc)).union (isCompact_sphere _ _)
  -- where the translates lie
  have hk₁ : ∀ z ∈ k₁, (a : ℝ) < z.re ∧ z.re < a + 2 * n + 3 ∧ z.im ∈ Icc (0 : ℝ) 1 := by
    rintro z hz
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
    have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have h1 : ((i : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    simp only [liftPoint]
    push_cast
    exact ⟨by linarith [(hr s).1], by linarith [(hr s).2], (u s).2.2⟩
  have hk₂ : ∀ z ∈ k₂, z.re < a + n ∧ (a : ℝ) - n - 3 < z.re ∧ z.im ∈ Icc (0 : ℝ) 1 := by
    rintro z hz
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
    have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have h1 : ((i : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    simp only [liftPoint]
    push_cast
    exact ⟨by linarith [(hr s).2], by linarith [(hr s).1], (u s).2.2⟩
  have habs := abs_le.1 (le_refl |(a : ℝ)|)
  have hball : ∀ x y : ℝ, |y| ≤ 2 → (a : ℝ) - n - 3 ≤ x → x ≤ a + 2 * n + 3 →
      (⟨x, y⟩ : ℂ) ∈ ball (0 : ℂ) R := fun x y hy h1 h2 => by
    refine mem_ball_of_abs ?_ hy
    have : |x| ≤ |(a : ℝ)| + 2 * n + 3 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hinter : K₁ ∩ K₂ = sphere 0 R := by
    refine subset_antisymm ?_ fun z hz => ⟨Or.inr hz, Or.inr hz⟩
    rintro z ⟨(h | h) | h, h'⟩ <;> rcases h' with (h' | h') | h'
    all_goals try assumption
    · exfalso
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
      obtain ⟨i', s', he⟩ := mem_iUnion.1 h'
      obtain ⟨he1, he2⟩ := Complex.ext_iff.1 he
      simp only [liftPoint] at he1 he2
      have hs : s' = s := hu.isEmbedding.injective (Prod.ext (by
        rw [← hθ, ← hθ, exp_turn_eq_iff]
        exact ⟨(i : ℕ) + ((i' : ℕ) + 1), by push_cast at he1 ⊢; linarith⟩) (Subtype.ext he2))
      subst hs
      push_cast at he1
      linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ _), (Nat.cast_nonneg (i' : ℕ) : (0 : ℝ) ≤ _)]
    · exact absurd h'.1.2 (hk₁ z h).1.not_ge
    · exact absurd h.1.1 (hk₂ z h').1.not_ge
    · exact absurd h'.1.2 (not_le.2 (by linarith [h.1.1]))
  -- neither set separates the two points
  set x₀ : ℝ := a + 1 / 2
  have hside : ∀ L : ℝ, (a : ℝ) - 1 ≤ L → L ≤ a + n + 1 → ∀ K : Set ℂ,
      (∀ z ∈ K, z ∉ sphere (0 : ℂ) R → z.im ∈ Icc (0 : ℝ) 1 ∧ z.re ≠ L) →
      (⟨x₀, 2⟩ : ℂ) ∈ connectedComponentIn Kᶜ ⟨x₀, -1⟩ := by
    intro L hL1 hL2 K hK
    have hns : ∀ x y, x ∈ uIcc x₀ L ∨ x = L → |y| ≤ 2 →
        (⟨x, y⟩ : ℂ) ∉ sphere (0 : ℂ) R := by
      intro x y hx hy h
      have hxI : x ∈ Icc ((a : ℝ) - 1) (a + n + 1) := by
        rcases hx with hx | rfl
        · exact uIcc_subset_Icc ⟨by simp only [x₀]; linarith, by simp only [x₀]; linarith⟩
            ⟨hL1, hL2⟩ hx
        · exact ⟨hL1, hL2⟩
      exact (mem_ball_zero_iff.1 (hball x y hy (by linarith [hxI.1]) (by linarith [hxI.2]))).ne
        (mem_sphere_zero_iff_norm.1 h)
    refine mem_component_detour (L := L) (fun x hx h => ?_) (fun y hy h => ?_) fun x hx h => ?_
    · linarith [(hK _ h (hns x _ (Or.inl hx) (by norm_num))).1.1]
    · exact (hK _ h (hns L y (Or.inr rfl)
        (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩))).2 rfl
    · linarith [(hK _ h (hns x _ (Or.inl hx) (by norm_num))).1.2]
  have hb₁ := hside ((a : ℝ) - 1 / 2) (by linarith) (by linarith) K₁ fun z hz hns => by
    rcases hz with (hz | hz) | hz
    · exact ⟨(hk₁ z hz).2.2, ne_of_gt (by linarith [(hk₁ z hz).1])⟩
    · exact ⟨hz.2, ne_of_gt (by linarith [hz.1.1])⟩
    · exact absurd hz hns
  have hb₂ := hside ((a : ℝ) + n + 1 / 2) (by linarith) (by linarith) K₂ fun z hz hns => by
    rcases hz with (hz | hz) | hz
    · exact ⟨(hk₂ z hz).2.2, ne_of_lt (by linarith [(hk₂ z hz).1])⟩
    · exact ⟨hz.2, ne_of_lt (by linarith [hz.1.2])⟩
    · exact absurd hz hns
  have hU : (⟨x₀, 2⟩ : ℂ) ∈ connectedComponentIn (K₁ ∪ K₂)ᶜ ⟨x₀, -1⟩ :=
    Jordan.mem_connectedComponentIn_union hK₁ hK₂
      (hinter ▸ (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 R)) hb₁ hb₂
  set W := connectedComponentIn (K₁ ∪ K₂)ᶜ (⟨x₀, -1⟩ : ℂ)
  have hW0 : (⟨x₀, -1⟩ : ℂ) ∈ W :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hU⟩)
  obtain ⟨L₀, hL₀W, γ, hγc, hγi, rfl, hγ0, hγ1⟩ := Jordan.exists_isArc_subset_of_isOpen
    (hK₁.union hK₂).isClosed.isOpen_compl.connectedComponentIn isPreconnected_connectedComponentIn
    hW0 hU (fun h => by have := congrArg Complex.im h; norm_num at this)
  have hball' : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ < R := by
    intro t ht
    by_contra! hge
    obtain ⟨r, hr', hre⟩ := intermediate_value_Icc ht.1
      ((hγc.norm).mono (Icc_subset_Icc le_rfl ht.2)) (show R ∈ Icc ‖γ 0‖ ‖γ t‖ from ⟨by
        rw [hγ0]
        exact (mem_ball_zero_iff.1 (hball x₀ (-1) (by norm_num) (by simp [x₀]; linarith)
          (by simp [x₀]; linarith))).le, hge⟩)
    exact connectedComponentIn_subset _ _ (hL₀W ⟨r, ⟨hr'.1, hr'.2.trans ht.2⟩, rfl⟩)
      (Or.inl (Or.inr (mem_sphere_zero_iff_norm.2 hre)))
  -- the last time at the bottom and the first time after it at the top
  have him : ContinuousOn (fun t => (γ t).im) (Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn hγc
  set S₀ := Icc (0 : ℝ) 1 ∩ (fun t => (γ t).im) ⁻¹' Iic 0
  have hS₀ : IsCompact S₀ := isCompact_Icc.of_isClosed_subset
    (him.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have h00 : (0 : ℝ) ∈ S₀ := ⟨left_mem_Icc.2 zero_le_one, by simp [hγ0]⟩
  set t₀ := sSup S₀
  have ht₀ : t₀ ∈ S₀ := hS₀.sSup_mem ⟨0, h00⟩
  set S₁ := Icc t₀ 1 ∩ (fun t => (γ t).im) ⁻¹' Ici 1
  have hsub : Icc t₀ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht₀.1.1 le_rfl
  have hS₁ : IsCompact S₁ := isCompact_Icc.of_isClosed_subset
    ((him.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have h11 : (1 : ℝ) ∈ S₁ := ⟨right_mem_Icc.2 ht₀.1.2, by simp [hγ1]⟩
  set t₁ := sInf S₁
  have ht₁ : t₁ ∈ S₁ := hS₁.sInf_mem ⟨1, h11⟩
  have ht01 : t₀ < t₁ := lt_of_le_of_ne ht₁.1.1 fun e => by
    have h1 : (1 : ℝ) ≤ (γ t₁).im := ht₁.2
    have h2 : (γ t₀).im ≤ 0 := ht₀.2
    rw [e] at h2
    linarith
  have hmid : ∀ t ∈ Ioo t₀ t₁, (γ t).im ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    refine ⟨not_le.1 fun h => ?_, not_le.1 fun h => ?_⟩
    · exact (le_csSup hS₀.bddAbove
        ⟨⟨ht₀.1.1.trans ht.1.le, ht.2.le.trans ht₁.1.2⟩, h⟩).not_gt ht.1
    · exact (csInf_le hS₁.bddBelow ⟨⟨ht.1.le, ht.2.le.trans ht₁.1.2⟩, h⟩).not_gt ht.2
  have hbot : (γ t₀).im = 0 := by
    refine le_antisymm ht₀.2 (not_lt.1 fun h => ?_)
    obtain ⟨r, hr', hre⟩ := intermediate_value_Icc ht01.le
      (him.mono (Icc_subset_Icc ht₀.1.1 ht₁.1.2))
      (show (0 : ℝ) ∈ Icc ((γ t₀).im) ((γ t₁).im) from ⟨h.le, zero_le_one.trans ht₁.2⟩)
    have : r ≤ t₀ :=
      le_csSup hS₀.bddAbove ⟨⟨ht₀.1.1.trans hr'.1, hr'.2.trans ht₁.1.2⟩, hre.le⟩
    rw [le_antisymm this hr'.1] at hre
    exact h.ne hre
  have htop : (γ t₁).im = 1 := by
    refine le_antisymm (not_lt.1 fun h => ?_) ht₁.2
    obtain ⟨r, hr', hre⟩ := intermediate_value_Icc ht01.le
      (him.mono (Icc_subset_Icc ht₀.1.1 ht₁.1.2))
      (show (1 : ℝ) ∈ Icc ((γ t₀).im) ((γ t₁).im) from ⟨hbot ▸ zero_le_one, h.le⟩)
    have : t₁ ≤ r := csInf_le hS₁.bddBelow ⟨⟨hr'.1, hr'.2.trans ht₁.1.2⟩, hre.ge⟩
    rw [le_antisymm hr'.2 this] at hre
    exact h.ne' hre
  set ρ : ℝ → ℝ := fun t => t₀ + t * (t₁ - t₀)
  have hρ : ∀ t ∈ Icc (0 : ℝ) 1, ρ t ∈ Icc t₀ t₁ := fun t ht =>
    ⟨by show t₀ ≤ t₀ + _; nlinarith [ht.1], by show t₀ + _ ≤ t₁; nlinarith [ht.2]⟩
  have hρI : MapsTo ρ (Icc 0 1) (Icc 0 1) := fun t ht =>
    Icc_subset_Icc ht₀.1.1 ht₁.1.2 (hρ t ht)
  have hρ0 : ρ 0 = t₀ := by simp [ρ]
  have hρ1 : ρ 1 = t₁ := by simp [ρ]
  have hρmid : ∀ t ∈ Ioo (0 : ℝ) 1, ρ t ∈ Ioo t₀ t₁ := fun t ht =>
    ⟨by show t₀ < t₀ + _; nlinarith [ht.1], by show t₀ + _ < t₁; nlinarith [ht.2]⟩
  refine ⟨γ ∘ ρ, hγc.comp (by fun_prop) hρI, hγi.comp (fun s _ t _ h =>
    mul_right_cancel₀ (sub_pos.2 ht01).ne' (add_left_cancel h)) hρI, by simp [hρ0, hbot],
    by simp [hρ1, htop], fun t ht => ?_, fun t ht j s he => ?_⟩
  · have himt : (γ (ρ t)).im ∈ Icc (0 : ℝ) 1 ∧ ((γ (ρ t)).im = 0 → t = 0) ∧
        ((γ (ρ t)).im = 1 → t = 1) := by
      rcases ht.1.eq_or_lt with rfl | h0
      · simp [hρ0, hbot]
      rcases ht.2.eq_or_lt with rfl | h1
      · simp [hρ1, htop]
      have := hmid _ (hρmid t ⟨h0, h1⟩)
      exact ⟨Ioo_subset_Icc_self this, fun e => absurd e this.1.ne', fun e => absurd e this.2.ne⟩
    refine ⟨?_, himt⟩
    have hnot : γ (ρ t) ∉ K₁ ∪ K₂ :=
      connectedComponentIn_subset _ _ (hL₀W ⟨ρ t, hρI ht, rfl⟩)
    have hre : |(γ (ρ t)).re| < R := (Complex.abs_re_le_norm _).trans_lt (hball' _ (hρI ht))
    rw [abs_lt] at hre
    constructor
    · exact not_le.1 fun h => hnot (Or.inr (Or.inl (Or.inr ⟨⟨hre.1.le, h⟩, himt.1⟩)))
    · exact not_le.1 fun h => hnot (Or.inl (Or.inl (Or.inr ⟨⟨h, hre.2.le⟩, himt.1⟩)))
  · have hnot : γ (ρ t) ∉ K₁ ∪ K₂ :=
      connectedComponentIn_subset _ _ (hL₀W ⟨ρ t, hρI ht, rfl⟩)
    have hre : (γ (ρ t)).re ∈ Ioo (a : ℝ) (a + n) := by
      have hb : |(γ (ρ t)).re| < R := (Complex.abs_re_le_norm _).trans_lt (hball' _ (hρI ht))
      rw [abs_lt] at hb
      have himt : (γ (ρ t)).im ∈ Icc (0 : ℝ) 1 := by rw [show γ (ρ t) = _ from he]; exact (u s).2.2
      exact ⟨not_le.1 fun h => hnot (Or.inr (Or.inl (Or.inr ⟨⟨hb.1.le, h⟩, himt⟩))),
        not_le.1 fun h => hnot (Or.inl (Or.inl (Or.inr ⟨⟨h, hb.2.le⟩, himt⟩)))⟩
    rw [show γ (ρ t) = _ from he] at hre hnot
    simp only [liftPoint] at hre
    have h1 : j < n + 2 := by
      have : (j : ℝ) < ((n + 2 : ℤ) : ℝ) := by push_cast; linarith [hre.2, (hr s).1]
      exact_mod_cast this
    have h2 : -(n + 2 : ℤ) < j := by
      have : ((-(n + 2 : ℤ) : ℤ) : ℝ) < j := by push_cast; linarith [hre.1, (hr s).2]
      exact_mod_cast this
    rcases le_or_gt 0 j with hj | hj
    · exact hnot (Or.inl (Or.inl (Or.inl (mem_iUnion.2
        ⟨⟨j.toNat, by omega⟩, s, by simp [liftPoint, Int.toNat_of_nonneg hj]⟩))))
    · obtain ⟨i, hi⟩ : ∃ i : ℕ, j = -((i : ℤ) + 1) := ⟨(-j - 1).toNat, by omega⟩
      subst hi
      exact hnot (Or.inr (Or.inl (Or.inl (mem_iUnion.2 ⟨⟨i, by omega⟩, s, rfl⟩))))

/-- **A disjoint arc over a shorter interval.** -/
theorem exists_disjoint_spanning {u : C(I, Circle × I)} (hu : IsSpanningArc u) {θ : C(I, ℝ)}
    (hθ : IsTurnLift u θ) {a : ℤ} {n : ℕ} (hn : 1 ≤ n)
    (hr : ∀ s, θ s ∈ Ioo (a : ℝ) (a + n + 1)) :
    ∃ (v : C(I, Circle × I)) (φ : C(I, ℝ)), IsSpanningArc v ∧ IsTurnLift v φ ∧
      Disjoint (range u) (range v) ∧ ∀ s, φ s ∈ Ioo (a : ℝ) (a + n) := by
  obtain ⟨c, hcc, hci, hc0, hc1, hc, hcu⟩ := exists_strip_path hu hθ hn hr
  have hcI : Continuous fun s : I => c s := hcc.comp_continuous continuous_subtype_val fun s => s.2
  let φ : C(I, ℝ) := ⟨fun s => (c s).re, Complex.continuous_re.comp hcI⟩
  let v : C(I, Circle × I) := ⟨fun s => (Circle.exp (2 * Real.pi * φ s),
    projIcc 0 1 zero_le_one (c s).im),
    (Circle.exp.continuous.comp (continuous_const.mul φ.continuous)).prodMk
      (continuous_projIcc.comp (Complex.continuous_im.comp hcI))⟩
  have hv2 : ∀ s : I, ((v s).2 : ℝ) = (c s).im := fun s =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one (hc s s.2).2.1)
  refine ⟨v, φ, ⟨v.continuous.isClosedEmbedding ?_ |>.isEmbedding, fun s => ?_, fun s => ?_⟩,
    fun s => rfl, ?_, fun s => (hc s s.2).1⟩
  · -- injective, as two points a whole number of turns apart would repeat into a crossing
    intro s t hst
    obtain ⟨j, hj⟩ := exp_turn_eq_iff.1 (congrArg Prod.fst hst)
    have him : (c s).im = (c t).im := by rw [← hv2, ← hv2, hst]
    by_cases hj0 : j = 0
    · exact Subtype.ext (hci s.2 t.2 (Complex.ext (by simpa [φ, hj0] using hj) him))
    exfalso
    wlog hjpos : 0 < j generalizing s t j
    · exact this hst.symm (-j) (by push_cast; linarith) him.symm (neg_ne_zero.2 hj0) (by omega)
    let ρ : ℝ → ℝ := fun r => (t : ℝ) + r * ((s : ℝ) - t)
    have hρ : MapsTo ρ (Icc 0 1) (Icc 0 1) := fun r hr =>
      ⟨by show 0 ≤ (t : ℝ) + _; nlinarith [hr.1, hr.2, s.2.1, t.2.1],
        by show (t : ℝ) + _ ≤ 1; nlinarith [hr.1, hr.2, s.2.2, t.2.2]⟩
    let g : ℝ → ℂ := fun r => c (ρ r) - ((r * j : ℝ) : ℂ)
    have hgc : ContinuousOn g (Icc 0 1) := (hcc.comp (by fun_prop) hρ).sub (by fun_prop)
    have hρ0 : ρ 0 = t := by simp [ρ]
    have hρ1 : ρ 1 = s := by simp [ρ]
    have hg01 : g 0 = g 1 := by
      apply Complex.ext <;> simp only [g, hρ0, hρ1]
      · simp
        exact eq_sub_iff_add_eq.2 (show (c s).re = (c t).re + j from hj).symm
      · simp [him]
    have hgcont : Continuous (g ∘ Int.fract) := hgc.comp_fract'' hg01
    let p : ℝ → ℂ := fun r => g (Int.fract r) + ((r * j : ℝ) : ℂ)
    have hp : Continuous p := hgcont.add (by fun_prop)
    have hfr : ∀ r, Int.fract r ∈ Icc (0 : ℝ) 1 := fun r =>
      ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩
    have hpim : ∀ r, (p r).im ∈ Icc (0 : ℝ) 1 := fun r => by
      simpa [p, g] using (hc _ (hρ (hfr r))).2.1
    have hpu : ∀ r s', p r ≠ liftPoint u θ 0 s' := fun r s' h => by
      refine hcu _ (hρ (hfr r)) (-(⌊r⌋ * j)) s' ?_
      have e : r * j = Int.fract r * j + (⌊r⌋ : ℝ) * j := by
        rw [← add_mul, Int.fract_add_floor]
      obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
      apply Complex.ext
      · simp [p, g, liftPoint] at h1 ⊢
        linarith
      · simpa [p, g, liftPoint] using h2
    -- far enough on both sides the repetition passes the whole lift
    have hpre : ∀ M : ℕ, (p (-(M : ℝ))).re = (c t).re - M * j ∧ (p M).re = (c t).re + M * j := by
      intro M
      have h1 : Int.fract (-(M : ℝ)) = 0 := by
        rw [show (-(M : ℝ)) = ((-(M : ℤ) : ℤ) : ℝ) by simp, Int.fract_intCast]
      simp [p, g, hρ0, h1]
      exact rfl
    set M : ℕ := 2 * n + 2
    obtain ⟨hl, hrr⟩ := hpre M
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjpos
    have ht' := (hc t t.2).1
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    let P' : ℝ → ℝ × ℝ := fun r =>
      ((p (-(M : ℝ) + r * (2 * M))).re, (p (-(M : ℝ) + r * (2 * M))).im)
    let Q' : ℝ → ℝ × ℝ := fun r =>
      ((liftPoint u θ 0 (projIcc 0 1 zero_le_one r)).re,
        (liftPoint u θ 0 (projIcc 0 1 zero_le_one r)).im)
    have hMj : (2 * n + 2 : ℝ) ≤ M * j := by
      have : (M : ℝ) = 2 * n + 2 := by simp [M]
      nlinarith
    have hx : ∀ r ∈ Icc (0 : ℝ) 1, (P' 0).1 ≤ (Q' r).1 ∧ (Q' r).1 ≤ (P' 1).1 := fun r _ => by
      have := hr (projIcc 0 1 zero_le_one r)
      have e1 : (-(M : ℝ) + 0 * (2 * M)) = -(M : ℝ) := by ring
      have e2 : (-(M : ℝ) + 1 * (2 * M)) = (M : ℝ) := by ring
      simp only [P', Q', e1, e2, hl, hrr, liftPoint, Int.cast_zero, add_zero]
      constructor <;> linarith [this.1, this.2, ht'.1, ht'.2]
    have hy : ∀ r ∈ Icc (0 : ℝ) 1, (Q' 0).2 ≤ (P' r).2 ∧ (P' r).2 ≤ (Q' 1).2 := fun r _ => by
      simpa [P', Q', liftPoint, (hu.zero_iff 0).2 rfl, (hu.one_iff 1).2 rfl] using
        hpim (-(M : ℝ) + r * (2 * M))
    obtain ⟨r, -, r', -, hrr'⟩ := Skein.Punctured.exists_eq_of_crossing (p := P') (q := Q')
      (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by
        have := continuous_liftPoint u θ 0
        fun_prop)) hx hy
    exact hpu _ _ (Complex.ext (Prod.mk.inj hrr').1 (Prod.mk.inj hrr').2)
  · rw [← Subtype.coe_inj, hv2]
    exact ⟨fun e => Subtype.ext ((hc s s.2).2.2.1 e), fun e => by simp [e, hc0]⟩
  · rw [← Subtype.coe_inj, hv2]
    exact ⟨fun e => Subtype.ext ((hc s s.2).2.2.2 e), fun e => by simp [e, hc1]⟩
  · rw [disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    obtain ⟨j, hj⟩ := exp_turn_eq_iff.1
      ((congrArg Prod.fst ht).trans (hθ s).symm)
    refine hcu t t.2 j s (Complex.ext hj ?_)
    rw [← hv2, ht]
    rfl

end SkeinStructure.Guts

end
