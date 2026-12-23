/-
Continuous logarithms on a compact convex planar set with finitely many round holes centred on
the real axis.
-/
import Canon.Lemmas.ContinuousLog.Annulus
import Mathlib.Algebra.BigOperators.Fin

/-!
# Continuous logarithms on a planar domain with holes

Let `K ⊆ ℂ` be compact and convex, and remove from it `g` open discs with real centres `c i`
and radii `r i`, whose closures lie in `K` and whose projections to the real axis are pairwise
disjoint and ordered.  On the remaining set `D`:

* every continuous nowhere vanishing function is `∏ i, (p - c i) ^ d i` times a function with a
  continuous logarithm (`ContinuousLog.exists_zpow_hasLogOn_holes`);
* a product `∏ i, (p - c i) ^ e i` with a continuous logarithm on the `j`-th circle has
  `e j = 0` (`ContinuousLog.eq_zero_of_hasLogOn_prod_zpow_sphere`).

So the nowhere vanishing functions on `D` modulo exponentials form a free abelian group on the
`g` classes of `p - c i`.  The proof cuts `D` along vertical lines between consecutive holes.
-/

open Set Complex Metric

namespace ContinuousLog

/-- A point of the closed disc about a real centre has real part within the radius of the
centre. -/
theorem re_mem_of_mem_closedBall {c r : ℝ} {p : ℂ} (hp : p ∈ closedBall (c : ℂ) r) :
    c - r ≤ p.re ∧ p.re ≤ c + r := by
  rw [mem_closedBall, dist_eq_norm] at hp
  have h := (Complex.abs_re_le_norm (p - c)).trans hp
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- A point of the open disc about a real centre has real part strictly within the radius of
the centre. -/
theorem re_mem_of_mem_ball {c r : ℝ} {p : ℂ} (hp : p ∈ ball (c : ℂ) r) :
    c - r < p.re ∧ p.re < c + r := by
  rw [mem_ball, dist_eq_norm] at hp
  have h := lt_of_le_of_lt (Complex.abs_re_le_norm (p - c)) hp
  rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h
  constructor <;> linarith [h.1, h.2]

/-- A finite family of reals below `b` is below some `τ < b`. -/
theorem exists_between_fin {g : ℕ} (a : Fin g → ℝ) (b : ℝ) (h : ∀ i, a i < b) :
    ∃ τ, (∀ i, a i < τ) ∧ τ < b := by
  classical
  let s : Finset ℝ := insert (b - 1) (Finset.univ.image a)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  have hlt : s.max' hs < b := by
    rw [Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · linarith
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact h i
  refine ⟨(s.max' hs + b) / 2, fun i => ?_, by linarith⟩
  have : a i ≤ s.max' hs :=
    Finset.le_max' s (a i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ i)))
  linarith

/-- **Functions on a planar domain with holes.** Let `K ⊆ ℂ` be compact and convex and let the
closed discs about the real points `c i` with radii `r i > 0` lie in `K`, with
`c i + r i < c j - r j` for `i < j`.  Then every continuous nowhere vanishing function on `K`
minus the open discs becomes, after division by suitable integer powers of the `p - c i`, a
function with a continuous logarithm. -/
theorem exists_zpow_hasLogOn_holes (g : ℕ) : ∀ (K : Set ℂ) (c r : Fin g → ℝ), IsCompact K →
    Convex ℝ K → (∀ i, 0 < r i) → (∀ i, closedBall (c i : ℂ) (r i) ⊆ K) →
    (∀ i j, i < j → c i + r i < c j - r j) → ∀ f : ℂ → ℂ,
    ContinuousOn f (K \ ⋃ i, ball (c i : ℂ) (r i)) →
    (∀ p ∈ K \ ⋃ i, ball (c i : ℂ) (r i), f p ≠ 0) →
    ∃ d : Fin g → ℤ,
      HasLogOn (fun p => f p * ∏ i, (p - c i) ^ (-(d i))) (K \ ⋃ i, ball (c i : ℂ) (r i)) := by
  induction g with
  | zero =>
    intro K c r hK hconv _ _ _ f hf h0
    refine ⟨fun _ => 0, ?_⟩
    have hK' : K \ ⋃ i : Fin 0, ball (c i : ℂ) (r i) = K := by simp
    rw [hK'] at hf h0 ⊢
    exact (hasLogOn_of_isCompact_convex hK hconv hf h0).congr fun p _ => by simp
  | succ g ih =>
    intro K c r hK hconv hr hball hsep f hf h0
    set last : Fin (g + 1) := Fin.last g with hlast
    let c' : Fin g → ℝ := fun i => c i.castSucc
    let r' : Fin g → ℝ := fun i => r i.castSucc
    -- a vertical line between the first `g` holes and the last one
    obtain ⟨τ, hτ1, hτ2⟩ := exists_between_fin (fun i : Fin g => c' i + r' i)
      (c last - r last) fun i => hsep i.castSucc last (Fin.castSucc_lt_last i)
    let K₁ : Set ℂ := K ∩ {p | p.re ≤ τ}
    let K₂ : Set ℂ := K ∩ {p | τ ≤ p.re}
    have hK₁ : IsCompact K₁ := hK.inter_right (isClosed_le Complex.continuous_re continuous_const)
    have hK₂ : IsCompact K₂ := hK.inter_right (isClosed_le continuous_const Complex.continuous_re)
    have hconv₁ : Convex ℝ K₁ := hconv.inter (convex_halfSpace_re_le τ)
    have hconv₂ : Convex ℝ K₂ := hconv.inter (convex_halfSpace_re_ge τ)
    have hball₁ : ∀ i : Fin g, closedBall (c' i : ℂ) (r' i) ⊆ K₁ := fun i p hp =>
      ⟨hball i.castSucc hp, by
        have := (re_mem_of_mem_closedBall hp).2
        have := hτ1 i
        show p.re ≤ τ
        linarith⟩
    have hball₂ : closedBall (c last : ℂ) (r last) ⊆ K₂ := fun p hp =>
      ⟨hball last hp, by
        have := (re_mem_of_mem_closedBall hp).1
        show τ ≤ p.re
        linarith⟩
    set D : Set ℂ := K \ ⋃ i, ball (c i : ℂ) (r i) with hD
    let D₁ : Set ℂ := K₁ \ ⋃ i : Fin g, ball (c' i : ℂ) (r' i)
    let D₂ : Set ℂ := K₂ \ ball (c last : ℂ) (r last)
    have hD₁ : D₁ ⊆ D := by
      rintro p ⟨⟨hpK, hpτ⟩, hp⟩
      refine ⟨hpK, ?_⟩
      rw [mem_iUnion, not_exists] at hp ⊢
      intro i
      induction i using Fin.lastCases with
      | last =>
        intro hpb
        have := (re_mem_of_mem_ball hpb).1
        have hpτ' : p.re ≤ τ := hpτ
        linarith
      | cast j => exact hp j
    have hD₂ : D₂ ⊆ D := by
      rintro p ⟨⟨hpK, hpτ⟩, hp⟩
      refine ⟨hpK, ?_⟩
      rw [mem_iUnion, not_exists]
      intro i
      induction i using Fin.lastCases with
      | last => exact hp
      | cast j =>
        intro hpb
        have := (re_mem_of_mem_ball hpb).2
        have := hτ1 j
        have hpτ' : τ ≤ p.re := hpτ
        simp only [c', r'] at *
        linarith
    have hDsub : D ⊆ D₁ ∪ D₂ := by
      rintro p ⟨hpK, hp⟩
      rw [mem_iUnion, not_exists] at hp
      rcases le_total p.re τ with h | h
      · refine Or.inl ⟨⟨hpK, h⟩, ?_⟩
        rw [mem_iUnion, not_exists]
        exact fun i => hp i.castSucc
      · exact Or.inr ⟨⟨hpK, h⟩, hp last⟩
    have hD₁cl : IsClosed D₁ := hK₁.isClosed.sdiff (isOpen_iUnion fun _ => isOpen_ball)
    have hD₂cl : IsClosed D₂ := hK₂.isClosed.sdiff isOpen_ball
    have hinter : D₁ ∩ D₂ = K₁ ∩ K₂ := by
      apply Subset.antisymm
      · exact fun p hp => ⟨hp.1.1, hp.2.1⟩
      · rintro p ⟨⟨hpK, hp1⟩, ⟨-, hp2⟩⟩
        have hp1' : p.re ≤ τ := hp1
        have hp2' : τ ≤ p.re := hp2
        refine ⟨⟨⟨hpK, hp1⟩, ?_⟩, ⟨⟨hpK, hp2⟩, ?_⟩⟩
        · rw [mem_iUnion, not_exists]
          intro i hpb
          have := (re_mem_of_mem_ball hpb).2
          have := hτ1 i
          simp only [c', r'] at *
          linarith
        · intro hpb
          have := (re_mem_of_mem_ball hpb).1
          linarith
    have hpre : IsPreconnected (D₁ ∩ D₂) := by
      rw [hinter]
      exact (hconv₁.inter hconv₂).isPreconnected
    -- the first `g` holes, by induction
    obtain ⟨d', hd'⟩ := ih K₁ c' r' hK₁ hconv₁ (fun i => hr i.castSucc) hball₁
      (fun i j hij => hsep i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hij)) f
      (hf.mono hD₁) (fun p hp => h0 p (hD₁ hp))
    -- the last hole
    obtain ⟨dl, hdl⟩ := exists_zpow_hasLogOn_annulus hK₂ hconv₂ (hr last) hball₂
      (hf.mono hD₂) (fun p hp => h0 p (hD₂ hp))
    refine ⟨Fin.snoc d' dl, ?_⟩
    have hprod : ∀ p : ℂ, ∏ i : Fin (g + 1), (p - c i) ^ (-(Fin.snoc (α := fun _ => ℤ) d' dl i))
        = (∏ i : Fin g, (p - c' i) ^ (-(d' i))) * (p - c last) ^ (-dl) := by
      intro p
      rw [Fin.prod_univ_castSucc]
      simp [c', hlast]
    -- on the left part the last factor has a logarithm
    have h₁ : HasLogOn (fun p => f p * ∏ i : Fin (g + 1),
        (p - c i) ^ (-(Fin.snoc (α := fun _ => ℤ) d' dl i))) D₁ := by
      have hlastlog : HasLogOn (fun p : ℂ => p - c last) K₁ := by
        refine hasLogOn_of_isCompact_convex hK₁ hconv₁
          (continuous_id.sub continuous_const).continuousOn fun p hp h => ?_
        have hp' : p.re ≤ τ := hp.2
        have h1 : p.re = c last := by
          have := congrArg Complex.re (sub_eq_zero.1 h)
          simpa using this
        have := hr last
        linarith
      refine (hd'.mul ((hlastlog.zpow (-dl)).mono sdiff_subset)).congr fun p _ => ?_
      rw [hprod, mul_assoc]
    -- on the right part the first `g` factors have logarithms
    have h₂ : HasLogOn (fun p => f p * ∏ i : Fin (g + 1),
        (p - c i) ^ (-(Fin.snoc (α := fun _ => ℤ) d' dl i))) D₂ := by
      have hfirst : ∀ i : Fin g, HasLogOn (fun p : ℂ => (p - c' i) ^ (-(d' i))) K₂ := by
        intro i
        refine (hasLogOn_of_isCompact_convex hK₂ hconv₂
          (continuous_id.sub continuous_const).continuousOn fun p hp h => ?_).zpow _
        have hp' : τ ≤ p.re := hp.2
        have h1 : p.re = c' i := by
          have := congrArg Complex.re (sub_eq_zero.1 h)
          simpa using this
        have := hr i.castSucc
        have := hτ1 i
        simp only [c', r'] at *
        linarith
      have hfirst' : HasLogOn (fun p : ℂ => ∏ i : Fin g, (p - c' i) ^ (-(d' i))) K₂ :=
        hasLogOn_prod Finset.univ fun i _ => hfirst i
      refine (hdl.mul (hfirst'.mono sdiff_subset)).congr fun p _ => ?_
      rw [hprod]
      ring
    exact (HasLogOn.union hD₁cl hD₂cl hpre h₁ h₂).mono hDsub

/-- Distinct holes have centres further apart than the sum of their radii. -/
theorem add_lt_abs_sub_of_sep {g : ℕ} {c r : Fin g → ℝ}
    (hsep : ∀ i j, i < j → c i + r i < c j - r j) {i j : Fin g} (hij : i ≠ j) :
    r i + r j < |c i - c j| := by
  rcases lt_or_gt_of_ne hij with h | h
  · have := hsep i j h
    have := neg_le_abs (c i - c j)
    linarith
  · have := hsep j i h
    have := le_abs_self (c i - c j)
    linarith

/-- **Independence of the classes of the holes.** If a product of integer powers of the
`p - c i` has a continuous logarithm on the `j`-th circle, then the `j`-th exponent vanishes. -/
theorem eq_zero_of_hasLogOn_prod_zpow_sphere {g : ℕ} {c r : Fin g → ℝ} (hr : ∀ i, 0 < r i)
    (hsep : ∀ i j, i < j → c i + r i < c j - r j) (e : Fin g → ℤ) (j : Fin g)
    (h : HasLogOn (fun p : ℂ => ∏ i, (p - c i) ^ e i) (sphere (c j : ℂ) (r j))) : e j = 0 := by
  classical
  -- the other factors do not vanish on the closed disc, which is convex
  have hne : ∀ i, i ≠ j → ∀ p ∈ closedBall (c j : ℂ) (r j), p - c i ≠ 0 := by
    intro i hij p hp h0
    have h1 := add_lt_abs_sub_of_sep hsep hij
    have h2 : ‖(c i : ℂ) - c j‖ ≤ r j := by
      rw [mem_closedBall, dist_eq_norm, sub_eq_zero.1 h0] at hp
      exact hp
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
    have := hr i
    linarith
  have hother : HasLogOn (fun p : ℂ => ∏ i ∈ Finset.univ.erase j, (p - c i) ^ (-(e i)))
      (sphere (c j : ℂ) (r j)) := by
    refine hasLogOn_prod _ fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    exact ((hasLogOn_of_isCompact_convex (isCompact_closedBall _ _) (convex_closedBall _ _)
      (continuous_id.sub continuous_const).continuousOn (hne i hij)).zpow _).mono
      sphere_subset_closedBall
  refine eq_zero_of_hasLogOn_zpow_sphere (c := (c j : ℂ)) (hr j) ((h.mul hother).congr ?_)
  intro p hp
  have hp' : p ∈ closedBall (c j : ℂ) (r j) := sphere_subset_closedBall hp
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (p - c i) ^ e i) (Finset.mem_univ j),
    mul_assoc, ← Finset.prod_mul_distrib]
  have : ∏ i ∈ Finset.univ.erase j, (p - c i) ^ e i * (p - c i) ^ (-(e i)) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (hne i hij p hp'))]
  rw [this, mul_one]

end ContinuousLog
