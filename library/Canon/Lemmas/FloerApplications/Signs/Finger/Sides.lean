/-
The regions of a small translate away from a tangency of the cores.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Boxes
import Mathlib.Data.Real.Sign

/-!
# Regions beside a tangency

Push the cores of bands by small negative multiples of the waves.  A set `A` meets the cores in
boxes and touches one of them from the side of the wave in a window.  Points off the thin bands
that one region of `A` and the pushed circles joins are joined without them and the cores, or lie
in the two regions left and right of the tangency: the push opens a neck between these two only.

## Main results

* `FarFloer.Signs.eventually_connectedComponentIn_cases`: the comparison of regions.
-/

noncomputable section

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : Type*}
  [Finite n]

/-- A product with a fixed real is positive exactly for one sign. -/
theorem sign_eq_of_mul_pos {a b : ℝ} (h : 0 < a * b) : Real.sign a = Real.sign b := by
  rcases mul_pos_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb]
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb]

/-- The sign times a positive number has the sign. -/
theorem sign_mul_mul_pos {a t : ℝ} (ha : a ≠ 0) (ht : 0 < t) : 0 < t * Real.sign a * a := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [Real.sign_of_neg h]; nlinarith
  · rw [Real.sign_of_pos h]; nlinarith

/-- An angle at distance more than `c` from the translates of `v` stays so nearby. -/
theorem eventually_forall_lt_abs {u c v : ℝ} (y : ℝ) {P : ℤ → Prop}
    (h : ∀ l, P l → c < |u + l * (2 * π) - v|) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 (u, y), ∀ l, P l → c < |x.1 + l * (2 * π) - v| := by
  have hF : {l : ℤ | |u + l * (2 * π) - v| ≤ c + 1}.Finite := by
    refine (Set.finite_Icc (-⌈|u - v| + |c| + 1⌉) ⌈|u - v| + |c| + 1⌉).subset fun l hl => ?_
    have hl' : |(l : ℝ)| ≤ |u - v| + |c| + 1 := by
      have h1 : |(l : ℝ) * (2 * π)| ≤ |u + l * (2 * π) - v| + |u - v| := by
        calc |(l : ℝ) * (2 * π)| = |(u + l * (2 * π) - v) - (u - v)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h1
      nlinarith [show |u + l * (2 * π) - v| ≤ c + 1 from hl, Real.two_le_pi, le_abs_self c,
        abs_nonneg (l : ℝ)]
    have := (abs_le.1 (hl'.trans (Int.le_ceil _)))
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hnear : ∀ᶠ x : ℝ × ℝ in 𝓝 (u, y), |x.1 - u| < 1 :=
    (show Continuous fun x : ℝ × ℝ => |x.1 - u| by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simp)
  have hfin : ∀ᶠ x : ℝ × ℝ in 𝓝 (u, y), ∀ l ∈ {l : ℤ | |u + l * (2 * π) - v| ≤ c + 1},
      P l → c < |x.1 + l * (2 * π) - v| := by
    refine hF.eventually_all.2 fun l _ => ?_
    by_cases hP : P l
    · exact (continuousAt_const.eventually_lt (show Continuous fun x : ℝ × ℝ =>
        |x.1 + l * (2 * π) - v| by fun_prop).continuousAt (h l hP)).mono fun x hx _ => hx
    · exact Eventually.of_forall fun x hx => absurd hx hP
  filter_upwards [hnear, hfin] with x hx1 hx2 l hP
  by_cases hl : |u + l * (2 * π) - v| ≤ c + 1
  · exact hx2 l hl hP
  · have : |u + l * (2 * π) - v| ≤ |x.1 + l * (2 * π) - v| + |x.1 - u| := by
      calc |u + l * (2 * π) - v| = |(x.1 + l * (2 * π) - v) - (x.1 - u)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    linarith [not_le.1 hl]

/-- Two translates of an interval shorter than a turn do not meet. -/
theorem eventually_forall_lt_abs_of_le {u c v y : ℝ} (hc : c < π) {l : ℤ}
    (h : |u + l * (2 * π) - v| ≤ c) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 (u, y), c < |x.1 + l * (2 * π) - v| →
      ∀ m : ℤ, c < |x.1 + m * (2 * π) - v| := by
  refine (eventually_forall_lt_abs y (P := fun m => m ≠ l) fun m hm => ?_).mono fun x hx hxl m =>
    if e : m = l then e ▸ hxl else hx m e
  have h1 : (1 : ℝ) ≤ |((m - l : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hm)
  have h2 : |((m - l : ℤ) : ℝ) * (2 * π)| ≤ |u + m * (2 * π) - v| + |u + l * (2 * π) - v| := by
    calc |((m - l : ℤ) : ℝ) * (2 * π)|
        = |(u + m * (2 * π) - v) - (u + l * (2 * π) - v)| := by push_cast; ring_nf
      _ ≤ _ := abs_sub _ _
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2
  nlinarith [Real.pi_pos]

/-- **The regions after the push.** -/
theorem eventually_connectedComponentIn_cases {K : Set S} {G : n → ℝ × ℝ → S} {h : n → ℝ → ℝ}
    (hG : IsBandFamily K G) (hh : ∀ i, Continuous (h i)) (hhp : ∀ i, Periodic (h i) (2 * π))
    {A : Set S} (hA : IsClosed A) {X : Set S} (hX : X.Finite) {I : S → n} {v η : S → ℝ}
    {g : S → ℝ → ℝ} {τ : ℝ} (hbox : ∀ p ∈ X, IsBandBox A (G (I p)) (v p) (η p) τ (g p))
    (hside : ∀ p ∈ X, ∀ u, |u - v p| ≤ η p → 0 < h (I p) u * h (I p) (v p))
    {i₀ : n} {u₀ r : ℝ} {q : ℝ → ℝ} (hr : 0 < r ∧ r < π) (hτ : 0 < τ ∧ τ < 1)
    (hqc : ContinuousOn q (Icc (u₀ - r) (u₀ + r))) (hq₀ : q u₀ = 0)
    (hsq : ∀ u y, |u - u₀| ≤ r → |y| ≤ τ → (G i₀ (u, y) ∈ A ↔ y = q u))
    (hq : ∀ u, |u - u₀| ≤ r → u ≠ u₀ → 0 < q u * h i₀ u₀)
    (hh₀ : ∀ u, |u - u₀| ≤ r → 0 < h i₀ u * h i₀ u₀)
    (hd : ∀ p ∈ X, ∀ p' ∈ X, ∀ x x' : ℝ × ℝ, |x.1 - v p| ≤ η p → |x.2| ≤ τ →
      |x'.1 - v p'| ≤ η p' → |x'.2| ≤ τ → G (I p) x = G (I p') x' → p = p')
    (hd₀ : ∀ p ∈ X, ∀ x x' : ℝ × ℝ, |x.1 - v p| ≤ η p → |x.2| ≤ τ →
      |x'.1 - u₀| ≤ r → |x'.2| ≤ τ → G (I p) x ≠ G i₀ x')
    (hcover : ∀ i u y, |y| ≤ τ → G i (u, y) ∈ A →
      (∃ p ∈ X, i = I p ∧ ∃ l : ℤ, |u + l * (2 * π) - v p| < η p) ∨
        (i = i₀ ∧ ∃ l : ℤ, |u + l * (2 * π) - u₀| < r)) :
    ∀ᶠ k in 𝓝 (0 : ℝ), 0 < k →
      ∀ x ∈ univ \ (A ∪ ⋃ i, range (bandGraph G h (-k) i)),
      ∀ y ∈ connectedComponentIn (univ \ (A ∪ ⋃ i, range (bandGraph G h (-k) i))) x,
      (∀ i u t, |t| < τ → G i (u, t) ≠ x) → (∀ i u t, |t| < τ → G i (u, t) ≠ y) →
      y ∈ connectedComponentIn (univ \ (A ∪ ⋃ i, range fun w => G i (w, 0))) x ∨
        ∀ z ∈ ({x, y} : Set S), z ∈
          connectedComponentIn (univ \ (A ∪ ⋃ i, range fun w => G i (w, 0)))
              (G i₀ (u₀ - r, τ * Real.sign (h i₀ u₀))) ∪
            connectedComponentIn (univ \ (A ∪ ⋃ i, range fun w => G i (w, 0)))
              (G i₀ (u₀ + r, τ * Real.sign (h i₀ u₀))) := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set B : Set S := ⋃ i, range fun w => G i (w, 0) with hB
  set T₀ : Set S := univ \ (A ∪ B) with hT₀
  have hBc : IsClosed B := isClosed_iUnion_of_finite fun i => (isCompact_range_of_periodic
    (γ := fun w => G i (w, 0)) ((hG.isBand i).contMDiff.continuous.comp (by fun_prop))
    fun w => (hG.isBand i).periodic w 0).isClosed
  have hT₀o : IsOpen T₀ := isOpen_univ.sdiff (hA.union hBc)
  have h00 : h i₀ u₀ ≠ 0 := fun h0 => by
    have := hh₀ u₀ (by simpa using hr.1.le)
    simp [h0] at this
  set PL := connectedComponentIn T₀ (G i₀ (u₀ - r, τ * Real.sign (h i₀ u₀))) with hPL
  set PR := connectedComponentIn T₀ (G i₀ (u₀ + r, τ * Real.sign (h i₀ u₀))) with hPR
  -- the regions with the two at the tangency taken as one
  set M : S → Set S := fun z => if z ∈ PL ∪ PR then PL ∪ PR else connectedComponentIn T₀ z
    with hM
  have hMeq : ∀ {z z'}, z' ∈ connectedComponentIn T₀ z → M z' = M z := fun {z z'} hz' => by
    have e := connectedComponentIn_eq hz'
    have hiff : ∀ w, (z' ∈ connectedComponentIn T₀ w ↔ z ∈ connectedComponentIn T₀ w) := fun w =>
      ⟨fun hm => by
        rw [connectedComponentIn_eq hm, ← e]
        exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z', hz'⟩),
      fun hm => connectedComponentIn_eq hm ▸ hz'⟩
    simp only [hM, mem_union, hPL, hPR, hiff, e]
  have hjoin : ∀ {Z : Set S}, IsPreconnected Z → Z ⊆ T₀ → ∀ {z z'}, z ∈ Z → z' ∈ Z →
      M z' = M z := fun {Z} hZ hZT {z z'} hz hz' => hMeq
        (IsPreconnected.subset_connectedComponentIn hZ hz hZT hz')
  -- points of the bands off the cores
  have hoff : ∀ {i : n} {u y : ℝ}, |y| < 1 → y ≠ 0 → G i (u, y) ∉ A → G i (u, y) ∈ T₀ := by
    intro i u y hy hy0 hnA
    refine ⟨mem_univ _, fun hm => hm.elim hnA fun hm => ?_⟩
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 hm
    obtain rfl := hG.eq_of_apply_eq j i (w, 0) (u, y) (by simp) hy hw
    exact hy0 ((hG.isBand j).injective (w, 0) (u, y) (by simp) hy hw).1.symm
  -- the point over the core on the side of the wave
  set P : n → ℝ → S := fun i u => G i (u, τ * Real.sign (h i u)) with hP
  have hPper : ∀ i u (l : ℤ), P i (u + l * (2 * π)) = P i u := fun i u l => by
    simp only [hP, (hhp i).int_mul l u]
    exact (hG.isBand i).periodic_int l _ _
  set strip : ℝ → n → ℝ → ℝ → Prop := fun k i u y =>
    h i u ≠ 0 ∧ ∃ t ∈ Ico (0 : ℝ) 1, y = -(t * (k * h i u)) with hstrip
  have hsmall : ∀ᶠ k in 𝓝 (0 : ℝ), ∀ i u, |k * h i u| < τ :=
    eventually_all.2 fun i => eventually_abs_mul_lt (hh i) (hhp i) hτ.1
  filter_upwards [hsmall] with k hks hk
  set Bk : Set S := ⋃ i, range (bandGraph G h (-k) i) with hBk
  set T : Set S := univ \ (A ∪ Bk) with hT
  have hBkc : IsClosed Bk := isClosed_iUnion_of_finite fun i => (isCompact_range_of_periodic
    (γ := bandGraph G h (-k) i) ((hG.isBand i).contMDiff.continuous.comp
      (continuous_id.prodMk (continuous_const.mul (hh i))))
    fun θ => by
      simp only [bandGraph, hhp i θ]
      exact (hG.isBand i).periodic θ _).isClosed
  have hTo : IsOpen T := isOpen_univ.sdiff (hA.union hBkc)
  have hstripy : ∀ {i u y}, strip k i u y → |y| < τ := fun {i u y} ⟨_, t, ht, hy⟩ => by
    rw [hy, abs_neg, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans_lt (hks i u)
  have hstripper : ∀ {i u y} (l : ℤ), strip k i (u + l * (2 * π)) y ↔ strip k i u y :=
    fun {i u y} l => by simp only [hstrip, (hhp i).int_mul l u]
  set Sig : Set S := {z | ∃ i u y, strip k i u y ∧ G i (u, y) = z} with hSig
  -- what a band point says about the boxes
  have hinbox : ∀ {p} {P' : ℝ → ℝ → Prop} {i u y}, |y| < 1 →
      ((∃ x : ℝ × ℝ, (|x.1 - v p| ≤ η p ∧ |x.2| ≤ τ ∧ P' x.1 x.2) ∧ G (I p) x = G i (u, y)) ↔
        i = I p ∧ |y| ≤ τ ∧ ∃ l : ℤ, |u + l * (2 * π) - v p| ≤ η p ∧ P' (u + l * (2 * π)) y) := by
    intro p P' i u y hy
    constructor
    · rintro ⟨x, ⟨hx1, hx2, hx3⟩, hxe⟩
      obtain rfl := hG.eq_of_apply_eq (I p) i x (u, y) (hx2.trans_lt hτ.2) hy hxe
      obtain ⟨e, l, hl⟩ := (hG.isBand (I p)).injective x (u, y) (hx2.trans_lt hτ.2) hy hxe
      simp only at e hl
      have he : u + (l : ℝ) * (2 * π) = x.1 := by linarith
      exact ⟨rfl, e ▸ hx2, l, by rw [he]; exact hx1, by rw [he, ← e]; exact hx3⟩
    · rintro ⟨rfl, hyτ, l, hl, hl'⟩
      exact ⟨(u + l * (2 * π), y), ⟨hl, hyτ, hl'⟩, (hG.isBand (I p)).periodic_int l _ _⟩
  set Bm : S → Set S := fun p => {z | ∃ x : ℝ × ℝ,
    (|x.1 - v p| ≤ η p ∧ |x.2| ≤ τ ∧ x.1 < g p x.2) ∧ G (I p) x = z} with hBm
  set Bp : S → Set S := fun p => {z | ∃ x : ℝ × ℝ,
    (|x.1 - v p| ≤ η p ∧ |x.2| ≤ τ ∧ g p x.2 < x.1) ∧ G (I p) x = z} with hBp
  set Bs : Set S := {z | ∃ x : ℝ × ℝ, (|x.1 - u₀| ≤ r ∧ |x.2| ≤ τ) ∧ G i₀ x = z} with hBs
  set E : S → ℝ → S := fun p e => P (I p) (v p + e * η p) with hE
  -- the label of a region
  set L : S → Set S := fun z =>
    if hz : z ∈ Sig then
      if z ∈ Bs then PL ∪ PR
      else if hm : ∃ p ∈ X, z ∈ Bm p then M (E hm.choose (-1))
      else if hp : ∃ p ∈ X, z ∈ Bp p then M (E hp.choose 1)
      else M (P hz.choose hz.choose_spec.choose)
    else M z with hL
  have hLbox : ∀ {z p}, z ∈ Sig → p ∈ X →
      (z ∈ Bm p → L z = M (E p (-1))) ∧ (z ∈ Bp p → L z = M (E p 1)) := by
    intro z p hz hp
    constructor
    · intro hm
      obtain ⟨x, ⟨hx1, hx2, -⟩, hxe⟩ := id hm
      have hns : z ∉ Bs := by
        rintro ⟨x', ⟨hx1', hx2'⟩, hxe'⟩
        exact hd₀ p hp x x' hx1 hx2 hx1' hx2' (hxe.trans hxe'.symm)
      have hex : ∃ p ∈ X, z ∈ Bm p := ⟨p, hp, hm⟩
      obtain ⟨hp', x', ⟨hx1', hx2', -⟩, hxe'⟩ := hex.choose_spec
      have e : hex.choose = p := hd _ hp' p hp x' x hx1' hx2' hx1 hx2 (hxe'.trans hxe.symm)
      simp only [hL, dif_pos hz, if_neg hns, dif_pos hex, e]
    · intro hm
      obtain ⟨x, ⟨hx1, hx2, hx3⟩, hxe⟩ := id hm
      have hns : z ∉ Bs := by
        rintro ⟨x', ⟨hx1', hx2'⟩, hxe'⟩
        exact hd₀ p hp x x' hx1 hx2 hx1' hx2' (hxe.trans hxe'.symm)
      have hnm : ¬ ∃ p ∈ X, z ∈ Bm p := by
        rintro ⟨p', hp', x', ⟨hx1', hx2', hx3'⟩, hxe'⟩
        obtain rfl := hd p' hp' p hp x' x hx1' hx2' hx1 hx2 (hxe'.trans hxe.symm)
        have := (hG.isBand (I p')).eq_of_abs_lt (hx2'.trans_lt hτ.2) (hx2.trans_lt hτ.2)
          (hxe'.trans hxe.symm) (by
            have := (hbox p' hp').width.2
            obtain ⟨a1, a2⟩ := abs_le.1 hx1
            obtain ⟨b1, b2⟩ := abs_le.1 hx1'
            rw [abs_lt]
            constructor <;> linarith)
        subst this
        exact lt_asymm hx3 hx3'
      have hex : ∃ p ∈ X, z ∈ Bp p := ⟨p, hp, hm⟩
      obtain ⟨hp', x', ⟨hx1', hx2', -⟩, hxe'⟩ := hex.choose_spec
      have e : hex.choose = p := hd _ hp' p hp x' x hx1' hx2' hx1 hx2 (hxe'.trans hxe.symm)
      simp only [hL, dif_pos hz, if_neg hns, dif_neg hnm, dif_pos hex, e]
  have hLout : ∀ {i u y}, strip k i u y →
      (∀ p ∈ X, I p = i → ∀ l : ℤ, η p < |u + l * (2 * π) - v p|) →
      (i₀ = i → ∀ l : ℤ, r < |u + l * (2 * π) - u₀|) → L (G i (u, y)) = M (P i u) := by
    intro i u y hs hout hout₀
    have hy1 : |y| < 1 := (hstripy hs).trans hτ.2
    have hz : G i (u, y) ∈ Sig := ⟨i, u, y, hs, rfl⟩
    have hns : G i (u, y) ∉ Bs := fun ⟨x, ⟨hx1, hx2⟩, hxe⟩ => by
      obtain rfl := hG.eq_of_apply_eq i₀ i x (u, y) (hx2.trans_lt hτ.2) hy1 hxe
      obtain ⟨-, l, hl⟩ := (hG.isBand i₀).injective x (u, y) (hx2.trans_lt hτ.2) hy1 hxe
      refine (hout₀ rfl l).not_ge ?_
      simp only at hl
      rwa [show u + (l : ℝ) * (2 * π) - u₀ = x.1 - u₀ by linarith]
    have hnone : ∀ {P' : ℝ → ℝ → Prop} {p}, p ∈ X → ¬ ∃ x : ℝ × ℝ,
        (|x.1 - v p| ≤ η p ∧ |x.2| ≤ τ ∧ P' x.1 x.2) ∧ G (I p) x = G i (u, y) := fun hp hex => by
      obtain ⟨e, -, l, hl, -⟩ := (hinbox hy1).1 hex
      exact (hout _ hp e.symm l).not_ge hl
    simp only [hL, dif_pos hz, if_neg hns,
      dif_neg (fun ⟨p, hp, hm⟩ => hnone (P' := fun a b => a < g p b) hp hm :
        ¬ ∃ p ∈ X, G i (u, y) ∈ Bm p),
      dif_neg (fun ⟨p, hp, hm⟩ => hnone (P' := fun a b => g p b < a) hp hm :
        ¬ ∃ p ∈ X, G i (u, y) ∈ Bp p)]
    have haux : ∀ (j : n) (u' y' : ℝ), strip k j u' y' → G j (u', y') = G i (u, y) →
        M (P j u') = M (P i u) := by
      intro j u' y' hs' he'
      have hy1' : |y'| < 1 := (hstripy hs').trans hτ.2
      obtain rfl := hG.eq_of_apply_eq j i (u', y') (u, y) hy1' hy1 he'
      obtain ⟨-, l, hl⟩ := (hG.isBand j).injective (u', y') (u, y) hy1' hy1 he'
      simp only at hl
      rw [show u' = u + l * (2 * π) by linarith, hPper]
    obtain ⟨y', hs', he'⟩ := hz.choose_spec.choose_spec
    exact haux _ _ y' hs' he'
  -- the values over the core off the boxes
  have hfree : ∀ {i u}, (∀ p ∈ X, I p = i → ∀ l : ℤ, η p ≤ |u + l * (2 * π) - v p|) →
      (i₀ = i → ∀ l : ℤ, r ≤ |u + l * (2 * π) - u₀|) → ∀ y, |y| ≤ τ → G i (u, y) ∉ A :=
    fun hout hout₀ y hy hmem => by
      rcases hcover _ _ y hy hmem with ⟨p, hp, rfl, l, hl⟩ | ⟨rfl, l, hl⟩
      · exact (hout p hp rfl l).not_gt hl
      · exact (hout₀ rfl l).not_gt hl
  have hτ1 : ∀ {i : n} {u : ℝ}, h i u ≠ 0 → |τ * Real.sign (h i u)| = τ ∧
      τ * Real.sign (h i u) ≠ 0 := fun {i u} hne => by
    rcases lt_or_gt_of_ne hne with h' | h'
    · rw [Real.sign_of_neg h']; simp [abs_of_pos hτ.1, hτ.1.ne']
    · rw [Real.sign_of_pos h']; simp [abs_of_pos hτ.1, hτ.1.ne']
  -- a short vertical segment on the side of the wave
  have hvert : ∀ {i u y}, h i u ≠ 0 → |y| ≤ τ → 0 < y * h i u →
      (∀ y', |y'| ≤ τ → 0 < y' * h i u → G i (u, y') ∉ A) →
      M (G i (u, y)) = M (P i u) := by
    intro i u y hne hy hpos hno
    refine hjoin ((convex_uIcc y (τ * Real.sign (h i u))).isPreconnected.image
      (fun y' => G i (u, y')) ((hG.isBand i).contMDiff.continuous.comp (by fun_prop)).continuousOn)
      ?_ ⟨_, right_mem_uIcc, rfl⟩ ⟨_, left_mem_uIcc, rfl⟩
    rintro _ ⟨y', hy', rfl⟩
    have hp' : 0 < τ * Real.sign (h i u) * h i u := sign_mul_mul_pos hne hτ.1
    have hy'τ : |y'| ≤ τ := by
      obtain ⟨ha, -⟩ := hτ1 hne
      rcases abs_le.1 hy with ⟨a1, a2⟩
      rcases abs_le.1 ha.le with ⟨b1, b2⟩
      rcases mem_uIcc.1 hy' with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    have hpos' : 0 < y' * h i u := by
      rcases mul_pos_iff.1 hpos with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · have := pos_of_mul_pos_left hp' a2.le
        rcases mem_uIcc.1 hy' with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> exact mul_pos (by linarith) a2
      · have := neg_of_mul_pos_left hp' a2.le
        rcases mem_uIcc.1 hy' with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
          exact mul_pos_of_neg_of_neg (by linarith) a2
    exact hoff (hy'τ.trans_lt hτ.2) (fun h0 => by simp [h0] at hpos') (hno y' hy'τ hpos')
  have hnearP : ∀ {i u}, (∀ p ∈ X, I p = i → ∀ l : ℤ, η p ≤ |u + l * (2 * π) - v p|) →
      (i₀ = i → ∀ l : ℤ, r ≤ |u + l * (2 * π) - u₀|) → h i u ≠ 0 →
      ∀ᶠ u' in 𝓝 u, M (P i u') = M (P i u) := by
    intro i u hout hout₀ hne
    obtain ⟨ha, hb⟩ := hτ1 hne
    have hin : P i u ∈ T₀ := hoff (ha.le.trans_lt hτ.2) hb (hfree hout hout₀ _ ha.le)
    have hc : ContinuousAt (fun u' => G i (u', τ * Real.sign (h i u))) u :=
      ((hG.isBand i).contMDiff.continuous.comp (by fun_prop)).continuousAt
    filter_upwards [hc.preimage_mem_nhds (hT₀o.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hin)), continuousAt_const.eventually_lt
        (((hh i).continuousAt (x := u)).mul (continuousAt_const (y := h i u)))
        (show (0 : ℝ) < h i u * h i u from mul_self_pos.2 hne)] with u' h1 h2
    rw [show P i u' = G i (u', τ * Real.sign (h i u)) by
      simp only [hP, sign_eq_of_mul_pos h2]]
    exact hMeq h1
  -- at every point the label is constant nearby
  have hlocal : ∀ z ∈ T, ∀ᶠ z' in 𝓝 z, z' ∈ T → L z' = L z := by
    intro z hzT
    set Γ : Set S := ⋃ i, (fun x : ℝ × ℝ => G i (x.2, -(x.1 * (k * h i x.2)))) ''
      (Icc 0 1 ×ˢ Icc 0 (2 * π)) with hΓ
    have hΓc : IsClosed Γ := isClosed_iUnion_of_finite fun i =>
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        ((hG.isBand i).contMDiff.continuous.comp (continuous_snd.prodMk
          (continuous_fst.mul
            (continuous_const.mul ((hh i).comp continuous_snd))).neg)).continuousOn
        ).isClosed
    have hSigΓ : Sig ⊆ Γ := by
      rintro _ ⟨i, u, y, ⟨hne, t, ht, rfl⟩, rfl⟩
      obtain ⟨u', hu', l, hl⟩ : ∃ u' ∈ Icc (0 : ℝ) (2 * π), ∃ l : ℤ, u' = u + l * (2 * π) :=
        ⟨toIcoMod Real.two_pi_pos 0 u, ⟨(toIcoMod_mem_Ico _ _ _).1,
          ((toIcoMod_mem_Ico _ _ _).2.trans_eq (zero_add _)).le⟩,
          -toIcoDiv Real.two_pi_pos 0 u, by rw [toIcoMod, zsmul_eq_mul]; push_cast; ring⟩
      refine mem_iUnion.2 ⟨i, (t, u'), ⟨⟨ht.1, ht.2.le⟩, hu'⟩, ?_⟩
      simp only [hl, (hhp i).int_mul l u]
      exact (hG.isBand i).periodic_int l _ _
    by_cases hzΓ : z ∈ Γ
    swap
    · have hzT₀ : z ∈ T₀ := ⟨mem_univ _, fun hm => hm.elim (fun h' => hzT.2 (Or.inl h'))
        fun h' => by
        obtain ⟨i, w, rfl⟩ := mem_iUnion.1 h'
        by_cases hne : h i w = 0
        · exact hzT.2 (Or.inr (mem_iUnion.2 ⟨i, w, by simp [bandGraph, hne]⟩))
        · exact hzΓ (hSigΓ ⟨i, w, 0, ⟨hne, 0, ⟨le_rfl, zero_lt_one⟩, by simp⟩, rfl⟩)⟩
      filter_upwards [hΓc.isOpen_compl.mem_nhds hzΓ,
        hT₀o.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzT₀)] with z' h1 h2 _
      simp only [hL, dif_neg (fun hm => h1 (hSigΓ hm) : z' ∉ Sig),
        dif_neg (fun hm => hzΓ (hSigΓ hm) : z ∉ Sig)]
      exact hMeq h2
    obtain ⟨i, ⟨t, u⟩, ⟨⟨ht0, ht1⟩, -⟩, rfl⟩ := mem_iUnion.1 hzΓ
    set y := -(t * (k * h i u)) with hy
    simp only at hzT ⊢
    have hnot : G i (u, y) ∉ A := fun h' => hzT.2 (Or.inl h')
    have hgr : ∀ {t'}, G i (u, y) = G i (u, -(t' * (k * h i u))) → t' ≠ 1 := fun e h1 =>
      hzT.2 (Or.inr (mem_iUnion.2 ⟨i, u, by rw [e, h1]; simp [bandGraph]⟩))
    have hne : h i u ≠ 0 := fun h0 => hgr (t' := 1) (by simp [hy, h0]) rfl
    have ht1' : t < 1 := lt_of_le_of_ne ht1 (hgr rfl)
    have hzs : strip k i u y := ⟨hne, t, ⟨ht0, ht1'⟩, rfl⟩
    have hyτ : |y| < τ := hstripy hzs
    -- it is enough to look at nearby band coordinates
    suffices key : ∃ c, L (G i (u, y)) = c ∧ ∀ᶠ x : ℝ × ℝ in 𝓝 (u, y),
        (strip k i x.1 x.2 → G i x ∈ T → L (G i x) = c) ∧
        (0 < x.2 * h i x.1 → |x.2| ≤ τ → G i x ∈ T → M (G i x) = c) by
      obtain ⟨c, hc, hev⟩ := key
      have hev' : ∀ᶠ x : ℝ × ℝ in 𝓝 (u, y), (G i x ∈ T → L (G i x) = c) := by
        have hsd : ∀ᶠ x : ℝ × ℝ in 𝓝 (u, y), |x.2| < τ ∧ 0 < h i x.1 * h i u ∧
            -(x.2 / (k * h i x.1)) < 1 := by
          refine ((continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
            hyτ).and ((continuousAt_const.eventually_lt
              ((((hh i).comp continuous_fst).continuousAt (x := (u, y))).mul
                (continuousAt_const (y := h i u))) (mul_self_pos.2 hne)).and
              (ContinuousAt.eventually_lt ?_ continuousAt_const ?_))
          · exact (continuousAt_snd.div (continuousAt_const.mul
              ((hh i).comp continuous_fst).continuousAt)
              (show k * h i u ≠ 0 from mul_ne_zero hk.ne' hne)).neg
          · show -(y / (k * h i u)) < 1
            rw [hy, neg_div, neg_neg, mul_div_assoc, div_self (mul_ne_zero hk.ne' hne), mul_one]
            exact ht1'
        filter_upwards [hev, hsd] with x ⟨hx1, hx2⟩ ⟨hxτ, hxh, hxt⟩ hxT
        have hne' : h i x.1 ≠ 0 := fun h0 => by simp [h0] at hxh
        by_cases hst : strip k i x.1 x.2
        · exact hx1 hst hxT
        have hneg : -(x.2 / (k * h i x.1)) < 0 := by
          by_contra hle
          exact hst ⟨hne', -(x.2 / (k * h i x.1)), ⟨not_lt.1 hle, hxt⟩, by
            field_simp⟩
        have hpos : 0 < x.2 * h i x.1 := by
          have h2 : 0 < x.2 / (k * h i x.1) := by linarith
          have h3 : x.2 * h i x.1 = x.2 / (k * h i x.1) * (k * (h i x.1 * h i x.1)) := by
            field_simp
          rw [h3]
          exact mul_pos h2 (mul_pos hk (mul_self_pos.2 hne'))
        have hnSig : G i x ∉ Sig := fun ⟨j, u', y', hs', he'⟩ => by
          obtain rfl := hG.eq_of_apply_eq j i (u', y') x ((hstripy hs').trans hτ.2)
            (hxτ.trans hτ.2) he'
          obtain ⟨e, l, hl⟩ := (hG.isBand j).injective (u', y') x ((hstripy hs').trans hτ.2)
            (hxτ.trans hτ.2) he'
          simp only at e hl
          refine hst ((hstripper l).1 ?_)
          rwa [show x.1 + (l : ℝ) * (2 * π) = u' by linarith, ← e]
        simp only [hL, dif_neg hnSig]
        exact hx2 hpos hxτ.le hxT
      obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hev'
      set O' := O ∩ univ ×ˢ Ioo (-1) 1
      have himg : IsOpen (G i '' O') := hG.isBandSystem.isOpen_image i O'
        (hOo.inter (isOpen_univ.prod isOpen_Ioo)) inter_subset_right
      filter_upwards [himg.mem_nhds ⟨(u, y), ⟨hxO, mem_univ _, abs_lt.1 (hyτ.trans hτ.2)⟩, rfl⟩]
        with z' ⟨x, hx, hxe⟩ hz'T
      subst hxe
      rw [hc]
      exact hO x hx.1 hz'T
    have hz : G i (u, y) ∈ Sig := ⟨i, u, y, hzs, rfl⟩
    have hSigmem : ∀ {x : ℝ × ℝ}, strip k i x.1 x.2 → G i x ∈ Sig := fun hst =>
      ⟨i, _, _, hst, rfl⟩
    have hedge : ∀ {i' : n} {u' : ℝ} {e : ℝ} {p}, p ∈ X → |e| = 1 → i' = I p →
        u' = v p + e * η p → (∀ q' ∈ X, I q' = i' → ∀ l : ℤ, η q' ≤ |u' + l * (2 * π) - v q'|) ∧
          (i₀ = i' → ∀ l : ℤ, r ≤ |u' + l * (2 * π) - u₀|) := by
      rintro i' u' e p hp he rfl rfl
      have hin : |v p + e * η p - v p| ≤ η p := by
        rw [add_sub_cancel_left, abs_mul, he, one_mul, abs_of_pos (hbox p hp).width.1]
      refine ⟨fun q' hq' hI l => not_lt.1 fun hlt => ?_, fun hI l => not_lt.1 fun hlt => ?_⟩
      · have e1 : G (I p) (v p + e * η p, 0) = G (I q') (v p + e * η p + l * (2 * π), 0) := by
          rw [hI]; exact ((hG.isBand (I p)).periodic_int l _ 0).symm
        obtain rfl := hd p hp q' hq' (v p + e * η p, 0) (v p + e * η p + l * (2 * π), 0) hin
          (by simp [hτ.1.le]) hlt.le (by simp [hτ.1.le]) e1
        obtain ⟨a1, a2⟩ := abs_lt.1 hlt
        rcases eq_or_ne l 0 with rfl | hl0
        · simp [abs_mul, he, abs_of_pos (hbox p hp).width.1] at hlt
        · have : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hl0
          have hw := (hbox p hp).width
          have : |(l : ℝ) * (2 * π)| < 2 * η p := by
            obtain ⟨b1, b2⟩ := abs_le.1 hin
            rw [abs_lt]; constructor <;> linarith
          rw [abs_mul, abs_of_pos Real.two_pi_pos] at this
          nlinarith [Real.pi_pos]
      · refine hd₀ p hp (v p + e * η p, 0) (v p + e * η p + l * (2 * π), 0) hin
          (by simp [hτ.1.le]) hlt.le (by simp [hτ.1.le]) ?_
        rw [hI]
        exact ((hG.isBand (I p)).periodic_int l _ 0).symm
    have hedge₀ : ∀ {i' : n} {u' : ℝ} {e : ℝ}, |e| = 1 → i' = i₀ → u' = u₀ + e * r →
        (∀ q' ∈ X, I q' = i' → ∀ l : ℤ, η q' ≤ |u' + l * (2 * π) - v q'|) ∧
          (i₀ = i' → ∀ l : ℤ, r ≤ |u' + l * (2 * π) - u₀|) := by
      rintro i' u' e he rfl rfl
      have hin : |u₀ + e * r - u₀| ≤ r := by
        rw [add_sub_cancel_left, abs_mul, he, one_mul, abs_of_pos hr.1]
      refine ⟨fun q' hq' hI l => not_lt.1 fun hlt => ?_, fun _ l => not_lt.1 fun hlt => ?_⟩
      · refine hd₀ q' hq' (u₀ + e * r + l * (2 * π), 0) (u₀ + e * r, 0) hlt.le
          (by simp [hτ.1.le]) hin (by simp [hτ.1.le]) ?_
        rw [hI]
        exact (hG.isBand i').periodic_int l _ 0
      · rcases eq_or_ne l 0 with rfl | hl0
        · simp [abs_mul, he, abs_of_pos hr.1] at hlt
        · have : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hl0
          have : |(l : ℝ) * (2 * π)| < 2 * r := by
            obtain ⟨b1, b2⟩ := abs_le.1 hin
            obtain ⟨a1, a2⟩ := abs_lt.1 hlt
            rw [abs_lt]; constructor <;> linarith
          rw [abs_mul, abs_of_pos Real.two_pi_pos] at this
          nlinarith [Real.pi_pos, hr.2]
    by_cases hcase₀ : i₀ = i ∧ ∃ l : ℤ, |u + l * (2 * π) - u₀| ≤ r
    · -- the window of the tangency
      obtain ⟨rfl, l, hl⟩ := hcase₀
      have hperh : ∀ w, h i₀ (w + l * (2 * π)) = h i₀ w := fun w => (hhp i₀).int_mul l w
      have hinBs : ∀ x : ℝ × ℝ, |x.1 + l * (2 * π) - u₀| ≤ r → |x.2| ≤ τ → G i₀ x ∈ Bs :=
        fun x h1 h2 => ⟨(x.1 + l * (2 * π), x.2), ⟨h1, h2⟩, (hG.isBand i₀).periodic_int l _ _⟩
      refine ⟨PL ∪ PR, by simp [hL, hz, hinBs (u, y) hl hyτ.le], ?_⟩
      have hedgeev : ∀ e : ℝ, |e| = 1 → u + l * (2 * π) = u₀ + e * r →
          ∀ᶠ x : ℝ × ℝ in 𝓝 (u, y), M (P i₀ x.1) = PL ∪ PR := by
        intro e he hue
        obtain ⟨ho1, ho2⟩ := hedge₀ he rfl hue
        have hne' : h i₀ (u + l * (2 * π)) ≠ 0 := by rwa [hperh]
        have hval : M (P i₀ (u + l * (2 * π))) = PL ∪ PR := by
          have hmem : P i₀ (u + l * (2 * π)) ∈ PL ∪ PR := by
            obtain ⟨ha, hb⟩ := hτ1 hne'
            have hT' := hoff (ha.le.trans_lt hτ.2) hb (hfree ho1 ho2 _ ha.le)
            have hsg : Real.sign (h i₀ (u + l * (2 * π))) = Real.sign (h i₀ u₀) :=
              sign_eq_of_mul_pos (hh₀ _ hl)
            rcases (abs_eq (zero_le_one' ℝ)).1 he with rfl | rfl
            · refine Or.inr ?_
              rw [hPR]
              have e' : P i₀ (u + l * (2 * π)) = G i₀ (u₀ + r, τ * Real.sign (h i₀ u₀)) := by
                simp only [hP]
                rw [hsg, hue, one_mul]
              rw [← e']
              exact mem_connectedComponentIn hT'
            · refine Or.inl ?_
              rw [hPL]
              have e' : P i₀ (u + l * (2 * π)) = G i₀ (u₀ - r, τ * Real.sign (h i₀ u₀)) := by
                simp only [hP]
                rw [hsg, hue, neg_one_mul, ← sub_eq_add_neg]
              rw [← e']
              exact mem_connectedComponentIn hT'
          simp only [hM, if_pos hmem]
        have := ((continuous_fst.add (continuous_const (y := (l : ℝ) * (2 * π)))).continuousAt
          (x := (u, y))).eventually (hnearP ho1 ho2 hne')
        filter_upwards [this] with x hx
        simp only [Pi.add_apply] at hx
        rw [← hPper i₀ x.1 l, hx, hval]
      -- over the window, below the curve
      have hbelow : ∀ x : ℝ × ℝ, |x.1 + l * (2 * π) - u₀| ≤ r → 0 < x.2 * h i₀ x.1 → |x.2| ≤ τ →
          |x.2| < |q (x.1 + l * (2 * π))| → M (G i₀ x) = PL ∪ PR := by
        intro x hxw hpos hxτ hlt
        set w := x.1 + (l : ℝ) * (2 * π) with hwdef
        have hwh : 0 < h i₀ x.1 * h i₀ u₀ := by rw [← hperh]; exact hh₀ _ hxw
        set σ := Real.sign (h i₀ u₀) with hσ
        have hσh : 0 < σ * h i₀ u₀ := by
          have := sign_mul_mul_pos h00 one_pos
          rwa [one_mul] at this
        have hσ1 : σ = 1 ∨ σ = -1 := by
          rcases lt_or_gt_of_ne h00 with h' | h'
          · exact Or.inr (Real.sign_of_neg h')
          · exact Or.inl (Real.sign_of_pos h')
        have hqne : q w ≠ 0 := fun h0 => by
          rw [h0, abs_zero] at hlt
          exact (abs_nonneg _).not_gt hlt
        have hwu : w ≠ u₀ := fun hw => hqne (by rw [hw, hq₀])
        set lam := |x.2| / |q w| with hlam
        have hlam0 : 0 < lam := div_pos (abs_pos.2 fun h0 => by simp [h0] at hpos) (abs_pos.2 hqne)
        have hlam1 : lam < 1 := (div_lt_one (abs_pos.2 hqne)).2 hlt
        set Y : ℝ → ℝ := fun b => σ * min τ (lam * |q b|) with hY
        obtain ⟨e, he, heside⟩ : ∃ e : ℝ, |e| = 1 ∧ ∀ b ∈ uIcc w (u₀ + e * r),
            |b - u₀| ≤ r ∧ b ≠ u₀ := by
          obtain ⟨a1, a2⟩ := abs_le.1 hxw
          rcases lt_or_gt_of_ne hwu with hlt' | hgt
          · refine ⟨-1, by simp, fun b hb => ?_⟩
            rw [uIcc_of_ge (by linarith), mem_Icc] at hb
            exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
          · refine ⟨1, by simp, fun b hb => ?_⟩
            rw [uIcc_of_le (by linarith), mem_Icc] at hb
            exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
        have hYb : ∀ b ∈ uIcc w (u₀ + e * r), |Y b| ≤ τ ∧ Y b ≠ 0 ∧ G i₀ (b, Y b) ∉ A := by
          intro b hb
          obtain ⟨hb1, hb2⟩ := heside b hb
          have hqb : q b ≠ 0 := fun h0 => by
            have := hq b hb1 hb2
            simp [h0] at this
          have hmin : 0 < min τ (lam * |q b|) := lt_min hτ.1 (mul_pos hlam0 (abs_pos.2 hqb))
          have habs : |Y b| = min τ (lam * |q b|) := by
            rcases hσ1 with hs | hs <;> simp [hY, hs, abs_of_pos hmin]
          refine ⟨habs.le.trans (min_le_left _ _), fun h0 => by simp [h0] at habs; linarith,
            fun hm => ?_⟩
          have h1 := (hsq b _ hb1 (habs.le.trans (min_le_left _ _))).1 hm
          have : lam * |q b| < |q b| := mul_lt_of_lt_one_left (abs_pos.2 hqb) hlam1
          linarith [min_le_right τ (lam * |q b|), habs, congrArg abs h1]
        have hqcu : ContinuousOn q (uIcc w (u₀ + e * r)) := hqc.mono fun b hb => by
          obtain ⟨a1, a2⟩ := abs_le.1 (heside b hb).1
          exact ⟨by linarith, by linarith⟩
        have hpath : M (G i₀ (w, Y w)) = M (G i₀ (u₀ + e * r, Y (u₀ + e * r))) := by
          refine hjoin ((convex_uIcc w (u₀ + e * r)).isPreconnected.image
            (fun b => G i₀ (b, Y b)) ((hG.isBand i₀).contMDiff.continuous.comp_continuousOn
              (continuousOn_id.prodMk (continuousOn_const.mul
                (continuousOn_const.inf (continuousOn_const.mul hqcu.abs)))))) ?_
            ⟨_, right_mem_uIcc, rfl⟩ ⟨_, left_mem_uIcc, rfl⟩
          rintro _ ⟨b, hb, rfl⟩
          obtain ⟨h1, h2, h3⟩ := hYb b hb
          exact hoff (h1.trans_lt hτ.2) h2 h3
        have hYw : Y w = x.2 := by
          have h1 : lam * |q w| = |x.2| := by rw [hlam]; field_simp
          simp only [hY, h1, min_eq_right hxτ]
          have h2 : 0 < x.2 * σ := by
            have := mul_pos (mul_pos hpos hwh) hσh
            nlinarith [sq_nonneg (h i₀ u₀), mul_pos hwh hσh]
          rcases hσ1 with hs | hs <;> rw [hs] at h2 ⊢
          · rw [abs_of_pos (by linarith)]; ring
          · rw [abs_of_neg (by linarith)]; ring
        obtain ⟨he1, -⟩ := heside _ (right_mem_uIcc (a := w) (b := u₀ + e * r))
        obtain ⟨hY1, hY2, -⟩ := hYb _ (right_mem_uIcc (a := w) (b := u₀ + e * r))
        have hEne : h i₀ (u₀ + e * r) ≠ 0 := fun h0 => by
          have := hh₀ _ he1
          simp [h0] at this
        have hEpos : 0 < Y (u₀ + e * r) * h i₀ (u₀ + e * r) := by
          have hσs : Real.sign (h i₀ (u₀ + e * r)) = σ := sign_eq_of_mul_pos (hh₀ _ he1)
          have hmin : 0 < min τ (lam * |q (u₀ + e * r)|) :=
            (le_min hτ.1.le (mul_nonneg hlam0.le (abs_nonneg _))).lt_of_ne fun h0 => hY2 (by
              simp [hY, ← h0])
          have := sign_mul_mul_pos hEne hmin
          rwa [hσs, mul_comm (min τ _) σ] at this
        obtain ⟨ho1, ho2⟩ := hedge₀ he rfl rfl
        have hfin := hvert hEne hY1 hEpos fun y' hy' _ => hfree ho1 ho2 y' hy'
        have hmem : P i₀ (u₀ + e * r) ∈ PL ∪ PR := by
          obtain ⟨ha, hb⟩ := hτ1 hEne
          have hT' := hoff (ha.le.trans_lt hτ.2) hb (hfree ho1 ho2 _ ha.le)
          simp only [hP, sign_eq_of_mul_pos (hh₀ _ he1)] at hT' ⊢
          rcases (abs_eq (zero_le_one' ℝ)).1 he with rfl | rfl
          · exact Or.inr (by simpa [hPR] using mem_connectedComponentIn hT')
          · exact Or.inl (by simpa [hPL, ← sub_eq_add_neg] using mem_connectedComponentIn hT')
        calc M (G i₀ x) = M (G i₀ (w, Y w)) := by
              rw [hYw, hwdef, (hG.isBand i₀).periodic_int l]
          _ = PL ∪ PR := by rw [hpath, hfin]; simp only [hM, if_pos hmem]
      -- near the point one is in the window or just past one edge
      have hwinev : ∀ᶠ x : ℝ × ℝ in 𝓝 (u, y), |x.1 + l * (2 * π) - u₀| ≤ r ∨
          ((∀ p ∈ X, I p = i₀ → ∀ m : ℤ, η p < |x.1 + m * (2 * π) - v p|) ∧
            (∀ m : ℤ, r < |x.1 + m * (2 * π) - u₀|) ∧ M (P i₀ x.1) = PL ∪ PR) := by
        have hc1 : Continuous fun x : ℝ × ℝ => |x.1 + l * (2 * π) - u₀| := by fun_prop
        rcases hl.lt_or_eq with hlt | heq
        · exact (hc1.continuousAt.eventually_lt continuousAt_const hlt).mono fun x hx =>
            Or.inl hx.le
        obtain ⟨e, he, hue⟩ : ∃ e : ℝ, |e| = 1 ∧ u + l * (2 * π) = u₀ + e * r := by
          rcases (abs_eq hr.1.le).1 heq with h' | h'
          exacts [⟨1, by simp, by linarith⟩, ⟨-1, by simp, by linarith⟩]
        have hfar : ∀ p ∈ X, I p = i₀ → ∀ m : ℤ, η p < |u + m * (2 * π) - v p| := by
          intro p hp hI m
          refine not_le.1 fun hle => hd₀ p hp (u + m * (2 * π), 0) (u + l * (2 * π), 0) hle
            (by simpa using hτ.1.le) hl (by simpa using hτ.1.le) ?_
          rw [hI, (hG.isBand i₀).periodic_int, (hG.isBand i₀).periodic_int]
        filter_upwards [hX.eventually_all.2 fun p hp => eventually_forall_lt_abs y
            (P := fun _ => I p = i₀) fun m hI => hfar p hp hI m,
          eventually_forall_lt_abs_of_le (y := y) hr.2 hl, hedgeev e he hue] with x hx1 hx2 hx3
        by_cases hin : |x.1 + l * (2 * π) - u₀| ≤ r
        · exact Or.inl hin
        · exact Or.inr ⟨fun p hp hI m => hx1 p hp m hI, hx2 (not_le.1 hin), hx3⟩
      have hqev : ∀ᶠ x : ℝ × ℝ in 𝓝 (u, y), |x.1 + l * (2 * π) - u₀| ≤ r → t = 0 →
          |x.2| < |q (x.1 + l * (2 * π))| := by
        by_cases ht : t = 0
        · have hy0 : y = 0 := by simp [hy, ht]
          have hqu : q (u + l * (2 * π)) ≠ 0 := fun h0 => hnot (by
            rw [← (hG.isBand i₀).periodic_int l, hy0]
            exact (hsq _ 0 hl (by simpa using hτ.1.le)).2 h0.symm)
          have hc : ContinuousWithinAt (fun x : ℝ × ℝ => |q (x.1 + l * (2 * π))| - |x.2|)
              {x | |x.1 + l * (2 * π) - u₀| ≤ r} (u, y) := by
            refine ((hqc.comp (by fun_prop : ContinuousOn (fun x : ℝ × ℝ => x.1 + l * (2 * π)) _)
              fun x hx => ?_).abs.sub (continuous_abs.comp continuous_snd).continuousOn) (u, y) hl
            obtain ⟨a1, a2⟩ := abs_le.1 (show |x.1 + l * (2 * π) - u₀| ≤ r from hx)
            exact ⟨by linarith, by linarith⟩
          have := hc.eventually (eventually_gt_nhds (show (0 : ℝ) < |q (u + l * (2 * π))| - |y| by
            simp [hy0, hqu]))
          rw [eventually_nhdsWithin_iff] at this
          exact this.mono fun x hx h1 _ => by linarith [hx h1]
        · exact Eventually.of_forall fun x _ h2 => absurd h2 ht
      have htev : ∀ᶠ x : ℝ × ℝ in 𝓝 (u, y), 0 < x.2 * h i₀ x.1 → t = 0 := by
        by_cases ht : t = 0
        · exact Eventually.of_forall fun _ _ => ht
        · have hneg : y * h i₀ u < 0 := by
            have : 0 < t * k * (h i₀ u * h i₀ u) :=
              mul_pos (mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht)) hk) (mul_self_pos.2 hne)
            rw [hy]
            nlinarith
          filter_upwards [(continuousAt_snd.mul
            (((hh i₀).comp continuous_fst).continuousAt (x := (u, y)))).eventually_lt
              continuousAt_const hneg] with x hx hpos
          exact absurd hpos (not_lt.2 hx.le)
      filter_upwards [hwinev, hqev, htev] with x hx hxq hxt
      refine ⟨fun hst _ => ?_, fun hpos hxτ _ => ?_⟩
      · rcases hx with hin | ⟨h1, h2, h3⟩
        · simp [hL, hSigmem hst, hinBs x hin (hstripy hst).le]
        · rw [hLout hst (fun p hp hI => h1 p hp hI) fun _ => h2, h3]
      · rcases hx with hin | ⟨h1, h2, h3⟩
        · exact hbelow x hin hpos hxτ (hxq hin (hxt hpos))
        · rw [hvert (fun h0 => by simp [h0] at hpos) hxτ hpos fun y' hy' _ =>
            hfree (fun p hp hI m => (h1 p hp hI m).le) (fun _ m => (h2 m).le) y' hy']
          exact h3
    rw [not_and] at hcase₀
    have hout₀ : i₀ = i → ∀ l : ℤ, r < |u + l * (2 * π) - u₀| := fun e l =>
      not_le.1 fun hle => hcase₀ e ⟨l, hle⟩
    by_cases hcase : ∃ p ∈ X, I p = i ∧ ∃ l : ℤ, |u + l * (2 * π) - v p| ≤ η p
    swap
    · -- off all boxes
      have hout : ∀ p ∈ X, I p = i → ∀ l : ℤ, η p < |u + l * (2 * π) - v p| :=
        fun p hp hI l => not_le.1 fun hle => hcase ⟨p, hp, hI, l, hle⟩
      refine ⟨M (P i u), hLout hzs hout hout₀, ?_⟩
      filter_upwards [hX.eventually_all.2 fun p hp => eventually_forall_lt_abs y
          (P := fun _ => I p = i) fun m hI => hout p hp hI m,
        eventually_forall_lt_abs y (P := fun _ => i₀ = i) fun m hI => hout₀ hI m,
        continuousAt_fst.eventually (hnearP (fun p hp hI l => (hout p hp hI l).le)
          (fun e l => (hout₀ e l).le) hne)] with x h1' h2' h3
      have h1 := fun p hp hI m => h1' p hp m hI
      have h2 := fun hI m => h2' m hI
      refine ⟨fun hst _ => ?_, fun hpos hxτ _ => ?_⟩
      · rw [hLout hst h1 h2, h3]
      · rw [hvert (fun h0 => by simp [h0] at hpos) hxτ hpos fun y' hy' _ =>
          hfree (fun p hp hI l => (h1 p hp hI l).le) (fun e l => (h2 e l).le) y' hy']
        exact h3
    -- a box
    obtain ⟨p, hp, rfl, l, hl⟩ := hcase
    have hbx := hbox p hp
    have hgne : u + l * (2 * π) ≠ g p y := fun e => hnot (by
      rw [← (hG.isBand (I p)).periodic_int l]
      exact (hbx.mem_iff _ _ hl hyτ.le).2 e)
    obtain ⟨e, he, hside'⟩ : ∃ e : ℝ, |e| = 1 ∧ 0 < e * (u + l * (2 * π) - g p y) := by
      rcases lt_or_gt_of_ne hgne with h' | h'
      exacts [⟨-1, by simp, by linarith⟩, ⟨1, by simp, by linarith⟩]
    have hmemB : ∀ x : ℝ × ℝ, |x.1 + l * (2 * π) - v p| ≤ η p → |x.2| ≤ τ →
        0 < e * (x.1 + l * (2 * π) - g p x.2) → strip k (I p) x.1 x.2 →
        L (G (I p) x) = M (E p e) := by
      intro x h1 h2 h3 hst
      obtain ⟨hm, hp'⟩ := hLbox (hSigmem hst) hp
      rcases (abs_eq (zero_le_one' ℝ)).1 he with rfl | rfl
      · exact hp' ⟨(x.1 + l * (2 * π), x.2), ⟨h1, h2, by simpa using h3⟩,
          (hG.isBand (I p)).periodic_int l _ _⟩
      · exact hm ⟨(x.1 + l * (2 * π), x.2), ⟨h1, h2, by simp at h3; simpa using h3⟩,
          (hG.isBand (I p)).periodic_int l _ _⟩
    refine ⟨M (E p e), hmemB (u, y) hl hyτ.le hside' hzs, ?_⟩
    obtain ⟨ho1, ho2⟩ := hedge hp he rfl rfl
    have hside₁ : ∀ b, |b - v p| ≤ η p → h (I p) b ≠ 0 := fun b hb h0 => by
      have := hside p hp b hb
      simp [h0] at this
    -- the box on the side of the wave
    have hbeside : ∀ x : ℝ × ℝ, |x.1 + l * (2 * π) - v p| ≤ η p → 0 < x.2 * h (I p) x.1 →
        |x.2| ≤ τ → 0 < e * (x.1 + l * (2 * π) - g p x.2) → M (G (I p) x) = M (E p e) := by
      intro x h1 hpos hxτ h3
      set b₁ := v p + e * η p with hb₁
      have hb₁in : |b₁ - v p| ≤ η p := by
        rw [hb₁, add_sub_cancel_left, abs_mul, he, one_mul, abs_of_pos hbx.width.1]
      have hsub : ∀ b ∈ uIcc (x.1 + l * (2 * π)) b₁, |b - v p| ≤ η p ∧ 0 < e * (b - g p x.2) := by
        intro b hb
        obtain ⟨a1, a2⟩ := abs_le.1 h1
        obtain ⟨c1, c2⟩ := abs_lt.1 (hbx.abs_sub_lt x.2 (abs_le.1 hxτ))
        rcases (abs_eq (zero_le_one' ℝ)).1 he with rfl | rfl
        · rw [hb₁, uIcc_of_le (by linarith), mem_Icc] at hb
          exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
        · rw [hb₁, uIcc_of_ge (by linarith), mem_Icc] at hb
          exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
      have hy0 : x.2 ≠ 0 := fun h0 => by simp [h0] at hpos
      have hpath : M (G (I p) (x.1 + l * (2 * π), x.2)) = M (G (I p) (b₁, x.2)) := by
        refine hjoin ((convex_uIcc (x.1 + l * (2 * π)) b₁).isPreconnected.image
          (fun b => G (I p) (b, x.2))
          ((hG.isBand (I p)).contMDiff.continuous.comp (by fun_prop)).continuousOn) ?_
          ⟨_, right_mem_uIcc, rfl⟩ ⟨_, left_mem_uIcc, rfl⟩
        rintro _ ⟨b, hb, rfl⟩
        obtain ⟨h4, h5⟩ := hsub b hb
        refine hoff (hxτ.trans_lt hτ.2) hy0 fun hm => ?_
        rw [(hbx.mem_iff b x.2 h4 hxτ).1 hm] at h5
        simp at h5
      have hpos₁ : 0 < x.2 * h (I p) b₁ := by
        have h6 := hside p hp _ hb₁in
        have h7 := hside p hp _ h1
        rw [(hhp (I p)).int_mul] at h7
        have := mul_pos (mul_pos hpos h7) h6
        nlinarith [sq_nonneg (h (I p) (v p)), mul_pos h6 h7, sq_nonneg (h (I p) x.1)]
      calc M (G (I p) x) = M (G (I p) (x.1 + l * (2 * π), x.2)) := by
            rw [(hG.isBand (I p)).periodic_int l]
        _ = M (E p e) := by
            rw [hpath]
            exact hvert (hside₁ _ hb₁in) hxτ hpos₁ fun y' hy' _ => hfree ho1 ho2 y' hy'
    have hsev : ∀ᶠ x : ℝ × ℝ in 𝓝 (u, y), |x.2| < τ ∧
        0 < e * (x.1 + l * (2 * π) - g p x.2) := by
      have hyI : y ∈ Ioo (-τ) τ := abs_lt.1 hyτ
      have hgc : ContinuousAt (g p) y := hbx.continuousOn.continuousAt (Icc_mem_nhds hyI.1 hyI.2)
      exact ((continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
        hyτ).and (continuousAt_const.eventually_lt
          (continuousAt_const.mul ((continuousAt_fst.add continuousAt_const).sub
            (hgc.comp (f := Prod.snd) continuousAt_snd))) hside')
    have hwev : ∀ᶠ x : ℝ × ℝ in 𝓝 (u, y), |x.1 + l * (2 * π) - v p| ≤ η p ∨
        ((∀ p' ∈ X, I p' = I p → ∀ m : ℤ, η p' < |x.1 + m * (2 * π) - v p'|) ∧
          (i₀ = I p → ∀ m : ℤ, r < |x.1 + m * (2 * π) - u₀|) ∧ M (P (I p) x.1) = M (E p e)) := by
      have hc1 : Continuous fun x : ℝ × ℝ => |x.1 + l * (2 * π) - v p| := by fun_prop
      rcases hl.lt_or_eq with hlt | heq
      · exact (hc1.continuousAt.eventually_lt continuousAt_const hlt).mono fun x hx => Or.inl hx.le
      have hue : u + l * (2 * π) = v p + e * η p := by
        obtain ⟨c1, c2⟩ := abs_lt.1 (hbx.abs_sub_lt y (abs_le.1 hyτ.le))
        rcases (abs_eq hbx.width.1.le).1 heq with h' | h' <;>
          rcases (abs_eq (zero_le_one' ℝ)).1 he with rfl | rfl <;> linarith
      have hfar : ∀ p' ∈ X, I p' = I p → p' ≠ p → ∀ m : ℤ, η p' < |u + m * (2 * π) - v p'| := by
        intro p' hp' hI hne' m
        refine not_le.1 fun hle => hne' (hd p' hp' p hp (u + m * (2 * π), 0) (u + l * (2 * π), 0)
          hle (by simpa using hτ.1.le) hl (by simpa using hτ.1.le) ?_)
        rw [hI, (hG.isBand (I p)).periodic_int, (hG.isBand (I p)).periodic_int]
      have hc2 : ∀ᶠ x : ℝ × ℝ in 𝓝 (u, y), M (P (I p) x.1) = M (E p e) := by
        have := ((continuous_fst.add (continuous_const (y := (l : ℝ) * (2 * π)))).continuousAt
          (x := (u, y))).eventually (hnearP (i := I p) (u := u + l * (2 * π))
            (hedge hp he rfl hue).1 (hedge hp he rfl hue).2
              (by rw [(hhp (I p)).int_mul]; exact hne))
        filter_upwards [this] with x hx
        simp only [Pi.add_apply] at hx
        rw [← hPper (I p) x.1 l, hx, hue]
      filter_upwards [hX.eventually_all.2 fun p' hp' => eventually_forall_lt_abs y
          (P := fun _ => I p' = I p ∧ p' ≠ p) fun m hI => hfar p' hp' hI.1 hI.2 m,
        eventually_forall_lt_abs y (P := fun _ => i₀ = I p) fun m hI => hout₀ hI m,
        eventually_forall_lt_abs_of_le (y := y) hbx.width.2 hl, hc2] with x h1' h2' h3 h4
      have h1 := fun p' hp' hI hpp m => h1' p' hp' m ⟨hI, hpp⟩
      have h2 := fun hI m => h2' m hI
      by_cases hin : |x.1 + l * (2 * π) - v p| ≤ η p
      · exact Or.inl hin
      refine Or.inr ⟨fun p' hp' hI m => ?_, h2, h4⟩
      by_cases hpp : p' = p
      · subst hpp
        exact h3 (not_le.1 hin) m
      · exact h1 p' hp' hI hpp m
    filter_upwards [hsev, hwev] with x ⟨hxlt, hxs⟩ hx
    refine ⟨fun hst _ => ?_, fun hpos hxτ _ => ?_⟩
    · rcases hx with hin | ⟨h1, h2, h3⟩
      · exact hmemB x hin hxlt.le hxs hst
      · rw [hLout hst h1 h2, h3]
    · rcases hx with hin | ⟨h1, h2, h3⟩
      · exact hbeside x hin hpos hxτ hxs
      · rw [hvert (fun h0 => by simp [h0] at hpos) hxτ hpos fun y' hy' _ =>
          hfree (fun p' hp' hI m => (h1 p' hp' hI m).le) (fun e' m => (h2 e' m).le) y' hy']
        exact h3
  -- the conclusion
  intro x hx y hy hxb hyb
  have hconst : L y = L x := by
    by_contra hne
    set W₁ : Set S := interior {z | z ∈ T → L z = L x}
    set W₂ : Set S := interior {z | z ∈ T → L z ≠ L x}
    have hcov : connectedComponentIn T x ⊆ W₁ ∪ W₂ := fun z hz => by
      have hzT := connectedComponentIn_subset _ _ hz
      by_cases e : L z = L x
      · exact Or.inl (mem_interior_iff_mem_nhds.2 ((hlocal z hzT).mono fun z' h' hT' =>
          (h' hT').trans e))
      · exact Or.inr (mem_interior_iff_mem_nhds.2 ((hlocal z hzT).mono fun z' h' hT' =>
          (h' hT').symm ▸ e))
    have hx₁ : x ∈ W₁ := mem_interior_iff_mem_nhds.2 (hlocal x hx)
    have hy₂ : y ∈ W₂ := mem_interior_iff_mem_nhds.2
      ((hlocal y (connectedComponentIn_subset _ _ hy)).mono fun z' h' hT' => (h' hT').symm ▸ hne)
    obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_connectedComponentIn W₁ W₂ isOpen_interior
      isOpen_interior hcov ⟨x, mem_connectedComponentIn hx, hx₁⟩ ⟨y, hy, hy₂⟩
    have h1 : z ∈ T → L z = L x := interior_subset (s := {z | z ∈ T → L z = L x}) hz1
    have h2 : z ∈ T → L z ≠ L x := interior_subset (s := {z | z ∈ T → L z ≠ L x}) hz2
    exact h2 (connectedComponentIn_subset _ _ hz) (h1 (connectedComponentIn_subset _ _ hz))
  have hnSig : ∀ z, (∀ i u t, |t| < τ → G i (u, t) ≠ z) → L z = M z := fun z hz => by
    simp only [hL, dif_neg (fun ⟨i, u, t, hs, he⟩ => hz i u t (hstripy hs) he : z ∉ Sig)]
  rw [hnSig x hxb, hnSig y hyb] at hconst
  have hyT : y ∈ T₀ := ⟨mem_univ _, fun hm => hm.elim
    (fun h' => (connectedComponentIn_subset _ _ hy).2 (Or.inl h')) fun h' => by
      obtain ⟨i, w, hw⟩ := mem_iUnion.1 h'
      exact hyb i w 0 (by simpa using hτ.1) hw⟩
  by_cases hxU : x ∈ PL ∪ PR
  · refine Or.inr fun z hz => ?_
    rcases hz with rfl | rfl
    · exact hxU
    · by_contra hyU
      simp only [hM, if_pos hxU, if_neg hyU] at hconst
      exact hyU (hconst ▸ mem_connectedComponentIn hyT)
  · refine Or.inl ?_
    by_cases hyU : y ∈ PL ∪ PR
    · simp only [hM, if_pos hyU, if_neg hxU] at hconst
      exact hconst ▸ hyU
    · simp only [hM, if_neg hxU, if_neg hyU] at hconst
      exact hconst ▸ mem_connectedComponentIn hyT

end FarFloer.Signs

end
