/-
Loops near a closed braid knot, read in the Artin presentation of the group of the closed braid.
-/
import Canon.Lemmas.Braid.ClosedBraidCore
import Canon.Lemmas.Braid.ClosedBraidGroup
import Canon.Lemmas.Braid.ClosedBraidSweep
import Canon.Lemmas.Braid.PageCircle
import Canon.Lemmas.FundamentalGroup.TorusLoop

/-!
# A meridian and a push-off of a closed braid knot, as words

Let `L` be a knot that is the closed braid of a non-empty word `w` on `n` strands, so that every
strand comes back to its slot after `N` runs through the word, and let `U` be a neighbourhood of
`L`.  `Braid.IsClosedBraid.exists_loops_presentedGroup` produces two loops of the complement of
`L` inside `U`, at one base point, and an isomorphism `E` of the fundamental group at this base
point with the group presented by the Artin relators of `w`, such that

* the first loop bounds a disc inside `U` and `E` carries its class to the generator `x_k₀`;
* the second loop is freely homotopic inside `U` to the knot, run through once, and `E` carries
  its class to the inverse of the class of a word `b` that conjugates `x_k₀` to its image
  under the `N`-th power of the Artin automorphism of `w`: `θ_w ^ N (x_k₀) = b x_k₀ b⁻¹`.

The loops live in the slice of the complement at the depth `1 / 4`, the page of
`Braid.IsClosedBraid.exists_mulEquiv_presentedGroup_slice`.  The first loop is the slice of a small
circle about the slot `k₀`; the second one carries a point `q₀` of this circle `N` times around
the closed braid, which is one run through the word repeated `N` times.  Closed up by an arc `a`
of the page from its base point to `q₀`, the second loop is the slice of the loop `a' a⁻¹` of the
page, where `a'` is the image of `a` under the `N`-th iterate of the map of the whole word
(`Braid.IsClosedBraid.homotopic_slice_flow`); and this iterate carries the loop `a c a⁻¹` around
the slot to `a' c a'⁻¹`, because near the slot it is the identity.

The hypothesis that the iterate is the identity near the slot `k₀` holds for every closed braid
knot (the strands make an even number of half turns in all); it is a hypothesis here and is
checked for the word at hand.

* `Braid.Straighten.exists_pos_forall_cylMap_wordMap_mem`: a thin neighbourhood of a strand.
* `Braid.Straighten.cocycle_symm`: a crossing function of the page on reversed paths.
* `Braid.IsClosedBraid.exists_loops_presentedGroup`: the two loops and their words.
-/

open scoped Manifold
open unitInterval Metric MulOpposite

namespace Braid

open Straighten FundamentalGroup

variable {n : ℕ}

namespace Straighten

/-- A thin neighbourhood of a strand: if the curve `s ↦ cylMap n m (wordMap v s c, s)`,
`0 ≤ s ≤ T`, lies in an open set `U`, then so do the curves through the points `c + z` of a
small disc about `c`. -/
theorem exists_pos_forall_cylMap_wordMap_mem (v : List (Fin (n - 1) × Bool)) (m : ℝ) (c : ℂ)
    (T : ℝ) {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hcore : ∀ s ∈ Set.Icc 0 T, cylMap n m (wordMap v s c, s) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ ∀ z : ℂ, ‖z‖ ≤ δ → ∀ s ∈ Set.Icc 0 T,
      cylMap n m (wordMap v s (c + z), s) ∈ U := by
  set G : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun x => cylMap n m (wordMap v x.2 (c + x.1), x.2) with hG
  have hGc : Continuous G := (continuous_cylMap n m).comp
    (((continuous_wordMap_prod v).comp
      (continuous_snd.prodMk (continuous_const.add continuous_fst))).prodMk continuous_snd)
  obtain ⟨u, t, hu, -, h0u, hTt, hut⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℂ))) (isCompact_Icc (a := (0 : ℝ)) (b := T))
    (hU.preimage hGc) (by
      rintro ⟨z, s⟩ ⟨hz, hs⟩
      obtain rfl : z = 0 := hz
      show cylMap n m (wordMap v s (c + 0), s) ∈ U
      rw [add_zero]
      exact hcore s hs)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  refine ⟨min (ε / 2) (1 / 8), by positivity, min_le_right _ _, fun z hz s hs => ?_⟩
  have hzu : z ∈ u := hεu (by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (hz.trans (min_le_left _ _)) (by linarith))
  exact hut (Set.mk_mem_prod hzu (hTt hs))

/-- A crossing function of the page is trivial on constant paths. -/
theorem cocycle_refl {Ψ : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ}
    (hM : ∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    {a : ℂ} (ha : a ∈ page n) : Ψ _ _ (Path.refl a) = 1 := by
  have h := hM (Path.refl a) (Path.refl a) (fun _ => ha) (fun _ => ha)
  rw [Path.refl_trans_refl] at h
  exact (mul_eq_left.1 h.symm)

/-- A crossing function of the page takes inverse values on reversed paths. -/
theorem cocycle_symm {Ψ : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ}
    (hM : ∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    (hH : ∀ {a b : ℂ} (p q : Path a b) (hp : ∀ t, p t ∈ page n) (hq : ∀ t, q t ∈ page n),
      (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → Ψ _ _ p = Ψ _ _ q)
    {a b : ℂ} (p : Path a b) (hp : ∀ t, p t ∈ page n) : Ψ _ _ p.symm = (Ψ _ _ p)⁻¹ := by
  have ha : a ∈ page n := by simpa using hp 0
  have h1 := hM p p.symm hp (Path.symm_mem hp)
  have h2 : Ψ _ _ (p.trans p.symm) = Ψ _ _ (Path.refl a) := by
    refine hH _ _ (Path.trans_mem hp (Path.symm_mem hp)) (fun _ => ha) ?_
    rw [Path.subtypeMk_trans p p.symm hp (Path.symm_mem hp)]
    exact ⟨(Path.Homotopy.reflTransSymm (p.subtypeMk hp)).symm⟩
  rw [h2, cocycle_refl hM ha] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

end Straighten

end Braid

namespace Braid

open Straighten FundamentalGroup

variable {n : ℕ}

/-- **Loops near a component of a closed braid, in the Artin presentation.**  Let `L` be the
closed braid of a non-empty word `w` on `n` strands whose component `c` starts in the slot `f c`,
let `U` be an open set that contains the component `c`, let `k₀` be a slot of its cycle, `N` the
number of runs through the word of this component, and suppose that the `N`-th iterate of the map
of the whole word is the identity near `k₀`.  Let `e` present the group at the base point of a
slice `ζ` of the page by the Artin relators, read off by `ψ` and the crossing function `Ψ`, as in
`Braid.IsClosedBraid.exists_mulEquiv_presentedGroup_slice`.  Then there are two loops `M` and
`Λ` at one point, a path from it to the base point and a word `b`, such that: `M` is freely
null-homotopic inside `U`; `Λ` is freely homotopic inside `U` to the component, run through once;
the path carries the class of `M` to `e x_k₀`; `b` conjugates `x_k₀` to its image under the
`N`-th iterate of the Artin automorphism; and the path carries the class of `Λ` to the inverse of
the class of `e b`. -/
theorem IsClosedBraidFrom.exists_loops_of_slice {m : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : w ≠ []) {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hf : IsClosedBraidFrom w f L) (c₀ : Fin m) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hLU : Set.range (L c₀) ⊆ U) {k₀ : Fin n}
    (hk₀ : (strandPerm w).SameCycle (f c₀) k₀) {N : ℕ} (hN : 0 < N)
    (hper : Function.minimalPeriod (strandPerm w) (f c₀) = N)
    (hfix : ∀ z : ℂ, ‖z‖ ≤ 1 / 8 →
      (wordMap w w.length)^[N] ((k₀.val : ℂ) + z) = (k₀.val : ℂ) + z)
    {ζ : C(↥(page n), ↥(L.carrierᶜ))}
    {ψ : FundamentalGroup ↥(page n) ⟨base n, base_mem_page n⟩ ≃* FreeGroup (Fin n)}
    {Ψ : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ}
    {e : PresentedGroup (Set.range (artinRelator w)) ≃*
      FundamentalGroup ↥(L.carrierᶜ) (ζ ⟨base n, base_mem_page n⟩)}
    (hζ : ∀ q, (ζ q : EuclideanSpace ℝ (Fin 3)) = wordChart w (q, 1 / 4))
    (hM : ∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    (hH : ∀ {a b : ℂ} (p q : Path a b) (hp : ∀ t, p t ∈ page n) (hq : ∀ t, q t ∈ page n),
      (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → Ψ _ _ p = Ψ _ _ q)
    (hC : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → Ψ _ _ p = 1)
    (hS : ∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
      Ψ _ _ p = MulOpposite.op (side k b * (side k a)⁻¹))
    (hψΨ : ∀ (l : Path (base n) (base n)) (hl : ∀ t, l t ∈ page n),
      ψ (VanKampen.loopClass (base_mem_page n) l hl) = (Ψ _ _ l).unop)
    (hψa : ∀ (a : Fin (n - 1) × Bool) (l : Path (base n) (base n)) (hl : ∀ t, l t ∈ page n)
      (hl' : ∀ t, pushLoop (letterMap a 1) (continuous_letterMap a 1) (letterMap_base a 1) l t ∈
        page n),
      ψ (VanKampen.loopClass (base_mem_page n)
          (pushLoop (letterMap a 1) (continuous_letterMap a 1) (letterMap_base a 1) l) hl') =
        artinLetterEquiv a (ψ (VanKampen.loopClass (base_mem_page n) l hl)))
    (he : ∀ g, e (PresentedGroup.mk _ (ψ g)) = FundamentalGroup.map ζ _ g) :
    ∃ (y : ↥(L.carrierᶜ)) (δ : Path y (ζ ⟨base n, base_mem_page n⟩)) (M Λ : Path y y)
      (b : FreeGroup (Fin n)),
      (∃ Hμ : C(I × I, U), (∀ r, Hμ (r, 0) = Hμ (r, 1)) ∧
        (∀ s, (Hμ (0, s) : EuclideanSpace ℝ (Fin 3)) = M s) ∧ ∀ s, Hμ (1, s) = Hμ (1, 0)) ∧
      (∃ (Hℓ : C(I × I, U)) (θ : C(I, ℝ)), θ 1 = θ 0 + 2 * Real.pi ∧
        (∀ r, Hℓ (r, 0) = Hℓ (r, 1)) ∧
        (∀ s, (Hℓ (0, s) : EuclideanSpace ℝ (Fin 3)) = L c₀ (θ s)) ∧
        ∀ s, (Hℓ (1, s) : EuclideanSpace ℝ (Fin 3)) = Λ s) ∧
      fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk M)) =
        e (PresentedGroup.of k₀) ∧
      (artinWordEquiv w)^[N] (FreeGroup.of k₀) = b * FreeGroup.of k₀ * b⁻¹ ∧
      fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk Λ)) =
        (e (PresentedGroup.mk _ b))⁻¹ := by
  classical
  have hL : IsClosedBraid w L := ⟨f, hf⟩
  have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨i₀, hi₀⟩ := hk₀
  -- the word repeated `N + 1` times, and the knot as a curve of its first strand
  set v : List (Fin (n - 1) × Bool) := (List.replicate (N + 1) w).flatten with hv
  set Φ : ℂ → ℂ := wordMap w w.length with hΦ
  have hcore : ∀ s : ℝ, 0 ≤ s → s ≤ ((N + 1 : ℕ) : ℝ) * w.length →
      cylMap n w.length (wordMap v s (k₀.val : ℂ), s) =
        L c₀ (2 * Real.pi * (i₀ + s / w.length) / N) := by
    intro s h0 h1
    rw [wordMap_natCast, ← hi₀, hf.cylMap_strand_flatten_replicate hw c₀ i₀ (N + 1) h0 h1, hper]
  -- the two facts on the `N + 1`-st power that the construction uses
  have hv0 : ∀ p : ℂ, wordMap v (1 / 4) p = wordMap w (1 / 4) p := by
    intro p
    have h := wordMap_flatten_replicate w (Nat.succ_pos N) (τ := 1 / 4) (by norm_num)
      (by linarith) p
    simpa using h
  have hv1 : ∀ p : ℂ, cylMap n w.length (wordMap v (1 / 4 + N * w.length) p,
      1 / 4 + N * w.length) = cylMap n w.length (wordMap w (1 / 4) (Φ^[N] p), 1 / 4) := by
    intro p
    have h := wordMap_flatten_replicate w (Nat.lt_succ_self N) (τ := 1 / 4) (by norm_num)
      (by linarith) p
    rw [add_comm (1 / 4 : ℝ), h]
    have h2 := cylMap_add_int_mul (n := n) (w.length : ℝ) (by linarith)
      (wordMap w (1 / 4) (Φ^[N] p)) (1 / 4) N
    rw [← h2]
    congr 2
    push_cast
    ring
  -- a thin neighbourhood of the knot inside `U`
  obtain ⟨δ, hδ, hδ8, hδU⟩ := exists_pos_forall_cylMap_wordMap_mem v (w.length : ℝ)
    (k₀.val : ℂ) (((N + 1 : ℕ) : ℝ) * w.length) hU
    (fun s hs => hLU (by
      rw [hcore s hs.1 hs.2]
      exact ⟨_, rfl⟩))
  -- the point below the slot, the circle about the slot, the arc from the base point
  set q₀ : ℂ := (k₀.val : ℂ) - δ * Complex.I with hq₀
  have hq₀' : q₀ = (k₀.val : ℂ) + -(δ * Complex.I) := sub_eq_add_neg _ _
  have hnormz : ‖-((δ : ℂ) * Complex.I)‖ = δ := by
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have hc := fun t => slotCircle_mem_page k₀ hδ hδ8 t
  have hcnorm : ∀ t, ‖slotCircle k₀ δ t - (k₀.val : ℂ)‖ = δ := by
    intro t
    show ‖(k₀.val : ℂ) - δ * Complex.I * Complex.exp (2 * Real.pi * t * Complex.I) -
      (k₀.val : ℂ)‖ = δ
    have h1 : (2 * (Real.pi : ℂ) * (t : ℝ) * Complex.I) = ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) *
        Complex.I := by
      push_cast
      ring
    rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hδ.le, h1, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hq₀p : q₀ ∈ page n := by simpa using hc 0
  have hbase_re : (base n).re = n - 1 / 4 := rfl
  have hbase_im : (base n).im = -2 := rfl
  have haC : ∀ t, Path.segment (base n) q₀ t ∈ pageCut n := by
    intro t
    have hre : (Path.segment (base n) q₀ t).re = (1 - (t : ℝ)) * (base n).re + t * q₀.re := by
      simp [Path.segment_apply, AffineMap.lineMap_apply_module]
    have him : (Path.segment (base n) q₀ t).im = (1 - (t : ℝ)) * (base n).im + t * q₀.im := by
      simp [Path.segment_apply, AffineMap.lineMap_apply_module]
    have hq₀re : q₀.re = k₀.val := by simp [hq₀]
    have hq₀im : q₀.im = -δ := by simp [hq₀]
    have hk : (k₀.val : ℝ) + 1 ≤ n := by exact_mod_cast k₀.isLt
    have ht0 := t.2.1
    have ht1 := t.2.2
    refine mem_pageCut_of_im_neg ?_ ?_
    · rw [hre, hbase_re, hq₀re]
      nlinarith
    · rw [him, hbase_im, hq₀im]
      nlinarith
  have hcutpage : pageCut n ⊆ page n := by
    rw [← pageCut_union_sheet n]
    exact Set.subset_union_left
  have haP : ∀ t, Path.segment (base n) q₀ t ∈ page n := fun t => hcutpage (haC t)
  -- the iterate of the map of the whole word: it preserves the page and fixes the circle
  have hΦc : Continuous Φ^[N] := (continuous_wordMap w _).iterate N
  have hΦpage : ∀ (j : ℕ) (p : ℂ), p ∈ page n → Φ^[j] p ∈ page n := by
    intro j
    induction j with
    | zero => exact fun p hp => hp
    | succ j ih =>
      intro p hp
      rw [Function.iterate_succ_apply']
      exact (wordMap_mem_page_iff w _).2 (ih p hp)
  have hΦbase : Φ^[N] (base n) = base n := Function.iterate_fixed (wordMap_base w _) N
  have hΦdisc : ∀ p : ℂ, ‖p - (k₀.val : ℂ)‖ ≤ 1 / 8 → Φ^[N] p = p := by
    intro p hp
    have h := hfix (p - (k₀.val : ℂ)) hp
    rwa [add_sub_cancel] at h
  have hΦq₀ : Φ^[N] q₀ = q₀ := by
    refine hΦdisc q₀ ?_
    rw [hq₀', add_sub_cancel_left, hnormz]
    exact hδ8
  -- the arc from the base point and its image, as paths of the plane
  set aC : Path (base n) q₀ := Path.segment (base n) q₀ with haCdef
  let aC' : Path (base n) q₀ :=
    { toFun := fun t => Φ^[N] (aC t)
      continuous_toFun := hΦc.comp aC.continuous
      source' := by rw [aC.source, hΦbase]
      target' := by rw [aC.target, hΦq₀] }
  have haP' : ∀ t, aC' t ∈ page n := fun t => hΦpage N _ (haP t)
  -- the same paths in the page, and the circle about the slot
  let a : Path (⟨base n, base_mem_page n⟩ : ↥(page n)) ⟨q₀, hq₀p⟩ := aC.subtypeMk haP
  let a' : Path (⟨base n, base_mem_page n⟩ : ↥(page n)) ⟨q₀, hq₀p⟩ := aC'.subtypeMk haP'
  let c : Path (⟨q₀, hq₀p⟩ : ↥(page n)) ⟨q₀, hq₀p⟩ := (slotCircle k₀ δ).subtypeMk hc
  have hζq : ∀ (p : ℂ) (hp : p ∈ page n), (ζ ⟨p, hp⟩ : EuclideanSpace ℝ (Fin 3)) =
      cylMap n w.length (wordMap v (1 / 4) p, 1 / 4) := by
    intro p hp
    rw [hζ, hv0]
    rfl
  have hsle : ∀ t : I, (1 / 4 + N * w.length * (t : ℝ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * w.length := by
    intro t
    have h1 := mul_nonneg (mul_nonneg hNR.le (by linarith : (0 : ℝ) ≤ w.length))
      (sub_nonneg.2 t.2.2)
    push_cast
    nlinarith
  have hs0 : ∀ t : I, (0 : ℝ) ≤ 1 / 4 + N * w.length * (t : ℝ) := by
    intro t
    have h1 := mul_nonneg (mul_nonneg hNR.le (by linarith : (0 : ℝ) ≤ w.length)) t.2.1
    linarith
  -- the push-off of the knot
  have hΛmem : ∀ t : I, cylMap n w.length (wordMap v (1 / 4 + N * w.length * t) q₀,
      1 / 4 + N * w.length * t) ∈ L.carrierᶜ := by
    intro t
    exact hL.cylMap_wordMap_flatten_replicate_notMem hw (N + 1) hq₀p (hs0 t) (hsle t)
  let Λ : Path (ζ ⟨q₀, hq₀p⟩) (ζ ⟨q₀, hq₀p⟩) :=
    { toFun := fun t => ⟨cylMap n w.length (wordMap v (1 / 4 + N * w.length * t) q₀,
        1 / 4 + N * w.length * t), hΛmem t⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous fun t : I => (1 / 4 + N * w.length * (t : ℝ) : ℝ) := by fun_prop
        exact (continuous_cylMap n _).comp (((continuous_wordMap_prod v).comp
          (h1.prodMk continuous_const)).prodMk h1)
      source' := by
        apply Subtype.ext
        rw [hζq]
        simp
      target' := by
        apply Subtype.ext
        rw [hζq]
        have h := hv1 q₀
        rw [hΦq₀, ← hv0] at h
        simpa using h }
  -- the disc of the circle
  have hcc : Continuous fun p : I × I => slotCircle k₀ δ p.2 :=
    (slotCircle k₀ δ).continuous.comp continuous_snd
  have hHμmem : ∀ p : I × I, cylMap n w.length (wordMap v (1 / 4) ((k₀.val : ℂ) +
      ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (slotCircle k₀ δ p.2 - (k₀.val : ℂ))), 1 / 4) ∈ U := by
    intro p
    have hp0 := p.1.2.1
    have hp1 := p.1.2.2
    refine hδU _ ?_ _ ⟨by norm_num, ?_⟩
    · rw [norm_mul, hcnorm, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith
    · push_cast
      nlinarith
  let Hμ : C(I × I, U) := ⟨fun p => ⟨_, hHμmem p⟩, by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : I × I => (k₀.val : ℂ) +
        ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (slotCircle k₀ δ p.2 - (k₀.val : ℂ)) := by fun_prop
    exact (continuous_cylMap n _).comp (((continuous_wordMap_prod v).comp
      (continuous_const.prodMk h1)).prodMk continuous_const)⟩
  -- the annulus between the knot and its push-off
  have hHℓmem : ∀ p : I × I, cylMap n w.length (wordMap v (1 / 4 + N * w.length * p.2)
      ((k₀.val : ℂ) + ((p.1 : ℝ) : ℂ) * -((δ : ℂ) * Complex.I)), 1 / 4 + N * w.length * p.2) ∈
        U := by
    intro p
    have hp0 := p.1.2.1
    have hp1 := p.1.2.2
    refine hδU _ ?_ _ ⟨hs0 p.2, hsle p.2⟩
    rw [norm_mul, hnormz, Complex.norm_real, Real.norm_of_nonneg hp0]
    nlinarith
  let Hℓ : C(I × I, U) := ⟨fun p => ⟨_, hHℓmem p⟩, by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : I × I => (1 / 4 + N * w.length * (p.2 : ℝ) : ℝ) := by fun_prop
    have h2 : Continuous fun p : I × I => (k₀.val : ℂ) +
        ((p.1 : ℝ) : ℂ) * -((δ : ℂ) * Complex.I) := by fun_prop
    exact (continuous_cylMap n _).comp (((continuous_wordMap_prod v).comp
      (h1.prodMk h2)).prodMk h1)⟩
  let θ : C(I, ℝ) := ⟨fun t => 2 * Real.pi * (i₀ + (1 / 4 + N * w.length * (t : ℝ)) / w.length) / N,
    by fun_prop⟩
  -- the isomorphism, at the base point of the loops
  let E : FundamentalGroup ↥(L.carrierᶜ) (ζ ⟨q₀, hq₀p⟩) ≃*
      PresentedGroup (Set.range (artinRelator w)) :=
    (fundamentalGroupMulEquivOfPath (a.map ζ.continuous).symm).trans e.symm
  have hEmap : ∀ (l : Path (base n) (base n)) (hl : ∀ t, l t ∈ page n)
      (γ : Path (ζ ⟨q₀, hq₀p⟩) (ζ ⟨q₀, hq₀p⟩)),
      Path.Homotopic ((a.map ζ.continuous).trans (γ.trans (a.map ζ.continuous).symm))
        ((l.subtypeMk hl).map ζ.continuous) →
      E (fromPath (Path.Homotopic.Quotient.mk γ)) = PresentedGroup.mk _ (Ψ _ _ l).unop := by
    intro l hl γ h
    show e.symm (fundamentalGroupMulEquivOfPath (a.map ζ.continuous).symm
      (fromPath (Path.Homotopic.Quotient.mk γ))) = _
    rw [fundamentalGroupMulEquivOfPath_mk, Path.symm_symm, MulEquiv.symm_apply_eq, ← hψΨ l hl, he]
    exact congrArg fromPath (Quotient.sound h)
  -- the meridian loop of the page and its image under the iterate
  set μC : Path (base n) (base n) := aC.trans ((slotCircle k₀ δ).trans aC.symm) with hμC
  have hμP : ∀ t, μC t ∈ page n :=
    Path.trans_mem haP (Path.trans_mem hc (Path.symm_mem haP))
  have hΨμ : Ψ _ _ μC = op (FreeGroup.of k₀) := by
    rw [hμC, hM _ _ haP (Path.trans_mem hc (Path.symm_mem haP)), hM _ _ hc (Path.symm_mem haP),
      hC aC haC, hC aC.symm (Path.symm_mem haC), cocycle_slotCircle hM hH hC hS k₀ hδ hδ8, one_mul,
      mul_one]
  set lC : Path (base n) (base n) := aC'.trans aC.symm with hlC
  have hlP : ∀ t, lC t ∈ page n := Path.trans_mem haP' (Path.symm_mem haP)
  have hΨl : Ψ _ _ lC = Ψ _ _ aC' := by
    rw [hlC, hM _ _ haP' (Path.symm_mem haP), hC aC.symm (Path.symm_mem haC), mul_one]
  set μC' : Path (base n) (base n) := aC'.trans ((slotCircle k₀ δ).trans aC'.symm) with hμC'
  have hμP' : ∀ t, μC' t ∈ page n :=
    Path.trans_mem haP' (Path.trans_mem hc (Path.symm_mem haP'))
  have hΨμ' : Ψ _ _ μC' = Ψ _ _ aC' * (op (FreeGroup.of k₀) * (Ψ _ _ aC')⁻¹) := by
    rw [hμC', hM _ _ haP' (Path.trans_mem hc (Path.symm_mem haP')),
      hM _ _ hc (Path.symm_mem haP'), cocycle_symm hM hH aC' haP',
      cocycle_slotCircle hM hH hC hS k₀ hδ hδ8]
  refine ⟨ζ ⟨q₀, hq₀p⟩, (a.map ζ.continuous).symm, c.map ζ.continuous, Λ, ((Ψ _ _ aC').unop)⁻¹,
    ⟨Hμ, ?_, ?_, ?_⟩,
    ⟨Hℓ, θ, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- the disc is a free homotopy
    intro r
    apply Subtype.ext
    show cylMap n w.length (wordMap v (1 / 4) ((k₀.val : ℂ) +
        ((1 - (r : ℝ) : ℝ) : ℂ) * (slotCircle k₀ δ 0 - (k₀.val : ℂ))), 1 / 4) =
      cylMap n w.length (wordMap v (1 / 4) ((k₀.val : ℂ) +
        ((1 - (r : ℝ) : ℝ) : ℂ) * (slotCircle k₀ δ 1 - (k₀.val : ℂ))), 1 / 4)
    rw [Path.source, Path.target]
  · -- it starts at the circle
    intro s
    show cylMap n w.length (wordMap v (1 / 4) ((k₀.val : ℂ) +
        ((1 - ((0 : I) : ℝ) : ℝ) : ℂ) * (slotCircle k₀ δ s - (k₀.val : ℂ))), 1 / 4) =
      (ζ ⟨slotCircle k₀ δ s, hc s⟩ : EuclideanSpace ℝ (Fin 3))
    rw [hζq]
    congr 3
    simp
  · -- it ends at a point
    intro s
    apply Subtype.ext
    show cylMap n w.length (wordMap v (1 / 4) ((k₀.val : ℂ) +
        ((1 - ((1 : I) : ℝ) : ℝ) : ℂ) * (slotCircle k₀ δ s - (k₀.val : ℂ))), 1 / 4) =
      cylMap n w.length (wordMap v (1 / 4) ((k₀.val : ℂ) +
        ((1 - ((1 : I) : ℝ) : ℝ) : ℂ) * (slotCircle k₀ δ 0 - (k₀.val : ℂ))), 1 / 4)
    simp
  · -- the knot is run through once
    show 2 * Real.pi * (i₀ + (1 / 4 + N * w.length * ((1 : I) : ℝ)) / w.length) / N =
      2 * Real.pi * (i₀ + (1 / 4 + N * w.length * ((0 : I) : ℝ)) / w.length) / N + 2 * Real.pi
    have h1 : (w.length : ℝ) ≠ 0 := by linarith
    have h2 : (N : ℝ) ≠ 0 := hNR.ne'
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
    field_simp
    ring
  · -- the annulus is a free homotopy
    intro r
    apply Subtype.ext
    show cylMap n w.length (wordMap v (1 / 4 + N * w.length * ((0 : I) : ℝ))
        ((k₀.val : ℂ) + ((r : ℝ) : ℂ) * -((δ : ℂ) * Complex.I)),
          1 / 4 + N * w.length * ((0 : I) : ℝ)) =
      cylMap n w.length (wordMap v (1 / 4 + N * w.length * ((1 : I) : ℝ))
        ((k₀.val : ℂ) + ((r : ℝ) : ℂ) * -((δ : ℂ) * Complex.I)),
          1 / 4 + N * w.length * ((1 : I) : ℝ))
    have h1 : ‖((r : ℝ) : ℂ) * -((δ : ℂ) * Complex.I)‖ ≤ 1 / 8 := by
      rw [norm_mul, hnormz, Complex.norm_real, Real.norm_of_nonneg r.2.1]
      nlinarith [r.2.1, r.2.2]
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_zero, add_zero, mul_one]
    rw [hv1, hfix _ h1, hv0]
  · -- it starts at the knot
    intro s
    show cylMap n w.length (wordMap v (1 / 4 + N * w.length * (s : ℝ))
        ((k₀.val : ℂ) + (((0 : I) : ℝ) : ℂ) * -((δ : ℂ) * Complex.I)),
          1 / 4 + N * w.length * (s : ℝ)) = L c₀ (θ s)
    simp only [Set.Icc.coe_zero, Complex.ofReal_zero, zero_mul, add_zero]
    exact hcore _ (hs0 s) (hsle s)
  · -- it ends at the push-off
    intro s
    show cylMap n w.length (wordMap v (1 / 4 + N * w.length * (s : ℝ))
        ((k₀.val : ℂ) + (((1 : I) : ℝ) : ℂ) * -((δ : ℂ) * Complex.I)),
          1 / 4 + N * w.length * (s : ℝ)) =
      cylMap n w.length (wordMap v (1 / 4 + N * w.length * (s : ℝ)) q₀,
        1 / 4 + N * w.length * (s : ℝ))
    rw [Set.Icc.coe_one, Complex.ofReal_one, one_mul, ← hq₀']
  · -- the class of the circle
    refine e.symm.injective ((hEmap μC hμP (c.map ζ.continuous) ?_).trans ?_)
    rotate_left
    · rw [hΨμ, e.symm_apply_apply]
      rfl
    · have e0 : μC.subtypeMk hμP = a.trans (c.trans a.symm) := by
        rw [Path.subtypeMk_trans aC _ haP (Path.trans_mem hc (Path.symm_mem haP)),
          Path.subtypeMk_trans _ _ hc (Path.symm_mem haP)]
        rfl
      rw [e0, Path.map_trans, Path.map_trans, Path.map_symm]
  · -- the Artin automorphism of the power of the word
    have hvlen : (((List.replicate N w).flatten.length : ℕ) : ℝ) = N * w.length := by
      rw [length_flatten_replicate]
      push_cast
      rfl
    have hpush : pushLoop (wordMap (List.replicate N w).flatten (List.replicate N w).flatten.length)
        (continuous_wordMap _ _) (wordMap_base _ _) μC = μC' := by
      ext t
      rw [pushLoop_apply, hvlen, wordMap_flatten_replicate_length, hμC, hμC']
      simp only [Path.trans_apply]
      split_ifs
      · rfl
      · exact hΦdisc _ (by rw [hcnorm]; exact hδ8)
      · rfl
    have key := mulEquiv_loopClass_pushLoop_wordMap ψ hψa (List.replicate N w).flatten μC hμP
      (pushLoop_wordMap_mem_page _ hμP)
    rw [VanKampen.loopClass_congr _ hpush _ hμP', hψΨ μC' hμP', hψΨ μC hμP, hΨμ, hΨμ', unop_op,
      artinWordEquiv_flatten_replicate] at key
    rw [← key, inv_inv]
    simp [mul_assoc]
  · -- the class of the push-off
    refine e.symm.injective ((hEmap lC hlP Λ ?_).trans ?_)
    rotate_left
    · rw [hΨl, map_inv, e.symm_apply_apply, map_inv, inv_inv]
    have e0 : lC.subtypeMk hlP = a'.trans a.symm := by
      rw [Path.subtypeMk_trans aC' _ haP' (Path.symm_mem haP)]
      rfl
    rw [e0]
    exact hL.homotopic_slice_flow hw N ζ hζ a a' (fun t => rfl) Λ (fun t => rfl)

/-- **Loops near a closed braid knot, in the Artin presentation.**  Let `L` be a knot that is
the closed braid of a non-empty word `w` on `n` strands, all of whose strands come back to their
slots after exactly `N` runs through the word, let `U` be an open set that contains `L`, and let
`k₀` be a slot near which the `N`-th iterate of the map of the whole word is the identity.  Then
there are a base point `y` of the complement of `L`, two loops `M` and `Λ` at `y`, an isomorphism
`E` of the fundamental group at `y` with the group presented by the Artin relators of `w`, and a
word `b`, such that: `M` is freely null-homotopic inside `U`; `Λ` is freely homotopic inside `U`
to the knot, run through once (`s ↦ L 0 (θ s)` with `θ 1 = θ 0 + 2π`); `E` carries the class of
`M` to the generator `x_k₀`; `b` conjugates `x_k₀` to its image under the `N`-th iterate of the
Artin automorphism of `w`; and `E` carries the class of `Λ` to the inverse of the class of
`b`. -/
theorem IsClosedBraid.exists_loops_presentedGroup {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : IsClosedBraid w L) {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hLU : L.carrier ⊆ U) (k₀ : Fin n) {N : ℕ} (hN : 0 < N)
    (hper : ∀ k : Fin n, Function.minimalPeriod (strandPerm w) k = N)
    (hfix : ∀ z : ℂ, ‖z‖ ≤ 1 / 8 →
      (wordMap w w.length)^[N] ((k₀.val : ℂ) + z) = (k₀.val : ℂ) + z) :
    ∃ (y : ↥(L.carrierᶜ)) (M Λ : Path y y)
      (E : FundamentalGroup ↥(L.carrierᶜ) y ≃* PresentedGroup (Set.range (artinRelator w)))
      (b : FreeGroup (Fin n)),
      (∃ Hμ : C(I × I, U), (∀ r, Hμ (r, 0) = Hμ (r, 1)) ∧
        (∀ s, (Hμ (0, s) : EuclideanSpace ℝ (Fin 3)) = M s) ∧ ∀ s, Hμ (1, s) = Hμ (1, 0)) ∧
      (∃ (Hℓ : C(I × I, U)) (θ : C(I, ℝ)), θ 1 = θ 0 + 2 * Real.pi ∧
        (∀ r, Hℓ (r, 0) = Hℓ (r, 1)) ∧
        (∀ s, (Hℓ (0, s) : EuclideanSpace ℝ (Fin 3)) = L 0 (θ s)) ∧
        ∀ s, (Hℓ (1, s) : EuclideanSpace ℝ (Fin 3)) = Λ s) ∧
      E (fromPath (Path.Homotopic.Quotient.mk M)) = PresentedGroup.of k₀ ∧
      (artinWordEquiv w)^[N] (FreeGroup.of k₀) = b * FreeGroup.of k₀ * b⁻¹ ∧
      E (fromPath (Path.Homotopic.Quotient.mk Λ)) = (PresentedGroup.mk _ b)⁻¹ := by
  obtain ⟨f, hf⟩ := id hL
  obtain ⟨ζ, ψ, Ψ, e, hζ, hM, hH, hC, hS, hψΨ, hψa, he⟩ :=
    hL.exists_mulEquiv_presentedGroup_slice hw
  obtain ⟨y, δ, M, Λ, b, hμ, hℓ, hEM, hb, hEΛ⟩ := hf.exists_loops_of_slice hw 0 hU
    (by rintro _ ⟨t, rfl⟩; exact hLU (Knot.Link.mem_carrier.2 ⟨0, t, rfl⟩))
    (hf.exists_zpow_strandPerm_apply_eq k₀) hN (hper _) hfix hζ hM hH hC hS hψΨ hψa he
  exact ⟨y, M, Λ, (fundamentalGroupMulEquivOfPath δ).trans e.symm, b, hμ, hℓ,
    (congrArg e.symm hEM).trans (e.symm_apply_apply _), hb,
    (congrArg e.symm hEΛ).trans (by rw [map_inv, e.symm_apply_apply])⟩

end Braid
