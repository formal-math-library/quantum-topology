import Canon.Lemmas.DiscEmbedding.Good.CompressedKernel
import Canon.Lemmas.DiscEmbedding.Good.CompressedTorus
import Canon.Lemmas.DiscEmbedding.Good.Fold.Compressed
import Canon.Lemmas.DiscEmbedding.Grope.TorusSources

/-!
# Dual discs before general position

Let a plumbed disc `E` leave the slab over the level `N` of one torus of a dual system along the
line `Im z = 1/2` at the height `η₀`, and let the curves of all tori at low real levels be
null-homotopic off the slab.  The compressed torus of the level `N` along two thin parallels of
`E` is then a thickened immersed disc with the germ of the torus at a small circle about the
puncture, it misses all tori of still lower levels, and their curves lie off it in the commutator
subgroup of the kernel of `π₁` of the complement of the hole.

## Main definitions

* `DiscEmbedding.PreDual`: such an immersed disc.

## Main results

* `DiscEmbedding.exists_preDual`: the compressed torus is one.
-/

open Set Metric Function Complex Filter Topology
open FundamentalGroup (RepresentsLoop exists_unitInterval_exp_eq)
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- Points over the middle of the torus are far from the punctures. -/
theorem lt_norm_sub_of_middle {z l : ℂ} (hl : l ∈ gaussLattice) (h : |z.im - 1 / 2| < 1 / 4) :
    1 / 4 < ‖z - l‖ := by
  obtain ⟨-, n, hn⟩ := mem_gaussLattice.1 hl
  refine lt_of_lt_of_le ?_ (abs_im_le_norm _)
  rw [sub_im, hn]
  rw [abs_lt] at h
  rcases le_or_gt n 0 with h0 | h0
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h0
    exact lt_abs.2 (Or.inl (by linarith))
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
    exact lt_abs.2 (Or.inr (by linarith))

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {W : Set M} {ι : Type*}

/-- A dual disc before general position: a thickened immersion with the germ of the torus of a
level at a small circle, missed by all lower levels, whose curves lie off it in the commutator
subgroup of the kernel over the complement of the hole. -/
structure PreDual (S : DualSystem J W ι) (i : ι) where
  /-- The level. -/
  level : ℝ
  /-- The radius of the small disc. -/
  holeRadius : ℝ
  /-- The thickened disc. -/
  toFun : ℂ × ℂ → M
  /-- The radius of the fibres. -/
  radius : ℝ
  /-- The level below which the tori miss it. -/
  deepLevel : ℝ
  /-- The level is at most `0`. -/
  level_nonpos : level ≤ 0
  /-- The small disc is small. -/
  holeRadius_mem : 0 < holeRadius ∧ holeRadius < 1 / 4
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The deep level is at most `0`. -/
  deepLevel_nonpos : deepLevel ≤ 0
  /-- The map is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ toFun (ball 0 2 ×ˢ ball 0 radius)
  /-- The differential is bijective. -/
  bijective_mfderiv : ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) radius,
    Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J toFun q)
  /-- It lands in the interior. -/
  mem_interior : ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) radius, toFun q ∈ J.interior M
  /-- Near its rim the disc is the torus. -/
  germ : ∀ p v : ℂ, 3 / 4 < ‖p‖ → ‖v‖ < radius →
    toFun (p, v) = S.torus i (holeRadius / p, level + v)
  /-- The open disc lies in `W` off the small disc. -/
  mem_diff : ∀ p : ℂ, ‖p‖ < 1 → toFun (p, 0) ∈
    W \ (fun z => S.torus i (z, (level : ℂ))) '' closedBall 0 holeRadius
  /-- Deep tori miss it and the small disc. -/
  notMem_deep : ∀ k z w, w.re ≤ deepLevel → z ∉ gaussLattice →
    S.torus k (z, w) ∉ (fun p => toFun (p, 0)) '' closedBall 0 1 ∪
      (fun z => S.torus i (z, (level : ℂ))) '' closedBall 0 holeRadius
  /-- Their curves lie in the commutator subgroup of the kernel. -/
  commutatorKer : ∀ k,
    IsInCommutatorKer (sdiff_subset :
      (W \ (fun z => S.torus i (z, (level : ℂ))) '' closedBall 0 holeRadius) \
        (fun p => toFun (p, 0)) '' closedBall 0 1 ⊆
      W \ (fun z => S.torus i (z, (level : ℂ))) '' closedBall 0 holeRadius)
      (S.torus k) (Complex.I / 2) 1 (deepLevel : ℂ) ∧
    IsInCommutatorKer (sdiff_subset :
      (W \ (fun z => S.torus i (z, (level : ℂ))) '' closedBall 0 holeRadius) \
        (fun p => toFun (p, 0)) '' closedBall 0 1 ⊆
      W \ (fun z => S.torus i (z, (level : ℂ))) '' closedBall 0 holeRadius)
      (S.torus k) (1 / 2) Complex.I (deepLevel : ℂ)

/-- The collar of a plumbed disc is its only part near the slab. -/
theorem eventually_mem_collar {E : PlumbedDiscs J M Unit} {Q : Set M} (hQ : IsClosed Q)
    (hEQ : ∀ x : ℂ, ‖x‖ < 1 → E.toFun () (x, 0) ∉ Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ q : ℂ, ‖q‖ ≤ 1 → E.toFun () (q, (a : ℂ)) ∈ Q →
      ∃ ζ : ℂ, exp (2 * Real.pi * I * ζ) = q ∧ ζ.im ∈ Ico 0 ε := by
  set U : Set (ℂ × ℂ) := {p | p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) E.radius ∧
    (Real.exp (-(2 * Real.pi * ε)) < ‖p.1‖ ∨ E.toFun () p ∉ Q)} with hU
  have hUo : IsOpen U := by
    have h1 : U = ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) E.radius ∩
        {p : ℂ × ℂ | Real.exp (-(2 * Real.pi * ε)) < ‖p.1‖} ∪
        (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) E.radius ∩ E.toFun () ⁻¹' Qᶜ) := by
      ext p
      simp only [hU, mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]
      tauto
    rw [h1]
    exact ((isOpen_ball.prod isOpen_ball).inter (isOpen_lt (by fun_prop) (by fun_prop))).union
      ((E.contMDiffOn ()).continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball)
        hQ.isOpen_compl)
  obtain ⟨δ, hδ, hsub⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_singleton (x := (0 : ℂ)))).exists_thickening_subset_open hUo (fun p ⟨hp, hp'⟩ => by
      obtain ⟨x, v⟩ := p
      obtain rfl : v = 0 := hp'
      have hx : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hp
      refine ⟨⟨mem_ball_zero_iff.2 (show ‖x‖ < 2 by linarith), mem_ball_self E.radius_pos⟩, ?_⟩
      rcases hx.lt_or_eq with h | h
      · exact Or.inr (hEQ x h)
      · exact Or.inl (h ▸ Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with a ha q hq hmem
  have h := hsub (mem_thickening_iff.2 ⟨(q, 0), ⟨mem_closedBall_zero_iff.2 hq, rfl⟩,
    show dist (q, (a : ℂ)) (q, (0 : ℂ)) < δ by simpa [Prod.dist_eq, hδ] using ha⟩)
  have hlt := h.2.resolve_right (not_not.2 hmem)
  have hq0 : q ≠ 0 := fun h0 => by
    simp only [h0, norm_zero] at hlt
    linarith [Real.exp_pos (-(2 * Real.pi * ε))]
  refine ⟨log q / (2 * Real.pi * I), by rw [mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log hq0], ?_⟩
  have him : (log q / (2 * Real.pi * I)).im = -Real.log ‖q‖ / (2 * Real.pi) := by
    rw [show log q / (2 * Real.pi * I) = -(log q * I) / ((2 * Real.pi : ℝ) : ℂ) by
      push_cast; field_simp; rw [I_sq]; ring, div_ofReal_im, neg_im, mul_im, I_re, I_im, log_re]
    ring
  rw [him]
  have hlog : Real.log ‖q‖ ≤ 0 := Real.log_nonpos (norm_nonneg q) hq
  have hlog' : -(2 * Real.pi * ε) < Real.log ‖q‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hq0)).2 hlt
  exact ⟨div_nonneg (by linarith) (by positivity),
    (div_lt_iff₀ (by positivity)).2 (by linarith)⟩

/-- A point `1 / 2 + i y` is no puncture. -/
theorem half_add_notMem (y : ℝ) : (1 / 2 + y * Complex.I : ℂ) ∉ gaussLattice := fun h => by
  obtain ⟨⟨n, hn⟩, -⟩ := mem_gaussLattice.1 h
  have h2 : (2 * n : ℤ) = (1 : ℝ) := by
    push_cast
    simp at hn
    linarith
  have : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- A point `i / 2 + y` is no puncture. -/
theorem half_I_add_notMem (y : ℝ) : (Complex.I / 2 + y * 1 : ℂ) ∉ gaussLattice := fun h => by
  obtain ⟨-, n, hn⟩ := mem_gaussLattice.1 h
  have h2 : (2 * n : ℤ) = (1 : ℝ) := by
    push_cast
    simp at hn
    linarith
  have : 2 * n = 1 := by exact_mod_cast h2
  omega

variable [T2Space M] [IsManifold J ∞ M] [LocallyPathConnectedSpace M] [LocallyCompactSpace M]

/-- **The compressed torus is a dual disc before general position**, and it is foldable. -/
theorem exists_preDual [Finite ι] (hopen : IsOpen (J.interior M)) (hW : IsOpen W)
    (hWJ : W ⊆ J.interior M) (S : DualSystem J W ι) (i : ι) {N η₀ ε₀ : ℝ} (hη₀ : 0 < η₀)
    (hηε : η₀ ≤ ε₀) (hε₀ : ε₀ ≤ 1 / 2) (hN : N + ε₀ ≤ 0) {j : ℤ} {E : PlumbedDiscs J M Unit}
    {ε : ℝ} (hε : 0 < ε)
    (hcollar : ∀ ζ v : ℂ, |ζ.im| < ε → ‖v‖ < ε → E.toFun () (exp (2 * Real.pi * I * ζ), v) =
      S.torus i (⟨ζ.re, 1 / 2 + (exp (-(turnAngle j ζ.re : ℝ) * I) * v).re⟩,
        ⟨N + (exp (-(turnAngle j ζ.re : ℝ) * I) * v).im, η₀ + ζ.im⟩))
    (hE : ∀ x ∈ closedBall (0 : ℂ) 1,
      E.toFun () (x, 0) ∈ W \ slab (S.torus i) N ε₀ η₀ ↔ ‖x‖ < 1)
    {N₁ : ℝ} (hN₁ : N₁ < N - ε₀)
    (hnull : ∀ k, ∀ a : ℝ, a ≤ N₁ →
      IsNullIn (W \ slab (S.torus i) N ε₀ η₀) (S.torus k) (I / 2) 1 a ∧
        IsNullIn (W \ slab (S.torus i) N ε₀ η₀) (S.torus k) (1 / 2) I a) :
    ∃ P : PreDual S i,
      IsFoldable J W (S.torus i) P.level P.holeRadius fun p => P.toFun (p, 0) := by
  classical
  set R := S.torus i with hRdef
  have hR : IsTube J gaussLattice R := S.isTube i
  set Q := slab R N ε₀ η₀ with hQ
  have hQc : IsCompact Q := isCompact_slab hR N ε₀ η₀
  have hre0 : ∀ {w : ℂ}, |w.re - N| ≤ ε₀ → w.re ≤ 0 := fun h => by linarith [(abs_le.1 h).2]
  have hlineW : ∀ (y : ℝ) (w : ℂ), |w.re - N| ≤ ε₀ → R (1 / 2 + y * I, w) ∈ W := fun y w h =>
    (S.mem_iff i _ w (hre0 h)).2 (half_add_notMem y)
  -- the disc lies in `W` and misses a disc about the puncture of the level
  set quarter : Set M := (fun z => R (z, (N : ℂ))) '' closedBall 0 (1 / 4) with hquarter
  have hquartQ : quarter ⊆ Q := image_subset_iff.2 fun z _ =>
    ⟨(z, (N : ℂ)), ⟨by simp [(hη₀.trans_le hηε).le],
      by simp [(hη₀.trans_le hηε).le, hη₀.le]⟩, rfl⟩
  have hrim : ∀ x : ℂ, ‖x‖ = 1 →
      ∃ s : ℝ, E.toFun () (x, 0) = R (⟨s, 1 / 2⟩, ⟨N, η₀⟩) := fun x hx => by
    obtain ⟨s, hs⟩ := exists_unitInterval_exp_eq ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
    have hexp : exp (2 * Real.pi * I * ((s : ℝ) : ℂ)) = x := by
      rw [← show ((Circle.exp (2 * Real.pi * (s : ℝ)) : Circle) : ℂ) = x from
        congrArg Subtype.val hs, Circle.coe_exp]
      push_cast
      ring_nf
    have h := hcollar (s : ℝ) 0 (by simpa using hε) (by simpa using hε)
    rw [hexp] at h
    exact ⟨s, h.trans (by simp)⟩
  have hEW : E.support ⊆ W ∩ quarterᶜ := fun y hy => by
    obtain ⟨⟨⟩, hy⟩ := mem_iUnion.1 hy
    obtain ⟨x, hx, rfl⟩ := hy
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
    · exact ⟨((hE x hx).2 h).1, fun h' => ((hE x hx).2 h).2 (hquartQ h')⟩
    · obtain ⟨s, hs⟩ := hrim x h
      simp only [hs]
      refine ⟨?_, ?_⟩
      · refine (S.mem_iff i _ _ (by simp; linarith [hη₀.le, hηε])).2 fun hl => ?_
        have := lt_norm_sub_of_middle (z := (⟨s, 1 / 2⟩ : ℂ)) hl (by norm_num)
        simp at this
        linarith
      · rintro ⟨z, -, he⟩
        have := congrArg Complex.im ((hR.eq_iff _ _).1 he).1
        simp only [ofReal_im] at this
        linarith
  have hEc : IsCompact E.support := isCompact_iUnion fun j =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((E.contMDiffOn j).continuousOn.comp (by fun_prop) fun x hx =>
        ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt one_lt_two),
          mem_ball_self E.radius_pos⟩)
  obtain ⟨Kn, hKn, hKnE, hKnW⟩ :=
    exists_compact_between hEc hW (hEW.trans inter_subset_left)
  obtain ⟨Na, hNa⟩ := S.thin Kn hKnW hKn
  set N₂ := min N₁ (Na - 1) with hN₂
  have hN₂1 : N₂ ≤ N₁ := min_le_left _ _
  have hN₂a : N₂ < Na := (min_le_right _ _).trans_lt (by linarith)
  -- the curves at the deep level
  let cd : Bool → ℂ × ℂ := fun b => if b then (I / 2, 1) else (1 / 2, I)
  have hcd : ∀ (b : Bool) (s : ℝ), (cd b).1 + s * (cd b).2 ∉ gaussLattice := by
    intro b s
    cases b
    · exact half_add_notMem s
    · exact half_I_add_notMem s
  have hex : ∀ kb : ι × Bool, ∃ γ : C(Circle, ↥((W \ Q) \ E.support)),
      (∀ s : ℝ, (γ (Circle.exp (2 * Real.pi * s)) : M) =
        S.torus kb.1 ((cd kb.2).1 + s * (cd kb.2).2, (N₂ : ℂ))) ∧
      ((ContinuousMap.inclusion (sdiff_subset : (W \ Q) \ E.support ⊆ W \ Q)).comp
        γ).Nullhomotopic := by
    rintro ⟨k, b⟩
    obtain ⟨γ, hγ, hnull'⟩ : IsNullIn (W \ Q) (S.torus k) (cd b).1 (cd b).2 N₂ := by
      cases b
      exacts [(hnull k N₂ hN₂1).2, (hnull k N₂ hN₂1).1]
    have hmem : ∀ z : Circle, (γ z : M) ∉ E.support := fun z hz => by
      obtain ⟨s, rfl⟩ := exists_unitInterval_exp_eq z
      rw [hγ] at hz
      exact hNa k _ _ (by simpa using hN₂a) (interior_subset (hKnE hz))
    exact ⟨⟨fun z => ⟨γ z, (γ z).2, hmem z⟩, by fun_prop⟩, hγ, hnull'⟩
  choose γ hγval hγnull using hex
  obtain ⟨O, hO, hEO, e₀, he₀, hker⟩ := exists_open_forall_mem_commutator_ker hopen hW hWJ hR
    hη₀ (hη₀.trans_le hηε) (fun y w h _ => hlineW y w h) hE
    ⟨ε, hε, fun t v ht hte hv => by
      have h := hcollar ⟨1 / 2, t⟩ v (by simpa [abs_of_nonneg ht] using hte) hv
      have hexp : exp (2 * Real.pi * I * ⟨1 / 2, t⟩) =
          -(Real.exp (-(2 * Real.pi * t)) : ℂ) := by
        have hsplit : 2 * (Real.pi : ℂ) * I * ⟨1 / 2, t⟩ =
            Real.pi * I + ((-(2 * Real.pi * t) : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
          all_goals ring
        rw [hsplit, exp_add, exp_pi_mul_I, ← ofReal_exp]
        ring
      rw [hexp] at h
      rw [h]
      congr 1
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [turnAngle]⟩ γ hγnull
  set O' := O ∩ (interior Kn ∩ quarterᶜ) with hO'
  have hquartc : IsClosed quarter :=
    ((isCompact_closedBall _ _).image (hR.contMDiff.continuous.comp (by fun_prop))).isClosed
  have hO'o : IsOpen O' := hO.inter (isOpen_interior.inter hquartc.isOpen_compl)
  have hEO' : ∀ x : ℂ, ‖x‖ ≤ 1 → E.toFun () (x, 0) ∈ O' := fun x hx => by
    have hx' : E.toFun () (x, 0) ∈ E.support :=
      mem_iUnion.2 ⟨(), x, mem_closedBall_zero_iff.2 hx, rfl⟩
    exact ⟨hEO hx', hKnE hx', (hEW hx').2⟩
  -- thin parallels and a small hole
  have hEQ : ∀ x : ℂ, ‖x‖ < 1 → E.toFun () (x, 0) ∉ Q := fun x hx =>
    ((hE x (mem_closedBall_zero_iff.2 hx.le)).2 hx).2
  have hcol := eventually_mem_collar hQc.isClosed hEQ hε
  have hcolR : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ q : ℂ, ‖q‖ ≤ 1 → ∀ a : ℝ, |a| = e / 4 →
      E.toFun () (q, (a : ℂ)) ∈ Q → ∃ ζ : ℂ, exp (2 * Real.pi * I * ζ) = q ∧ ζ.im ∈ Ico 0 ε := by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hcol
    filter_upwards [Ioo_mem_nhdsGT hδ] with e ⟨he, heδ⟩ q hq a ha
    exact hball (by rw [dist_zero_right, Real.norm_eq_abs, ha]; linarith) q hq
  obtain ⟨δ, hδ, hδO⟩ : ∃ δ > 0, ∀ (q : ℂ) (a : ℝ), ‖q‖ ≤ 1 → |a| < δ →
      E.toFun () (q, (a : ℂ)) ∈ W := by
    obtain ⟨δ, hδ, hsub⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_singleton (x := (0 : ℂ)))).exists_thickening_subset_open
      ((E.contMDiffOn ()).continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball) hW)
      (fun q ⟨hq1, hq2⟩ => by
        obtain ⟨x, v⟩ := q
        obtain rfl : v = 0 := hq2
        exact ⟨⟨closedBall_subset_ball one_lt_two hq1, mem_ball_self E.radius_pos⟩,
          (hEW (mem_iUnion.2 ⟨(), x, hq1, rfl⟩)).1⟩)
    exact ⟨δ, hδ, fun q a hq ha => (hsub (mem_thickening_iff.2 ⟨(q, 0),
      ⟨mem_closedBall_zero_iff.2 hq, rfl⟩, by simp [Prod.dist_eq, hδ, ha]⟩)).2⟩
  have hfine : ∀ᶠ e : ℝ in 𝓝[>] 0, e / 4 < δ ∧ e < η₀ / 4 ∧ e / 4 < E.radius := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hδ (show 0 < η₀ / 4 by linarith))
      E.radius_pos)] with e he
    obtain ⟨h1, h2⟩ := lt_min_iff.1 he.2
    obtain ⟨h1, h3⟩ := lt_min_iff.1 h1
    exact ⟨by linarith [he.1], h3, by linarith [he.1]⟩
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, e < e₀ ∧ 0 < e ∧ e ≤ ε₀ ∧ e < 1 / 2 ∧ e < ε := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min he₀ (hη₀.trans_le hηε))
      (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hε))] with e he
    obtain ⟨h1, h2⟩ := lt_min_iff.1 he.2
    exact ⟨(lt_min_iff.1 h1).1, he.1, (lt_min_iff.1 h1).2.le, lt_min_iff.1 h2⟩
  obtain ⟨e, hct, ⟨heδ, heh, herE⟩, hcolE, hee₀, he, hee, he1, heε⟩ :=
    ((exists_compressedTorus hR N E.radius_pos hη₀ hε (E.contMDiffOn ()) (E.bijective_mfderiv ())
      (E.mem_interior ()) hcollar hO'o hEO').and (hfine.and (hcolR.and hsmall))).exists
  have hc4' : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c ∧ c < 1 / 4 :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)
  have hcπ' : ∀ᶠ c : ℝ in 𝓝[>] 0, Real.pi * c < 1 / 100 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 400 by norm_num)] with c hc
    nlinarith [Real.pi_lt_four, hc.1, hc.2]
  obtain ⟨c, ⟨D, r, hDdef, hr, hDs, hDb, hDi, hDrim, hDcore, -⟩, ⟨hc, hc4⟩, hH, hcπ⟩ :=
    (hct.and (hc4'.and (eventually_holeCoord.and hcπ'))).exists
  have hfold : IsFoldable J W R N c fun p => D (p, 0) := by
    rw [hDdef]
    exact isFoldable_compressedDisc S i (by linarith [hη₀.le, hηε]) hη₀ (hηε.trans hε₀) hε hcollar
      he heh hc hcπ hH (E.contMDiffOn ()) herE (by linarith)
      fun q a hq ha => hδO q a hq (by linarith)
  set hole : Set M := (fun z => R (z, (N : ℂ))) '' closedBall 0 c with hhole
  have hholeq : hole ⊆ quarter := image_mono (closedBall_subset_closedBall hc4.le)
  have hlattice : ∀ z : ℂ, (∀ l ∈ gaussLattice, c ≤ ‖z - l‖) → R (z, (N : ℂ)) ∈ W :=
    fun z hz => (S.mem_iff i z _ (by simp; linarith [hη₀.le, hηε])).2 fun hl => by
      have := hz z hl
      rw [sub_self, norm_zero] at this
      linarith
  -- where the core runs
  have hclass : ∀ p : ℂ, ‖p‖ ≤ 1 →
      (∃ z : ℂ, (∀ l ∈ gaussLattice, c ≤ ‖z - l‖) ∧
        (‖p‖ < 1 → ∀ l ∈ gaussLattice, c < ‖z - l‖) ∧ D (p, 0) = R (z, (N : ℂ))) ∨
      (∃ s t d : ℝ, t ∈ Icc 0 η₀ ∧ d ∈ Icc (-(e / 2)) (e / 2) ∧
        D (p, 0) = R (bandPlace (1 / 2) N
          (axisTurn j (radialTilt (η₀ / 2)) (⟨s, t⟩, (d : ℂ))))) ∨
      ∃ q : ℂ, ‖q‖ ≤ 1 ∧ D (p, 0) ∈ O' ∧ ∃ a : ℝ, |a| = e / 4 ∧
        D (p, 0) = E.toFun () (q, (a : ℂ)) := by
    intro p hp
    rcases hp.lt_or_eq with hp | hp
    · rcases hDcore p hp with ⟨z, hz, he'⟩ | hB | ⟨q, hq, hqO, he' | he'⟩
      · exact Or.inl ⟨z, fun l hl => (hz l hl).le, fun _ => hz, he'⟩
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr ⟨q, hq, hqO, e / 4, abs_of_pos (by linarith), he'⟩)
      · exact Or.inr (Or.inr ⟨q, hq, hqO, -(e / 4),
          by rw [abs_neg, abs_of_pos (by linarith)], by rw [he']; push_cast; ring_nf⟩)
    · refine Or.inl ⟨c / p, fun l hl => ?_, fun h => absurd hp h.ne, ?_⟩
      · have hn : ‖(c : ℂ) / p‖ = c := by
          rw [norm_div, hp, div_one, Complex.norm_of_nonneg hc.le]
        rcases eq_or_ne l 0 with rfl | hl0
        · rw [sub_zero, hn]
        · have h1 := one_le_norm_of_mem_gaussLattice hl hl0
          have h2 := norm_sub_norm_le l ((c : ℂ) / p)
          rw [norm_sub_rev, hn] at h2
          linarith
      · rw [hDrim p 0 (by linarith) (by simpa using hr), add_zero]
  have hband : ∀ {s t d : ℝ}, t ∈ Icc 0 η₀ → d ∈ Icc (-(e / 2)) (e / 2) →
      let q := bandPlace (1 / 2) N (axisTurn j (radialTilt (η₀ / 2)) (⟨s, t⟩, (d : ℂ)))
      R q ∈ W ∧ R q ∈ Q ∧ R q ∉ quarter := fun {s t d} ht hd => by
    obtain ⟨hs, hy, hrew, himw⟩ := bandPoint_mem (j := j) (N := N) (s := s) hη₀ hηε hε₀ hee he1 ht hd
    refine ⟨(S.mem_iff i _ _ (hre0 hrew)).2 fun hl => ?_, ⟨_, ⟨hrew, himw⟩, rfl⟩, ?_⟩
    · have := lt_norm_sub_of_middle (l := (bandPlace (1 / 2) N
        (axisTurn j (radialTilt (η₀ / 2)) (⟨s, t⟩, (d : ℂ)))).1) hl hy
      rw [sub_self, norm_zero] at this
      linarith
    · rintro ⟨z, hz, he'⟩
      obtain ⟨-, hl⟩ := (hR.eq_iff _ _).1 he'
      have := lt_norm_sub_of_middle hl hy
      simp only [sub_sub_cancel] at this
      linarith [mem_closedBall_zero_iff.1 hz]
  have hcoreW : ∀ p : ℂ, ‖p‖ < 1 → D (p, 0) ∈ W \ hole := fun p hp => by
    rcases hclass p hp.le with ⟨z, hz, hz', he'⟩ | ⟨s, t, d, ht, hd, he'⟩ | ⟨q, hq, hqO, -⟩
    · refine ⟨he' ▸ hlattice z hz, ?_⟩
      rintro ⟨z', hzc, he''⟩
      rw [he'] at he''
      obtain ⟨-, hl⟩ := (hR.eq_iff _ _).1 he''
      have := hz' hp _ hl
      simp only [sub_sub_cancel] at this
      linarith [mem_closedBall_zero_iff.1 hzc]
    · rw [he']
      exact ⟨(hband ht hd).1, fun h => (hband ht hd).2.2 (hholeq h)⟩
    · exact ⟨hKnW (interior_subset hqO.2.1), fun h => hqO.2.2 (hholeq h)⟩
  set P : Set M := (fun p => D (p, 0)) '' closedBall 0 1 with hP
  have hPQ : P ⊆ Q ∪ O' := by
    rintro _ ⟨p, hp, rfl⟩
    rcases hclass p (mem_closedBall_zero_iff.1 hp) with
      ⟨z, -, -, he'⟩ | ⟨s, t, d, ht, hd, he'⟩ | ⟨q, hq, hqO, -⟩
    · exact Or.inl ⟨(z, (N : ℂ)), ⟨by simp [(hη₀.trans_le hηε).le],
        by simp [(hη₀.trans_le hηε).le, hη₀.le]⟩, he'.symm⟩
    · exact Or.inl (he' ▸ (hband ht hd).2.1 :)
    · exact Or.inr hqO
  have hN₂0 : N₂ ≤ 0 := by linarith [hη₀.le, hηε]
  have hdeep : ∀ k z w, w.re ≤ N₂ → z ∉ gaussLattice → S.torus k (z, w) ∉ P ∪ hole := by
    intro k z w hw hz h
    have hKn' : S.torus k (z, w) ∉ Kn := hNa k z w (hw.trans_lt hN₂a)
    have hQ' : S.torus k (z, w) ∉ Q := by
      rintro ⟨⟨z', w'⟩, ⟨hre, -⟩, he'⟩
      have hww := S.level_eq i k (z', w') (z, w) (hre0 hre) he'
      simp only at hww
      linarith [(abs_le.1 hre).1]
    rcases h with h | h
    · exact (hPQ h).elim hQ' fun h' => hKn' (interior_subset h'.2.1)
    · exact hQ' (hquartQ (hholeq h))
  -- the slice over the line
  have hslice : ∀ (y : ℝ) (w : ℂ), |w.re - N| ≤ ε₀ → w.im ∈ Icc (-ε₀) η₀ →
      R (1 / 2 + y * I, w) ∈ P → (y, w - (N : ℂ)) ∈ bandSet (1 / 2) e := by
    rintro y w hw hwi ⟨p, hp, he'⟩
    simp only at he'
    rcases hclass p (mem_closedBall_zero_iff.1 hp) with
      ⟨z, -, -, hz⟩ | ⟨s, t, d, ht, hd, hB⟩ | ⟨q, hq, -, a, ha, hA⟩
    · rw [hz] at he'
      obtain ⟨hw', -⟩ := (hR.eq_iff _ _).1 he'
      simp only at hw'
      subst hw'
      exact ⟨by simp, Or.inl (by simp)⟩
    · rw [hB] at he'
      obtain ⟨hw', hl⟩ := (hR.eq_iff _ _).1 he'
      obtain ⟨⟨n, hn⟩, m, hm⟩ := mem_gaussLattice.1 hl
      have hs : (⟨s, t⟩ : ℂ).re = 1 / 2 + ((-n : ℤ) : ℝ) := by
        simp [bandPlace, axisTurn] at hn
        push_cast
        show s = _
        linarith
      rw [axisTurn_of_slice j _ (q := (⟨s, t⟩, (d : ℂ))) hs] at hw' hm
      simp [bandPlace] at hw' hm
      refine ⟨by rw [← hw']; simp, Or.inr ⟨by rw [← hw']; simpa using ht.1, m, ?_⟩⟩
      rw [show y - 1 / 2 - (m : ℝ) = d by linarith]
      exact abs_le.2 hd
    · have hQp : E.toFun () (q, (a : ℂ)) ∈ Q := by
        rw [← hA, he']
        exact ⟨(1 / 2 + y * I, w), ⟨hw, hwi⟩, rfl⟩
      obtain ⟨ζ, hζ, hζ0, hζε⟩ := hcolE q hq a ha hQp
      have hav : ‖(a : ℂ)‖ < ε := by rw [Complex.norm_real, Real.norm_eq_abs, ha]; linarith
      have h := hcollar ζ a (by rwa [abs_of_nonneg hζ0]) hav
      rw [hζ, ← hA, he'] at h
      obtain ⟨hw', hl⟩ := (hR.eq_iff _ _).1 h
      obtain ⟨⟨n, hn⟩, m, hm⟩ := mem_gaussLattice.1 hl
      have hs : ζ.re = 1 / 2 + (n : ℝ) := by simp at hn; linarith
      have hrot : exp (-(turnAngle j ζ.re : ℝ) * I) = 1 := by
        obtain ⟨h1, h2⟩ := turnAngle_cos_sin_add_int j (1 / 2) n
        rw [← hs] at h1 h2
        simp only [turnAngle, sub_self, mul_zero, Real.cos_zero, Real.sin_zero] at h1 h2
        rw [exp_mul_I, ← ofReal_neg, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
        simp only [turnAngle]
        rw [h1, h2]
        simp
      rw [hrot, one_mul] at hw' hm
      simp only at hw'
      simp at hm
      have him : ζ.im = 0 := by
        have := congrArg Complex.im hw'
        simp only at this
        linarith [hwi.2]
      refine ⟨by rw [hw']; simp, Or.inr ⟨by rw [hw']; simp [him, hη₀.le], -m, ?_⟩⟩
      push_cast
      rw [show y - 1 / 2 - -(m : ℝ) = a by linarith, ha]
      linarith
  -- the smaller open set
  have hline' : ∀ (y : ℝ) (w : ℂ), |w.re - N| ≤ ε₀ → R (1 / 2 + y * I, w) ∈ W \ hole := by
    refine fun y w hw => ⟨hlineW y w hw, ?_⟩
    rintro ⟨z, hz, he'⟩
    obtain ⟨-, hl⟩ := (hR.eq_iff _ _).1 he'
    obtain ⟨⟨n, hn⟩, -⟩ := mem_gaussLattice.1 hl
    simp at hn
    have hz' := (abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
    rw [abs_le] at hz'
    rcases le_or_gt n 0 with h0 | h0
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast h0
      linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
      linarith
  have hsub : W \ Q ⊆ W \ hole := sdiff_subset_sdiff_right (hholeq.trans hquartQ)
  have hsnd : ∀ w : ℂ, |w.re - N| ≤ ε₀ → w.im ∈ Icc (-ε₀) η₀ →
      IsNullIn (W \ hole) R (1 / 2) I w := fun w hw _ => by
    refine ((hnull i N₂ hN₂1).2.mono hsub).of_homotopy
      (fun q : ℝ × ℝ => R (1 / 2 + q.2 * I, (1 - q.1 : ℝ) * (N₂ : ℂ) + (q.1 : ℂ) * w))
      (hR.contMDiff.continuous.comp (by fun_prop)).continuousOn (fun t ht s => ?_)
      (fun t _ s => ?_) (fun s => by simp [R]) fun s => by simp
    · have hre : ((1 - t : ℝ) * (N₂ : ℂ) + (t : ℂ) * w).re ≤ 0 := by
        simp
        nlinarith [hre0 hw, ht.1, ht.2]
      refine ⟨(S.mem_iff i _ _ hre).2 (half_add_notMem s), ?_⟩
      rintro ⟨z, hz, he'⟩
      obtain ⟨-, hl⟩ := (hR.eq_iff _ _).1 he'
      obtain ⟨⟨n, hn⟩, -⟩ := mem_gaussLattice.1 hl
      simp at hn
      have hz' := (abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
      rw [abs_le] at hz'
      rcases le_or_gt n 0 with h0 | h0
      · have : (n : ℝ) ≤ 0 := by exact_mod_cast h0
        linarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
        linarith
    · refine (hR.eq_iff _ _).2 ⟨rfl, mem_gaussLattice.2 ⟨⟨0, by simp⟩, -1, by simp⟩⟩
  have hdone : ∀ (k : ι) (b : Bool),
      IsInCommutatorKer (sdiff_subset : (W \ hole) \ P ⊆ W \ hole) (S.torus k) (cd b).1 (cd b).2
        (N₂ : ℂ) := fun k b => by
    have hmem : ∀ z : Circle, (γ (k, b) z : M) ∈ (W \ hole) \ P := fun z => by
      obtain ⟨s, rfl⟩ := exists_unitInterval_exp_eq z
      rw [hγval]
      have h := hdeep k ((cd b).1 + (s : ℝ) * (cd b).2) N₂ (by simp) (hcd b s)
      exact ⟨⟨(S.mem_iff k _ _ (by simpa using hN₂0)).2 (hcd b s), fun h' => h (Or.inr h')⟩,
        fun h' => h (Or.inl h')⟩
    refine ⟨⟨fun z => ⟨γ (k, b) z, hmem z⟩, by fun_prop⟩, hγval (k, b), fun y g hg => ?_⟩
    exact hker (W \ hole) P e ⟨he.le, hee₀⟩ hsub (fun y w hw _ => hline' y w hw) hsnd
      (hPQ.trans (union_subset_union_right _ inter_subset_left)) hslice (k, b) _ (fun z => rfl) y g hg
  exact ⟨{
    level := N
    holeRadius := c
    toFun := D
    radius := r
    deepLevel := N₂
    level_nonpos := by linarith [hη₀.le, hηε]
    holeRadius_mem := ⟨hc, hc4⟩
    radius_pos := hr
    deepLevel_nonpos := hN₂0
    contMDiffOn := hDs
    bijective_mfderiv := hDb
    mem_interior := hDi
    germ := hDrim
    mem_diff := hcoreW
    notMem_deep := hdeep
    commutatorKer := fun k => ⟨hdone k true, hdone k false⟩ }, hfold⟩

end DiscEmbedding
