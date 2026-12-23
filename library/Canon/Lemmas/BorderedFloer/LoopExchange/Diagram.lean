/-
Exchanging the axes of the boundary dualises the type D invariant.
-/
import Canon.Lemmas.BorderedFloer.ClosedDiagram
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Winding
import Canon.Lemmas.BorderedFloer.LoopExchange.Code
import Canon.Lemmas.HeegaardFloer.MirrorDiagram

/-!
# Exchanging the axes

With the two axes exchanged a parametrisation gives the boundary its other orientation.  The same
surface and curves, with the two loops exchanged and seen from the other side, are a diagram of
it, and the type D invariant becomes the dual one.

## Main results

* `BorderedFloer.LoopExchange.isCFD_comp_swap`: `CFD` of the exchanged parametrisation is the dual.
-/

noncomputable section

namespace BorderedFloer.LoopExchange

open Set Function HeegaardFloer

/-! ### Reflected charts -/

/-- The direction with the sum of two exponents. -/
theorem I_pow_val_add (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) 4, pow_add, pow_mul, Complex.I_pow_four,
    one_pow, one_mul]

/-- The inverse of a direction. -/
theorem neg_I_pow_val (a : ZMod 4) : (-Complex.I) ^ a.val = Complex.I ^ (-a).val := by
  rw [← conj_I_pow_val, map_pow, Complex.conj_I]

/-- The reflection of the plane in the line at angle `q π / 4`. -/
def reflection (q : ZMod 4) : ℂ ≃ₜ ℂ where
  toFun z := Complex.I ^ q.val * (starRingEnd ℂ) z
  invFun z := Complex.I ^ q.val * (starRingEnd ℂ) z
  left_inv z := by
    show Complex.I ^ q.val * (starRingEnd ℂ) (Complex.I ^ q.val * (starRingEnd ℂ) z) = z
    rw [map_mul, conj_I_pow_val, Complex.conj_conj, ← mul_assoc, ← I_pow_val_add,
      add_neg_cancel, ZMod.val_zero, pow_zero, one_mul]
  right_inv z := by
    show Complex.I ^ q.val * (starRingEnd ℂ) (Complex.I ^ q.val * (starRingEnd ℂ) z) = z
    rw [map_mul, conj_I_pow_val, Complex.conj_conj, ← mul_assoc, ← I_pow_val_add,
      add_neg_cancel, ZMod.val_zero, pow_zero, one_mul]
  continuous_toFun := continuous_const.mul Complex.continuous_conj
  continuous_invFun := continuous_const.mul Complex.continuous_conj

/-- A reflection keeps the norm. -/
theorem norm_reflection (q : ZMod 4) (z : ℂ) : ‖reflection q z‖ = ‖z‖ := by
  show ‖Complex.I ^ q.val * (starRingEnd ℂ) z‖ = ‖z‖
  simp

/-- A reflection keeps the unit disc. -/
theorem reflection_mem_ball {q : ZMod 4} {z : ℂ} :
    reflection q z ∈ Metric.ball (0 : ℂ) 1 ↔ z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_reflection]

/-- A reflection permutes the quarters of the disc. -/
theorem reflection_mem_sector_iff (q j : ZMod 4) (z : ℂ) :
    reflection q z ∈ sector j ↔ z ∈ sector (q - j - 1) := by
  have hv : reflection q z * (-Complex.I) ^ j.val =
      (starRingEnd ℂ) (z * (Complex.I ^ j.val * Complex.I ^ (-q).val)) := by
    show Complex.I ^ q.val * (starRingEnd ℂ) z * _ = _
    rw [map_mul, map_mul, conj_I_pow_val, conj_I_pow_val, neg_neg, neg_I_pow_val]
    ring
  have hw : z * (-Complex.I) ^ (q - j - 1).val =
      z * (Complex.I ^ j.val * Complex.I ^ (-q).val) * Complex.I := by
    rw [neg_I_pow_val, show -(q - j - 1) = j + -q + 1 by ring, I_pow_val_add, I_pow_val_add,
      show (1 : ZMod 4).val = 1 from rfl, pow_one]
    ring
  simp only [sector, Set.mem_ofPred_eq, norm_reflection, hv, hw]
  generalize z * (Complex.I ^ j.val * Complex.I ^ (-q).val) = v
  simp [and_comm]

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A chart followed by a reflection. -/
def reflectedChart (q : ZMod 4) (c : OpenPartialHomeomorph S ℂ) : OpenPartialHomeomorph S ℂ :=
  c.transHomeomorph (reflection q)

/-- The inverse of a reflected chart. -/
theorem reflectedChart_symm_apply (q : ZMod 4) (c : OpenPartialHomeomorph S ℂ) (z : ℂ) :
    (reflectedChart q c).symm z = c.symm (reflection q z) := rfl

/-- A reflected chart onto the disc is a chart onto the disc. -/
theorem reflectedChart_target (q : ZMod 4) {c : OpenPartialHomeomorph S ℂ}
    (h : c.target = Metric.ball 0 1) : (reflectedChart q c).target = Metric.ball 0 1 := by
  ext z
  change reflection q z ∈ c.target ↔ _
  rw [h, reflection_mem_ball]

/-- The corners of a reflected chart. -/
theorem cornerSet_reflectedChart (q : ZMod 4) (c : OpenPartialHomeomorph S ℂ) (j : ZMod 4) :
    cornerSet (reflectedChart q c) j = cornerSet c (q - j - 1) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨reflection q z, ?_, rfl⟩
    rwa [reflection_mem_sector_iff, show q - (q - j - 1) - 1 = j by ring]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨reflection q z, (reflection_mem_sector_iff q j z).2 hz, ?_⟩
    show ((c.symm (reflection q (reflection q z)) : S) : M) = ((c.symm z : S) : M)
    exact congrArg (fun v => ((c.symm v : S) : M)) ((reflection q).left_inv z)

/-- A direction is reflected to a direction. -/
theorem reflection_mul_I_pow (q j : ZMod 4) (r : ℝ) :
    reflection q (r * Complex.I ^ j.val) = r * Complex.I ^ (q - j).val := by
  show Complex.I ^ q.val * (starRingEnd ℂ) (r * Complex.I ^ j.val) = _
  rw [map_mul, Complex.conj_ofReal, conj_I_pow_val, sub_eq_add_neg, I_pow_val_add]
  ring

/-- The reflection in the diagonal exchanges the coordinates. -/
theorem reflection_one_re_im (z : ℂ) :
    (reflection 1 z).re = z.im ∧ (reflection 1 z).im = z.re := by
  show (Complex.I ^ (1 : ZMod 4).val * (starRingEnd ℂ) z).re = z.im ∧
    (Complex.I ^ (1 : ZMod 4).val * (starRingEnd ℂ) z).im = z.re
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
  simp

/-- The reflection in the axis keeps the real part. -/
theorem reflection_zero_re_im (z : ℂ) :
    (reflection 0 z).re = z.re ∧ (reflection 0 z).im = -z.im := by
  show (Complex.I ^ (0 : ZMod 4).val * (starRingEnd ℂ) z).re = z.re ∧
    (Complex.I ^ (0 : ZMod 4).val * (starRingEnd ℂ) z).im = -z.im
  simp

/-! ### The exchanged diagram -/

variable {g : ℕ}

omit [TopologicalSpace M] in
/-- The two loops, exchanged, cover the same points. -/
theorem iUnion_range_rev (l : Fin 2 → Circle → M) :
    ⋃ s, range (l (Fin.rev s)) = ⋃ s, range (l s) :=
  Fin.rev_surjective.iUnion_comp fun s => range (l s)

/-- The exchanged parametrisation is a bordered structure. -/
theorem isBorderedStructure_swap {bd : Set M} {φ : ℝ × ℝ → M}
    (h : IsBorderedStructure bd φ) : IsBorderedStructure bd (φ ∘ Prod.swap) where
  isTopologicalManifold := h.isTopologicalManifold
  compactSpace := h.compactSpace
  connectedSpace := h.connectedSpace
  orientable := h.orientable
  boundary_eq := h.boundary_eq
  continuous := h.continuous.comp continuous_swap
  range_eq := by rw [range_comp, Prod.swap_surjective.range_eq, image_univ, h.range_eq]
  apply_eq_iff x y := by
    rw [Function.comp_apply, Function.comp_apply, h.apply_eq_iff]
    exact ⟨fun ⟨i, j, e⟩ => ⟨j, i, by rw [← Prod.swap_swap x, e]; simp⟩,
      fun ⟨i, j, e⟩ => ⟨j, i, by rw [e]; simp⟩⟩

/-- **The diagram with the loops exchanged is one of the exchanged parametrisation.** -/
theorem isBorderedDiagram_exchange [T2Space M] {bd : Set M} {φ : ℝ × ℝ → M} {C U : Set M}
    {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
    (h : IsBorderedDiagramOf bd φ g C U a b l) :
    IsBorderedDiagramOf bd (φ ∘ Prod.swap) g C U a b (fun s => l (Fin.rev s)) := by
  obtain ⟨hl1, hl2, hl3, hl4⟩ := h.lower_disjoint
  have hrev : Fin.rev (0 : Fin 2) = 1 ∧ Fin.rev (1 : Fin 2) = 0 := ⟨rfl, rfl⟩
  refine .of_curves (isBorderedStructure_swap h.isBorderedStructure) h.union_eq_univ h.isClosed
    h.exists_homeomorph h.disjoint_boundary h.upper_isEmbedding h.upper_disjoint h.upper_bounds
    h.upper_connected ⟨h.lower_isEmbedding.1, fun s => h.lower_isEmbedding.2 (Fin.rev s)⟩
    ⟨hl1, fun i s => hl2 i (Fin.rev s), ?_, ?_⟩ ?_ ?_ (by
      rw [iUnion_range_rev]
      exact h.lower_connected)
  · simp only [hrev.1, hrev.2, inter_comm (range (l 1)), hl3, hl4]
  · simp only [hrev.1, hrev.2, hl4]
  · obtain ⟨D, G, hD, hDD, hDG, hG, hG01, hball⟩ := h.exists_cut
    refine ⟨D, fun s => G (Fin.rev s), hD, hDD, fun i s => hDG i (Fin.rev s), fun s => ?_,
      fun x y => ?_, ?_⟩
    · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hG (Fin.rev s)
      refine ⟨e1, e2, e3, e4, e5, fun t => ?_⟩
      show G (Fin.rev s) _ = φ ((axisPoint s t).swap)
      rw [e6 t]
      fin_cases s <;> simp [axisPoint]
    · simp only [hrev.1, hrev.2]
      rw [eq_comm, hG01]
      exact ⟨fun ⟨p, q, r⟩ => ⟨q, p, r.symm⟩, fun ⟨p, q, r⟩ => ⟨q, p, r.symm⟩⟩
    · rwa [Fin.rev_surjective.iUnion_comp fun s => range (G s)]
  · obtain ⟨⟨c, hc⟩, htrans⟩ := h.transverse
    refine ⟨⟨reflectedChart 1 c, ?_⟩, ?_⟩
    · obtain ⟨ht, hp, haxes⟩ := hc
      simp only [hrev.1, hrev.2, hl4]
      refine ⟨reflectedChart_target 1 ht, ?_, fun z hz => ?_⟩
      · rw [reflectedChart_symm_apply, show reflection 1 0 = 0 by
          show Complex.I ^ _ * (starRingEnd ℂ) 0 = 0; simp]
        exact hp
      · obtain ⟨hre, him⟩ := reflection_one_re_im z
        obtain ⟨hA, hB⟩ := haxes _ (reflection_mem_ball.2 hz)
        rw [reflectedChart_symm_apply]
        exact ⟨hB.trans (by rw [hre]), hA.trans (by rw [him])⟩
    · simp only [iUnion_range_rev, hrev.1, hl4]
      exact htrans

variable {m : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}

/-- **The exchanged code is read off the exchanged diagram.** -/
theorem isBorderedCodeAt_exchange (hl : l 1 1 = l 0 1) {pt : Fin m → M}
    {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M}
    (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w) :
    IsBorderedCodeAt S a b (fun s => l (Fin.rev s)) p₀ (exchangeEdge p₀ edge) (exchangeLow low) up
      (P.image (exchangeCorner p₀)) pt (fun p => reflectedChart (quarter p₀ p) (c p)) w := by
  unfold IsBorderedCodeAt at h ⊢
  simp only [iUnion_range_rev] at h ⊢
  obtain ⟨⟨hinj, hpt0, hptB, hrange⟩, hon, hchart, ⟨ε, hε, hstart⟩, hcoh, hedge, hcorner, hP⟩ := h
  have hinv : ∀ d, edge (edge d) = d := fun d => (hedge d).1
  have hrev : Fin.rev (0 : Fin 2) = 1 ∧ Fin.rev (1 : Fin 2) = 0 := ⟨rfl, rfl⟩
  have hcs : ∀ d : Fin m × ZMod 4, cornerSet (reflectedChart (quarter p₀ d.1) (c d.1)) d.2 =
      cornerSet (c (exchangeCorner p₀ d).1) (exchangeCorner p₀ d).2 := fun d => by
    rw [cornerSet_reflectedChart]
    refine congrArg (cornerSet (c d.1)) ?_
    show _ = -d.2 - 1 + quarter p₀ d.1
    ring
  refine ⟨⟨hinj, by simpa only [hrev.1, hl] using hpt0, hptB,
      by simpa only [hrev.1, hl] using hrange⟩, fun p hp => ⟨?_, (hon p hp).2⟩,
    fun p => ?_, ⟨ε, hε, fun t ht => ?_⟩, fun p q => ?_, fun d => ?_, ?_, fun d => ?_⟩
  · obtain ⟨u, hu⟩ := (hon p hp).1
    refine ⟨u, ?_⟩
    rcases hlow : low p with i | s <;> simpa [exchangeLow, hlow] using hu
  · obtain ⟨ht, hp, haxes⟩ := hchart p
    refine ⟨reflectedChart_target _ ht, ?_, fun z hz => ?_⟩
    · rw [reflectedChart_symm_apply, show reflection (quarter p₀ p) 0 = 0 by
        show Complex.I ^ _ * (starRingEnd ℂ) 0 = 0; simp]
      exact hp
    · obtain ⟨hA, hB, hA0, hB0⟩ := haxes _ ((reflection_mem_ball (q := quarter p₀ p)).2 hz)
      rw [reflectedChart_symm_apply]
      by_cases hp0 : p = p₀
      · have hq : quarter p₀ p = 1 := by simp [quarter, hp0]
        obtain ⟨hre, him⟩ := reflection_one_re_im z
        rw [hq] at hA hB hA0 hB0 ⊢
        simp only [hp0, if_true, hrev.1, hrev.2, forall_true_left] at hA hB hA0 hB0 ⊢
        exact ⟨hB.trans (by rw [hre]), hA.trans (by rw [him]),
          fun h => (hA0 h).symm.imp (fun e => hre ▸ e) (fun e => him ▸ e), hB0⟩
      · have hq : quarter p₀ p = 0 := by simp [quarter, hp0]
        obtain ⟨hre, him⟩ := reflection_zero_re_im z
        rw [hq] at hA hB hA0 hB0 ⊢
        simp only [hp0, if_false, false_implies] at hA hB ⊢
        exact ⟨hA.trans (by rw [him, neg_eq_zero]), hB.trans (by rw [hre]), trivial, trivial⟩
  · obtain ⟨⟨r₀, hr₀, e₀⟩, r₁, hr₁, e₁⟩ := hstart t ht
    have hq : quarter p₀ p₀ = 1 := by simp [quarter]
    have h0 : ∀ r : ℝ, reflection 1 (r : ℂ) = r * Complex.I := fun r => by
      simpa [show (1 : ZMod 4).val = 1 from rfl] using reflection_mul_I_pow 1 0 r
    have h1 : ∀ r : ℝ, reflection 1 (r * Complex.I) = (r : ℂ) := fun r => by
      simpa [show (1 : ZMod 4).val = 1 from rfl] using reflection_mul_I_pow 1 1 r
    simp only [hrev.1, hrev.2, hq, reflectedChart_symm_apply, h0, h1]
    exact ⟨⟨r₁, hr₁, e₁⟩, r₀, hr₀, e₀⟩
  · -- a family of embedded discs, reflected in a turning line
    obtain ⟨k, hk, hmem, hends⟩ := hcoh p q
    let θ : ℝ → ℂ := fun t => Complex.exp
      ((((1 - t) * (quarter p₀ p).val + t * (quarter p₀ q).val) * (Real.pi / 2) : ℝ) * Complex.I)
    have hθ : ∀ t, ‖θ t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
    have hball : ∀ t, MapsTo (fun z => θ t * (starRingEnd ℂ) z) (Metric.ball (0 : ℂ) 1)
        (Metric.ball 0 1) := fun t z hz => by
      rw [mem_ball_zero_iff, norm_mul, hθ, Complex.norm_conj, one_mul]
      exact mem_ball_zero_iff.1 hz
    have hends' : θ 0 = Complex.I ^ (quarter p₀ p).val ∧
        θ 1 = Complex.I ^ (quarter p₀ q).val := by
      have key : ∀ n : ℕ, Complex.exp (((n * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
          Complex.I ^ n := fun n => by
        rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]
        push_cast
        rw [Complex.exp_pi_div_two_mul_I]
      exact ⟨by
        show Complex.exp _ = _
        rw [sub_zero, one_mul, zero_mul, add_zero]
        exact key _, by
        show Complex.exp _ = _
        rw [sub_self, zero_mul, zero_add, one_mul]
        exact key _⟩
    refine ⟨fun t z => k t (θ t * (starRingEnd ℂ) z), ?_, fun t ht => ⟨?_, ?_⟩, fun z hz => ?_⟩
    · exact hk.comp (Continuous.continuousOn (by fun_prop :
        Continuous fun v : ℝ × ℂ => (v.1, θ v.1 * (starRingEnd ℂ) v.2)))
        fun v hv => ⟨hv.1, hball v.1 hv.2⟩
    · refine (hmem t ht).1.comp (Set.injOn_of_injective fun x y hxy => ?_) (hball t)
      exact (starRingEnd ℂ).injective (mul_left_cancel₀ (Complex.exp_ne_zero _) hxy)
    · exact (hmem t ht).2.comp (hball t)
    · have h01 := hends _ ((reflection_mem_ball (q := quarter p₀ p)).2 hz)
      have h11 := hends _ ((reflection_mem_ball (q := quarter p₀ q)).2 hz)
      rw [reflectedChart_symm_apply, reflectedChart_symm_apply]
      constructor
      · show k 0 (θ 0 * _) = _
        rw [hends'.1]
        exact h01.1
      · show k 1 (θ 1 * _) = _
        rw [hends'.2]
        exact h11.2
  · -- the arc of an end is the arc of its other end, run backwards
    refine ⟨exchangeEdge_involutive hinv d, fun h' => ?_, ?_⟩
    · have h1 := exchangeEdge_exchangeEnd p₀ edge (exchangeEnd p₀ d)
      rw [exchangeEnd_exchangeEnd, h'] at h1
      have h2 := congrArg (exchangeEnd p₀) h1
      rw [exchangeEnd_exchangeEnd] at h2
      exact (hedge (exchangeEnd p₀ d)).2.1 h2.symm
    obtain ⟨d, rfl⟩ : ∃ e, exchangeEnd p₀ e = d :=
      ⟨_, exchangeEnd_exchangeEnd p₀ d⟩
    rw [exchangeEdge_exchangeEnd]
    obtain ⟨h₀, hcont, h00, h10, harc, ⟨ε₀, hε₀, hnear0⟩, ⟨ε₁, hε₁, hnear1⟩, hpush⟩ :=
      (hedge (edge d)).2.2
    rw [hinv] at h10 hnear1
    have hdir : ∀ (e : Fin m × ZMod 4) (r : ℝ),
        reflection (quarter p₀ e.1) (r * Complex.I ^ (exchangeEnd p₀ e).2.val) =
          r * Complex.I ^ e.2.val := fun e r => by
      rw [reflection_mul_I_pow]
      show (r : ℂ) * Complex.I ^ (quarter p₀ e.1 - (-e.2 + quarter p₀ e.1)).val = _
      ring_nf
    refine ⟨fun t s => h₀ (1 - t) s, ?_, ?_, ?_, fun t ht => ?_, ⟨ε₁, hε₁, fun t ht => ?_⟩,
      ⟨ε₀, hε₀, fun t ht => ?_⟩, fun s hs => ⟨?_, ?_, fun t ht => ?_⟩⟩
    · have hmaps : MapsTo (fun q : ℝ × ℝ => (1 - q.1, q.2)) (Icc 0 1 ×ˢ Icc 0 1)
          (Icc 0 1 ×ˢ Icc 0 1) := by
        rintro ⟨t, s⟩ ⟨ht, hs⟩
        exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hs⟩
      exact hcont.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (1 - q.1, q.2)).continuousOn
        hmaps
    · simp only [sub_zero]
      exact h10
    · simp only [sub_self]
      exact h00
    · exact harc (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · obtain ⟨r, hr, hr'⟩ := hnear1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨r, hr, ?_⟩
      show h₀ (1 - t) 0 = _
      rw [reflectedChart_symm_apply, show (exchangeEnd p₀ d).1 = d.1 from rfl, hdir]
      exact hr'
    · obtain ⟨r, hr, hr'⟩ := hnear0 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨r, hr, ?_⟩
      show h₀ (1 - t) 0 = _
      rw [reflectedChart_symm_apply, show (exchangeEnd p₀ (edge d)).1 = (edge d).1 from rfl, hdir]
      exact hr'
    · have h1 := (hpush s hs).2.1
      simp only [sub_zero]
      rw [hcs]
      have e : exchangeCorner p₀ (exchangeEnd p₀ d) = faceNext edge (edge d) := by
        refine Prod.ext (by simp [faceNext, hinv]; rfl) ?_
        simp only [faceNext, hinv]
        show -(-d.2 + quarter p₀ d.1) - 1 + quarter p₀ d.1 = d.2 - 1
        ring
      rwa [e]
    · have h1 := (hpush s hs).1
      simp only [sub_self]
      rw [hcs]
      have e : exchangeCorner p₀ (faceNext (exchangeEdge p₀ edge) (exchangeEnd p₀ d)) =
          edge d := by
        simp only [faceNext, exchangeEdge_exchangeEnd]
        refine Prod.ext rfl ?_
        show -(-(edge d).2 + quarter p₀ (edge d).1 - 1) - 1 + quarter p₀ (edge d).1 = (edge d).2
        ring
      rwa [e]
    · exact (hpush s hs).2.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [hcs (p₀, 0), exchangeCorner_self, neg_zero]
    exact hcorner
  · rw [mem_image_exchangeCorner, hP, hcs]

/-- **The exchanged diagram is nice.** -/
theorem isNiceBorderedDiagram_exchange (hl : l 1 1 = l 0 1)
    (h : IsNiceBorderedDiagram S a b l) :
    IsNiceBorderedDiagram S a b (fun s => l (Fin.rev s)) := by
  obtain ⟨m, p₀, edge, low, up, P, pt, c, w, hcode, hregion, hsmall⟩ := h
  have hinv : ∀ d, edge (edge d) = d := fun d => (hcode.2.2.2.2.2.1 d).1
  refine ⟨m, p₀, exchangeEdge p₀ edge, exchangeLow low, up, P.image (exchangeCorner p₀), pt,
    fun p => reflectedChart (quarter p₀ p) (c p), w, isBorderedCodeAt_exchange hl hcode, ?_,
    hasSmallFaces_exchange hinv hsmall⟩
  simp only [iUnion_range_rev]
  intro y hy hwy
  obtain ⟨hdisc, d, hd⟩ := hregion y hy hwy
  rw [iUnion_range_rev]
  refine ⟨hdisc, exchangeCorner p₀ d, ?_⟩
  rw [cornerSet_reflectedChart]
  refine subset_of_eq_of_subset ?_ hd
  refine congrArg (cornerSet (c d.1)) ?_
  show quarter p₀ d.1 - (-d.2 - 1 + quarter p₀ d.1) - 1 = d.2
  ring

/-- **Exchanging the axes dualises `CFD`.** -/
theorem isCFD_comp_swap [T2Space M] {bd : Set M} {φ : ℝ × ℝ → M} {G : Type*} [Fintype G]
    [DecidableEq G] {N : TypeD G} (h : IsCFD bd φ N) :
    IsCFD bd (φ ∘ Prod.swap) (CurveTwist.dual N) := by
  obtain ⟨hφ, g, C, U, a, b, l, m, p₀, edge, low, up, P, N', hdia, hnice, ⟨pt, c, w, hcode⟩,
    hidem, hδ, heq⟩ := h
  have hl : l 1 1 = l 0 1 := hdia.lower_disjoint.2.2.2
  have hinv : ∀ d, edge (edge d) = d := fun d => (hcode.2.2.2.2.2.1 d).1
  let e : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x} ≃
      {x : Finset (Fin m) // IsBorderedGenerator p₀ (exchangeLow low) up x} :=
    Equiv.subtypeEquivRight fun _ => isBorderedGenerator_exchange.symm
  have hidem' : ∀ x, (CurveTwist.dual N').idem (e.symm x) =
      generatorIdem (exchangeLow low) x.1 := fun x => by
    rw [generatorIdem_exchange (isBorderedGenerator_exchange.1 x.2)]
    show N'.idem (e.symm x) + 1 = _
    rw [hidem]
    rfl
  have hδ' : ∀ x y, (CurveTwist.dual N').δ (e.symm x) (e.symm y) =
      typeDMatrix p₀ (exchangeEdge p₀ edge) (exchangeLow low) up (P.image (exchangeCorner p₀))
        x y := fun x y => by
    rw [typeDMatrix_exchange hinv, ← hδ]
    rfl
  let N'' : TypeD {x : Finset (Fin m) // IsBorderedGenerator p₀ (exchangeLow low) up x} :=
    { idem := fun x => generatorIdem (exchangeLow low) x.1
      δ := typeDMatrix p₀ (exchangeEdge p₀ edge) (exchangeLow low) up
        (P.image (exchangeCorner p₀))
      idem_mul_δ_mul_idem := fun x y => by
        rw [← hidem', ← hidem', ← hδ']
        exact (CurveTwist.dual N').idem_mul_δ_mul_idem _ _
      δ_mul_δ := Matrix.ext fun x z => by
        rw [Matrix.mul_apply, Matrix.zero_apply, ← e.sum_comp]
        have := congrFun (congrFun (CurveTwist.dual N').δ_mul_δ (e.symm x)) (e.symm z)
        rw [Matrix.mul_apply, Matrix.zero_apply] at this
        rw [← this]
        exact Finset.sum_congr rfl fun y _ => by rw [← hδ', ← hδ', e.symm_apply_apply] }
  refine ⟨isBorderedStructure_swap hφ, g, C, U, a, b, fun s => l (Fin.rev s), m, p₀,
    exchangeEdge p₀ edge, exchangeLow low, up, P.image (exchangeCorner p₀), N'',
    isBorderedDiagram_exchange hdia, isNiceBorderedDiagram_exchange hl hnice,
    ⟨pt, _, w, isBorderedCodeAt_exchange hl hcode⟩, fun _ => rfl, rfl, ?_⟩
  refine CurveExistence.isHomotopyEquivalent_trans (CurveTwist.isHomotopyEquivalent_dual heq) ?_
  refine CurveUniqueness.isHomotopyEquivalent_of_renaming e (fun x => ?_) fun x y => ?_
  · show generatorIdem (exchangeLow low) (e x).1 = _
    rw [← hidem', e.symm_apply_apply]
  · show typeDMatrix p₀ _ _ up _ (e x) (e y) = _
    rw [← hδ', e.symm_apply_apply, e.symm_apply_apply]

end BorderedFloer.LoopExchange
