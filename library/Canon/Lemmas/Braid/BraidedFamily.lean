/-
Families of braided links, and the number of turns of a braided link about the axis.
-/
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Knot.FamilyThrough
import Canon.Lemmas.Analysis.WindingIntegral

/-!
# Families of braided links

A braided link is deformed through braided links to the closed braid of a word, and the total
number of turns about the axis is unchanged by such deformations; on the closed braid of a word on
`n` strands it is `n`.

## Main results

* `Braid.IsBraided.exists_isClosedBraid_joinedThrough`: every braided link is joined through
  braided links to the closed braid of a word.
* `Braid.totalTurn_eq_of_joinedThrough`: the turns are constant along such families.
* `Braid.IsClosedBraid.totalTurn_eq`: the closed braid of a word on `n` strands turns `n` times.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Braid

open ClosedBraid Knot.Link.AngularForm

variable {n m : ℕ}

/-- A curve through braided links over the unit interval joins its ends through braided links. -/
theorem joinedThrough_braided_of_curveFamily
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
        (Γ : ℝ → Fin m → ℝ → EuclideanSpace ℝ (Fin 3))
    (hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2)
    (hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, Function.Periodic (Γ u i) (2 * Real.pi))
    (hbr : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t,
      0 < Γ u i t 0 * deriv (Γ u i) t 1 - Γ u i t 1 * deriv (Γ u i) t 0)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (h0 : ∀ i t, Γ 0 i t = L i t) (h1 : ∀ i t, Γ 1 i t = L' i t) :
    Knot.Link.JoinedThrough IsBraided L L' := by
  refine Knot.Link.joinedThrough_of_curveFamily L L' Γ hΓ hper (fun u hu i t h => ?_) hinj
    (fun u hu K hK i t => ?_) h0 h1
  · have := hbr u hu i t
    rw [h] at this
    simp at this
  · rw [show (K i : ℝ → EuclideanSpace ℝ (Fin 3)) = Γ u i from funext (hK i)]
    exact hbr u hu i t

/-- Homotopic loops of configurations close up to links joined through braided links. -/
theorem joinedThrough_braided_of_confHomotopic {ρ : Equiv.Perm (Fin n)}
    {r z r' z' : Fin n → ℝ → ℝ} (hh : ConfHomotopic ρ r z r' z') (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : ∀ c t, L c t = cyl (r (f c) (Function.minimalPeriod ρ (f c) * t),
      z (f c) (Function.minimalPeriod ρ (f c) * t)) (Function.minimalPeriod ρ (f c) * t))
    (hL' : ∀ c t, L' c t = cyl (r' (f c) (Function.minimalPeriod ρ (f c) * t),
      z' (f c) (Function.minimalPeriod ρ (f c) * t)) (Function.minimalPeriod ρ (f c) * t)) :
    Knot.Link.JoinedThrough IsBraided L L' := by
  obtain ⟨R, Z, hR, hZ, h1, rfl, rfl, rfl, rfl⟩ := hh
  have hc : ∀ u k, ContDiff ℝ ∞ fun θ => (R u k θ, Z u k θ) := fun u k =>
    ((hR k).prodMk (hZ k)).comp (contDiff_const.prodMk contDiff_id)
  refine joinedThrough_braided_of_curveFamily L L'
    (fun u c t => cyl (R u (f c) (Function.minimalPeriod ρ (f c) * t),
      Z u (f c) (Function.minimalPeriod ρ (f c) * t)) (Function.minimalPeriod ρ (f c) * t))
    ?_ ?_ ?_ ?_ (fun c t => (hL c t).symm) (fun c t => (hL' c t).symm)
  · intro c
    exact contDiff_cyl (((hR (f c)).prodMk (hZ (f c))).comp
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))) (contDiff_const.mul contDiff_snd)
  · intro u hu c
    exact periodic_strandCurve ρ (fun k θ => (R u k θ, Z u k θ))
      (fun k θ => Prod.ext ((h1 u hu).shift_r k θ) ((h1 u hu).shift_z k θ)) (f c)
  · intro u hu c t
    rw [cyl_mul_deriv_sub (hc u (f c))]
    exact mul_pos (pow_pos ((h1 u hu).pos _ _) 2) (Nat.cast_pos.2 (minimalPeriod_pos ρ (f c)))
  · intro u hu c c' s t hst
    exact strandCurve_eq_imp ρ (fun k θ => (R u k θ, Z u k θ))
      (fun k θ => Prod.ext ((h1 u hu).shift_r k θ) ((h1 u hu).shift_z k θ))
      (fun θ k l hkl => (h1 u hu).inj θ k l (congrArg Prod.fst hkl) (congrArg Prod.snd hkl))
      (fun k θ => (h1 u hu).pos k θ) hf hst

/-- Every braided link is joined, through braided links, to the closed braid of a word. -/
theorem IsBraided.exists_isClosedBraid_joinedThrough
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsBraided K) :
    ∃ (N : ℕ) (w : List (Fin (N - 1) × Bool)) (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) m),
      IsClosedBraid w C ∧ Knot.Link.JoinedThrough IsBraided K C := by
  obtain ⟨d, ρ, ζ, ψ, hψ, hpos, hper, hd, hρ, hζ, hρp, hζp, hρpos, hform⟩ :=
    K.exists_reparam_angular_form h
  obtain ⟨r, z, f, hc, hf, hK'⟩ := exists_confLoop_of_angular_form d ρ ζ
    (K.reparam ψ hψ hpos hper) hd hρ hζ hρp hζp hρpos hform
  have h1 : Knot.Link.JoinedThrough IsBraided K (K.reparam ψ hψ hpos hper) :=
    Knot.Link.joinedThrough_reparam (fun φ hφ hp hq => h.reparam φ hφ hp hq) ψ hψ hpos hper
  let ι : (Σ i : Fin m, Fin (d i)) ≃ Fin (∑ i, d i) := finSigmaFinEquiv
  obtain ⟨e, w, hπw, hall⟩ := exists_confHomotopic_strandPos (hc.relabel ι)
  have hf₁ : ∀ k : Fin (∑ i, d i), ∃! c : Fin m, (strandPerm w).SameCycle (e (ι (f c))) k := by
    intro k
    obtain ⟨c, hc1, hc2⟩ := hf (ι.symm (e.symm k))
    rw [← hπw]
    exact ⟨c, (sameCycle_conj_iff e _ _ _).2 ((sameCycle_conj_iff ι _ _ _).2 hc1),
      fun c' hc' => hc2 c' ((sameCycle_conj_iff ι _ _ _).1 ((sameCycle_conj_iff e _ _ _).1 hc'))⟩
  refine ⟨_, w, closedBraid w (fun c => e (ι (f c))) hf₁, isClosedBraid_closedBraid _ _ _,
    h1.trans (joinedThrough_braided_of_confHomotopic hall (fun c => e (ι (f c))) hf₁ _ _
      (fun c t => ?_) (fun c t => ?_))⟩
  · rw [hK', ← hπw, minimalPeriod_conj, minimalPeriod_conj]
    simp only [Equiv.symm_apply_apply]
  · rw [closedBraid_apply]

/-- The total angle by which the components of a link turn about the vertical axis, the integral
of `(x y' - y x') / (x² + y²)` over a period, summed over the components. -/
def totalTurn (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) : ℝ :=
  ∑ i, ∫ t in (0 : ℝ)..2 * Real.pi,
    (L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0) / (L i t 0 ^ 2 + L i t 1 ^ 2)

/-- A braided link does not meet the axis. -/
theorem IsBraided.sq_add_sq_pos
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} (h : IsBraided L)
    (i : Fin m)
    (t : ℝ) : 0 < L i t 0 ^ 2 + L i t 1 ^ 2 := by
  have h1 := h i t
  by_contra hcon
  have hx : L i t 0 = 0 := by nlinarith [sq_nonneg (L i t 0), sq_nonneg (L i t 1)]
  have hy : L i t 1 = 0 := by nlinarith [sq_nonneg (L i t 0), sq_nonneg (L i t 1)]
  simp [hx, hy] at h1

/-- The total turn is constant along families of braided links. -/
theorem totalTurn_eq_of_joinedThrough {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) m}
    (h : Knot.Link.JoinedThrough IsBraided L L') : totalTurn L = totalTurn L' := by
  obtain ⟨F, hF, h0, h1, hP⟩ := h
  set g : Fin m → ℝ → ℝ := fun i u => ∫ t in (0 : ℝ)..2 * Real.pi,
    (F u i t 0 * deriv (F u i) t 1 - F u i t 1 * deriv (F u i) t 0) /
      (F u i t 0 ^ 2 + F u i t 1 ^ 2) with hg
  have hint : ∀ i u, ∃ k : ℤ, g i u = k * (2 * Real.pi) := by
    intro i u
    have hd : ∀ (a : Fin 3) t, HasDerivAt (fun t => F u i t a) (deriv (F u i) t a) t := fun a t =>
      (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivAt t
        (((F u).contDiff i).differentiable (by simp) t).hasDerivAt
    have hv : ∀ a : Fin 3, Continuous fun t => deriv (F u i) t a := fun a =>
      (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
        (((F u).contDiff i).continuous_deriv (by simp))
    exact WindingIntegral.exists_int_integral_eq (hd 0) (hd 1) (hv 0) (hv 1)
      (fun t => by
        have := (hP u).sq_add_sq_pos i t
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        simp [hcon.1, hcon.2] at this)
      (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) (by simpa using (F u).periodic i 0))
      (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) (by simpa using (F u).periodic i 0))
  have hcont : ∀ i, Continuous (g i) := by
    intro i
    have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2 :=
      Knot.Link.contMDiff_prod_iff_contDiff.1 (hF i)
    have hder : ∀ u t, deriv (F u i) t =
        fderiv ℝ (fun q : ℝ × ℝ => F q.1 i q.2) (u, t) (0, 1) := fun u t =>
      ((hs.differentiable (by simp) (u, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))).deriv
    have hx : ∀ a : Fin 3, Continuous fun q : ℝ × ℝ => F q.1 i q.2 a := fun a =>
      (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hs.continuous
    have hv : ∀ a : Fin 3, Continuous fun q : ℝ × ℝ => deriv (F q.1 i) q.2 a := by
      intro a
      simp only [hder]
      exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
        ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((((hx 0).mul (hv 1)).sub ((hx 1).mul (hv 0))).div (((hx 0).pow 2).add ((hx 1).pow 2))
        fun q => ((hP q.1).sq_add_sq_pos i q.2).ne') _ _
  have hconst : ∀ i, g i 0 = g i 1 := by
    intro i
    by_contra hne
    obtain ⟨a, ha⟩ := hint i 0
    obtain ⟨b, hb⟩ := hint i 1
    have hab : a ≠ b := fun e => hne (by rw [ha, hb, e])
    have hm : (((min a b : ℤ) : ℝ) + 1 / 2) * (2 * Real.pi) ∈ Set.uIcc (g i 0) (g i 1) := by
      rw [Set.mem_uIcc, ha, hb]
      have h2 := Real.pi_pos
      rcases lt_or_gt_of_ne hab with h | h
      · left
        have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
        rw [min_eq_left h.le]
        constructor <;> nlinarith
      · right
        have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
        rw [min_eq_right h.le]
        constructor <;> nlinarith
    obtain ⟨u, -, hu⟩ := intermediate_value_uIcc (hcont i).continuousOn hm
    obtain ⟨k, hk⟩ := hint i u
    rw [hk] at hu
    have h3 := mul_right_cancel₀ (by positivity) hu
    have h4 : (2 * k : ℝ) = 2 * ((min a b : ℤ) : ℝ) + 1 := by linarith
    have h5 : 2 * k = 2 * min a b + 1 := by exact_mod_cast h4
    omega
  rw [← h0, ← h1]
  exact Finset.sum_congr rfl fun i _ => hconst i

/-- The lengths of the cycles through base slots that meet every cycle once add up to the number
of slots. -/
theorem sum_minimalPeriod (ρ : Equiv.Perm (Fin n)) (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k) :
    ∑ c, Function.minimalPeriod ρ (f c) = n := by
  let g : (Σ c : Fin m, Fin (Function.minimalPeriod ρ (f c))) → Fin n :=
    fun p => (⇑ρ)^[p.2.val] (f p.1)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨c, j⟩ ⟨c', j'⟩ h
      have hsame : ∀ (c : Fin m) (j : ℕ), ρ.SameCycle (f c) ((⇑ρ)^[j] (f c)) := fun c j =>
        ⟨j, by rw [zpow_natCast, ← Equiv.Perm.coe_pow]⟩
      obtain rfl : c = c' :=
        (hf _).unique (hsame c j.val) (by
          show ρ.SameCycle (f c') ((⇑ρ)^[j.val] (f c))
          have h' : (⇑ρ)^[j.val] (f c) = (⇑ρ)^[j'.val] (f c') := h
          rw [h']
          exact hsame c' j'.val)
      have : j = j' := Fin.ext (Function.iterate_injOn_Iio_minimalPeriod j.2 j'.2 h)
      rw [this]
    · intro k
      obtain ⟨c, hc, -⟩ := hf k
      obtain ⟨j, -, hj⟩ := hc.exists_pow_eq'
      refine ⟨⟨c, ⟨j % Function.minimalPeriod ρ (f c), Nat.mod_lt _ (minimalPeriod_pos ρ _)⟩⟩, ?_⟩
      show (⇑ρ)^[j % Function.minimalPeriod ρ (f c)] (f c) = k
      rw [Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow]
      exact hj
  simpa using Fintype.card_of_bijective hg

/-- The closed braid of a word on `n` strands turns `n` times about the axis. -/
theorem IsClosedBraid.totalTurn_eq {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
        (h : IsClosedBraid w L) :
    totalTurn L = n * (2 * Real.pi) := by
  have hbr := h.isBraided
  obtain ⟨f, hf, hL⟩ := h
  have hc : ∀ c, ∫ t in (0 : ℝ)..2 * Real.pi,
      (L c t 0 * deriv (L c) t 1 - L c t 1 * deriv (L c) t 0) / (L c t 0 ^ 2 + L c t 1 ^ 2) =
        Function.minimalPeriod (strandPerm w) (f c) * (2 * Real.pi) := by
    intro c
    have hfun : (L c : ℝ → EuclideanSpace ℝ (Fin 3)) = fun t => cyl (strandPos w (f c)
        (Function.minimalPeriod (strandPerm w) (f c) * t))
          (Function.minimalPeriod (strandPerm w) (f c) * t) := funext (hL c)
    rw [intervalIntegral.integral_congr
      (g := fun _ => (Function.minimalPeriod (strandPerm w) (f c) : ℝ)) fun t _ => ?_]
    · simp [mul_comm]
    · have hne := (hbr.sq_add_sq_pos c t).ne'
      simp only [hfun, cyl_mul_deriv_sub (contDiff_strandPos w (f c))] at hne ⊢
      rw [cyl_apply_zero, cyl_apply_one] at hne ⊢
      rw [div_eq_iff hne]
      set θ := (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * t
      linear_combination (-(strandPos w (f c) θ).1 ^ 2 *
        (Function.minimalPeriod (strandPerm w) (f c) : ℝ)) * Real.cos_sq_add_sin_sq θ
  unfold totalTurn
  rw [Finset.sum_congr rfl fun c _ => hc c, ← Finset.sum_mul]
  congr 1
  rw [← Nat.cast_sum, sum_minimalPeriod (strandPerm w) f hf]

end Braid
