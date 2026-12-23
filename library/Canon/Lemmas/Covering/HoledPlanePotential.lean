/-
Path transports on the plane less finitely many points.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Covering.PullbackPotential
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Path transports on the plane less finitely many points

A path transport on the plane less finitely many points which is trivial on a small circle round
each of them has a potential. A punctured ball is the union of two slit balls, which are star
shaped and meet in two half balls, and triviality on the circle says that the potentials of the
two fit on both halves; so the transport extends over the points one by one.

## Main results

* `PathTransport.exists_isPotentialOn_puncturedBall`: the punctured ball.
* `PathTransport.exists_potential_compl_finset`: the plane less finitely many points.
-/

open Set Metric unitInterval

namespace PathTransport

universe v

variable {G : Type v} [Group G]

/-- On a star shaped part of a set a path transport has a potential. -/
private theorem exists_isPotentialOn_starConvex {U P : Set ℂ} (θ : PathTransport ↥U G) {p : ℂ}
    (hP : StarConvex ℝ p P) (hne : P.Nonempty) (hPU : P ⊆ U) :
    ∃ u : ↥U → G, θ.IsPotentialOn (Subtype.val ⁻¹' P) u := by
  classical
  have : ContractibleSpace ↥P := hP.contractibleSpace hne
  obtain ⟨u, hu⟩ := θ.exists_potential_map
    (⟨inclusion hPU, continuous_inclusion hPU⟩ : C(↥P, ↥U))
  refine ⟨fun x => if hx : (x : ℂ) ∈ P then u ⟨x, hx⟩ else 1, fun a b γ hγ => ?_⟩
  have ha : (a : ℂ) ∈ P := γ.source ▸ hγ 0
  have hb : (b : ℂ) ∈ P := γ.target ▸ hγ 1
  simp only [dif_pos ha, dif_pos hb]
  let γ' : Path (⟨a, ha⟩ : ↥P) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  exact (θ.toFun_congr _ (γ'.map (continuous_inclusion hPU)) fun _ => rfl).trans (hu γ')

/-- The ball round `c` slit along the ray from `c` against `s * I`, for a sign `s`. -/
private def slitBall (c : ℂ) (ρ s : ℝ) : Set ℂ :=
  {z ∈ ball c ρ | z.re ≠ c.re ∨ 0 < s * (z.im - c.im)}

private theorem starConvex_slitBall {c : ℂ} {ρ s : ℝ} (hρ : 0 < ρ) (hs : |s| = 1) :
    StarConvex ℝ (c + ((s * (ρ / 2) : ℝ) : ℂ) * Complex.I) (slitBall c ρ s) := by
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  intro z hz a b ha hb hab
  set q : ℂ := c + ((s * (ρ / 2) : ℝ) : ℂ) * Complex.I with hq
  refine ⟨convex_ball c ρ ?_ hz.1 ha hb hab, ?_⟩
  · rw [mem_ball_iff_norm, hq, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_pos (by linarith)]
    linarith
  · simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      hq, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    obtain rfl : a = 1 - b := by linarith
    rcases eq_or_lt_of_le hb with rfl | hb0
    · right
      simp only [sub_zero, one_mul, zero_mul, add_zero, add_sub_cancel_left, ← mul_assoc, hss]
      linarith
    · rcases hz.2 with h | h
      · left
        intro he
        exact h (mul_left_cancel₀ hb0.ne' (by linarith))
      · right
        have e : s * ((1 - b) * (c.im + s * (ρ / 2)) + b * z.im - c.im) =
            (1 - b) * (ρ / 2) + b * (s * (z.im - c.im)) := by linear_combination ((1 - b) * (ρ / 2)) * hss
        rw [e]
        nlinarith [mul_pos hb0 h, mul_nonneg ha hρ.le]

private theorem slitBall_subset {c : ℂ} {ρ s : ℝ} : slitBall c ρ s ⊆ ball c ρ \ {c} :=
  fun z hz => ⟨hz.1, fun he => by
    rw [mem_singleton_iff] at he
    simpa [he] using hz.2⟩

private theorem isOpen_slitBall {c : ℂ} {ρ s : ℝ} : IsOpen (slitBall c ρ s) := by
  refine isOpen_ball.inter (IsOpen.union (isOpen_ne_fun (f := fun z : ℂ => z.re) (g := fun _ => c.re)
    (by fun_prop) (by fun_prop)) ?_)
  exact isOpen_lt continuous_const (continuous_const.mul (Complex.continuous_im.sub continuous_const))

/-- **The punctured ball.** A path transport on a set containing a ball less its centre, trivial
on a circle round the centre, has a potential on the punctured ball. -/
theorem exists_isPotentialOn_puncturedBall {U : Set ℂ} (θ : PathTransport ↥U G) {c : ℂ} {r ρ : ℝ}
    (hr : 0 < r) (hrρ : r < ρ) (hU : ball c ρ \ {c} ⊆ U)
    (hcirc : ∀ (x : ↥U) (γ : Path x x),
      (∀ t : I, (γ t : ℂ) = c + r * Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I)) →
        θ.toFun γ = 1) :
    ∃ u : ↥U → G, θ.IsPotentialOn (Subtype.val ⁻¹' (ball c ρ \ {c})) u := by
  classical
  have hρ : 0 < ρ := hr.trans hrρ
  set Sp := slitBall c ρ 1 with hSp
  set Sm := slitBall c ρ (-1) with hSm
  have hne : ∀ s : ℝ, |s| = 1 → (slitBall c ρ s).Nonempty := fun s hs => ⟨c + r, by
    refine ⟨?_, Or.inl (by simp [hr.ne'])⟩
    simp [abs_of_pos hr, hrρ]⟩
  obtain ⟨u₁, hu₁⟩ := exists_isPotentialOn_starConvex θ (starConvex_slitBall (c := c) hρ (s := 1)
    (by simp)) (hne 1 (by simp)) (slitBall_subset.trans hU)
  obtain ⟨u₂, hu₂⟩ := exists_isPotentialOn_starConvex θ (starConvex_slitBall (c := c) hρ (s := -1)
    (by simp)) (hne (-1) (by simp)) (slitBall_subset.trans hU)
  -- the two halves in which the slit balls meet
  have hhalf : ∀ (s : ℝ), |s| = 1 → ∃ k : G, ∀ x : ↥U, (x : ℂ) ∈ ball c ρ →
      0 < s * ((x : ℂ).re - c.re) → u₂ x = k * u₁ x := fun s hs => by
    set H : Set ℂ := ball c ρ ∩ {z | 0 < s * (z.re - c.re)} with hH
    have hHs : ∀ z ∈ H, z.re ≠ c.re := fun z hz he => by simpa [he] using hz.2
    have hHU : H ⊆ U := fun z hz => hU ⟨hz.1, fun he => by
      rw [mem_singleton_iff] at he
      exact hHs z hz (by rw [he])⟩
    have hconv : Convex ℝ H := (convex_ball c ρ).inter <| by
      intro z hz w hw a b ha hb hab
      simp only [mem_ofPred_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at hz hw ⊢
      obtain rfl : a = 1 - b := by linarith
      have e : s * ((1 - b) * z.re + b * w.re - c.re) =
          (1 - b) * (s * (z.re - c.re)) + b * (s * (w.re - c.re)) := by ring
      rw [e]
      rcases eq_or_lt_of_le hb with rfl | hb0
      · simpa using hz
      · nlinarith [mul_pos hb0 hw, mul_nonneg ha hz.le]
    have hHne : H.Nonempty := ⟨c + (s * r : ℝ), by
      refine ⟨?_, ?_⟩
      · simp [hs, abs_of_pos hr, hrρ]
      · have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
        simp only [mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, add_sub_cancel_left,
          ← mul_assoc, hss, one_mul]
        exact hr⟩
    obtain ⟨k, hk⟩ := (hu₁.mono fun x hx => (⟨hx.1, Or.inl (hHs _ hx)⟩ : (x : ℂ) ∈ Sp))
      |>.exists_const_mul (hu₂.mono fun x hx => (⟨hx.1, Or.inl (hHs _ hx)⟩ : (x : ℂ) ∈ Sm))
        ((hconv.isPathConnected hHne).preimage_coe hHU)
    exact ⟨k, fun x h1 h2 => hk x ⟨h1, h2⟩⟩
  obtain ⟨k, hk⟩ := hhalf 1 (by simp)
  obtain ⟨k', hk'⟩ := hhalf (-1) (by simp)
  -- the circle: its upper half is in the first slit ball, its lower half in the second
  let pt : I → ℂ := fun t => c + r * Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I)
  have hre : ∀ t : I, (pt t).re = c.re + r * Real.cos (2 * Real.pi * t) := fun t => by
    simp [pt, Complex.exp_re]
  have him : ∀ t : I, (pt t).im = c.im + r * Real.sin (2 * Real.pi * t) := fun t => by
    simp [pt, Complex.exp_im]
  have hball : ∀ t, pt t ∈ ball c ρ := fun t => by
    simp [pt, Complex.norm_exp, abs_of_pos hr, hrρ]
  have hUpt : ∀ t, pt t ∈ U := fun t => hU ⟨hball t, fun he => by
    have h0 : ‖pt t - c‖ = r := by simp [pt, Complex.norm_exp, abs_of_pos hr]
    rw [mem_singleton_iff] at he
    rw [he, sub_self, norm_zero] at h0
    linarith⟩
  have h01 : pt 0 = c + r ∧ pt 1 = c + r := by
    simp [pt, Complex.exp_two_pi_mul_I]
  let γ : Path (⟨pt 0, hUpt 0⟩ : ↥U) ⟨pt 0, hUpt 0⟩ :=
    { toFun := fun t => ⟨pt t, hUpt t⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := rfl
      target' := Subtype.ext (h01.2.trans h01.1.symm) }
  set m : I := ⟨1 / 2, by norm_num, by norm_num⟩ with hm
  have hupper : ∀ t, (γ.subpath 0 m t : ℂ) ∈ Sp := fun t => by
    obtain ⟨w, hw, hwe⟩ := (Path.range_subpath_of_le γ 0 m bot_le).subset (mem_range_self t)
    rw [← hwe]
    refine ⟨hball w, ?_⟩
    change (pt w).re ≠ c.re ∨ _
    rw [hre, show ((γ w : ↥U) : ℂ) = pt w from rfl, him]
    by_cases hc : Real.cos (2 * Real.pi * w) = 0
    · right
      have h0 : 0 ≤ Real.sin (2 * Real.pi * w) := Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos, w.2.1])
        (by nlinarith [Real.pi_pos, show (w : ℝ) ≤ 1 / 2 from hw.2])
      have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * w)
      rw [hc] at h1
      simp only [one_mul, add_sub_cancel_left]
      exact mul_pos hr (lt_of_le_of_ne h0 fun e => by rw [← e] at h1; norm_num at h1)
    · left
      intro e
      exact hc ((mul_eq_zero.1 (by linarith : r * Real.cos (2 * Real.pi * w) = 0)).resolve_left
        hr.ne')
  have hlower : ∀ t, (γ.subpath m 1 t : ℂ) ∈ Sm := fun t => by
    obtain ⟨w, hw, hwe⟩ := (Path.range_subpath_of_le γ m 1 le_top).subset (mem_range_self t)
    rw [← hwe]
    refine ⟨hball w, ?_⟩
    change (pt w).re ≠ c.re ∨ _
    rw [hre, show ((γ w : ↥U) : ℂ) = pt w from rfl, him]
    by_cases hc : Real.cos (2 * Real.pi * w) = 0
    · right
      have h0 : Real.sin (2 * Real.pi * w) ≤ 0 := by
        rw [show 2 * Real.pi * (w : ℝ) = (2 * Real.pi * w - 2 * Real.pi) + 2 * Real.pi by ring,
          Real.sin_add_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos, w.2.2])
          (by nlinarith [Real.pi_pos, show (1 : ℝ) / 2 ≤ w from hw.1])
      have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * w)
      rw [hc] at h1
      simp only [neg_mul, one_mul, add_sub_cancel_left, Left.neg_pos_iff]
      exact mul_neg_of_pos_of_neg hr (lt_of_le_of_ne h0 fun e => by rw [e] at h1; norm_num at h1)
    · left
      intro e
      exact hc ((mul_eq_zero.1 (by linarith : r * Real.cos (2 * Real.pi * w) = 0)).resolve_left
        hr.ne')
  have hsum := θ.map_subpath_mul γ 0 m 1
  rw [hu₁ _ hupper, hu₂ _ hlower, Path.subpath_zero_one, map_cast,
    hcirc _ γ fun t => rfl] at hsum
  have hγ0 : u₂ (γ 1) = k * u₁ (γ 1) := hk _ (hball 1) (by
    change 0 < 1 * ((pt 1).re - c.re)
    simp [h01.2, hr])
  have hγm : u₂ (γ m) = k' * u₁ (γ m) := hk' _ (hball m) (by
    change 0 < -1 * ((pt m).re - c.re)
    rw [hre, show 2 * Real.pi * ((m : I) : ℝ) = Real.pi by simp [hm]; ring, Real.cos_pi]
    simp [hr])
  have hkk : k' = k := by
    rw [show γ 0 = γ 1 by rw [γ.source, γ.target], hγ0, hγm] at hsum
    have h : (u₁ (γ 1))⁻¹ * (k'⁻¹ * k) * u₁ (γ 1) = 1 := by
      rw [← hsum]
      group
    rw [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right, inv_mul_eq_one] at h
    exact h
  -- the two potentials fit
  let u : ↥U → G := fun x => if (x : ℂ) ∈ Sp then u₁ x else k⁻¹ * u₂ x
  have hu : ∀ x : ↥U, (x : ℂ) ∈ Sm → k⁻¹ * u₂ x = u x := fun x hx => by
    by_cases hxp : (x : ℂ) ∈ Sp
    · rcases lt_trichotomy (x : ℂ).re c.re with h | h | h
      · simp only [u, if_pos hxp, hk' x hx.1 (by linarith), hkk, inv_mul_cancel_left]
      · exfalso
        have h1 := hxp.2.resolve_left (not_not.2 h)
        have h2 := hx.2.resolve_left (not_not.2 h)
        linarith
      · simp only [u, if_pos hxp, hk x hx.1 (by linarith), inv_mul_cancel_left]
    · simp only [u, if_neg hxp]
  refine ⟨u, (IsPotentialOn.iUnion (P := fun b : Bool => Subtype.val ⁻¹' (cond b Sp Sm))
    (fun b => ?_) fun b => ?_).mono fun x hx => ?_⟩
  · cases b <;> exact isOpen_slitBall.preimage continuous_subtype_val
  · cases b
    · exact (hu₂.const_mul k⁻¹).congr fun x hx => hu x hx
    · exact hu₁.congr fun x hx => (if_pos hx).symm
  · obtain ⟨hxb, hxc⟩ := hx
    simp only [mem_iUnion, mem_preimage, Bool.exists_bool, cond_false, cond_true]
    by_cases h : (x : ℂ).re = c.re
    · rcases lt_trichotomy (x : ℂ).im c.im with h' | h' | h'
      · exact Or.inl ⟨hxb, Or.inr (by linarith)⟩
      · exact absurd (Complex.ext h h') hxc
      · exact Or.inr ⟨hxb, Or.inr (by linarith)⟩
    · exact Or.inl ⟨hxb, Or.inl h⟩

/-- **The plane less finitely many points.** A path transport on the plane less a finite set,
trivial on a circle round each of the points which separates it from the others, has a
potential. -/
theorem exists_potential_compl_finset (C : Finset ℂ) (θ : PathTransport ↥((C : Set ℂ)ᶜ) G)
    (hcirc : ∀ c ∈ C, ∃ r > 0, (∀ d ∈ C, d ≠ c → r < dist d c) ∧
      ∀ (x : ↥((C : Set ℂ)ᶜ)) (γ : Path x x),
        (∀ t : I, (γ t : ℂ) = c + r * Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I)) →
          θ.toFun γ = 1) :
    ∃ u : ↥((C : Set ℂ)ᶜ) → G, θ.IsPotentialOn univ u := by
  classical
  induction C using Finset.induction with
  | empty =>
    obtain ⟨u, hu⟩ := exists_isPotentialOn_starConvex θ (p := (0 : ℂ)) (P := univ)
      (convex_univ.starConvex (mem_univ _)) univ_nonempty (by simp)
    exact ⟨u, hu.mono (by simp)⟩
  | insert c C hc ih =>
    obtain ⟨r, hr, hsep, hloop⟩ := hcirc c (Finset.mem_insert_self c C)
    -- a larger ball still free of the others
    obtain ⟨ρ, hrρ, hρ⟩ : ∃ ρ, r < ρ ∧ ∀ d ∈ C, ρ ≤ dist d c := by
      rcases C.eq_empty_or_nonempty with rfl | hC
      · exact ⟨r + 1, by linarith, by simp⟩
      · obtain ⟨d, hd, hmin⟩ := C.exists_min_image (fun d => dist d c) hC
        exact ⟨dist d c, hsep d (Finset.mem_insert_of_mem hd) fun e => hc (e ▸ hd), hmin⟩
    have hsub : ball c ρ \ {c} ⊆ ((insert c C : Finset ℂ) : Set ℂ)ᶜ := by
      rintro z ⟨hz, hzc⟩ hzC
      rw [Finset.coe_insert] at hzC
      rcases hzC with h | h
      · exact hzc h
      · exact absurd (mem_ball.1 hz) (not_lt.2 (hρ z h))
    have hincl : ((insert c C : Finset ℂ) : Set ℂ)ᶜ ⊆ (C : Set ℂ)ᶜ :=
      compl_subset_compl.2 (by simp)
    obtain ⟨u, hu⟩ := exists_isPotentialOn_puncturedBall θ hr hrρ hsub hloop
    -- the extension over `c`
    set A : Set ↥((C : Set ℂ)ᶜ) := Subtype.val ⁻¹' ((insert c C : Finset ℂ) : Set ℂ)ᶜ
    set B : Set ↥((C : Set ℂ)ᶜ) := Subtype.val ⁻¹' ball c ρ
    let f : C(↥A, ↥(((insert c C : Finset ℂ) : Set ℂ)ᶜ)) :=
      ⟨fun x => ⟨x.1, x.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    let w : ↥B → G := fun x =>
      if hx : ((x : ↥((C : Set ℂ)ᶜ)) : ℂ) ∈ ((insert c C : Finset ℂ) : Set ℂ)ᶜ then u ⟨_, hx⟩
      else 1
    obtain ⟨θ', ⟨hθ', -⟩, -⟩ := existsUnique_of_isOpen_union
      (U := A) (V := B)
      ((Finset.finite_toSet _).isClosed.isOpen_compl.preimage continuous_subtype_val)
      (isOpen_ball.preimage continuous_subtype_val)
      (eq_univ_of_forall fun x => by
        by_cases h : (x : ℂ) = c
        · exact Or.inr (by simp [B, h, hr.trans hrρ])
        · exact Or.inl (by simp [A, h]; exact x.2))
      (θ.comap f) ((trivial ↥B G).gauge w) fun {a b} p hp hp' => by
        rw [trivial_gauge_toFun]
        refine (hu ((p.subtypeMk hp).map f.continuous) fun t => ⟨hp' t, fun e => hp t ?_⟩).trans ?_
        · rw [Finset.coe_insert]
          exact Or.inl e
        · have ha : ((a : ↥((C : Set ℂ)ᶜ)) : ℂ) ∈ ((insert c C : Finset ℂ) : Set ℂ)ᶜ :=
            p.source ▸ hp 0
          have hb : ((b : ↥((C : Set ℂ)ᶜ)) : ℂ) ∈ ((insert c C : Finset ℂ) : Set ℂ)ᶜ :=
            p.target ▸ hp 1
          simp only [w, dif_pos ha, dif_pos hb]
          rfl
    have hrestrict : ∀ {a b : ↥(((insert c C : Finset ℂ) : Set ℂ)ᶜ)} (p : Path a b),
        θ'.toFun (p.map (continuous_inclusion hincl)) = θ.toFun p := fun {a b} p => by
      let q : Path (⟨inclusion hincl a, a.2⟩ : ↥A) ⟨inclusion hincl b, b.2⟩ :=
        { toFun := fun t => ⟨inclusion hincl (p t), (p t).2⟩
          continuous_toFun := Continuous.subtype_mk
            ((continuous_inclusion hincl).comp p.continuous) _
          source' := Subtype.ext (by simp)
          target' := Subtype.ext (by simp) }
      have h := congrArg (fun (ξ : PathTransport ↥A G) => ξ.toFun q) hθ'
      exact ((θ'.toFun_congr _ _ fun _ => rfl).trans h).trans (θ.toFun_congr _ _ fun _ => rfl)
    obtain ⟨v, hv⟩ := ih θ' fun d hd => by
      obtain ⟨s, hs, hsep', hloop'⟩ := hcirc d (Finset.mem_insert_of_mem hd)
      refine ⟨s, hs, fun e he => hsep' e (Finset.mem_insert_of_mem he), fun x γ hγ => ?_⟩
      have hmem : ∀ t, (γ t : ℂ) ∈ ((insert c C : Finset ℂ) : Set ℂ)ᶜ := fun t hin => by
        have hn : dist (γ t : ℂ) d = s := by
          simp [hγ t, Complex.norm_exp, abs_of_pos hs]
        rw [Finset.coe_insert] at hin
        rcases hin with h | h
        · have := hsep' c (Finset.mem_insert_self c C) fun e => hc (e ▸ hd)
          rw [← h, hn] at this
          exact lt_irrefl _ this
        · exact (γ t).2 h
      let γ' : Path (⟨x, by simpa using hmem 0⟩ : ↥(((insert c C : Finset ℂ) : Set ℂ)ᶜ))
          ⟨x, by simpa using hmem 0⟩ :=
        { toFun := fun t => ⟨γ t, hmem t⟩
          continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
          source' := Subtype.ext (by simp)
          target' := Subtype.ext (by simp) }
      rw [θ'.toFun_congr γ (γ'.map (continuous_inclusion hincl)) fun _ => rfl, hrestrict]
      exact hloop' _ γ' hγ
    exact ⟨v ∘ inclusion hincl, fun a b p _ =>
      (hrestrict p).symm.trans (hv _ fun _ => mem_univ _)⟩

end PathTransport
