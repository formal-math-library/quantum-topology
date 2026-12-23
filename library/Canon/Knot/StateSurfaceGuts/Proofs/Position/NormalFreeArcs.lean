/-
Two families of spanning arcs of a parabolic annulus are moved off one another.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Upper.Transport
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalAnnulusMoves
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalStraightenArc

/-!
# Freeing spanning arcs

In coordinates where one spanning arc is a fibre, everything off this fibre can be squeezed
beside it.  So an arc can be moved into any neighbourhood of an arc disjoint from it, and by
induction on the length of an interval under its lift off any other arc.  One squeeze more frees
finitely many disjoint arcs from finitely many others.

## Main results

* `SkeinStructure.Guts.IsParabolicAnnulus.exists_squeeze`: squeezing beside a fibre.
* `SkeinStructure.Guts.IsParabolicAnnulus.exists_disjoint_arc`: one arc moved off another.
* `SkeinStructure.Guts.IsParabolicAnnulus.exists_free_arcs`: families moved off one another.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A motion of the line with support in `[lo, hi]` that carries `u` to `v`. -/
theorem exists_family_shift {lo hi u v : ℝ} (hu : u ∈ Ioo lo hi) (hv : v ∈ Ioo lo hi) :
    ∃ F : I → ℝ ≃ₜ ℝ, Continuous (fun p : I × ℝ => F p.1 p.2) ∧ F 0 = Homeomorph.refl ℝ ∧
      (∀ t, ∀ x ∉ Icc lo hi, F t x = x) ∧ (∀ t, StrictMono (F t)) ∧ F 1 u = v := by
  have hl : 0 < u - lo := sub_pos.2 hu.1
  have hh : 0 < hi - u := sub_pos.2 hu.2
  set τ : ℝ → ℝ := fun x => max 0 (min ((x - lo) / (u - lo)) ((hi - x) / (hi - u))) with hτ
  have hτc : Continuous τ := by fun_prop
  have hτout : ∀ x, x ≤ lo ∨ hi ≤ x → τ x = 0 := by
    rintro x (h | h) <;> refine max_eq_left ?_
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le)
    · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)
  have hup : ∀ x y, x ≤ y → τ y ≤ τ x + (y - x) / (u - lo) := fun x y h => by
    have hd : 0 ≤ (y - x) / (u - lo) := div_nonneg (by linarith) hl.le
    refine max_le (add_nonneg (le_max_left _ _) hd) ?_
    refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
    rw [← min_add_add_right, ← add_div, show x - lo + (y - x) = y - lo by ring]
    refine min_le_min le_rfl ?_
    linarith [div_le_div_of_nonneg_right (show hi - y ≤ hi - x by linarith) hh.le]
  have hdown : ∀ x y, x ≤ y → τ x ≤ τ y + (y - x) / (hi - u) := fun x y h => by
    have hd : 0 ≤ (y - x) / (hi - u) := div_nonneg (by linarith) hh.le
    refine max_le (add_nonneg (le_max_left _ _) hd) ?_
    refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
    rw [← min_add_add_right, ← add_div, show hi - y + (y - x) = hi - x by ring]
    refine min_le_min ?_ le_rfl
    linarith [div_le_div_of_nonneg_right (show x - lo ≤ y - lo by linarith) hl.le]
  have hmono : ∀ t : I, StrictMono fun x => x + (t : ℝ) * (v - u) * τ x := fun t x y hxy => by
    dsimp only
    rcases le_total u v with huv | huv
    · have hc : (t : ℝ) * (v - u) ≤ v - u := mul_le_of_le_one_left (by linarith) t.2.2
      have hk : (v - u) * ((y - x) / (hi - u)) < y - x := by
        rw [mul_div_assoc', div_lt_iff₀ hh]
        nlinarith [hv.2]
      nlinarith [mul_le_mul_of_nonneg_left (hdown x y hxy.le)
        (mul_nonneg t.2.1 (sub_nonneg.2 huv)), mul_le_mul_of_nonneg_right hc
        (div_nonneg (sub_nonneg.2 hxy.le) hh.le)]
    · have hc : (t : ℝ) * (u - v) ≤ u - v := mul_le_of_le_one_left (by linarith) t.2.2
      have hk : (u - v) * ((y - x) / (u - lo)) < y - x := by
        rw [mul_div_assoc', div_lt_iff₀ hl]
        nlinarith [hv.1]
      nlinarith [mul_le_mul_of_nonneg_left (hup x y hxy.le)
        (mul_nonneg t.2.1 (sub_nonneg.2 huv)), mul_le_mul_of_nonneg_right hc
        (div_nonneg (sub_nonneg.2 hxy.le) hl.le)]
  have hsurj : ∀ t : I, Function.Surjective fun x => x + (t : ℝ) * (v - u) * τ x := fun t => by
    refine (continuous_id.add (continuous_const.mul hτc)).surjective
      (Filter.tendsto_id.congr' ?_) (Filter.tendsto_id.congr' ?_)
    · filter_upwards [Filter.eventually_ge_atTop hi] with x hx
      simp [hτout x (Or.inr hx)]
    · filter_upwards [Filter.eventually_le_atBot lo] with x hx
      simp [hτout x (Or.inl hx)]
  let F : I → ℝ ≃ₜ ℝ := fun t =>
    (StrictMono.orderIsoOfSurjective _ (hmono t) (hsurj t)).toHomeomorph
  have hF : ∀ t x, F t x = x + (t : ℝ) * (v - u) * τ x := fun t x => rfl
  refine ⟨F, ?_, Homeomorph.ext fun x => by simp [hF], fun t x hx => ?_, hmono, ?_⟩
  · simp only [hF]
    fun_prop
  · rw [hF, hτout x ((not_and_or.1 hx).imp (fun h => (not_le.1 h).le) fun h => (not_le.1 h).le),
      mul_zero, add_zero]
  · rw [hF, hτ]
    simp [hl.ne', hh.ne']

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X}

/-- **Squeezing beside a fibre.**  All angles at distance `δ` from the fibre at angle zero are
carried within `η` above it. -/
theorem IsParabolicAnnulus.exists_squeeze (hX : IsPared P) {α : C(Circle × I, X)}
    (hα : IsParabolicAnnulus P α) {δ η : ℝ} (hδ : 0 < δ) (hδ' : δ < Real.pi) (hη : 0 < η) :
    ∃ (H : I → X ≃ₜ X) (f : ℝ → ℝ), KeepsSet P H ∧ Continuous f ∧
      (∀ t, ∀ y ∈ parabolic P, y ∉ range α → H t y = y) ∧
      ∀ x ∈ Icc δ (2 * Real.pi - δ),
        f x ∈ Ioo 0 η ∧ ∀ s, H 1 (α (Circle.exp x, s)) = α (Circle.exp (f x), s) := by
  set m := min δ η
  have hm : 0 < m := lt_min hδ hη
  have hm1 : m ≤ δ := min_le_left _ _
  have hm2 : m ≤ η := min_le_right _ _
  obtain ⟨F, hFc, hF0, hFout, hFm, hFu⟩ := exists_family_shift (lo := m / 4)
    (hi := 2 * Real.pi - δ / 2) (u := 2 * Real.pi - δ) (v := m / 2)
    ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩
  obtain ⟨H, hH, hmove, -, hfix⟩ := hα.exists_keepsSet_move hX (a := m / 4)
    (b := 2 * Real.pi - δ / 2) (by linarith [Real.pi_pos]) (by linarith)
    (fun t _ => F t) (hFc.comp (continuous_fst.prodMk continuous_snd.snd)) (fun _ => hF0)
    fun t _ => hFout t
  refine ⟨H, F 1, hH, (F 1).continuous, hfix, fun x hx => ⟨⟨?_, ?_⟩, fun s =>
    hmove 1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩ s⟩⟩
  · have : F 1 0 = 0 := hFout 1 0 fun h => by linarith [h.1]
    rw [← this]
    exact hFm 1 (by linarith [hx.1])
  · have := (hFm 1).monotone hx.2
    rw [hFu] at this
    linarith

/-- The angles of a compact set off the fibre at angle zero keep a distance from it. -/
private theorem exists_angle_bound {K : Set (Circle × I)} (hK : IsCompact K)
    (h1 : ∀ p ∈ K, p.1 ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧
      ∀ p ∈ K, ∃ x ∈ Icc δ (2 * Real.pi - δ), Circle.exp x = p.1 := by
  let U : ℕ → Set (Circle × I) := fun n =>
    (Circle.exp '' Ioo (1 / ((n : ℝ) + 1)) (2 * Real.pi - 1 / ((n : ℝ) + 1))) ×ˢ univ
  have hU : ∀ n, IsOpen (U n) := fun n =>
    (Circle.isCoveringMap_exp.isOpenMap _ isOpen_Ioo).prod isOpen_univ
  have hmono : Monotone U := fun n k h => by
    have : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
    exact prod_mono (image_mono (Ioo_subset_Ioo this (by linarith))) subset_rfl
  have hcov : K ⊆ ⋃ n, U n := fun p hp => by
    obtain ⟨x, hx⟩ := Circle.exp_surjective p.1
    set y := toIcoMod Real.two_pi_pos 0 x
    have hy : y ∈ Ico 0 (2 * Real.pi) := by simpa [y] using toIcoMod_mem_Ico Real.two_pi_pos 0 x
    have hye : Circle.exp y = p.1 := by
      rw [← hx, Circle.exp_eq_exp]
      exact ⟨-toIcoDiv Real.two_pi_pos 0 x, by
        simp only [y, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; push_cast; ring⟩
    have hy0 : 0 < y := hy.1.lt_of_ne' fun h => h1 p hp (by rw [← hye, h, Circle.exp_zero])
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hy0 (sub_pos.2 hy.2))
    refine mem_iUnion.2 ⟨n, ⟨⟨y, ⟨?_, ?_⟩, hye⟩, mem_univ _⟩⟩
    · linarith [min_le_left y (2 * Real.pi - y)]
    · linarith [min_le_right y (2 * Real.pi - y)]

  obtain ⟨n, hn⟩ := hK.elim_directed_cover U hU hcov hmono.directed_le
  refine ⟨1 / ((n : ℝ) + 1), by positivity,
      (div_le_one (by positivity)).2 (by simp) |>.trans_lt (by linarith [Real.two_le_pi]),
      fun p hp => ?_⟩
  obtain ⟨⟨x, hx, hxe⟩, -⟩ := hn hp
  exact ⟨x, Ioo_subset_Icc_self hx, hxe⟩

omit [T2Space X] in
/-- A point fixed by a stage is fixed by its inverse. -/
private theorem symm_apply_eq {H : I → X ≃ₜ X} {t : I} {y : X} (h : H t y = y) :
    (H t).symm y = y :=
  (H t).symm_apply_eq.2 h.symm

/-- The step: an arc with a lift over some interval is moved off the fibre at angle zero. -/
private theorem exists_off_fibre (hX : IsPared P) {α : C(Circle × I, X)}
    (hα : IsParabolicAnnulus P α) (n : ℕ) : ∀ {u : C(I, Circle × I)}, IsSpanningArc u →
      ∀ {θ : C(I, ℝ)}, IsTurnLift u θ → ∀ {a : ℤ}, (∀ s, θ s ∈ Ioo (a : ℝ) (a + n + 1)) →
      ∃ H : I → X ≃ₜ X, KeepsSet P H ∧ (∀ t, ∀ y ∈ parabolic P, y ∉ range α → H t y = y) ∧
        ∀ s, H 1 (α (u s)) ∈ α '' {p | p.1 ≠ 1} := by
  induction n with
  | zero =>
    intro u _ θ hθ a hr
    refine ⟨fun _ => Homeomorph.refl X, ⟨continuous_snd, rfl, fun _ => image_id P⟩,
      fun _ _ _ _ => rfl, fun s => ⟨u s, fun h => ?_, rfl⟩⟩
    rw [← hθ, ← Circle.exp_zero, ← mul_zero (2 * Real.pi), exp_turn_eq_iff] at h
    obtain ⟨j, hj⟩ := h
    rw [zero_add] at hj
    have h1 : (a : ℝ) < j := hj ▸ (hr s).1
    have h2 : (j : ℝ) < a + 1 := by have := (hr s).2; rw [hj] at this; simpa using this
    have h1' : a < j := by exact_mod_cast h1
    have h2' : j < a + 1 := by exact_mod_cast h2
    omega
  | succ n ih =>
    intro u hu θ hθ a hr
    obtain ⟨v, φ, hv, hφ, huv, hφr⟩ := exists_disjoint_spanning hu hθ (n := n + 1) (by omega)
      (fun s => by simpa using hr s)
    obtain ⟨e, he0, he1, hev⟩ := exists_straighten_spanning hv
    have hβ := hα.comp e he0 he1
    -- the arc in the new coordinates, off the fibre
    let u' : C(I, Circle × I) := (e.symm : C(Circle × I, Circle × I)).comp u
    have hu'1 : ∀ s, (u' s).1 ≠ 1 := fun s h => by
      refine disjoint_left.1 huv (mem_range_self s) (hev.subset ?_)
      exact ⟨u' s, h, e.apply_symm_apply _⟩
    obtain ⟨δ, hδ, hδπ, hδu⟩ := exists_angle_bound
      (isCompact_range u'.continuous) (fun p ⟨s, hs⟩ => hs ▸ hu'1 s)
    -- a lift of the new coordinates in the old ones, which at angle zero lies over the interval
    let g : C(ℝ × ℝ, Circle) := ⟨fun p => (e (Circle.exp p.1, projIcc 0 1 zero_le_one p.2)).1,
      continuous_fst.comp (e.continuous.comp ((Circle.exp.continuous.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd)))⟩
    have hv0 : ∀ y : I, ∃ s, v s = e (1, y) := fun y => hev.subset ⟨(1, y), rfl, rfl⟩
    obtain ⟨s₀, hs₀⟩ := hv0 0
    obtain ⟨L, ⟨hL0, hLg⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g (0, 0)
      (2 * Real.pi * φ s₀) (by simp [g, hφ s₀, hs₀])
    have hLe : ∀ p, Circle.exp (L p) = g p := fun p => congrFun hLg p
    let ρ : I → I := fun y => (hv.isEmbedding.toHomeomorph).symm ⟨e (1, y), hv0 y⟩
    have hρ : Continuous ρ := hv.isEmbedding.toHomeomorph.symm.continuous.comp
      ((e.continuous.comp (Continuous.prodMk_right 1)).subtype_mk _)
    have hρe : ∀ y, v (ρ y) = e (1, y) := fun y =>
      congrArg Subtype.val (hv.isEmbedding.toHomeomorph.apply_symm_apply ⟨e (1, y), hv0 y⟩)
    have hρ0 : ρ 0 = s₀ := hv.isEmbedding.injective ((hρe 0).trans hs₀.symm)
    have hL1 : ∀ y : I, L (0, y) = 2 * Real.pi * φ (ρ y) := by
      refine congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
        (g₁ := fun y : I => L (0, (y : ℝ))) (g₂ := fun y => 2 * Real.pi * φ (ρ y))
        (L.continuous.comp (continuous_const.prodMk continuous_subtype_val))
        (continuous_const.mul (φ.continuous.comp hρ)) (funext fun y => ?_) 0 ?_)
      · show Circle.exp (L (0, (y : ℝ))) = Circle.exp _
        rw [hLe, hφ, hρe]
        simp [g, projIcc_val]
      · show L (0, _) = _
        rw [hρ0, ← hL0]
        simp
    -- beside the fibre the lift stays over the interval
    set W : Set (ℝ × ℝ) :=
      L ⁻¹' Ioo (2 * Real.pi * a) (2 * Real.pi * (a + ((n + 1 : ℕ) : ℝ)))
    obtain ⟨η, hη, hηW⟩ := ((isCompact_singleton (x := (0 : ℝ))).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_thickening_subset_open
        (t := W) (isOpen_Ioo.preimage L.continuous) fun ⟨x, y⟩ ⟨hx, hy⟩ => by
          obtain rfl : x = 0 := hx
          show L (0, ((⟨y, hy⟩ : I) : ℝ)) ∈ Ioo _ _
          rw [hL1]
          exact ⟨mul_lt_mul_of_pos_left (hφr _).1 Real.two_pi_pos,
            mul_lt_mul_of_pos_left (hφr _).2 Real.two_pi_pos⟩
    obtain ⟨H, f, hH, hfc, hfix, hf⟩ := hβ.exists_squeeze hX hδ hδπ hη
    -- the squeezed arc
    obtain ⟨θ', hθ'⟩ := exists_turnLift u'
    obtain ⟨j, hj⟩ : ∃ j : ℤ, ∀ s, θ' s - j ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨⌊θ' 0⌋, fun s => ?_⟩
      have hne : ∀ r (k : ℤ), θ' r ≠ k := fun r k h => hu'1 r (by
        rw [← hθ' r, h, ← Circle.exp_zero, ← mul_zero (2 * Real.pi), exp_turn_eq_iff]
        exact ⟨k, by simp⟩)
      have hfl := Int.floor_le (θ' 0)
      have hlf := Int.lt_floor_add_one (θ' 0)
      constructor
      · by_contra! hle
        obtain ⟨r, hr'⟩ := mem_range_of_exists_le_of_exists_ge θ'.continuous
          ⟨s, sub_nonpos.1 hle⟩ ⟨0, hfl⟩
        exact hne r _ hr'
      · by_contra! hge
        obtain ⟨r, hr'⟩ := mem_range_of_exists_le_of_exists_ge θ'.continuous
          (c := ((⌊θ' 0⌋ + 1 : ℤ) : ℝ)) ⟨0, by push_cast; linarith⟩ ⟨s, by push_cast; linarith⟩
        exact hne r _ hr'
    let x : C(I, ℝ) := ⟨fun s => 2 * Real.pi * (θ' s - j), by fun_prop⟩
    have hxexp : ∀ s, Circle.exp (x s) = (u' s).1 := fun s => by
      rw [← hθ' s]
      exact exp_turn_eq_iff.2 ⟨-j, by push_cast; ring⟩
    have hxI : ∀ s, x s ∈ Icc δ (2 * Real.pi - δ) := fun s => by
      obtain ⟨y, hy, hye⟩ := hδu _ (mem_range_self s)
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hxexp s).trans hye.symm)
      have h0 : 0 < x s ∧ x s < 2 * Real.pi :=
        ⟨mul_pos Real.two_pi_pos (hj s).1, mul_lt_of_lt_one_right Real.two_pi_pos (hj s).2⟩
      obtain rfl : k = 0 := by
        have h1 : (k : ℝ) < 1 := by nlinarith [hy.1, h0.2, Real.pi_pos]
        have h2 : (-1 : ℝ) < k := by nlinarith [hy.2, h0.1, Real.pi_pos]
        have h1' : k < 1 := by exact_mod_cast h1
        have h2' : -1 < k := by exact_mod_cast h2
        omega
      rw [hk]
      simpa using hy
    let u₁ : C(I, Circle × I) := ⟨fun s => e (Circle.exp (f (x s)), (u' s).2),
      e.continuous.comp ((Circle.exp.continuous.comp (hfc.comp x.continuous)).prodMk
        (continuous_snd.comp u'.continuous))⟩
    have hmove : ∀ s, H 1 (α (u s)) = α (u₁ s) := fun s => by
      have h := (hf _ (hxI s)).2 (u' s).2
      rw [hxexp] at h
      simpa [u', u₁] using h
    have hu₁ : IsSpanningArc u₁ := by
      refine ⟨u₁.continuous.isClosedEmbedding ?_ |>.isEmbedding, fun s => ?_, fun s => ?_⟩
      · intro s t h
        exact hu.isEmbedding.injective (hα.isEmbedding.injective ((H 1).injective
          (by rw [hmove, hmove, h])))
      · rw [← hu.zero_iff s, show (u₁ s).2 = 0 ↔ (u' s).2 = 0 from he0 _,
          ← he0 (u' s), show e (u' s) = u s from e.apply_symm_apply _]
      · rw [← hu.one_iff s, show (u₁ s).2 = 1 ↔ (u' s).2 = 1 from he1 _,
          ← he1 (u' s), show e (u' s) = u s from e.apply_symm_apply _]
    let θ₁ : C(I, ℝ) := ⟨fun s => L (f (x s), ((u' s).2 : ℝ)) / (2 * Real.pi), by fun_prop⟩
    obtain ⟨H', hH', hfix', hH'u⟩ := ih hu₁ (θ := θ₁) (fun s => by
        show Circle.exp (2 * Real.pi * (L _ / (2 * Real.pi))) = _
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hLe]
        simp [g, u₁, projIcc_val]) (a := a) fun s => by
      have hs := (hf _ (hxI s)).1
      have hmem : (f (x s), ((u' s).2 : ℝ)) ∈ W := hηW <| Metric.mem_thickening_iff.2
        ⟨(0, ((u' s).2 : ℝ)), ⟨rfl, (u' s).2.2⟩, by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
            abs_of_pos hs.1]
          exact hs.2⟩
      obtain ⟨hl, hr'⟩ := hmem
      push_cast at hl hr'
      show L _ / (2 * Real.pi) ∈ _
      rw [mem_Ioo, lt_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
      constructor <;> linarith
    refine ⟨_, hH.trans hH', fun t y hy hyα => ?_, fun s => ?_⟩
    · show H' t (H t y) = y
      rw [hfix t y hy (by rwa [ContinuousMap.coe_comp, ContinuousMap.coe_coe,
        e.surjective.range_comp]), hfix' t y hy hyα]
    · show H' 1 (H 1 _) ∈ _
      rw [hmove]
      exact hH'u s

/-- **One arc is moved off another.** -/
theorem IsParabolicAnnulus.exists_disjoint_arc (hX : IsPared P) {α : C(Circle × I, X)}
    (hα : IsParabolicAnnulus P α) {u w : C(I, Circle × I)} (hu : IsSpanningArc u)
    (hw : IsSpanningArc w) :
    ∃ H : I → X ≃ₜ X, KeepsSet P H ∧ (∀ t, ∀ y ∈ parabolic P, y ∉ range α → H t y = y) ∧
      ∀ s, H 1 (α (u s)) ∈ α '' (range w)ᶜ := by
  obtain ⟨e, he0, he1, hew⟩ := exists_straighten_spanning hw
  let u' : C(I, Circle × I) := (e.symm : C(Circle × I, Circle × I)).comp u
  have hu' : IsSpanningArc u' := by
    refine ⟨e.symm.isEmbedding.comp hu.isEmbedding, fun s => ?_, fun s => ?_⟩
    · rw [← hu.zero_iff s, ← he0 (u' s)]; simp [u']
    · rw [← hu.one_iff s, ← he1 (u' s)]; simp [u']
  obtain ⟨θ, hθ⟩ := exists_turnLift u'
  obtain ⟨B, hB⟩ := (isCompact_range θ.continuous).isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt B
  obtain ⟨H, hH, hfix, hHu⟩ := exists_off_fibre hX (hα.comp e he0 he1) (2 * N) hu' hθ
    (a := -(N : ℤ)) fun s => by
      have h := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hB _ (mem_range_self s)))
      push_cast
      constructor <;> linarith [h.1, h.2]
  refine ⟨H, hH, fun t y hy hyα => hfix t y hy (by rwa [ContinuousMap.coe_comp,
    ContinuousMap.coe_coe, e.surjective.range_comp]), fun s => ?_⟩
  obtain ⟨p, hp, hps⟩ := hHu s
  rw [show (α.comp (e : C(Circle × I, Circle × I))) (u' s) = α (u s) by simp [u']] at hps
  refine ⟨e p, fun hm => hp ?_, hps⟩
  rw [← hew, e.injective.mem_set_image] at hm
  exact hm

/-- A neighbourhood of a fibre on one side misses a compact set off the fibre. -/
private theorem exists_side_bound {K : Set (Circle × I)} (hK : IsCompact K)
    (h1 : ∀ p ∈ K, p.1 ≠ 1) :
    ∃ η : ℝ, 0 < η ∧ η < Real.pi ∧ ∀ x ∈ Ioo 0 η, ∀ s, (Circle.exp x, s) ∉ K := by
  obtain ⟨δ, hδ, hδπ, hδK⟩ := exists_angle_bound hK h1
  refine ⟨δ, hδ, hδπ, fun x hx s hs => ?_⟩
  obtain ⟨y, hy, hye⟩ := hδK _ hs
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hye
  have h1 : (n : ℝ) < 1 := by nlinarith [hy.2, hx.1, Real.pi_pos]
  have h2 : (0 : ℝ) < n := by nlinarith [hy.1, hx.2, Real.pi_pos]
  have h1' : n < 1 := by exact_mod_cast h1
  have h2' : 0 < n := by exact_mod_cast h2
  omega

/-- Squeezing beside one arc of a family moves a compact set off it to the rest of a compact
set off that arc. -/
private theorem exists_squeeze_beside (hX : IsPared P) {α : C(Circle × I, X)}
    (hα : IsParabolicAnnulus P α) {u : C(I, Circle × I)} (hu : IsSpanningArc u) {A : Set X}
    (hA : IsCompact A) (hAu : Disjoint A (α '' range u)) (hAα : A ⊆ range α)
    {B : Set (Circle × I)} (hB : IsCompact B) (hBu : Disjoint B (range u)) :
    ∃ H : I → X ≃ₜ X, KeepsSet P H ∧ (∀ t, ∀ y ∈ parabolic P, y ∉ range α → H t y = y) ∧
      ∀ y ∈ A, H 1 y ∈ α '' (B ∪ range u)ᶜ := by
  obtain ⟨e, he0, he1, heu⟩ := exists_straighten_spanning hu
  have hfib : ∀ p, e p ∈ range u ↔ p.1 = 1 := fun p => by
    rw [← heu, e.injective.mem_set_image]
    rfl
  obtain ⟨η, hη, hηπ, hηB⟩ := exists_side_bound (hB.image e.symm.continuous)
    (fun p ⟨b, hb, hbp⟩ h1 => disjoint_left.1 hBu hb (by
      rw [← e.apply_symm_apply b, hbp]
      exact (hfib p).2 h1))
  have hAe : IsCompact ((α ∘ e) ⁻¹' A) :=
    ((hA.isClosed).preimage (α.continuous.comp e.continuous)).isCompact
  obtain ⟨δ, hδ, hδπ, hδA⟩ := exists_angle_bound hAe fun p hp h1 =>
    disjoint_left.1 hAu hp ⟨e p, (hfib p).2 h1, rfl⟩
  obtain ⟨H, f, hH, -, hfix, hf⟩ := (hα.comp e he0 he1).exists_squeeze hX hδ hδπ hη
  refine ⟨H, hH, fun t y hy hyα => hfix t y hy (by rwa [ContinuousMap.coe_comp,
    ContinuousMap.coe_coe, e.surjective.range_comp]), fun y hy => ?_⟩
  obtain ⟨p, rfl⟩ := hAα hy
  obtain ⟨x, hx, hxe⟩ := hδA (e.symm p) (by simpa using hy)
  obtain ⟨hfx, hmove⟩ := hf x hx
  have h := hmove (e.symm p).2
  rw [hxe] at h
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, e.apply_symm_apply] at h
  refine ⟨e (Circle.exp (f x), (e.symm p).2), fun hm => ?_, h.symm⟩
  rcases hm with hm | hm
  · exact hηB _ hfx _ ⟨_, hm, e.symm_apply_apply _⟩
  · obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (((hfib _).1 hm).trans Circle.exp_zero.symm)
    have h1 : (n : ℝ) < 1 := by nlinarith [hfx.2, Real.pi_pos]
    have h2 : (0 : ℝ) < n := by nlinarith [hfx.1, Real.pi_pos]
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : 0 < n := by exact_mod_cast h2
    omega

/-- **Families of spanning arcs are moved off one another.** -/
theorem IsParabolicAnnulus.exists_free_arcs (hX : IsPared P) {α : C(Circle × I, X)}
    (hα : IsParabolicAnnulus P α) {r p : ℕ} {v : Fin r → C(I, Circle × I)}
    {g : Fin p → C(I, Circle × I)} (hv : ∀ j, IsSpanningArc (v j))
    (hg : ∀ j, IsSpanningArc (g j)) (hvd : Pairwise fun i j => Disjoint (range (v i)) (range (v j)))
    (hgd : Pairwise fun i j => Disjoint (range (g i)) (range (g j))) :
    ∃ H : I → X ≃ₜ X, KeepsSet P H ∧ (∀ t, ∀ y ∈ parabolic P, y ∉ range α → H t y = y) ∧
      ∀ j s i s', H 1 (α (v j s)) ≠ α (g i s') := by
  classical
  have := hX.compactSpace
  rcases r.eq_zero_or_pos with rfl | hr
  · exact ⟨fun _ => Homeomorph.refl X, ⟨continuous_snd, rfl, fun _ => image_id P⟩,
      fun _ _ _ _ => rfl, fun j => j.elim0⟩
  rcases p.eq_zero_or_pos with rfl | hp
  · exact ⟨fun _ => Homeomorph.refl X, ⟨continuous_snd, rfl, fun _ => image_id P⟩,
      fun _ _ _ _ => rfl, fun _ _ i => i.elim0⟩
  let j₀ : Fin r := ⟨0, hr⟩
  let i₀ : Fin p := ⟨0, hp⟩
  have hrest : ∀ {k : ℕ} (w : Fin k → C(I, Circle × I)),
      Pairwise (fun i j => Disjoint (range (w i)) (range (w j))) → ∀ k₀,
      IsCompact (⋃ i ∈ {i | i ≠ k₀}, range (w i)) ∧
        Disjoint (⋃ i ∈ {i | i ≠ k₀}, range (w i)) (range (w k₀)) := fun w hw k₀ =>
    ⟨(toFinite _).isCompact_biUnion fun i _ => isCompact_range (w i).continuous,
      disjoint_iUnion₂_left.2 fun i hi => hw hi⟩
  -- first move one gap off one arc
  obtain ⟨H₁, hH₁, hfix₁, hH₁g⟩ := hα.exists_disjoint_arc hX (hg i₀) (hv j₀)
  set A₁ : Set X := H₁ 1 '' (α '' range (g i₀))
  have hA₁ : IsCompact A₁ :=
    ((isCompact_range (g i₀).continuous).image α.continuous).image (H₁ 1).continuous
  -- then that gap off all arcs
  obtain ⟨H₂, hH₂, hfix₂, hH₂A⟩ := exists_squeeze_beside hX hα (hv j₀) hA₁ (disjoint_left.2 (by
      rintro _ ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩ ⟨q, hq, hqe⟩
      obtain ⟨q', hq', hqe'⟩ := hH₁g s
      rw [← hqe'] at hqe
      exact hq' (hα.isEmbedding.injective hqe ▸ hq)))
    (by
      rintro _ ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨q', -, hqe'⟩ := hH₁g s
      exact ⟨q', hqe'⟩) (hrest v hvd j₀).1 (hrest v hvd j₀).2
  -- run backwards it moves all arcs off the gap
  let G : I → X ≃ₜ X := fun t => ((H₁ t).trans (H₂ t)).symm
  have hG : KeepsSet P G := (hH₁.trans hH₂).symm
  have hGfix : ∀ t, ∀ y ∈ parabolic P, y ∉ range α → G t y = y := fun t y hy hyα =>
    symm_apply_eq (H := fun t => (H₁ t).trans (H₂ t))
      (by show H₂ t (H₁ t y) = y; rw [hfix₁ t y hy hyα, hfix₂ t y hy hyα])
  obtain ⟨O, -, hOe⟩ := hα.exists_isOpen
  have hin : ∀ j s, G 1 (α (v j s)) ∈ range α := by
    intro j s
    have hpar : α (v j s) ∈ parabolic P := (hOe.symm.subset (mem_range_self _)).2
    by_contra h
    have hm : G 1 (α (v j s)) ∈ parabolic P := by
      rw [← image_parabolic_homeomorph (G 1) (hG.2.2 1)]
      exact mem_image_of_mem _ hpar
    have h' := hGfix 1 _ hm h
    exact h (by rw [(G 1).injective h']; exact mem_range_self _)
  set A₂ : Set X := ⋃ j, G 1 '' (α '' range (v j))
  have hA₂ : IsCompact A₂ := isCompact_iUnion fun j =>
    ((isCompact_range (v j).continuous).image α.continuous).image (G 1).continuous
  obtain ⟨H₃, hH₃, hfix₃, hH₃A⟩ := exists_squeeze_beside hX hα (hg i₀) hA₂ (disjoint_left.2 (by
      rintro y hy ⟨_, ⟨s', rfl⟩, hgy⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩ := hj
      obtain ⟨q, hq, hqe⟩ := hH₂A _ (mem_image_of_mem _ (mem_image_of_mem α (mem_range_self s')))
      have : H₂ 1 (H₁ 1 (α (g i₀ s'))) = α (v j s) := by
        rw [hgy]
        exact ((H₁ 1).trans (H₂ 1)).apply_symm_apply _
      rw [this] at hqe
      refine hq ?_
      rw [hα.isEmbedding.injective hqe]
      by_cases hj : j = j₀
      · exact Or.inr (hj ▸ mem_range_self s)
      · exact Or.inl (mem_iUnion₂.2 ⟨j, hj, mem_range_self s⟩)))
    (iUnion_subset fun j => by
      rintro _ ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩
      exact hin j s) (hrest g hgd i₀).1 (hrest g hgd i₀).2
  refine ⟨_, hG.trans hH₃, fun t y hy hyα => ?_, fun j s i s' he => ?_⟩
  · show H₃ t (G t y) = y
    rw [hGfix t y hy hyα, hfix₃ t y hy hyα]
  · obtain ⟨q, hq, hqe⟩ := hH₃A _ (mem_iUnion.2 ⟨j, mem_image_of_mem _
      (mem_image_of_mem α (mem_range_self s))⟩)
    refine hq ?_
    rw [hα.isEmbedding.injective (hqe.trans he)]
    by_cases hi : i = i₀
    · exact Or.inr (hi ▸ mem_range_self s')
    · exact Or.inl (mem_iUnion₂.2 ⟨i, hi, mem_range_self s'⟩)

end SkeinStructure.Guts

end
