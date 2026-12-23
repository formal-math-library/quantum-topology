/-
The product neighbourhood of a regular level of a piecewise-linear map.
-/
import Canon.Lemmas.PL.SelectionInverse
import Canon.Lemmas.PiecewiseLinear.PolygonMove
import Canon.Lemmas.StatementNotions.PLTopology.Affine

/-!
# Product neighbourhoods of levels of piecewise-linear maps

Let `f` be a piecewise-linear map to `ℝᵏ` that is linear far out and, near every point at which it
vanishes, a coordinate along straight directions.  Then `f` is a product over a neighbourhood of
zero.  To change the value of `f` by a small vector `z`, one uses up `z` in finitely many steps,
each of them along the straight directions near one point.  The steps are so short that together
they differ from the identity by a contraction.

## Main results

* `PLTopology.exists_levelTube`: the product neighbourhood.
-/

open Set Filter Topology PLBlob

namespace PLTopology

/-! ### Piecewise-linear norms -/

/-- The greatest absolute value of the coordinates is piecewise linear. -/
theorem isPLOn_norm {ι : Type*} [Fintype ι] (s : Set (ι → ℝ)) : IsPLOn (fun x => ‖x‖) s := by
  classical
  let a (i : ι) : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  refine ⟨continuous_norm.continuousOn, insert 0 (Finset.univ.image fun i => (a i).toAffineMap) ∪
    Finset.univ.image fun i => (-a i).toAffineMap, fun x _ => ?_⟩
  cases isEmpty_or_nonempty ι
  · exact ⟨0, by simp, by simp [Subsingleton.elim x 0]⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖x i‖
  have h : ‖x‖ = |x i| := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi)
    (norm_le_pi_norm x i)
  rcases abs_choice (x i) with h' | h'
  · exact ⟨_, Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))), h.trans h'⟩
  · exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), h.trans h'⟩

/-- The norm of a product is piecewise linear if the norms of the factors are. -/
theorem isPLOn_norm_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hE : IsPLOn (fun x : E => ‖x‖) univ)
    (hF : IsPLOn (fun x : F => ‖x‖) univ) (s : Set (E × F)) : IsPLOn (fun x => ‖x‖) s :=
  (hE.comp (isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap s)
    (mapsTo_univ _ _)).max (hF.comp (isPLOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap s) (mapsTo_univ _ _))

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype κ]

/-! ### Vectors with their entries cut off -/

/-- A vector with its entries cut off at `s` and `-s`. -/
def cutOff (s : ℝ) (r : κ → ℝ) : κ → ℝ := fun j => max (-s) (min s (r j))

theorem norm_cutOff_sub_le (s s' : ℝ) (r r' : κ → ℝ) :
    ‖cutOff s r - cutOff s' r'‖ ≤ |s - s'| + ‖r - r'‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have h1 := abs_max_sub_max_le_max (-s) (min s (r j)) (-s') (min s' (r' j))
  have h2 := abs_min_sub_min_le_max s (r j) s' (r' j)
  have h3 := norm_le_pi_norm (r - r') j
  rw [← neg_sub', abs_neg] at h1
  rw [Pi.sub_apply, Real.norm_eq_abs] at h3 ⊢
  have h4 : |s - s'| ≤ |s - s'| + ‖r - r'‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h5 : |r j - r' j| ≤ |s - s'| + ‖r - r'‖ := h3.trans (le_add_of_nonneg_left (abs_nonneg _))
  exact h1.trans (max_le h4 (h2.trans (max_le h4 h5)))

theorem norm_cutOff_le {s : ℝ} (hs : 0 ≤ s) (r : κ → ℝ) : ‖cutOff s r‖ ≤ ‖r‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  have h := norm_le_pi_norm r j
  rw [Real.norm_eq_abs] at h ⊢
  exact abs_le.2 ⟨le_max_of_le_right (le_min (by linarith [norm_nonneg r]) (abs_le.1 h).1),
    max_le (by linarith [norm_nonneg r]) (min_le_of_right_le (abs_le.1 h).2)⟩

omit [Fintype κ] in
theorem cutOff_zero_right {s : ℝ} (hs : 0 ≤ s) : cutOff s (0 : κ → ℝ) = 0 :=
  funext fun j => by simp [cutOff, hs]

omit [Fintype κ] in
theorem cutOff_zero_left (r : κ → ℝ) : cutOff 0 r = 0 :=
  funext fun j => by simp [cutOff]

theorem norm_sub_cutOff_le {s : ℝ} (hs : 0 ≤ s) (r : κ → ℝ) :
    ‖r - cutOff s r‖ ≤ max 0 (‖r‖ - s) := by
  refine (pi_norm_le_iff_of_nonneg (le_max_left _ _)).2 fun j => ?_
  have h := norm_le_pi_norm r j
  rw [Real.norm_eq_abs, abs_le] at h
  rw [Pi.sub_apply, Real.norm_eq_abs, cutOff]
  rcases le_total s (r j) with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    exact le_max_of_le_right (by linarith)
  rw [min_eq_right h1]
  rcases le_total (-s) (r j) with h2 | h2
  · rw [max_eq_right h2, sub_self, abs_zero]
    exact le_max_left _ _
  · rw [max_eq_left h2, abs_of_nonpos (by linarith)]
    exact le_max_of_le_right (by linarith)

omit [FiniteDimensional ℝ E] in
theorem IsPLOn.cutOff {t : Set E} {s : E → ℝ} {r : E → κ → ℝ} (hs : IsPLOn s t) (hr : IsPLOn r t) :
    IsPLOn (fun x => cutOff (s x) (r x)) t :=
  isPLOn_pi fun j => (((isPLOn_const 0 t).sub hs).congr fun x _ => (zero_sub (s x)).symm).max
    (hs.min ((isPLOn_apply j univ).comp hr (mapsTo_univ _ _)))

/-! ### Steps along straight directions -/

/-- Where the function `p.1` is positive, the map `f` is a coordinate along the directions of
`p.2`. -/
structure IsStep (f : E → κ → ℝ) (p : (E → ℝ) × ((κ → ℝ) →L[ℝ] E)) : Prop where
  isPLOn : IsPLOn p.1 univ
  lipschitzWith : LipschitzWith 1 p.1
  nonneg : ∀ x, 0 ≤ p.1 x
  exists_eq : ∃ η > 0, ∀ x y t, 0 < p.1 x → ‖y - x‖ ≤ η → ‖t‖ ≤ η → f (y + p.2 t) = f y + t

/-- **A sequence of steps.**  The value of `f` can be changed by `z`, up to a rest `ρ`, by a move
`φ` that depends on the point as little as one wants. -/
theorem exists_steps {f : E → κ → ℝ} {l : List ((E → ℝ) × ((κ → ℝ) →L[ℝ] E))}
    (hl : ∀ p ∈ l, IsStep f p) :
    ∃ C ≥ (1 : ℝ), ∀ δ ≥ (0 : ℝ), ∃ (φ : E × (κ → ℝ) → E) (ρ : E × (κ → ℝ) → κ → ℝ),
      IsPLOn φ univ ∧ IsPLOn ρ univ ∧ (∀ x, φ (x, 0) = 0) ∧
      (∀ p q, ‖φ p - φ q‖ ≤ C * (δ * ‖p.1 - q.1‖ + ‖p.2 - q.2‖)) ∧
      (∀ p q, ‖ρ p - ρ q‖ ≤ C * (δ * ‖p.1 - q.1‖ + ‖p.2 - q.2‖)) ∧
      (∀ p, ‖ρ p‖ ≤ max 0 (‖p.2‖ - δ * (l.map fun c => c.1 p.1).sum)) ∧
      (∀ p, C * ‖p.2‖ ≤ 1 → f (p.1 + φ p) = f p.1 + p.2 - ρ p) ∧
      ∀ (v : (κ → ℝ) →L[ℝ] E) (p), (∀ c ∈ l, c.1 p.1 = 0 ∨ c.2 = v) → φ p = v (p.2 - ρ p) := by
  induction l with
  | nil =>
    refine ⟨1, le_rfl, fun δ hδ => ⟨fun _ => 0, Prod.snd, isPLOn_const 0 univ,
      isPLOn_of_isLinearMap (LinearMap.snd ℝ _ _).isLinear univ, fun _ => rfl, fun p q => ?_,
      fun p q => ?_, fun p => ?_, fun p _ => ?_, fun v p _ => ?_⟩⟩
    · simp only [sub_self, norm_zero]
      positivity
    · rw [one_mul]
      exact le_add_of_nonneg_left (by positivity)
    · simp
    · simp
    · simp
  | cons c l ih =>
    obtain ⟨C, hC, h⟩ := ih fun p hp => hl p (List.mem_cons_of_mem c hp)
    obtain ⟨hc, hcl, hc0, η, hη, hv⟩ := hl c List.mem_cons_self
    have hC0 : 0 < C := one_pos.trans_le hC
    have hCη : 0 ≤ C / η := by positivity
    have hCv : 0 ≤ ‖c.2‖ * (C + 1) := by positivity
    refine ⟨2 * C + 1 + ‖c.2‖ * (C + 1) + C / η, by linarith, fun δ hδ => ?_⟩
    obtain ⟨φ, ρ, hφ, hρ, h0, hφl, hρl, hρn, hf, hφv⟩ := h δ hδ
    have hs (p : E × (κ → ℝ)) : 0 ≤ δ * c.1 p.1 := mul_nonneg hδ (hc0 _)
    have hA (p q : E × (κ → ℝ)) : 0 ≤ δ * ‖p.1 - q.1‖ + ‖p.2 - q.2‖ := by positivity
    have hsum (x : E) : 0 ≤ (l.map fun c => c.1 x).sum := List.sum_nonneg fun a ha => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      exact (hl p (List.mem_cons_of_mem c hp)).nonneg x
    have hρz (p : E × (κ → ℝ)) : ‖ρ p‖ ≤ ‖p.2‖ :=
      (hρn p).trans (max_le (norm_nonneg _) (sub_le_self _ (mul_nonneg hδ (hsum _))))
    have hcut0 {p : E × (κ → ℝ)} (h : c.1 p.1 = 0) : cutOff (δ * c.1 p.1) (ρ p) = 0 := by
      rw [h, mul_zero, cutOff_zero_left]
    have hcut (p q : E × (κ → ℝ)) : ‖cutOff (δ * c.1 p.1) (ρ p) - cutOff (δ * c.1 q.1) (ρ q)‖ ≤
        (C + 1) * (δ * ‖p.1 - q.1‖ + ‖p.2 - q.2‖) := by
      refine (norm_cutOff_sub_le _ _ _ _).trans ?_
      have h1 : |δ * c.1 p.1 - δ * c.1 q.1| ≤ δ * ‖p.1 - q.1‖ := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hδ]
        have := hcl.dist_le_mul p.1 q.1
        rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at this
        exact mul_le_mul_of_nonneg_left this hδ
      linarith [hρl p q, norm_nonneg (p.2 - q.2)]
    have hk : IsPLOn (fun p : E × (κ → ℝ) => cutOff (δ * c.1 p.1) (ρ p)) univ := by
      refine IsPLOn.cutOff ?_ hρ
      exact (isPLOn_of_isLinearMap (LinearMap.mulLeft ℝ δ).isLinear univ).comp
        (hc.comp (isPLOn_of_isLinearMap (LinearMap.fst ℝ _ _).isLinear univ) (mapsTo_univ _ _))
        (mapsTo_univ _ _)
    refine ⟨fun p => φ p + c.2 (cutOff (δ * c.1 p.1) (ρ p)),
      fun p => ρ p - cutOff (δ * c.1 p.1) (ρ p),
      hφ.add ((isPLOn_of_isLinearMap c.2.toLinearMap.isLinear univ).comp hk (mapsTo_univ _ _)),
      hρ.sub hk, fun x => ?_, fun p q => ?_, fun p q => ?_, fun p => ?_, fun p hp => ?_,
      fun v p hp => ?_⟩ <;> dsimp only
    · rw [h0, norm_le_zero_iff.1 ((hρz (x, 0)).trans_eq norm_zero), cutOff_zero_right (hs (x, 0)),
        map_zero, zero_add]
    · rw [add_sub_add_comm, ← map_sub]
      refine (norm_add_le _ _).trans ((add_le_add (hφl p q) ((c.2.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hcut p q) (norm_nonneg _)))).trans ?_)
      rw [← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (hA p q)
    · rw [sub_sub_sub_comm]
      refine (norm_sub_le _ _).trans ((add_le_add (hρl p q) (hcut p q)).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (hA p q)
    · refine (norm_sub_cutOff_le (hs p) _).trans (max_le (le_max_left _ _) ?_)
      rw [List.map_cons, List.sum_cons, mul_add]
      rcases le_max_iff.1 (hρn p) with h | h
      · exact le_max_of_le_left (by linarith [hs p])
      · exact le_max_of_le_right (by linarith)
    · have hp1 : C * ‖p.2‖ ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith)
        (norm_nonneg _)).trans hp
      have hp2 : C * ‖p.2‖ ≤ η := by
        have : C / η * ‖p.2‖ ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith)
          (norm_nonneg _)).trans hp
        rwa [div_mul_eq_mul_div, div_le_one hη] at this
      rcases (hc0 p.1).eq_or_lt with h | h
      · rw [hcut0 h.symm, map_zero, add_zero, sub_zero, hf p hp1]
      · have h1 : ‖φ p‖ ≤ C * ‖p.2‖ := by simpa [h0] using hφl p (p.1, 0)
        have h2 : ‖p.2‖ ≤ C * ‖p.2‖ := le_mul_of_one_le_left (norm_nonneg _) hC
        rw [← add_assoc, hv p.1 (p.1 + φ p) _ h (by rw [add_sub_cancel_left]; exact h1.trans hp2)
          (((norm_cutOff_le (hs p) _).trans (hρz p)).trans (h2.trans hp2)), hf p hp1, sub_add]
    · rw [hφv v p fun c' hc' => hp c' (List.mem_cons_of_mem c hc'), sub_sub_eq_add_sub,
        add_sub_right_comm, map_add, add_right_inj]
      rcases hp c List.mem_cons_self with h | h
      · rw [hcut0 h, map_zero, map_zero]
      · rw [h]

/-- Finitely many steps suffice near the zeros of a map that is linear and onto far out and, near
its zeros, a coordinate along straight directions. -/
theorem exists_isStep (hE : IsPLOn (fun x : E => ‖x‖) univ) {f : E → κ → ℝ} (hf : Continuous f)
    {L : E →ₗ[ℝ] κ → ℝ} {v₀ : (κ → ℝ) →ₗ[ℝ] E} (hv₀ : ∀ t, L (v₀ t) = t) {R : ℝ}
    (hL : ∀ x, R ≤ ‖x‖ → f x = L x) (hloc : ∀ x, f x = 0 → ∃ v : (κ → ℝ) →ₗ[ℝ] E,
      ∀ᶠ z in 𝓝 (x, (0 : κ → ℝ)), f (z.1 + v z.2) = f z.1 + z.2) :
    ∃ l : List ((E → ℝ) × ((κ → ℝ) →L[ℝ] E)), (∀ p ∈ l, IsStep f p) ∧
      (∃ c > 0, ∀ x, ‖f x‖ < c → c ≤ (l.map fun p => p.1 x).sum) ∧
      ∃ R', ∀ x, R' ≤ ‖x‖ → ∀ p ∈ l, p.1 x = 0 ∨ p.2 = v₀.toContinuousLinearMap := by
  classical
  choose! v hv using hloc
  have hr : ∀ x, ∃ r > 0, f x = 0 → ∀ y t, ‖y - x‖ < r → ‖t‖ < r → f (y + v x t) = f y + t := by
    intro x
    by_cases hx : f x = 0
    · obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (hv x hx)
      refine ⟨r, hr, fun _ y t hy ht => h (y := (y, t)) ?_⟩
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
      exact ⟨hy, ht⟩
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  choose r hr0 hr using hr
  let bump (x y : E) : ℝ := max 0 (r x / 3 - ‖y - x‖)
  let far (y : E) : ℝ := max 0 (min 1 (‖y‖ - (R + 1)))
  obtain ⟨T, hT0, hT⟩ := ((isCompact_closedBall (0 : E) (R + 2)).inter_left (isClosed_eq hf
    (continuous_const (y := (0 : κ → ℝ))))).elim_nhds_subcover (fun x => Metric.ball x (r x / 3))
      fun x _ => Metric.ball_mem_nhds x (div_pos (hr0 x) three_pos)
  let l : List ((E → ℝ) × ((κ → ℝ) →L[ℝ] E)) := (far, v₀.toContinuousLinearMap) ::
    T.toList.map fun x => (bump x, (v x).toContinuousLinearMap)
  have hl : ∀ p ∈ l, IsStep f p := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · refine ⟨(isPLOn_const 0 univ).max ((isPLOn_const 1 univ).min (hE.sub (isPLOn_const _ univ))),
        LipschitzWith.of_le_add fun x y => ?_, fun x => le_max_left _ _,
        1 / (1 + ‖v₀.toContinuousLinearMap‖), by positivity, fun x y t hx hy ht => ?_⟩
      · refine max_le (add_nonneg (le_max_left _ _) dist_nonneg) ?_
        have h := norm_sub_norm_le x y
        rw [← dist_eq_norm] at h
        rcases le_total (‖y‖ - (R + 1)) 1 with h1 | h1
        · exact (min_le_right _ _).trans (le_trans (by linarith) (add_le_add_left
            ((min_eq_right h1).symm.le.trans (le_max_right _ _)) _))
        · exact (min_le_left _ _).trans (le_trans (le_add_of_nonneg_right dist_nonneg)
            (add_le_add_left ((min_eq_left h1).symm.le.trans (le_max_right _ _)) _))
      · have h0 : R + 1 < ‖x‖ := by
          rcases lt_max_iff.1 hx with h | h
          · exact absurd h (lt_irrefl 0)
          · linarith [(lt_min_iff.1 h).2]
        have h1 : ‖y - x‖ + ‖v₀.toContinuousLinearMap t‖ ≤ 1 := by
          refine (add_le_add hy ((v₀.toContinuousLinearMap.le_opNorm t).trans
            (mul_le_mul_of_nonneg_left ht (norm_nonneg _)))).trans_eq ?_
          field_simp
        have h2 := norm_sub_norm_le x y
        have h3 := norm_sub_norm_le y (-v₀.toContinuousLinearMap t)
        rw [norm_sub_rev] at h2
        rw [norm_neg, sub_neg_eq_add] at h3
        have h4 := norm_nonneg (v₀.toContinuousLinearMap t)
        have h5 := norm_nonneg (y - x)
        rw [hL _ (by linarith), hL y (by linarith), map_add]
        exact congrArg _ (hv₀ t)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      refine ⟨(isPLOn_const 0 univ).max ((isPLOn_const _ univ).sub (hE.comp
        ((isPLOn_id univ).sub (isPLOn_const x univ)) (mapsTo_univ _ _))),
        LipschitzWith.of_le_add fun y y' => ?_, fun x => le_max_left _ _,
        r x / 3, div_pos (hr0 x) three_pos, fun y y' t hy hy' ht => ?_⟩
      · refine max_le (add_nonneg (le_max_left _ _) dist_nonneg) (le_trans ?_ (add_le_add_left
          (le_max_right _ _) _))
        have h := dist_triangle y' y x
        rw [dist_comm y' y, dist_eq_norm y' x, dist_eq_norm y x] at h
        linarith
      · have h1 : ‖y - x‖ < r x / 3 := by
          rcases lt_max_iff.1 hy with h | h
          · exact absurd h (lt_irrefl 0)
          · linarith
        have h2 := norm_sub_le_norm_sub_add_norm_sub y' y x
        exact hr x (hT0 x (Finset.mem_toList.1 hx)).1 y' t (by linarith [hr0 x])
          (by linarith [hr0 x])
  have hle {p} (hp : p ∈ l) (x : E) : p.1 x ≤ (l.map fun p => p.1 x).sum := by
    refine List.single_le_sum (fun a ha => ?_) _ (List.mem_map_of_mem hp)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    exact (hl q hq).nonneg x
  refine ⟨l, hl, ?_, ∑ x ∈ T, (‖x‖ + r x), fun y hy p hp => ?_⟩
  · obtain ⟨c, hc0, hc⟩ := (isCompact_closedBall (0 : E) (R + 2)).exists_forall_le' (a := 0)
      (hf.norm.max (continuous_list_sum l fun p hp =>
        (hl p hp).lipschitzWith.continuous)).continuousOn fun x hx => by
        by_cases h : f x = 0
        · obtain ⟨x', hx', h'⟩ := mem_iUnion₂.1 (hT ⟨h, hx⟩)
          refine lt_max_of_lt_right (lt_of_lt_of_le ?_ (hle (List.mem_cons_of_mem _
            (List.mem_map_of_mem (Finset.mem_toList.2 hx'))) x))
          exact lt_max_of_lt_right (sub_pos.2 (mem_ball_iff_norm.1 h'))
        · exact lt_max_of_lt_left (norm_pos_iff.2 h)
    refine ⟨min c 1, lt_min hc0 one_pos, fun x hx => ?_⟩
    rcases le_total ‖x‖ (R + 2) with h | h
    · rcases le_max_iff.1 (hc x (mem_closedBall_zero_iff.2 h)) with h' | h'
      · exact absurd (hx.trans_le (min_le_left _ _)) h'.not_gt
      · exact (min_le_left _ _).trans h'
    · refine (min_le_right _ _).trans (le_trans ?_ (hle List.mem_cons_self x))
      exact le_max_of_le_right (le_min le_rfl (by linarith))
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inr rfl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      have h1 := Finset.single_le_sum (f := fun x => ‖x‖ + r x)
        (fun x _ => add_nonneg (norm_nonneg x) (hr0 x).le) (Finset.mem_toList.1 hx)
      have h2 := norm_sub_norm_le y x
      exact Or.inl (max_eq_left (by linarith [hr0 x]))

/-- A piecewise-linear move that depends on the point by a contraction is a family of
homeomorphisms, and their inverses form a piecewise-linear family. -/
theorem exists_inverse_move {φ : E × (κ → ℝ) → E} (hφ : IsPLOn φ univ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p q, ‖φ p - φ q‖ ≤ ‖p.1 - q.1‖ / 2 + C * ‖p.2 - q.2‖) :
    ∃ S : E × (κ → ℝ) → E, Continuous S ∧
      (∀ p, PL.IsAffineSelectionAt id (fun p => (S p, p.2)) p) ∧
      (∀ p, S p + φ (S p, p.2) = p.1) ∧ ∀ p, S (p.1 + φ p, p.2) = p.1 := by
  classical
  have hbij (z : κ → ℝ) : Function.Bijective fun x => x + φ (x, z) :=
    PiecewiseLinear.bijective_id_add (L := 1 / 2) (by norm_num) <|
      LipschitzWith.of_dist_le_mul fun x y => by
        have := h (x, z) (y, z)
        rw [sub_self, norm_zero, mul_zero, add_zero] at this
        rw [dist_eq_norm, dist_eq_norm]
        refine this.trans_eq ?_
        push_cast
        ring
  choose S hS using fun p : E × (κ → ℝ) => (hbij p.2).2 p.1
  have hSc : Continuous S := by
    refine (LipschitzWith.of_dist_le_mul (K := (2 * (1 + C)).toNNReal) fun p q => ?_).continuous
    have h1 := h (S p, p.2) (S q, q.2)
    have h2 : S p - S q = p.1 - q.1 - (φ (S p, p.2) - φ (S q, q.2)) := by
      have e1 : S p + φ (S p, p.2) = p.1 := hS p
      have e2 : S q + φ (S q, q.2) = q.1 := hS q
      rw [← e1, ← e2]
      abel
    have h3 := norm_sub_le (p.1 - q.1) (φ (S p, p.2) - φ (S q, q.2))
    have h4 : ‖p.1 - q.1‖ ≤ dist p q := by
      rw [Prod.dist_eq, ← dist_eq_norm]
      exact le_max_left _ _
    have h5 : C * ‖p.2 - q.2‖ ≤ C * dist p q := by
      rw [Prod.dist_eq, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hC
    rw [← h2] at h3
    rw [dist_eq_norm (S p), Real.coe_toNNReal _ (by positivity)]
    linarith
  refine ⟨S, hSc, fun p => ?_, hS, fun p => (hbij p.2).1 (hS (p.1 + φ p, p.2))⟩
  let Φ (q : ↥(univ : Set (E × (κ → ℝ)))) : E × (κ → ℝ) := (q.1.1 + φ q.1, q.1.2)
  have hΦ : Continuous Φ := by
    have := continuousOn_univ.1 hφ.1
    fun_prop
  obtain ⟨u, hu, A, hA⟩ := PL.IsAffineSelectionAt.inverse (κ := Unit) (C := fun _ => univ)
    (fun _ => convex_univ) (iUnion_const _).symm (f := Φ) (q := ⟨(S p, p.2), mem_univ _⟩) (by
      obtain ⟨A, hA⟩ := hφ.2
      refine ⟨univ, univ_mem, A.image fun a => AffineMap.id ℝ (E × (κ → ℝ)) + a.prod 0,
        fun q _ => ?_⟩
      obtain ⟨a, ha, h⟩ := hA q.1 trivial
      exact ⟨_, Finset.mem_image_of_mem _ ha, Prod.ext (by simp [Φ, h]) (by simp [Φ])⟩)
    univ_mem hΦ.continuousOn fun q _ q' _ h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      refine Subtype.ext (Prod.ext ((hbij q.1.2).1 ?_) h2)
      exact h1.trans (congrArg (fun z => q'.1.1 + φ (q'.1.1, z)) h2.symm)
  refine ⟨{p | ⟨(S p, p.2), mem_univ _⟩ ∈ u}, ?_, A, fun q hq => ?_⟩
  · exact (Continuous.subtype_mk (hSc.prodMk continuous_snd) _).continuousAt hu
  · obtain ⟨a, ha, h⟩ := hA _ hq
    exact ⟨a, ha, h.trans (congrArg a (Prod.ext (hS q) rfl))⟩

/-! ### The product neighbourhood -/

/-- **Product neighbourhoods of levels.**  Let a piecewise-linear map `f` be linear and onto far out
and, near every point at which it vanishes, a coordinate along straight directions.  Then it is a
product over a neighbourhood of zero, by a piecewise-linear homeomorphism that far out moves the
points along one choice of straight directions. -/
theorem exists_levelTube (hE : IsPLOn (fun x : E => ‖x‖) univ) {f : E → κ → ℝ} (hf : Continuous f)
    (hf' : ∀ x, PL.IsAffineSelectionAt id f x) {L : E →ₗ[ℝ] κ → ℝ} {v₀ : (κ → ℝ) →ₗ[ℝ] E}
    (hv₀ : ∀ t, L (v₀ t) = t) {R : ℝ} (hL : ∀ x, R ≤ ‖x‖ → f x = L x)
    (hloc : ∀ x, f x = 0 → ∃ v : (κ → ℝ) →ₗ[ℝ] E, ∀ᶠ z in 𝓝 (x, (0 : κ → ℝ)),
      f (z.1 + v z.2) = f z.1 + z.2) :
    ∃ ε > 0, ∃ e : PLHomeo ({x | f x = 0} ×ˢ Metric.closedBall (0 : κ → ℝ) ε) {x | ‖f x‖ ≤ ε},
      (∀ p, f (e p) = p.1.2) ∧ (∀ p, p.1.2 = 0 → (e p : E) = p.1.1) ∧
        ∃ R', ∀ p, R' ≤ ‖p.1.1‖ → (e p : E) = p.1.1 + v₀ p.1.2 := by
  classical
  obtain ⟨l, hl, ⟨c, hc0, hc⟩, R', hR'⟩ := exists_isStep hE hf hv₀ hL hloc
  let M (x : E) : ℝ := (l.map fun c => c.1 x).sum
  have hM (x y : E) : M x ≤ M y + l.length * ‖x - y‖ := by
    have h := List.sum_le_sum (l := l) (f := fun c => c.1 x) (g := fun c => c.1 y + ‖x - y‖)
      fun p hp => by
        have := (hl p hp).lipschitzWith.le_add_mul x y
        rwa [NNReal.coe_one, one_mul, dist_eq_norm] at this
    rwa [List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul] at h
  obtain ⟨C, hC, h⟩ := exists_steps hl
  have hC0 : 0 < C := one_pos.trans_le hC
  obtain ⟨φ, ρ, hφ, -, h0, hφl, -, hρ, hfφ, hφv⟩ := h (1 / (2 * C)) (by positivity)
  obtain ⟨ε, hε, h1, h2, h3, h4⟩ : ∃ ε > 0, ε < c ∧ C * ε ≤ 1 ∧ l.length * (C * ε) ≤ c / 2 ∧
      ε ≤ 1 / (2 * C) * (c / 2) := by
    have key (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a * ε < b :=
      (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const_mul a).tendsto' 0 0
        (mul_zero a))).eventually_lt_const hb
    obtain ⟨ε, ⟨⟨h1, h2⟩, h3, h4⟩, hε⟩ := ((((key 1 hc0).and (key C one_pos)).and
      ((key (l.length * C) (half_pos hc0)).and
        (key 1 (b := 1 / (2 * C) * (c / 2)) (by positivity)))).and self_mem_nhdsWithin).exists
    exact ⟨ε, hε, by rwa [one_mul] at h1, h2.le, by rw [← mul_assoc]; exact h3.le,
      by rw [one_mul] at h4; exact h4.le⟩
  obtain ⟨S, hSc, hSPL, hS, hSφ⟩ := exists_inverse_move hφ hC0.le fun p q =>
    (hφl p q).trans_eq (by field_simp)
  -- near the zeros of `f` nothing of a small vector is left over
  have hρ0 {p : E × (κ → ℝ)} (hp : ‖p.2‖ ≤ ε) (hpM : c / 2 ≤ M p.1) : ρ p = 0 :=
    norm_le_zero_iff.1 ((hρ p).trans (max_le le_rfl (sub_nonpos.2 (hp.trans (h4.trans
      (mul_le_mul_of_nonneg_left hpM (by positivity)))))))
  have hz {p : E × (κ → ℝ)} (hp : ‖p.2‖ ≤ ε) (hpM : c / 2 ≤ M p.1) :
      f (p.1 + φ p) = f p.1 + p.2 := by
    rw [hfφ p ((mul_le_mul_of_nonneg_left hp hC0.le).trans h2), hρ0 hp hpM, sub_zero]
  have hMx {x : E} (hx : f x = 0) : c / 2 ≤ M x :=
    (half_le_self hc0.le).trans (hc x (by rwa [hx, norm_zero]))
  have hup (p : ↥({x | f x = 0} ×ˢ Metric.closedBall (0 : κ → ℝ) ε)) :
      f (p.1.1 + φ p.1) = p.1.2 := by
    rw [hz (mem_closedBall_zero_iff.1 p.2.2) (hMx p.2.1), show f p.1.1 = 0 from p.2.1, zero_add]
  have hdown (y : {x | ‖f x‖ ≤ ε}) : f (S (y.1, f y.1)) = 0 := by
    obtain ⟨y, hy⟩ := y
    have e : S (y, f y) + φ (S (y, f y), f y) = y := hS (y, f y)
    have h5 : ‖φ (S (y, f y), f y)‖ ≤ C * ε := by
      have := hφl (S (y, f y), f y) (S (y, f y), 0)
      rw [h0, sub_zero, sub_self, norm_zero, mul_zero, zero_add, sub_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_left hy hC0.le)
    have h6 := hM y (S (y, f y))
    rw [sub_eq_iff_eq_add'.2 e.symm] at h6
    have h7 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg l.length)
    have h8 := hz (p := (S (y, f y), f y)) hy (by linarith [hc y (hy.trans_lt h1)])
    rw [e] at h8
    exact left_eq_add.1 (h8.trans (add_comm _ _))
  have hmem (p : ↥({x | f x = 0} ×ˢ Metric.closedBall (0 : κ → ℝ) ε)) :
      p.1.1 + φ p.1 ∈ {x | ‖f x‖ ≤ ε} := by
    rw [mem_ofPred_eq, hup]
    exact mem_closedBall_zero_iff.1 p.2.2
  have hmem' (y : {x | ‖f x‖ ≤ ε}) :
      (S (y.1, f y.1), f y.1) ∈ {x | f x = 0} ×ˢ Metric.closedBall (0 : κ → ℝ) ε :=
    ⟨hdown y, mem_closedBall_zero_iff.2 y.2⟩
  have hφP : IsPLOn (fun p : E × (κ → ℝ) => p.1 + φ p) univ :=
    (isPLOn_of_isLinearMap (LinearMap.fst ℝ E (κ → ℝ)).isLinear univ).add hφ
  have hSf : Continuous fun y : {x | ‖f x‖ ≤ ε} => (S (y.1, f y.1), f y.1) := by fun_prop
  let e : PLHomeo ({x | f x = 0} ×ˢ Metric.closedBall (0 : κ → ℝ) ε) {x | ‖f x‖ ≤ ε} :=
    { toFun := fun p => ⟨p.1.1 + φ p.1, hmem p⟩
      invFun := fun y => ⟨(S (y.1, f y.1), f y.1), hmem' y⟩
      left_inv := fun p => Subtype.ext (Prod.ext
        ((congrArg (fun z => S (p.1.1 + φ p.1, z)) (hup p)).trans (hSφ p.1)) (hup p))
      right_inv := fun y => Subtype.ext (hS (y.1, f y.1))
      continuous_toFun := ((continuousOn_univ.1 hφP.1).comp continuous_subtype_val).subtype_mk hmem
      continuous_invFun := hSf.subtype_mk hmem'
      isPL_toFun := (isPL_iff_isPLOn (f' := fun p => p.1 + φ p) fun _ => rfl).2 fun x _ =>
        ⟨univ, univ_mem, hφP⟩
      isPL_invFun := isPL_iff.2 ⟨hSf.subtype_mk hmem', fun y => by
        refine PL.IsAffineSelectionAt.comp (f' := fun y : {x | ‖f x‖ ≤ ε} => ((y : E), f y))
          (κ := id) (hSPL (y.1, f y.1)) ?_ (by fun_prop)
        obtain ⟨u, hu, A, hA⟩ := hf' y.1
        refine ⟨Subtype.val ⁻¹' u, continuous_subtype_val.continuousAt hu,
          A.image fun a => (AffineMap.id ℝ E).prod a, fun z hz => ?_⟩
        obtain ⟨a, ha, h⟩ := hA _ hz
        exact ⟨_, Finset.mem_image_of_mem _ ha, Prod.ext rfl h⟩⟩ }
  refine ⟨ε, hε, e, hup, fun p hp => ?_, R', fun p hp => ?_⟩
  · change p.1.1 + φ (p.1.1, p.1.2) = p.1.1
    rw [hp, h0, add_zero]
  · change p.1.1 + φ p.1 = _
    rw [hφv v₀.toContinuousLinearMap p.1 (hR' _ hp),
      hρ0 (mem_closedBall_zero_iff.1 p.2.2) (hMx p.2.1), sub_zero]
    rfl

end PLTopology
