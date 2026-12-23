/-
The tracks of the pieces of a picture with legs.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Slots
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RowNet

/-!
# The tracks of a picture with legs

A picture consists of petals round the holes over a matching of their legs and of a row of single
legs to their right, of such a picture upside down far above, and of the single legs joining the
two rows.  It is the union of pieces, one leaving each of the places of the two rows: a cap of a
matching, a petal or a leg.  The successor of a piece leaves where it arrives, and the pieces
continue each other smoothly and meet only so.

## Main definitions

* `Canon.BHMVPlanar.Place`, `Canon.BHMVPlanar.placeSucc`: the places and the successor.
* `Canon.BHMVPlanar.track`: the pieces.

## Main results

* `Canon.BHMVPlanar.track_next`, `Canon.BHMVPlanar.track_inj`,
  `Canon.BHMVPlanar.deriv_track_ne_zero`.
-/

noncomputable section

open Set Function Real
open Canon.PlanarMatching (petalSize petalNest rowMap rowMap_involutive bundleSize)
open Canon.Skein.Encircling (capCurve capDepth capHeight)
open scoped ContDiff

namespace Canon.PlanarMatching

/-- A row of petals has an even number of points. -/
theorem even_petalSize : ∀ {g : ℕ} (a : Fin g → ℕ), Even (petalSize a)
  | 0, _ => ⟨0, rfl⟩
  | g + 1, a => by
    obtain ⟨k, hk⟩ := even_petalSize fun j => a j.castSucc
    exact ⟨k + a (Fin.last g), by rw [petalSize, hk]; ring⟩

end Canon.PlanarMatching

namespace Canon.BHMVPlanar

/-! ### Levels -/

/-- The identity down to `-8`, staying above `-9`. -/
def deepen (t : ℝ) : ℝ :=
  -8 - (-8 - t) / (1 + 3 * (-8 - t) * expNegInvGlue (3 * (-8 - t)))

private lemma deepen_den_pos (u : ℝ) : 0 < 1 + 3 * u * expNegInvGlue (3 * u) := by
  rcases le_or_gt u 0 with h | h
  · simp [expNegInvGlue.zero_of_nonpos (show 3 * u ≤ 0 by linarith)]
  · positivity [expNegInvGlue.nonneg (3 * u)]

theorem deepen_of_le {t : ℝ} (h : -8 ≤ t) : deepen t = t := by
  rw [deepen, expNegInvGlue.zero_of_nonpos (by linarith)]
  ring

theorem neg_nine_lt_deepen (t : ℝ) : -9 < deepen t := by
  rcases le_or_gt (-8) t with h | h
  · rw [deepen_of_le h]; linarith
  · set u := -8 - t with hu
    have hu0 : 0 < u := by linarith
    have hE := expNegInvGlue.nonneg (3 * u)
    suffices u / (1 + 3 * u * expNegInvGlue (3 * u)) < 1 by rw [deepen]; linarith
    rw [div_lt_one (deepen_den_pos u)]
    rcases lt_or_ge u (1 / 3) with h1 | h1
    · nlinarith
    · have hpos : 1 / 3 < expNegInvGlue (3 * u) := by
        refine lt_of_lt_of_le ?_ (expNegInvGlue.monotone (show (1 : ℝ) ≤ 3 * u by linarith))
        rw [expNegInvGlue, if_neg (by norm_num), inv_one, Real.exp_neg, one_div]
        exact inv_strictAnti₀ (Real.exp_pos 1) Real.exp_one_lt_three
      nlinarith

theorem contDiff_deepen : ContDiff ℝ ∞ deepen := by
  have : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  refine contDiff_const.sub (ContDiff.div (by fun_prop) (by fun_prop) fun t => ?_)
  exact (deepen_den_pos (-8 - t)).ne'

theorem deriv_deepen_pos (t : ℝ) : 0 < deriv deepen t := by
  set u := -8 - t with hu
  have hE : HasDerivAt expNegInvGlue ((3 * u)⁻¹ ^ 2 * expNegInvGlue (3 * u)) (3 * u) := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (p := 1) (3 * u)
  have hd : HasDerivAt (fun t : ℝ => -8 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (-8)
  have hq : HasDerivAt (fun v => v / (1 + 3 * v * expNegInvGlue (3 * v)))
      (((1 + 3 * u * expNegInvGlue (3 * u)) - u * (3 * expNegInvGlue (3 * u) +
        3 * u * ((3 * u)⁻¹ ^ 2 * expNegInvGlue (3 * u) * 3))) /
          (1 + 3 * u * expNegInvGlue (3 * u)) ^ 2) u := by
    have h3 : HasDerivAt (fun v : ℝ => 3 * v) 3 u := by
      simpa using (hasDerivAt_id u).const_mul (3 : ℝ)
    refine ((hasDerivAt_id u).fun_div ((h3.fun_mul (hE.comp u h3)).const_add 1)
      (deepen_den_pos u).ne').congr_deriv ?_
    simp
  have h : HasDerivAt deepen
      (((1 + 3 * u * expNegInvGlue (3 * u)) - u * (3 * expNegInvGlue (3 * u) +
        3 * u * ((3 * u)⁻¹ ^ 2 * expNegInvGlue (3 * u) * 3))) /
          (1 + 3 * u * expNegInvGlue (3 * u)) ^ 2) t :=
    ((hq.comp t hd).const_sub (-8)).congr_deriv (by ring)
  rw [h.deriv]
  refine div_pos ?_ (pow_pos (deepen_den_pos u) 2)
  rcases eq_or_ne u 0 with h0 | h0
  · simp [h0]
  · have e : u * (3 * u * ((3 * u)⁻¹ ^ 2 * expNegInvGlue (3 * u) * 3)) =
        expNegInvGlue (3 * u) := by field_simp
    have : expNegInvGlue (3 * u) < 1 := by
      rw [expNegInvGlue]
      split_ifs with h1
      · exact one_pos
      · exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (inv_pos.2 (not_le.1 h1)))
    linarith

/-- The levels of the caps below a row with legs over `m` points of petals. -/
def deepLevel (m : ℕ) (t : ℝ) : ℝ := petalProfile m (deepen t)

theorem contDiff_deepLevel (m : ℕ) : ContDiff ℝ ∞ (deepLevel m) :=
  (petalProfile_spec m).1.comp contDiff_deepen

theorem deriv_deepLevel_pos (m : ℕ) (t : ℝ) : 0 < deriv (deepLevel m) t := by
  rw [show deepLevel m = petalProfile m ∘ deepen from rfl,
    deriv_comp t ((petalProfile_spec m).1.differentiable (by simp) _)
      (contDiff_deepen.differentiable (by simp) _)]
  exact mul_pos ((petalProfile_spec m).2.1 _) (deriv_deepen_pos t)

theorem strictMono_deepLevel (m : ℕ) : StrictMono (deepLevel m) :=
  strictMono_of_deriv_pos (deriv_deepLevel_pos m)

theorem deepLevel_of_le (m : ℕ) {t : ℝ} (h : -8 ≤ t) : deepLevel m t = petalProfile m t := by
  rw [deepLevel, deepen_of_le h]

/-- Below the cut the levels lie between `-3/2` and `-4/5`, and deep ones below `-21/20`. -/
theorem deepLevel_bounds (m : ℕ) {t : ℝ} (h : t ≤ -1) :
    deepLevel m t ∈ Ioc (-(3 / 2) : ℝ) (-(4 / 5)) ∧ (t ≤ -7 → deepLevel m t ≤ -(21 / 20)) := by
  obtain ⟨-, -, -, -, h1, -, h7, -, hN⟩ := petalProfile_spec m
  have hm := strictMono_deepLevel m
  refine ⟨⟨?_, ?_⟩, fun h' => ?_⟩
  · rw [← hN]
    exact strictMono_petalProfile m
      (lt_of_le_of_lt (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) (neg_nine_lt_deepen t))
  · rw [← h1, ← deepLevel_of_le m (show (-8 : ℝ) ≤ -1 by norm_num)]
    exact hm.monotone h
  · rw [← h7, ← deepLevel_of_le m (show (-8 : ℝ) ≤ -7 by norm_num)]
    exact hm.monotone h'

/-! ### Rows and places -/

variable {g n : ℕ}

/-- The row of the legs of petals and of the single legs. -/
def legRowOf (a : Fin g → ℕ) (c : Fin n → ℕ) : Fin (petalSize a + bundleSize c) → ℝ :=
  Fin.append (petalRow a) fun q => legSlope g c q * crossHeight g

theorem leg_base_mem (g : ℕ) (c : Fin n → ℕ) (q : Fin (bundleSize c)) :
    legSlope g c q * crossHeight g ∈ Ioo (3 * (g : ℝ) + 6 / 5) (3 * g + 3 / 2) := by
  obtain ⟨h1, h2⟩ := legSlope_mem (g := g) c q
  have := leg_mem (g := g) ⟨h1.le, h2.le⟩ 0
  rwa [legLevel_of_le (.inl (by norm_num))] at this

theorem strictMono_legRowOf (a : Fin g → ℕ) (c : Fin n → ℕ) : StrictMono (legRowOf a c) := by
  intro r r' h
  induction r using Fin.addCases with
  | left r =>
    induction r' using Fin.addCases with
    | left r' =>
      simp only [legRowOf, Fin.append_left]
      exact strictMono_petalRow a (show r < r' from h)
    | right q =>
      simp only [legRowOf, Fin.append_left, Fin.append_right]
      linarith [(petalRow_clear a r).2.1, (leg_base_mem g c q).1]
  | right q =>
    induction r' using Fin.addCases with
    | left r' =>
      exfalso
      rw [Fin.lt_def] at h
      simp at h
      omega
    | right q' =>
      simp only [legRowOf, Fin.append_right]
      exact mul_lt_mul_of_pos_right (strictMono_legSlope (g := g) c
        (show q < q' from Nat.lt_of_add_lt_add_left h))
        (crossHeight_pos g)

/-- The places of the two rows. -/
abbrev Place (a b : Fin g → ℕ) (c : Fin n → ℕ) : Type :=
  Fin (petalSize a + bundleSize c) ⊕ Fin (petalSize b + bundleSize c)

variable {a b : Fin g → ℕ} {c : Fin n → ℕ} (D : PlanarMatching 0 (petalSize a + bundleSize c))
  (E : PlanarMatching 0 (petalSize b + bundleSize c))

/-- A piece that leaves this place runs away from the other row: below the lower row at its even
places, above the upper one at its odd places. -/
def IsOutward : Place a b c → Prop
  | .inl i => Even (i : ℕ)
  | .inr i => ¬ Even (i : ℕ)

instance : DecidablePred (IsOutward (a := a) (b := b) (c := c)) := fun p => by
  cases p <;> unfold IsOutward <;> infer_instance

/-- The partner in the matchings of the rows. -/
def outerPartner : Place a b c → Place a b c := Sum.map (rowMap D) (rowMap E)

/-- The partner along the petals and the legs. -/
def innerPartner : Place a b c → Place a b c :=
  Sum.elim
    (Fin.append (fun r => .inl (Fin.castAdd _ (rowMap (petalNest a) r)))
      fun q => .inr (Fin.natAdd _ q))
    (Fin.append (fun r => .inr (Fin.castAdd _ (rowMap (petalNest b) r)))
      fun q => .inl (Fin.natAdd _ q))

theorem innerPartner_innerPartner (p : Place a b c) : innerPartner (innerPartner p) = p := by
  rcases p with i | i <;> induction i using Fin.addCases <;>
    simp [innerPartner, rowMap_involutive _ _]

theorem isOutward_outerPartner (p : Place a b c) :
    IsOutward (outerPartner D E p) ↔ ¬ IsOutward p := by
  rcases p with i | i <;>
    simp only [IsOutward, outerPartner, Sum.map_inl, Sum.map_inr, Skein.Encircling.even_rowMap_iff,
      not_not]

theorem isOutward_innerPartner (p : Place a b c) :
    IsOutward (innerPartner p) ↔ ¬ IsOutward p := by
  have ha := PlanarMatching.even_petalSize a
  have hb := PlanarMatching.even_petalSize b
  rcases p with i | i <;> induction i using Fin.addCases <;>
    simp only [IsOutward, innerPartner, Sum.elim_inl, Sum.elim_inr, Fin.append_left,
      Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, Skein.Encircling.even_rowMap_iff,
      Nat.even_add, ha, hb, true_iff, not_not]

/-- The piece after the one that leaves a place. -/
def placeSucc : Equiv.Perm (Place a b c) where
  toFun p := if IsOutward p then outerPartner D E p else innerPartner p
  invFun p := if IsOutward p then innerPartner p else outerPartner D E p
  left_inv p := by
    by_cases h : IsOutward p <;>
      simp [h, isOutward_outerPartner, isOutward_innerPartner, innerPartner_innerPartner]
    rcases p with i | i <;> simp [outerPartner, rowMap_involutive _ i]
  right_inv p := by
    by_cases h : IsOutward p <;>
      simp [h, isOutward_outerPartner, isOutward_innerPartner, innerPartner_innerPartner]
    rcases p with i | i <;> simp [outerPartner, rowMap_involutive _ i]

/-- The point of a place. -/
def placePoint : Place a b c → ℝ × ℝ :=
  Sum.elim (fun i => (legRowOf a c i, 0)) fun i => (legRowOf b c i, netHeight g)

/-! ### Tracks -/

/-- The height along a leg, from the lower row to the upper one. -/
def legRise (g m m' : ℕ) (t : ℝ) : ℝ :=
  (1 - smoothTransition (3 * t - 1)) * petalProfile m (6 * t) +
    smoothTransition (3 * t - 1) * (netHeight g - petalProfile m' (6 * (1 - t)))

/-- A cap beyond a row, on the far side from the other row. -/
def outerTrack : Place a b c → ℝ → ℝ × ℝ :=
  Sum.elim
    (fun i t => ((capCurve (legRowOf a c) (-1) i (rowMap D i) t).1,
      deepLevel (petalSize a) (capCurve (legRowOf a c) (-1) i (rowMap D i) t).2))
    fun i t => mirror (netHeight g) ((capCurve (legRowOf b c) (-1) i (rowMap E i) t).1,
      deepLevel (petalSize b) (capCurve (legRowOf b c) (-1) i (rowMap E i) t).2)

/-- The leg at a place of the single legs, from the lower row to the upper one. -/
def legTrack (a b : Fin g → ℕ) (c : Fin n → ℕ) (q : Fin (bundleSize c)) (t : ℝ) : ℝ × ℝ :=
  (legSlope g c q * legLevel g (legRise g (petalSize a) (petalSize b) t),
    legRise g (petalSize a) (petalSize b) t)

/-- A petal or a leg between the rows. -/
def innerTrack : Place a b c → ℝ → ℝ × ℝ :=
  Sum.elim
    (Fin.append (fun r t => profileMap (petalSize a)
        (capCurve (petalRow a) 1 r (rowMap (petalNest a) r) t))
      fun q t => legTrack a b c q t)
    (Fin.append (fun r t => mirror (netHeight g) (profileMap (petalSize b)
        (capCurve (petalRow b) 1 r (rowMap (petalNest b) r) t)))
      fun q t => legTrack a b c q (1 - t))

/-- The piece that leaves a place. -/
def track (p : Place a b c) : ℝ → ℝ × ℝ :=
  if IsOutward p then outerTrack D E p else innerTrack p

theorem contDiff_legRise (g m m' : ℕ) : ContDiff ℝ ∞ (legRise g m m') := by
  have h1 := (petalProfile_spec m).1
  have h2 := (petalProfile_spec m').1
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold legRise
  fun_prop

theorem legRise_of_le (g m m' : ℕ) {t : ℝ} (h : t ≤ 1 / 3) :
    legRise g m m' t = petalProfile m (6 * t) := by
  simp [legRise, smoothTransition.zero_of_nonpos (show 3 * t - 1 ≤ 0 by linarith)]

theorem legRise_of_ge (g m m' : ℕ) {t : ℝ} (h : 2 / 3 ≤ t) :
    legRise g m m' t = netHeight g - petalProfile m' (6 * (1 - t)) := by
  simp [legRise, smoothTransition.one_of_one_le (show 1 ≤ 3 * t - 1 by linarith)]

theorem deriv_legRise_pos (g m m' : ℕ) (t : ℝ) : 0 < deriv (legRise g m m') t := by
  obtain ⟨h1, h1', -, -, -, h7, -⟩ := petalProfile_spec m
  obtain ⟨h2, h2', -, -, -, h7', -⟩ := petalProfile_spec m'
  have hσ := (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (3 * t - 1)
  have hu : HasDerivAt (fun t : ℝ => 6 * t) 6 t := by
    simpa using (hasDerivAt_id t).const_mul (6 : ℝ)
  have hv : HasDerivAt (fun t : ℝ => 6 * (1 - t)) (-6) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).const_mul (6 : ℝ)
  have hw : HasDerivAt (fun t : ℝ => 3 * t - 1) 3 t := by
    simpa using ((hasDerivAt_id t).const_mul (3 : ℝ)).sub_const 1
  have hS := hσ.hasDerivAt.comp t hw
  have hB := (h1.differentiable (by simp) (6 * t)).hasDerivAt.comp t hu
  have hT := ((h2.differentiable (by simp) (6 * (1 - t))).hasDerivAt.comp t hv).const_sub
    (netHeight g)
  have h : HasDerivAt (legRise g m m') _ t := ((hS.const_sub 1).fun_mul hB).fun_add (hS.fun_mul hT)
  rw [h.deriv]
  simp only [Function.comp_apply]
  have p1 : 0 < deriv (petalProfile m) (6 * t) * 6 := mul_pos (h1' _) (by norm_num)
  have p2 : 0 < -(deriv (petalProfile m') (6 * (1 - t)) * -6) := by linarith [h2' (6 * (1 - t))]
  have s0 := smoothTransition.nonneg (3 * t - 1)
  have s1 := smoothTransition.le_one (3 * t - 1)
  have key : 0 ≤ deriv smoothTransition (3 * t - 1) * 3 *
      (netHeight g - petalProfile m' (6 * (1 - t)) - petalProfile m (6 * t)) := by
    by_cases ht : 3 * t - 1 ≤ 0
    · rw [deriv_smoothTransition_eq_zero (Or.inl ht)]; simp
    by_cases ht' : 1 ≤ 3 * t - 1
    · rw [deriv_smoothTransition_eq_zero (Or.inr ht')]; simp
    refine mul_nonneg (mul_nonneg smoothTransition.monotone.deriv_nonneg (by norm_num)) ?_
    have i1 : petalProfile m (6 * t) ≤ 21 / 20 :=
      h7 ▸ (strictMono_petalProfile m).monotone (by linarith)
    have i2 : petalProfile m' (6 * (1 - t)) ≤ 21 / 20 :=
      h7' ▸ (strictMono_petalProfile m').monotone (by linarith)
    linarith [four_le_netHeight g]
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left (deriv (petalProfile m) (6 * t) * 6)
      (-(deriv (petalProfile m') (6 * (1 - t)) * -6))) (sub_nonneg.2 s1),
    mul_le_mul_of_nonneg_left (min_le_right (deriv (petalProfile m) (6 * t) * 6)
      (-(deriv (petalProfile m') (6 * (1 - t)) * -6))) s0, lt_min p1 p2]

theorem strictMono_legRise (g m m' : ℕ) : StrictMono (legRise g m m') :=
  strictMono_of_deriv_pos (deriv_legRise_pos g m m')

theorem legRise_zero_one (g m m' : ℕ) :
    legRise g m m' 0 = 0 ∧ legRise g m m' 1 = netHeight g := by
  rw [legRise_of_le g m m' (by norm_num : (0 : ℝ) ≤ 1 / 3),
    legRise_of_ge g m m' (by norm_num : (2 / 3 : ℝ) ≤ 1)]
  simp [(petalProfile_spec m).2.2.1, (petalProfile_spec m').2.2.1]

theorem contDiff_legTrack (q : Fin (bundleSize c)) : ContDiff ℝ ∞ (legTrack a b c q) :=
  (contDiff_const.mul ((contDiff_legLevel g).comp (contDiff_legRise g _ _))).prodMk
    (contDiff_legRise g _ _)

theorem contDiff_track (p : Place a b c) : ContDiff ℝ ∞ (track D E p) := by
  have hc : ∀ {N : ℕ} (x : Fin N → ℝ) (ν : ℝ) (i j : Fin N), ContDiff ℝ ∞ (capCurve x ν i j) :=
    Skein.Encircling.contDiff_capCurve
  rw [track]
  split_ifs
  · rcases p with i | i
    · exact (hc _ _ _ _).fst.prodMk ((contDiff_deepLevel _).comp (hc _ _ _ _).snd)
    · exact (hc (legRowOf b c) (-1) i (rowMap E i)).fst.prodMk
        (contDiff_const.sub ((contDiff_deepLevel (petalSize b)).comp
          (hc (legRowOf b c) (-1) i (rowMap E i)).snd))
  · rcases p with i | i <;> induction i using Fin.addCases <;>
      simp only [innerTrack, Sum.elim_inl, Sum.elim_inr, Fin.append_left, Fin.append_right]
    · exact (contDiff_profileMap _).comp (hc _ _ _ _)
    · exact contDiff_legTrack _
    · exact (hc (petalRow b) 1 _ _).fst.prodMk
        (contDiff_const.sub ((petalProfile_spec _).1.comp (hc (petalRow b) 1 _ _).snd))
    · exact (contDiff_legTrack _).comp (contDiff_const.sub contDiff_id)

/-- The pieces start at their places. -/
theorem track_zero (p : Place a b c) : track D E p 0 = placePoint p := by
  have hc : ∀ {N : ℕ} (x : Fin N → ℝ) (ν : ℝ) (i j : Fin N), capCurve x ν i j 0 = (x i, 0) :=
    fun x ν i j => by
      rw [(Skein.Encircling.capCurve_cut x ν i j (by norm_num)).1]; simp
  have h0 : ∀ m, deepLevel m 0 = 0 := fun m => by
    rw [deepLevel_of_le m (by norm_num), (petalProfile_spec m).2.2.1]
  rw [track]
  split_ifs
  · rcases p with i | i <;> simp [outerTrack, placePoint, hc, h0, mirror]
  · rcases p with i | i <;> induction i using Fin.addCases <;>
      simp [innerTrack, placePoint, hc, legRowOf, mirror, profileMap, legTrack,
        (petalProfile_spec _).2.2.1, legRise_zero_one, legLevel_of_le (g := g) (y := (0 : ℝ))
          (.inl (by norm_num)), legLevel_of_le (g := g) (y := netHeight g) (.inr (by norm_num))]

/-- Each piece continues as its successor. -/
theorem track_next (p : Place a b c) {τ : ℝ} (hτ : |τ| < 1 / 3) :
    track D E p (1 + τ) = track D E (placeSucc D E p) τ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hτ
  -- near an end a piece is upright
  have hend : ∀ {N : ℕ} (x : Fin N → ℝ) (ν : ℝ) (i j : Fin N),
      capCurve x ν i j τ = (x i, ν * (6 * τ)) ∧
        capCurve x ν i j (1 + τ) = (x j, ν * (6 * -τ)) := fun x ν i j =>
    ⟨(Skein.Encircling.capCurve_cut x ν i j (by linarith)).1, by
      rw [show (1 : ℝ) + τ = 1 - -τ by ring]
      exact (Skein.Encircling.capCurve_cut x ν i j (by linarith)).2⟩
  have hdeep : ∀ m : ℕ, deepLevel m (6 * τ) = petalProfile m (6 * τ) ∧
      deepLevel m (-(6 * τ)) = petalProfile m (-(6 * τ)) :=
    fun m => ⟨deepLevel_of_le m (by linarith), deepLevel_of_le m (by linarith)⟩
  have hlow : ∀ (m : ℕ) {u : ℝ}, |u| < 1 / 3 → petalProfile m (6 * u) ≤ 21 / 20 := fun m u hu =>
    (petalProfile_spec m).2.2.2.2.2.1 ▸
      (strictMono_petalProfile m).monotone (by linarith [(abs_lt.1 hu).2])
  have hw : ∀ y, y ≤ 21 / 20 ∨ netHeight g - 21 / 20 ≤ y → legLevel g y = crossHeight g := by
    intro y hy
    refine legLevel_of_le_abs ?_
    obtain ⟨e1, e2⟩ := crossHeight_mem g
    have := crossWindow_mem g
    simp only [netHeight, Set.mem_Ioc] at *
    rcases hy with hy | hy
    · exact le_abs.2 (.inr (by linarith))
    · exact le_abs.2 (.inl (by linarith))
  have hτ' : |-τ| < 1 / 3 := by rwa [abs_neg]
  have hleg : ∀ (q : Fin (bundleSize c)), legTrack a b c q τ =
        (legSlope g c q * crossHeight g, petalProfile (petalSize a) (6 * τ)) ∧
      legTrack a b c q (1 + τ) = (legSlope g c q * crossHeight g,
        netHeight g - petalProfile (petalSize b) (6 * -τ)) := fun q => by
    simp only [legTrack, legRise_of_le g (petalSize a) (petalSize b) (show τ ≤ 1 / 3 by linarith),
      legRise_of_ge g (petalSize a) (petalSize b) (show 2 / 3 ≤ 1 + τ by linarith),
      show (1 : ℝ) - (1 + τ) = -τ by ring, hw _ (.inl (hlow _ hτ)),
      hw (netHeight g - petalProfile (petalSize b) (6 * -τ))
        (.inr (by linarith [hlow (petalSize b) hτ'])), and_self]
  have hleg' : ∀ q : Fin (bundleSize c), legTrack a b c q (1 - τ) = (legSlope g c q * crossHeight g,
        netHeight g - petalProfile (petalSize b) (6 * τ)) ∧
      legTrack a b c q (-τ) =
        (legSlope g c q * crossHeight g, petalProfile (petalSize a) (6 * -τ)) := fun q => by
    simp only [legTrack, legRise_of_le g (petalSize a) (petalSize b) (show -τ ≤ 1 / 3 by linarith),
      legRise_of_ge g (petalSize a) (petalSize b) (show 2 / 3 ≤ 1 - τ by linarith),
      show (1 : ℝ) - (1 - τ) = τ by ring, hw _ (.inl (hlow _ hτ')),
      hw (netHeight g - petalProfile (petalSize b) (6 * τ))
        (.inr (by linarith [hlow (petalSize b) hτ])), and_self]
  by_cases h : IsOutward p
  · have hs : placeSucc D E p = outerPartner D E p := if_pos h
    rw [hs, track, if_pos h, track, if_neg (by rw [isOutward_outerPartner]; exact not_not.2 h)]
    rcases p with i | i <;>
      simp only [outerPartner, Sum.map_inl, Sum.map_inr, outerTrack, Sum.elim_inl, Sum.elim_inr,
        innerTrack, (hend _ _ _ _).2]
    all_goals
      generalize rowMap _ i = j
      induction j using Fin.addCases
    all_goals
      simp [legRowOf, profileMap, mirror, (hend _ _ _ _).1, (hleg _).1, (hleg' _).1, (hdeep _).1]
  · have hs : placeSucc D E p = innerPartner p := if_neg h
    rw [hs, track, if_neg h, track, if_pos ((isOutward_innerPartner p).2 h)]
    rcases p with i | i <;> induction i using Fin.addCases <;>
      simp [innerTrack, innerPartner, outerTrack, legRowOf, profileMap, mirror, (hend _ _ _ _).1,
        (hend _ _ _ _).2, (hleg _).2, (hleg' _).2, (hdeep _).2]

/-- No piece is stationary. -/
theorem deriv_track_ne_zero (p : Place a b c) (t : ℝ) : deriv (track D E p) t ≠ 0 := by
  have hcap : ∀ {N : ℕ} {x : Fin N → ℝ}, StrictMono x → ∀ {ν : ℝ}, ν ≠ 0 → ∀ {i j : Fin N},
      i ≠ j → ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → (∀ s, deriv f s ≠ 0) →
      deriv (fun t => ((capCurve x ν i j t).1, f (capCurve x ν i j t).2)) t ≠ 0 := by
    intro N x hx ν hν i j hij f hf hf' h
    have hd := ((Skein.Encircling.contDiff_capCurve x ν i j).differentiable (by simp) t).hasDerivAt
    have h1 : HasDerivAt (fun t => (capCurve x ν i j t).1)
        (deriv (capCurve x ν i j) t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have h2 : HasDerivAt (fun t => f (capCurve x ν i j t).2)
        (deriv f (capCurve x ν i j t).2 * (deriv (capCurve x ν i j) t).2) t :=
      (hf.differentiable (by simp) _).hasDerivAt.comp t
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd)
    rw [(h1.prodMk h2).deriv, Prod.mk_eq_zero] at h
    exact Skein.Encircling.deriv_capCurve_ne_zero hx.injective hν hij t
      (Prod.ext h.1 ((mul_eq_zero.1 h.2).resolve_left (hf' _)))
  have hY : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → (∀ s, deriv f s ≠ 0) →
      ContDiff ℝ ∞ (fun s => netHeight g - f s) ∧
        ∀ s, deriv (fun s => netHeight g - f s) s ≠ 0 := fun hf hf' =>
    ⟨contDiff_const.sub hf, fun s => by rw [deriv_const_sub]; exact neg_ne_zero.2 (hf' s)⟩
  have hdeep := fun m => And.intro (contDiff_deepLevel m) fun s => (deriv_deepLevel_pos m s).ne'
  have hprof := fun m => And.intro (petalProfile_spec m).1 fun s =>
    ((petalProfile_spec m).2.1 s).ne'
  have hleg : ∀ q s, deriv (legTrack a b c q) s ≠ 0 := fun q s h => by
    have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      ((contDiff_legTrack (a := a) (b := b) q).differentiable (by simp) s).hasDerivAt
    rw [h, map_zero] at this
    exact (deriv_legRise_pos g (petalSize a) (petalSize b) s).ne' this.deriv
  have hnest : ∀ {N : ℕ} (d : PlanarMatching 0 N) (i : Fin N), i ≠ rowMap d i := fun d i =>
    (PlanarMatching.rowMap_ne d i).symm
  rw [track]
  split_ifs
  · rcases p with i | i
    · exact hcap (strictMono_legRowOf a c) (by norm_num) (hnest D i) (hdeep _).1 (hdeep _).2
    · exact hcap (strictMono_legRowOf b c) (by norm_num) (hnest E i) (hY (hdeep _).1 (hdeep _).2).1
        (hY (hdeep _).1 (hdeep _).2).2
  · rcases p with i | i <;> induction i using Fin.addCases <;>
      simp only [innerTrack, Sum.elim_inl, Sum.elim_inr, Fin.append_left, Fin.append_right]
    · exact hcap (strictMono_petalRow a) one_ne_zero (hnest _ _) (hprof _).1 (hprof _).2
    · exact hleg _ t
    · exact hcap (strictMono_petalRow b) one_ne_zero (hnest _ _) (hY (hprof _).1 (hprof _).2).1
        (hY (hprof _).1 (hprof _).2).2
    · rename_i q _
      rw [deriv_comp_const_sub (f := legTrack a b c q)]
      exact neg_ne_zero.2 (hleg q _)

/-- Where a piece lies after its start. -/
theorem track_zone (p : Place a b c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (IsOutward p → Sum.elim (fun _ => (track D E p t).2 ∈ Ioo (-(3 / 2) : ℝ) 0)
      (fun _ => (track D E p t).2 ∈ Ioo (netHeight g) (netHeight g + 3 / 2)) p) ∧
    (¬ IsOutward p → Sum.elim
      (Fin.append
        (fun _ => (track D E p t).1 < 3 * g + 6 / 5 ∧ (track D E p t).2 ∈ Ioc (0 : ℝ) (3 / 2))
        fun _ => 3 * g + 6 / 5 < (track D E p t).1 ∧
          (track D E p t).2 ∈ Ioo (0 : ℝ) (netHeight g))
      (Fin.append
        (fun _ => (track D E p t).1 < 3 * g + 6 / 5 ∧
          (track D E p t).2 ∈ Ico (netHeight g - 3 / 2) (netHeight g))
        fun _ => 3 * g + 6 / 5 < (track D E p t).1 ∧
          (track D E p t).2 ∈ Ioo (0 : ℝ) (netHeight g)) p) := by
  have hH : ∀ {N : ℕ} (i j : Fin N), capHeight (capDepth i j) t ∈ Ioo (0 : ℝ) (5 * N + 9) := by
    intro N i j
    obtain ⟨⟨e1, e2⟩, e3⟩ := Skein.Encircling.capHeight_bounds (u := 0) (by norm_num) i j
      (t := t) ⟨ht.1.le, by linarith [ht.2]⟩
    refine ⟨lt_of_le_of_ne (by linarith) fun e => ?_, by linarith⟩
    rcases e3 (by linarith) with e' | e' <;> linarith [ht.1, ht.2]
  have hdeep : ∀ m, ∀ s < 0, deepLevel m s ∈ Ioo (-(3 / 2) : ℝ) 0 := fun m s hs => by
    have h0 : deepLevel m 0 = 0 := by
      rw [deepLevel_of_le m (by norm_num), (petalProfile_spec m).2.2.1]
    refine ⟨?_, h0 ▸ strictMono_deepLevel m hs⟩
    rw [← (petalProfile_spec m).2.2.2.2.2.2.2.2]
    exact strictMono_petalProfile m
      (lt_of_le_of_lt (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) (neg_nine_lt_deepen s))
  have hnest : ∀ {a : Fin g → ℕ} (r : Fin (petalSize a)),
      (profileMap (petalSize a) (capCurve (petalRow a) 1 r (rowMap (petalNest a) r) t)).1 <
          3 * g + 6 / 5 ∧
        (profileMap (petalSize a) (capCurve (petalRow a) 1 r (rowMap (petalNest a) r) t)).2 ∈
          Ioc (0 : ℝ) (3 / 2) := by
    intro a r
    obtain ⟨e1, e2⟩ := hH r (rowMap (petalNest a) r)
    obtain ⟨⟨s0, s1⟩, -⟩ := Skein.Encircling.capTurn_spec t
    obtain ⟨-, -, p0, -, -, -, -, pN, -⟩ := petalProfile_spec (petalSize a)
    have hm := strictMono_petalProfile (petalSize a)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [profileMap, capCurve, one_mul]
    · have := (petalRow_clear a r).2.1
      have := (petalRow_clear a (rowMap (petalNest a) r)).2.1
      rcases eq_or_lt_of_le s1 with e | e
      · rw [e]; linarith
      · nlinarith
    · exact p0 ▸ hm e1
    · exact pN ▸ hm.monotone e2.le
  have hleg : ∀ (q : Fin (bundleSize c)), ∀ s ∈ Ioo (0 : ℝ) 1,
      3 * g + 6 / 5 < (legTrack a b c q s).1 ∧
        (legTrack a b c q s).2 ∈ Ioo (0 : ℝ) (netHeight g) := fun q s hs => by
    obtain ⟨h1, h2⟩ := legSlope_mem (g := g) c q
    obtain ⟨h3, h4⟩ := legRise_zero_one g (petalSize a) (petalSize b)
    exact ⟨(leg_mem ⟨h1.le, h2.le⟩ _).1, h3 ▸ strictMono_legRise g _ _ hs.1,
      h4 ▸ strictMono_legRise g _ _ hs.2⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases p with i | i <;> simp only [track, if_pos h, outerTrack, Sum.elim_inl, Sum.elim_inr]
    · exact hdeep _ _ (by simp only [capCurve]; linarith [(hH i (rowMap D i)).1])
    · have := hdeep (petalSize b) (capCurve (legRowOf b c) (-1) i (rowMap E i) t).2
        (by simp only [capCurve]; linarith [(hH i (rowMap E i)).1])
      simp only [mirror, mem_Ioo] at this ⊢
      constructor <;> linarith
  · rcases p with i | i <;> induction i using Fin.addCases <;>
      simp only [track, if_neg h, innerTrack, Sum.elim_inl, Sum.elim_inr, Fin.append_left,
        Fin.append_right]
    · exact hnest _
    · exact hleg _ t ht
    · obtain ⟨k1, k2, k3⟩ := hnest (a := b) (by assumption)
      simp only [mirror, mem_Ico]
      exact ⟨k1, by linarith, by linarith⟩
    · exact hleg _ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The pieces meet only at their ends. -/
theorem track_inj {p r : Place a b c} {σ τ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1) (hτ : τ ∈ Ico (0 : ℝ) 1)
    (h : track D E p σ = track D E r τ) : p = r ∧ σ = τ := by
  have hY := four_le_netHeight g
  have hrow : ∀ p : Place a b c, (placePoint p).2 = 0 ∧ p.isLeft ∨
      (placePoint p).2 = netHeight g ∧ p.isRight := by
    rintro (i | i) <;> simp [placePoint]
  -- an interior point is not at a row
  have hoff : ∀ (p : Place a b c) {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
      (track D E p t).2 ≠ 0 ∧ (track D E p t).2 ≠ netHeight g := fun p t ht => by
    obtain ⟨hz, hz'⟩ := track_zone D E p ht
    by_cases hp : IsOutward p
    · have := hz hp
      rcases p with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr, mem_Ioo] at this <;>
        constructor <;> intro e <;> linarith
    · have := hz' hp
      rcases p with i | i <;> induction i using Fin.addCases <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Fin.append_left, Fin.append_right, mem_Ioo, mem_Ioc,
          mem_Ico] at this <;> constructor <;> intro e <;> linarith
  rcases eq_or_lt_of_le hσ.1 with rfl | hσ' <;> rcases eq_or_lt_of_le hτ.1 with rfl | hτ'
  · rw [track_zero, track_zero] at h
    refine ⟨?_, rfl⟩
    rcases p with i | i <;> rcases r with k | k <;> simp [placePoint] at h ⊢
    · exact (strictMono_legRowOf a c).injective h
    · linarith [h.2]
    · linarith [h.2]
    · exact (strictMono_legRowOf b c).injective h
  · exfalso
    rw [track_zero] at h
    rcases hrow p with ⟨e, -⟩ | ⟨e, -⟩
    · exact (hoff r ⟨hτ', hτ.2⟩).1 (h ▸ e)
    · exact (hoff r ⟨hτ', hτ.2⟩).2 (h ▸ e)
  · exfalso
    rw [track_zero] at h
    rcases hrow r with ⟨e, -⟩ | ⟨e, -⟩
    · exact (hoff p ⟨hσ', hσ.2⟩).1 (h.symm ▸ e)
    · exact (hoff p ⟨hσ', hσ.2⟩).2 (h.symm ▸ e)
  obtain ⟨hzp, hzp'⟩ := track_zone D E p ⟨hσ', hσ.2⟩
  obtain ⟨hzr, hzr'⟩ := track_zone D E r ⟨hτ', hτ.2⟩
  -- two caps on one side
  have hsame : ∀ {N : ℕ} {x : Fin N → ℝ}, StrictMono x → ∀ (d : PlanarMatching 0 N) {ν : ℝ},
      ν ≠ 0 → ∀ {i k : Fin N}, (Even (i : ℕ) ↔ Even (k : ℕ)) →
      capCurve x ν i (rowMap d i) σ = capCurve x ν k (rowMap d k) τ → i = k ∧ σ = τ := by
    intro N x hx d ν hν i k hpar e
    rcases Skein.Encircling.capCurve_inj hx hν d e with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · exact ⟨rfl, rfl⟩
    · rw [Skein.Encircling.even_rowMap_iff] at hpar
      tauto
  by_cases hp : IsOutward p <;> by_cases hr : IsOutward r
  · have e1 := hzp hp
    have e2 := hzr hr
    rcases p with i | i <;> rcases r with k | k <;>
      simp only [Sum.elim_inl, Sum.elim_inr, h, mem_Ioo] at e1 e2
    rotate_left
    · linarith
    · linarith
    rotate_left
    all_goals
      simp only [track, if_pos hp, if_pos hr, outerTrack, Sum.elim_inl, Sum.elim_inr, mirror,
        Prod.ext_iff, sub_right_inj, (strictMono_deepLevel _).injective.eq_iff] at h
      simp only [IsOutward] at hp hr
    · obtain ⟨rfl, rfl⟩ := hsame (strictMono_legRowOf a c) D (by norm_num : (-1 : ℝ) ≠ 0)
        (iff_of_true hp hr) (Prod.ext h.1 h.2)
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hsame (strictMono_legRowOf b c) E (by norm_num : (-1 : ℝ) ≠ 0)
        (iff_of_false hp hr) (Prod.ext h.1 h.2)
      exact ⟨rfl, rfl⟩
  · exfalso
    have e1 := hzp hp
    have e2 := hzr' hr
    rcases p with i | i <;> rcases r with k | k <;> induction k using Fin.addCases <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.append_left, Fin.append_right, h, mem_Ioo,
        mem_Ioc, mem_Ico] at e1 e2 <;> linarith
  · exfalso
    have e1 := hzp' hp
    have e2 := hzr hr
    rcases p with i | i <;> rcases r with k | k <;> induction i using Fin.addCases <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.append_left, Fin.append_right, h, mem_Ioo,
        mem_Ioc, mem_Ico] at e1 e2 <;> linarith
  · have e1 := hzp' hp
    have e2 := hzr' hr
    have hlegs : ∀ {q q' : Fin (bundleSize c)} {s s' : ℝ},
        legTrack a b c q s = legTrack a b c q' s' → q = q' ∧ s = s' := fun {q q' s s'} e => by
      obtain ⟨e0, e3⟩ := Prod.ext_iff.1 e
      obtain rfl := (strictMono_legRise g _ _).injective e3
      exact ⟨(strictMono_legSlope c).injective (mul_right_cancel₀ (legLevel_pos g _).ne' e0), rfl⟩
    rcases p with i | i <;> rcases r with k | k <;> induction i using Fin.addCases <;>
      induction k using Fin.addCases <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.append_left, Fin.append_right, h, mem_Ioo,
        mem_Ioc, mem_Ico] at e1 e2 <;>
      first
      | (exfalso; linarith [e1.1, e2.1])
      | skip
    all_goals
      simp only [track, if_neg hp, if_neg hr, innerTrack, Sum.elim_inl, Sum.elim_inr,
        Fin.append_left, Fin.append_right] at h
      have hp' := hp
      have hr' := hr
      simp only [IsOutward, Fin.val_castAdd, Fin.val_natAdd, Nat.even_add,
        PlanarMatching.even_petalSize, true_iff, not_not] at hp' hr'
    · obtain ⟨rfl, rfl⟩ := hsame (strictMono_petalRow a) (petalNest a) one_ne_zero
        (iff_of_false hp' hr') (injective_profileMap _ h)
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hlegs h
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, -⟩ := hlegs h
      exact absurd hr' hp'
    · obtain ⟨rfl, -⟩ := hlegs h
      exact absurd hp' hr'
    · obtain ⟨rfl, rfl⟩ := hsame (strictMono_petalRow b) (petalNest b) one_ne_zero
        (iff_of_true hp' hr') (injective_profileMap _ (injective_mirror _ h))
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, e⟩ := hlegs h
      exact ⟨rfl, by linarith⟩

end Canon.BHMVPlanar

end
