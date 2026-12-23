/-
Translatable tangles as sleeves, towards Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.CableCopies
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Slide
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Zigzag
import Canon.Lemmas.Manifold.CurveCrossings

/-!
# Translatable tangles slide through zigzags

The translates along the first axis of a translatable tangle, thickened in the second normal
direction, are a sleeve over small squares round the feet.  The sleeve carries the straight lines
to the tangle and the passes of a narrow zigzag to its shifted copies, so the tangle slides
through the box of such a zigzag and becomes there the tangle of these copies.

## Main definitions

* `Canon.SlabTangle.translateSleeve`: the sleeve of a translatable tangle.

## Main results

* `Canon.SlabTangle.IsTranslatable.exists_isSlabMove`: it is a sleeve over small squares.
* `Canon.SlabTangle.IsShift.copies_isIsotopic`: the coordinate of shifted copies does not matter.
* `Canon.SlabTangle.IsTranslatable.exists_zigzag_slide`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Filter
open Real (smoothTransition)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- The squares of half-side `ρ` round the feet. -/
def footSquares (n : ℕ) (ρ : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ i : Fin n, |p.1 - ((i : ℝ) + 1)| < ρ ∧ |p.2| < ρ}

theorem isOpen_footSquares (n : ℕ) (ρ : ℝ) : IsOpen (footSquares n ρ) := by
  simp only [footSquares, ofPred_exists, ofPred_and]
  exact isOpen_iUnion fun i =>
    (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)

/-- The translates of a curve, thickened along the normal of its last two coordinates. -/
def curveSleeve (f : ℝ → V) (c : ℝ) (x : V) : V :=
  !₂[f (x 2) 0 + (x 0 - c), f (x 2) 1 + x 1 * deriv (fun u => f u 2) (x 2),
    f (x 2) 2 - x 1 * deriv (fun u => f u 1) (x 2)]

open Classical in
/-- The sleeve of a tangle: near the foot of a strand it is that of the strand. -/
def translateSleeve (Y : SlabTangle n 0) (x : V) : V :=
  if h : ∃ i : Fin n, |x 0 - ((i : ℝ) + 1)| < 1 / 2 then
    curveSleeve (Y.toFun h.choose) ((h.choose : ℝ) + 1) x
  else x

theorem translateSleeve_apply (Y : SlabTangle n 0) {x : V} {i : Fin n}
    (h : |x 0 - ((i : ℝ) + 1)| < 1 / 2) :
    translateSleeve Y x = curveSleeve (Y.toFun i) ((i : ℝ) + 1) x := by
  have hex : ∃ j : Fin n, |x 0 - ((j : ℝ) + 1)| < 1 / 2 := ⟨i, h⟩
  suffices hi : hex.choose = i by rw [translateSleeve, dif_pos hex, hi]
  have h1 := abs_lt.1 hex.choose_spec
  have h2 := abs_lt.1 h
  have e1 : ((hex.choose : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith
  have e2 : ((i : ℕ) : ℝ) < (hex.choose : ℕ) + 1 := by linarith
  exact Fin.ext (le_antisymm (Nat.lt_add_one_iff.1 (by exact_mod_cast e1))
    (Nat.lt_add_one_iff.1 (by exact_mod_cast e2)))

theorem translateSleeve_eventuallyEq (Y : SlabTangle n 0) {x : V} {i : Fin n}
    (h : |x 0 - ((i : ℝ) + 1)| < 1 / 2) :
    translateSleeve Y =ᶠ[𝓝 x] curveSleeve (Y.toFun i) ((i : ℝ) + 1) := by
  filter_upwards [(isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.sub
    continuous_const).abs continuous_const).mem_nhds h] with y hy
  exact translateSleeve_apply Y hy

theorem contDiff_deriv_coord (Y : SlabTangle n 0) (i : Fin n) (k : Fin 3) :
    ContDiff ℝ ∞ (deriv fun u => Y.toFun i u k) :=
  (contDiff_infty_iff_deriv.1 (contDiff_toFun_coord Y i k)).2

theorem contDiff_curveSleeve (Y : SlabTangle n 0) (i : Fin n) :
    ContDiff ℝ ∞ (curveSleeve (Y.toFun i) ((i : ℝ) + 1)) := by
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : V => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hY := fun k => (contDiff_toFun_coord Y i k).comp (hp 2)
  have hD := fun k => (contDiff_deriv_coord Y i k).comp (hp 2)
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [curveSleeve]
  exacts [(hY 0).add ((hp 0).sub contDiff_const), (hY 1).add ((hp 1).mul (hD 2)),
    (hY 2).sub ((hp 1).mul (hD 1))]

/-- The density of the sleeve of the strand `i` at the height `z` and the distance `b`. -/
private def density (Y : SlabTangle n 0) (i : Fin n) (b z : ℝ) : ℝ :=
  deriv (fun u => Y.toFun i u 1) z ^ 2 + deriv (fun u => Y.toFun i u 2) z ^ 2 +
    b * (deriv (fun u => Y.toFun i u 1) z * deriv (deriv fun u => Y.toFun i u 2) z -
      deriv (fun u => Y.toFun i u 2) z * deriv (deriv fun u => Y.toFun i u 1) z)

private theorem injective_fderiv_curveSleeve (Y : SlabTangle n 0) (i : Fin n) {x : V}
    (hx : 0 < density Y i (x 1) (x 2))
    (hn : 0 < deriv (fun u => Y.toFun i u 1) (x 2) ^ 2 +
      deriv (fun u => Y.toFun i u 2) (x 2) ^ 2) :
    Injective (fderiv ℝ (curveSleeve (Y.toFun i) ((i : ℝ) + 1)) x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hline : HasDerivAt (fun u : ℝ => x + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (fun u : ℝ => curveSleeve (Y.toFun i) ((i : ℝ) + 1) (x + u • v)) 0 0 := by
    have := (((contDiff_curveSleeve Y i).differentiable (by simp) x).hasFDerivAt
      ).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    rwa [hv] at this
  have hl : ∀ j : Fin 3, HasDerivAt (fun u : ℝ => x j + u * v j) (v j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (x j)
  have hY : ∀ k, HasDerivAt (fun u : ℝ => Y.toFun i (x 2 + u * v 2) k)
      (deriv (fun u => Y.toFun i u k) (x 2) * v 2) 0 := fun k =>
    ((contDiff_toFun_coord Y i k).differentiable (by simp) (x 2)).hasDerivAt.comp_of_eq
      (0 : ℝ) (hl 2) (by simp)
  have hD : ∀ k, HasDerivAt (fun u : ℝ => deriv (fun w => Y.toFun i w k) (x 2 + u * v 2))
      (deriv (deriv fun u => Y.toFun i u k) (x 2) * v 2) 0 := fun k =>
    ((contDiff_deriv_coord Y i k).differentiable (by simp) (x 2)).hasDerivAt.comp_of_eq
      (0 : ℝ) (hl 2) (by simp)
  have c0 := (hasDerivAt_coord hd 0).unique
    (((hY 0).add ((hl 0).sub_const ((i : ℝ) + 1))).congr_of_eventuallyEq
      (.of_forall fun u => by simp [curveSleeve]))
  have c1 := (hasDerivAt_coord hd 1).unique
    (((hY 1).add ((hl 1).mul (hD 2))).congr_of_eventuallyEq
      (.of_forall fun u => by simp [curveSleeve]))
  have c2 := (hasDerivAt_coord hd 2).unique
    (((hY 2).sub ((hl 1).mul (hD 1))).congr_of_eventuallyEq
      (.of_forall fun u => by simp [curveSleeve]))
  simp only [PiLp.zero_apply, zero_mul, add_zero] at c0 c1 c2
  set p := deriv (fun u => Y.toFun i u 1) (x 2)
  set q := deriv (fun u => Y.toFun i u 2) (x 2)
  have h2 : v 2 = 0 := by
    have : v 2 * density Y i (x 1) (x 2) = 0 := by
      simp only [density]
      linear_combination -p * c1 - q * c2
    exact (mul_eq_zero.1 this).resolve_right hx.ne'
  have h1 : v 1 = 0 := by
    have : v 1 * (p ^ 2 + q ^ 2) = 0 := by
      simp only [h2, mul_zero, add_zero, zero_add, zero_sub] at c1 c2
      linear_combination -q * c1 + p * c2
    exact (mul_eq_zero.1 this).resolve_right hn.ne'
  ext j
  fin_cases j
  · simpa [h2] using c0.symm
  · exact h1
  · exact h2

namespace IsTranslatable

variable {Y : SlabTangle n 0}

theorem normSq_pos (h : Y.IsTranslatable) (i : Fin n) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    0 < deriv (fun u => Y.toFun i u 1) z ^ 2 + deriv (fun u => Y.toFun i u 2) z ^ 2 := by
  rcases h i z hz with h | h
  · linarith [pow_two_pos_of_ne_zero h, sq_nonneg (deriv (fun u => Y.toFun i u 2) z)]
  · linarith [pow_two_pos_of_ne_zero h, sq_nonneg (deriv (fun u => Y.toFun i u 1) z)]

/-- The sleeve of a translatable tangle is a sleeve over small squares round the feet. -/
theorem exists_isSlabMove (h : Y.IsTranslatable) :
    ∃ ρ > (0 : ℝ), ρ ≤ 1 / 2 ∧
      IsSlabMove (cylinder (footSquares n ρ)) (translateSleeve Y) := by
  obtain ⟨δ, hδ, hv⟩ := Y.vertical
  set δ' := min δ (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ one_half_pos
  -- near the faces the sleeve is the identity
  have hend : ∀ i (x : V), x 2 < δ' ∨ 1 - δ' < x 2 →
      curveSleeve (Y.toFun i) ((i : ℝ) + 1) x = x := fun i x hx => by
    have hx' : x 2 < δ ∨ 1 - δ < x 2 := hx.imp (fun h => h.trans_le (min_le_left _ _))
      fun h => by linarith [min_le_left δ (1 / 2)]
    have hev : ∀ᶠ u in 𝓝 (x 2), Y.toFun i u = !₂[(i : ℝ) + 1, 0, u] := by
      filter_upwards [((isOpen_Iio (a := δ)).union (isOpen_Ioi (a := 1 - δ))).mem_nhds hx']
        with u hu
      exact hv i u hu
    have d1 : deriv (fun u => Y.toFun i u 1) (x 2) = 0 := by
      rw [EventuallyEq.deriv_eq (hev.mono fun u hu => show _ = (fun _ => (0 : ℝ)) u by simp [hu]),
        deriv_const]
    have d2 : deriv (fun u => Y.toFun i u 2) (x 2) = 1 := by
      rw [EventuallyEq.deriv_eq (hev.mono fun u hu => show _ = id u by simp [hu]), deriv_id]
    ext j
    fin_cases j <;> simp [curveSleeve, hv i _ hx', d1, d2]
  set F : Fin n → V → V := fun i => curveSleeve (Y.toFun i) ((i : ℝ) + 1)
  have hF : ∀ i, Continuous (F i) := fun i => (contDiff_curveSleeve Y i).continuous
  have hF0 : ∀ i z, F i !₂[(i : ℝ) + 1, 0, z] = Y.toFun i z := fun i z => by
    ext j
    fin_cases j <;> simp [F, curveSleeve]
  -- the thickening is small enough
  have hA : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ i, ∀ z ∈ Icc (0 : ℝ) 1, 0 < density Y i b z :=
    eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually fun z hz => by
      have hc : Continuous fun q : ℝ × ℝ => density Y i q.1 q.2 := by
        have c := fun k => ((contDiff_deriv_coord Y i k).continuous.comp
          (continuous_snd (X := ℝ) (Y := ℝ)))
        have c' := fun k => (((contDiff_infty_iff_deriv.1 (contDiff_deriv_coord Y i k)).2
          ).continuous.comp (continuous_snd (X := ℝ) (Y := ℝ)))
        exact (((c 1).pow 2).add ((c 2).pow 2)).add
          (continuous_fst.mul (((c 1).mul (c' 2)).sub ((c 2).mul (c' 1))))
      refine (hc.continuousAt.eventually_mem (s := Ioi (0 : ℝ))
        (IsOpen.mem_nhds isOpen_Ioi ?_)).mono fun q hq => hq
      simpa [density, mem_Ioi] using h.normSq_pos i hz
  have hH : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ i, ∀ z ∈ Icc δ' (1 - δ'),
      F i !₂[(i : ℝ) + 1, b, z] 2 ∈ Ioo (0 : ℝ) 1 :=
    eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually fun z hz => by
      have hc : Continuous fun q : ℝ × ℝ => F i !₂[(i : ℝ) + 1, q.1, q.2] 2 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp ((hF i).comp
          (contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop :
            ContDiff ℝ ∞ fun q : ℝ × ℝ => (!₂[(i : ℝ) + 1, q.1, q.2] : V)).continuous)
      refine hc.continuousAt.eventually_mem (IsOpen.mem_nhds isOpen_Ioo ?_)
      rw [hF0]
      exact Y.mem_slab i z ⟨hδ'0.trans_le hz.1, by linarith [hz.2]⟩
  have hpt : ∀ (i : Fin n), Continuous fun q : (ℝ × ℝ) × ℝ =>
      (!₂[(i : ℝ) + 1 + q.1.1, q.1.2, q.2] : V) := fun i =>
    (contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop :
      ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (!₂[(i : ℝ) + 1 + q.1.1, q.1.2, q.2] : V)).continuous
  set P : Fin n → (ℝ × ℝ) → ℝ → V := fun i a z => !₂[(i : ℝ) + 1 + a.1, a.2, z] with hP
  have hI : ∀ᶠ q in 𝓝 (((0, 0), (0, 0)) : (ℝ × ℝ) × (ℝ × ℝ)), ∀ i j,
      ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        F i (P i q.1 w.1) = F j (P j q.2 w.2) → P i q.1 w.1 = P j q.2 w.2 :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun w hw => by
        have c1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => P i q.1.1 q.2.1 :=
          (hpt i).comp ((continuous_fst.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_snd))
        have c2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => P j q.1.2 q.2.2 :=
          (hpt j).comp ((continuous_snd.comp continuous_fst).prodMk
            (continuous_snd.comp continuous_snd))
        by_cases he : Y.toFun i w.1 = Y.toFun j w.2
        · obtain ⟨rfl, hw'⟩ := Y.injective i j w.1 hw.1 w.2 hw.2 he
          obtain ⟨U, hU, hinj⟩ := ((contDiff_curveSleeve Y i).contDiffAt.hasStrictFDerivAt
            (by simp)).exists_nhds_injOn
            (injective_fderiv_curveSleeve Y i (x := !₂[(i : ℝ) + 1, 0, w.1])
              (by simpa [density] using h.normSq_pos i hw.1) (by simpa using h.normSq_pos i hw.1))
          have e1 : P i (0, 0) w.1 = !₂[(i : ℝ) + 1, 0, w.1] := by simp [hP]
          filter_upwards [c1.continuousAt.preimage_mem_nhds (by rwa [e1]),
            c2.continuousAt.preimage_mem_nhds (by rwa [← hw', e1])] with q h1 h2 e
          exact hinj h1 h2 e
        · have hne := ((hF i).comp c1).continuousAt (x := (((0, 0), (0, 0)), w))
          have hne' := ((hF j).comp c2).continuousAt (x := (((0, 0), (0, 0)), w))
          have key : ∀ᶠ q in 𝓝 ((((0, 0), (0, 0)), w) : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)),
              F i (P i q.1.1 q.2.1) ≠ F j (P j q.1.2 q.2.2) := by
            refine (hne.prodMk hne').eventually_mem
              ((isClosed_diagonal (X := V)).isOpen_compl.mem_nhds ?_)
            simpa [hP, hF0] using he
          exact key.mono fun q h1 h2 => absurd h2 h1
  obtain ⟨ρ₁, hρ₁, hAH⟩ := Metric.eventually_nhds_iff.1 (hA.and hH)
  obtain ⟨ρ₂, hρ₂, hI'⟩ := Metric.eventually_nhds_iff.1 hI
  obtain ⟨ρ, hρ, hρ1, hρ2, hρh⟩ : ∃ ρ > (0 : ℝ), ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ 1 / 2 :=
    ⟨min (min ρ₁ ρ₂) (1 / 2), by simp [hρ₁, hρ₂],
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  set O := cylinder (footSquares n ρ)
  have hmem : ∀ x ∈ O, ∃ i : Fin n, |x 0 - ((i : ℝ) + 1)| < ρ ∧ |x 1| < ρ := fun x hx => hx
  have happ : ∀ x ∈ O, ∀ i : Fin n, |x 0 - ((i : ℝ) + 1)| < ρ → translateSleeve Y x = F i x :=
    fun x _ i hi => translateSleeve_apply Y (hi.trans_le hρh)
  have hfix : ∀ x ∈ O, x 2 < δ' ∨ 1 - δ' < x 2 → translateSleeve Y x = x := fun x hx hz => by
    obtain ⟨i, hi, -⟩ := hmem x hx
    rw [happ x hx i hi]
    exact hend i x hz
  have hmaps : ∀ x ∈ O, x 2 ∈ Ioo (0 : ℝ) 1 → translateSleeve Y x 2 ∈ Ioo (0 : ℝ) 1 := by
    intro x hx hz
    by_cases hzd : x 2 ∈ Icc δ' (1 - δ')
    · obtain ⟨i, hi, hb⟩ := hmem x hx
      rw [happ x hx i hi]
      have hF2 : F i x 2 = F i !₂[(i : ℝ) + 1, x 1, x 2] 2 := by simp [F, curveSleeve]
      rw [hF2]
      exact (hAH (by simpa [Real.dist_eq] using hb.trans_le hρ1)).2 i _ hzd
    · simp only [mem_Icc, not_and_or, not_le] at hzd
      rwa [hfix x hx hzd]
  have hout : ∀ x ∈ O, x 2 ∉ Ioo (0 : ℝ) 1 → translateSleeve Y x = x := fun x hx hz => by
    simp only [mem_Ioo, not_and_or, not_lt] at hz
    exact hfix x hx (hz.imp (fun h => h.trans_lt hδ'0) fun h => by linarith)
  refine ⟨ρ, hρ, hρh, isOpen_cylinder (isOpen_footSquares n ρ), fun x hx => ?_,
    fun x hx y hy e => ?_, fun x hx => ?_, hmaps, δ', hδ'0, hfix⟩
  · obtain ⟨i, hi, -⟩ := hmem x hx
    exact ((contDiff_curveSleeve Y i).contDiffAt.congr_of_eventuallyEq
      (translateSleeve_eventuallyEq Y (hi.trans_le hρh))).contDiffWithinAt
  · by_cases hz : x 2 ∈ Ioo (0 : ℝ) 1
    · have hy2 : y 2 ∈ Ioo (0 : ℝ) 1 := by
        by_contra hc
        exact hc ((hout y hy hc) ▸ e ▸ hmaps x hx hz)
      obtain ⟨i, hi, hb⟩ := hmem x hx
      obtain ⟨j, hj, hb'⟩ := hmem y hy
      rw [happ x hx i hi, happ y hy j hj] at e
      have ex : P i (x 0 - ((i : ℝ) + 1), x 1) (x 2) = x := by
        ext k; fin_cases k <;> simp [hP]
      have ey : P j (y 0 - ((j : ℝ) + 1), y 1) (y 2) = y := by
        ext k; fin_cases k <;> simp [hP]
      rw [← ex, ← ey] at e ⊢
      refine @hI' ((x 0 - ((i : ℝ) + 1), x 1), (y 0 - ((j : ℝ) + 1), y 1)) ?_ i j
        (x 2, y 2) ⟨Ioo_subset_Icc_self hz, Ioo_subset_Icc_self hy2⟩ e
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
      exact ⟨⟨hi.trans_le hρ2, hb.trans_le hρ2⟩, hj.trans_le hρ2, hb'.trans_le hρ2⟩
    · have hy2 : y 2 ∉ Ioo (0 : ℝ) 1 := fun hc => hz ((hout x hx hz) ▸ e ▸ hmaps y hy hc)
      rwa [hout x hx hz, hout y hy hy2] at e
  · obtain ⟨i, hi, hb⟩ := hmem x hx
    rw [(translateSleeve_eventuallyEq Y (hi.trans_le hρh)).fderiv_eq]
    by_cases hz : x 2 ∈ Icc (0 : ℝ) 1
    · exact injective_fderiv_curveSleeve Y i
        ((hAH (by simpa [Real.dist_eq] using hb.trans_le hρ1)).1 i _ hz) (h.normSq_pos i hz)
    · have hz' : x 2 < δ' ∨ 1 - δ' < x 2 := by
        simp only [mem_Icc, not_and_or, not_le] at hz
        exact hz.imp (fun h => h.trans hδ'0) fun h => by linarith
      have hev : curveSleeve (Y.toFun i) ((i : ℝ) + 1) =ᶠ[𝓝 x] id := by
        filter_upwards [((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
          continuous_const).union (isOpen_lt continuous_const
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).mem_nhds hz'] with y hy
        exact hend i y hy
      rw [hev.fderiv_eq, fderiv_id]
      exact injective_id

end IsTranslatable

/-- The copies do not depend on the coordinate that takes the shifted feet to their places. -/
theorem IsShift.copies_isIsotopic {M : ℕ} {τ : SlabTangle n 0} {π : Fin M → Fin n}
    {o : Fin M → ℝ} {F F' : ℝ → ℝ} (h : IsShift τ π o F) (h' : IsShift τ π o F') :
    h.copies.IsIsotopic h'.copies := by
  set G : ℝ → ℝ → ℝ := fun u x => (1 - smoothTransition u) * F x + smoothTransition u * F' x
  have hG : ∀ u, IsShift τ π o (G u) := fun u =>
    { contDiff := (contDiff_const.mul h.contDiff).add (contDiff_const.mul h'.contDiff)
      deriv_pos := fun x => by
        have hd : HasDerivAt (G u)
            ((1 - smoothTransition u) * deriv F x + smoothTransition u * deriv F' x) x :=
          ((h.contDiff.differentiable (by simp) x).hasDerivAt.const_mul _).add
            ((h'.contDiff.differentiable (by simp) x).hasDerivAt.const_mul _)
        rw [hd.deriv]
        have := (convex_Ioi (0 : ℝ)) (mem_Ioi.2 (h.deriv_pos x)) (mem_Ioi.2 (h'.deriv_pos x))
          (sub_nonneg.2 (smoothTransition.le_one u)) (smoothTransition.nonneg u)
          (sub_add_cancel 1 (smoothTransition u))
        simpa using this
      apply := fun m => by
        simp only [G, h.apply, h'.apply]
        ring
      injective := h.injective }
  obtain ⟨δ, hδ, hv⟩ := τ.vertical
  refine .rel _ _ ⟨fun u => (hG u).copies, fun m => ?_,
    ⟨δ, hδ, fun u m t ht => IsShift.copyArc_straight (hG u) m (hv _ t ht)⟩, fun m t _ => ?_⟩
  · have hq : ∀ c : Fin 3, ContDiff ℝ ∞ fun q : ℝ × ℝ => τ.toFun (π m) q.2 c := fun c =>
      (contDiff_toFun_coord τ (π m) c).comp contDiff_snd
    have hS : ContDiff ℝ ∞ fun q : ℝ × ℝ => smoothTransition q.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    refine contDiff_euclidean.2 fun c => ?_
    fin_cases c <;> simp [IsShift.copies_toFun, G]
    exacts [((contDiff_const.sub hS).mul (h.contDiff.comp ((hq 0).add contDiff_const))).add
      (hS.mul (h'.contDiff.comp ((hq 0).add contDiff_const))), hq 1, hq 2]
  · simp [IsShift.copies_toFun, G]

/-- An increasing diffeomorphism of the line as a map of the plane. -/
def lineDiffeo (S : ℝ ≃ₜ ℝ) (hS : ContDiff ℝ ∞ S) (hS' : ContDiff ℝ ∞ S.symm) : PlaneDiffeo where
  toEquiv := S.toEquiv.prodCongr (Equiv.refl ℝ)
  contMDiff_toFun := ((hS.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  contMDiff_invFun := ((hS'.comp contDiff_fst).prodMk contDiff_snd).contMDiff

@[simp] theorem lineDiffeo_apply (S : ℝ ≃ₜ ℝ) (hS : ContDiff ℝ ∞ S)
    (hS' : ContDiff ℝ ∞ S.symm) (p : ℝ × ℝ) : lineDiffeo S hS hS' p = (S p.1, p.2) := rfl

@[simp] theorem lineDiffeo_symm_apply (S : ℝ ≃ₜ ℝ) (hS : ContDiff ℝ ∞ S)
    (hS' : ContDiff ℝ ∞ S.symm) (p : ℝ × ℝ) :
    (lineDiffeo S hS hS').symm p = (S.symm p.1, p.2) := rfl

variable {R : ℕ}

/-- With a diffeomorphism as coordinate the box of the passes is the chart of a band. -/
theorem bandChart_lineDiffeo (S : ℝ ≃ₜ ℝ) (hS : ContDiff ℝ ∞ S) (hS' : ContDiff ℝ ∞ S.symm) :
    bandChart (lineDiffeo S hS hS') (2 / 5) (3 / 5) = zigzagBox S := by
  funext x
  ext j
  fin_cases j <;> simp [bandChart, zigzagBox]
  ring

/-- In the middle heights the zigzag has nothing but its passes. -/
theorem isZigzagBox_zigzag {ε a : ℝ} (hε : IsPassWidth R ε) {S : ℝ ≃ₜ ℝ} (hS : ContDiff ℝ ∞ S)
    (hS' : ContDiff ℝ ∞ S.symm) (hg : IsPassCoord n R ε S) :
    IsZigzagBox (lineDiffeo S hS hS') (2 / 5) (3 / 5) (n * (2 * R + 1)) (zigzag n R hε a) where
  lt := by norm_num
  crosses := by
    rw [bandChart_lineDiffeo]
    exact crosses_zigzag hε hg
  mem_box i t ht := by
    rw [bandChart_lineDiffeo]
    have hh : (zigzag n R hε a).toFun i t 2 = zigHeight R t := by simp [zigzag, zigzagArc]
    rw [hh] at ht
    obtain ⟨j, -, hj⟩ := zigzagArc_mem_middle (a := a) hε i (Ioo_subset_Icc_self ht)
    refine ⟨slotLine ((passIndex n R).symm (i, j)) (1 / 2 + 15 * (zigHeight R t - 1 / 2)),
      slotLine_mem_slotBox _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    refine Eq.trans ?_ hj.symm
    ext k
    fin_cases k <;> simp [zigzagBox, slotLine_eq, hg.apply, passPos_symm]

/-- **A translatable tangle slides through narrow zigzags.**  It becomes, in the box of the
passes, the tangle of its copies shifted to the passes. -/
theorem IsTranslatable.exists_zigzag_slide {Y : SlabTangle n 0} (h : Y.IsTranslatable) :
    ∃ θ > (0 : ℝ), ∀ (R : ℕ) {ε : ℝ} (hε : IsPassWidth R ε), ε * (2 * R + 1) ≤ θ →
      ∀ {g : ℝ → ℝ} (hg : IsPassCoord n R ε g) {F : ℝ → ℝ}
        (hs : IsShift Y (fun k => (passIndex n R k).1)
          (fun k => ε * ((passIndex n R k).2 : ℝ)) F)
        (X : SlabTangle (n * (2 * R + 1)) 0),
          (((crosses_zigzag (a := 0) hε hg).plug X).stackOn Y).IsIsotopic
              ((crosses_zigzag (a := 0) hε hg).plug (X.stackOn hs.copies)) ∧
            (Y.stackOn ((crosses_zigzag (a := 0) hε hg).plug X)).IsIsotopic
              ((crosses_zigzag (a := 0) hε hg).plug (hs.copies.stackOn X)) := by
  obtain ⟨ρ, hρ, hρh, hR⟩ := h.exists_isSlabMove
  refine ⟨ρ / 2, half_pos hρ, fun R ε hε hθ g hg F hs X => ?_⟩
  obtain ⟨S, hS, hS', hSd, hSd', hSa⟩ := exists_increasing_homeomorph
    (u := fun m : Fin (n * (2 * R + 1)) => (m : ℝ) + 1) (fun m m' hm => by
      have : ((m : ℕ) : ℝ) < (m' : ℕ) := by exact_mod_cast hm
      linarith) (strictMono_passPos (n := n) hε)
  have hgS : IsPassCoord n R ε S := ⟨hS, hSd, hSa⟩
  have hz := isZigzagBox_zigzag (a := 0) hε hS hS' hgS
  have hline : ∀ i : Fin n, (((i : ℝ) + 1, 0) : ℝ × ℝ) ∈ footSquares n ρ := fun i =>
    ⟨i, by simpa using hρ, by simpa using hρ⟩
  have hΓ : ∀ i t, (zigzag n R hε 0).toFun i t ∈ cylinder (footSquares n ρ) := fun i t => by
    have h0 : 0 ≤ zigStep R (zigPhase R t) * (1 - smoothTransition (100 * t - 98)) :=
      mul_nonneg (zigStep_nonneg _ _) (sub_nonneg.2 (smoothTransition.le_one _))
    have h1 : zigStep R (zigPhase R t) * (1 - smoothTransition (100 * t - 98)) ≤ 2 * (R : ℝ) :=
      (mul_le_of_le_one_right (zigStep_nonneg _ _)
        (by linarith [smoothTransition.nonneg (100 * t - 98)])).trans (zigStep_le _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hε.1.le
    refine ⟨i, ?_, by simpa [zigzag, zigzagArc] using hρ⟩
    have hx : (zigzag n R hε 0).toFun i t 0 - ((i : ℝ) + 1) =
        ε * (zigStep R (zigPhase R t) * (1 - smoothTransition (100 * t - 98))) := by
      simp [zigzag, zigzagArc]
    rw [hx, abs_of_nonneg (mul_nonneg hε.1.le h0)]
    linarith [hε.1]
  have eY : sleeveTangle hR hline = Y := eq_of_toFun fun i t => by
    have hi : |(!₂[(i : ℝ) + 1, 0, t] : V) 0 - ((i : ℝ) + 1)| < 1 / 2 := by simp
    simp [sleeveTangle, translateSleeve_apply Y hi]
    ext j
    fin_cases j <;> simp [curveSleeve]
  have hs' : IsShift Y (fun k => (passIndex n R k).1)
      (fun k => ε * ((passIndex n R k).2 : ℝ)) S.symm :=
    ⟨hS', hSd', fun k => by
      rw [← S.symm_apply_apply ((k : ℝ) + 1), hSa]; rfl, hs.injective⟩
  have eD : cableTangle hR (lineDiffeo S hS hS') (hz.place_mem hΓ) = hs'.copies :=
    eq_of_toFun fun m t => by
      have hj : ((passIndex n R m).2 : ℝ) + 1 ≤ ((2 * R + 1 : ℕ) : ℝ) := by
        exact_mod_cast (passIndex n R m).2.isLt
      push_cast at hj
      have hj' := mul_le_mul_of_nonneg_left hj hε.1.le
      have hi : |(!₂[passPos n R ε m, 0, t] : V) 0 - (((passIndex n R m).1 : ℝ) + 1)| < 1 / 2 := by
        simp [passPos, abs_of_nonneg (mul_nonneg hε.1.le
          (Nat.cast_nonneg (α := ℝ) ((passIndex n R m).2 : ℕ)))]
        linarith [hε.1]
      rw [cableTangle_toFun, IsShift.copies_toFun]
      have hπ : lineDiffeo S hS hS' ((m : ℝ) + 1, 0) = (passPos n R ε m, 0) := by
        simp [hSa m]
      rw [hπ, translateSleeve_apply Y hi]
      ext j
      fin_cases j <;> simp [planarMap, curveSleeve, passPos]
  have ecopy := IsShift.copies_isIsotopic hs' hs
  have hplug : ∀ Z, (crosses_zigzag (a := 0) hε hgS).plug Z = hz.crosses.plug Z := fun Z =>
    eq_of_toFun fun i t => by
      simp only [Crosses.plug_toFun, bandChart_lineDiffeo]
  have hgg := fun Z => plug_zigzag_isIsotopic (a := (0 : ℝ)) (a' := 0) hε hε hg hgS Z
  constructor
  · refine .trans _ _ _ (IsIsotopic.stackOn (hgg X) (.refl Y)) ?_
    refine .trans _ _ _ ?_ (.symm _ _ (hgg _))
    rw [hplug, hplug]
    refine .trans _ _ _ ?_ (hz.crosses.plug_isIsotopic (IsIsotopic.stackOn (.refl X) ecopy))
    have key := hz.plug_stackOn_isIsotopic (isOpen_footSquares n ρ) hR hΓ hline X
    rwa [eY, eD] at key
  · refine .trans _ _ _ (IsIsotopic.stackOn (.refl Y) (hgg X)) ?_
    refine .trans _ _ _ ?_ (.symm _ _ (hgg _))
    rw [hplug, hplug]
    refine .trans _ _ _ ?_ (hz.crosses.plug_isIsotopic (IsIsotopic.stackOn ecopy (.refl X)))
    have key := hz.stackOn_plug_isIsotopic (isOpen_footSquares n ρ) hR hΓ hline X
    rwa [eY, eD] at key

end Canon.SlabTangle

end
