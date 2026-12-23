/-
Stacking of tangles in a slab, towards Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Main
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Stack

/-!
# Stacking tangles in a slab

A tangle is squeezed into a band of heights, and one tangle is stacked on another at a level.
Stacking respects isotopy and congruence modulo box moves of any weight; up to isotopy it is
associative and the straight tangle is a unit on both sides.

## Main definitions

* `Canon.SlabTangle.straight`: the vertical lines.
* `Canon.SlabTangle.squeezeTangle`: a tangle squeezed into a band of heights.
* `Canon.SlabTangle.stackAt`, `Canon.SlabTangle.stackOn`: one tangle above another.

## Main results

* `Canon.SlabTangle.IsCongruent.stackOn`
* `Canon.SlabTangle.stackOn_assoc`
* `Canon.SlabTangle.stackOn_straight`, `Canon.SlabTangle.straight_stackOn`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Filter

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h : ℕ}

/-- The coordinates of a velocity are the derivatives of the coordinates. -/
theorem hasDerivAt_coord {f : ℝ → V} {t : ℝ} {v : V} (hf : HasDerivAt f v t) (j : Fin 3) :
    HasDerivAt (fun u => f u j) (v j) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hf

/-- A point of a vertical line is off the fixed lines. -/
theorem vertical_notMem_fixedLines (i : Fin n) (t : ℝ) :
    (!₂[(i : ℝ) + 1, 0, t] : V) ∉ fixedLines n h := by
  rintro ⟨j, hj, -⟩
  have h1 : (i : ℝ) = ((n + j : ℕ) : ℝ) := by
    simpa using hj
  have h2 : (i : ℕ) = n + j := by exact_mod_cast h1
  omega

/-- The straight tangle: the vertical lines. -/
def straight (n h : ℕ) : SlabTangle n h where
  toFun i t := !₂[(i : ℝ) + 1, 0, t]
  smooth i := contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
  deriv_ne_zero i t _ hd := by
    have hs : ContDiff ℝ ∞ fun t : ℝ => (!₂[(i : ℝ) + 1, 0, t] : V) :=
      contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
    have h2 := hasDerivAt_coord (hs.differentiable (by simp) t).hasDerivAt 2
    rw [hd] at h2
    exact one_ne_zero ((hasDerivAt_id' t).unique (by simpa using h2))
  vertical := ⟨1, one_pos, fun _ _ _ => rfl⟩
  mem_slab i t ht := by simpa using ht
  injective i j s _ t _ he := by
    have h0 := congrArg (fun x : V => x 0) he
    have h2 := congrArg (fun x : V => x 2) he
    simp at h0 h2
    exact ⟨Fin.ext h0, h2⟩
  avoids i t _ := vertical_notMem_fixedLines i t

@[simp] theorem straight_toFun (i : Fin n) (t : ℝ) :
    (straight n h).toFun i t = !₂[(i : ℝ) + 1, 0, t] := rfl

/-- Below the slab and above it a tangle is vertical. -/
theorem toFun_of_notMem_Ioo (γ : SlabTangle n h) (i : Fin n) {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    γ.toFun i t = !₂[(i : ℝ) + 1, 0, t] := by
  obtain ⟨δ, hδ, hv⟩ := γ.vertical
  refine hv i t ?_
  simp only [mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with ht | ht
  · exact .inl (ht.trans_lt hδ)
  · exact .inr (by linarith)

/-- A tangle misses the fixed lines at every parameter. -/
theorem notMem_fixedLines (γ : SlabTangle n h) (i : Fin n) (t : ℝ) :
    γ.toFun i t ∉ fixedLines n h := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact γ.avoids i t ht
  · rw [γ.toFun_of_notMem_Ioo i fun h => ht (Ioo_subset_Icc_self h)]
    exact vertical_notMem_fixedLines i t

/-- A point of a tangle is in the open slab exactly for the parameters in the open interval. -/
theorem toFun_two_mem_Ioo_iff (γ : SlabTangle n h) (i : Fin n) (t : ℝ) :
    γ.toFun i t 2 ∈ Ioo (0 : ℝ) 1 ↔ t ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨fun hm => by_contra fun ht => ?_, γ.mem_slab i t⟩
  rw [γ.toFun_of_notMem_Ioo i ht] at hm
  exact ht (by simpa using hm)

/-- The arcs are injective at all parameters. -/
theorem eq_of_toFun_eq (γ : SlabTangle n h) {i j : Fin n} {s t : ℝ}
    (he : γ.toFun i s = γ.toFun j t) : i = j ∧ s = t := by
  by_cases hs : s ∈ Ioo (0 : ℝ) 1
  · have ht : t ∈ Ioo (0 : ℝ) 1 := (γ.toFun_two_mem_Ioo_iff j t).1 (he ▸ γ.mem_slab i s hs)
    exact γ.injective i j s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht) he
  · have ht : t ∉ Ioo (0 : ℝ) 1 := fun ht =>
      hs ((γ.toFun_two_mem_Ioo_iff i s).1 (he.symm ▸ γ.mem_slab j t ht))
    rw [γ.toFun_of_notMem_Ioo i hs, γ.toFun_of_notMem_Ioo j ht] at he
    have h0 := congrArg (fun x : V => x 0) he
    have h2 := congrArg (fun x : V => x 2) he
    simp at h0 h2
    exact ⟨Fin.ext h0, h2⟩

/-- The velocity of an arc never vanishes. -/
theorem deriv_ne_zero' (γ : SlabTangle n h) (i : Fin n) (t : ℝ) : deriv (γ.toFun i) t ≠ 0 := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact γ.deriv_ne_zero i t ht
  have hev : γ.toFun i =ᶠ[𝓝 t] (straight n h).toFun i := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with u hu
    exact γ.toFun_of_notMem_Ioo i fun h => hu (Ioo_subset_Icc_self h)
  rw [hev.deriv_eq]
  intro hd
  have h2 := hasDerivAt_coord ((straight n h).smooth i |>.differentiable (by simp) t).hasDerivAt 2
  rw [hd] at h2
  exact one_ne_zero ((hasDerivAt_id' t).unique (by simpa using h2))

/-! ### Squeezing -/

/-- The arc `f` squeezed into the heights from `c` to `c + r`. -/
def squeezeArc (c r : ℝ) (f : ℝ → V) (t : ℝ) : V :=
  !₂[f ((t - c) / r) 0, f ((t - c) / r) 1, r * f ((t - c) / r) 2 + c]

/-- Squeezing a vertical point gives the vertical point at the height of the parameter. -/
theorem squeezeArc_of_vertical {c r : ℝ} (hr : r ≠ 0) {f : ℝ → V} {a t : ℝ}
    (hf : f ((t - c) / r) = !₂[a, 0, (t - c) / r]) : squeezeArc c r f t = !₂[a, 0, t] := by
  ext j
  fin_cases j <;> simp [squeezeArc, hf]
  field_simp
  ring

/-- Outside the band a squeezed arc of a tangle is vertical. -/
theorem squeezeArc_of_notMem (γ : SlabTangle n h) {c r : ℝ} (hr : 0 < r) (i : Fin n) {t : ℝ}
    (ht : t ∉ Ioo c (c + r)) : squeezeArc c r (γ.toFun i) t = !₂[(i : ℝ) + 1, 0, t] := by
  refine squeezeArc_of_vertical hr.ne' (γ.toFun_of_notMem_Ioo i fun hm => ht ?_)
  obtain ⟨h1, h2⟩ := hm
  rw [lt_div_iff₀ hr] at h1
  rw [div_lt_iff₀ hr] at h2
  exact ⟨by linarith, by linarith⟩

/-- Squeezed arcs depend smoothly on the band and the arc. -/
theorem contDiff_squeezeArc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c r t : E → ℝ} (hc : ContDiff ℝ ∞ c) (hr : ContDiff ℝ ∞ r) (hr0 : ∀ x, r x ≠ 0)
    (ht : ContDiff ℝ ∞ t) {f : E → ℝ → V} (hf : ContDiff ℝ ∞ fun q : E × ℝ => f q.1 q.2) :
    ContDiff ℝ ∞ fun x => squeezeArc (c x) (r x) (f x) (t x) := by
  have harg : ContDiff ℝ ∞ fun x => (t x - c x) / r x := (ht.sub hc).div hr hr0
  have hg : ContDiff ℝ ∞ fun x => f x ((t x - c x) / r x) :=
    hf.comp (contDiff_id.prodMk harg)
  have hj : ∀ j : Fin 3, ContDiff ℝ ∞ fun x => f x ((t x - c x) / r x) j :=
    contDiff_euclidean.1 hg
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [squeezeArc]
  exacts [hj 0, hj 1, (hr.mul (hj 2)).add hc]

/-- A tangle squeezed into a band of heights inside the slab. -/
def squeezeTangle (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r) (hcr : c + r ≤ 1) (γ : SlabTangle n h) :
    SlabTangle n h where
  toFun i := squeezeArc c r (γ.toFun i)
  smooth i := contDiff_squeezeArc contDiff_const contDiff_const (fun _ => hr.ne') contDiff_id
    ((γ.smooth i).comp contDiff_snd)
  deriv_ne_zero i t _ := by
    intro hd
    have hγ := ((γ.smooth i).differentiable (by simp) ((t - c) / r)).hasDerivAt
    have hs : HasDerivAt (fun u => γ.toFun i ((u - c) / r))
        ((1 / r) • deriv (γ.toFun i) ((t - c) / r)) t := by
      have h1 : HasDerivAt (fun u => (u - c) / r) (1 / r) t :=
        ((hasDerivAt_id t).sub_const c).div_const r
      exact hγ.scomp t h1
    have hq : HasDerivAt (squeezeArc c r (γ.toFun i))
        (deriv (squeezeArc c r (γ.toFun i)) t) t :=
      ((contDiff_squeezeArc contDiff_const contDiff_const (fun _ => hr.ne') contDiff_id
        ((γ.smooth i).comp contDiff_snd)).differentiable (by simp) t).hasDerivAt
    rw [hd] at hq
    have hr' : 1 / r ≠ 0 := one_div_ne_zero hr.ne'
    have e0 := (hasDerivAt_coord hs 0).unique (by simpa [squeezeArc] using hasDerivAt_coord hq 0)
    have e1 := (hasDerivAt_coord hs 1).unique (by simpa [squeezeArc] using hasDerivAt_coord hq 1)
    have e2 := (((hasDerivAt_coord hs 2).const_mul r).add_const c).unique
      (by simpa [squeezeArc] using hasDerivAt_coord hq 2)
    refine γ.deriv_ne_zero' i ((t - c) / r) (PiLp.ext fun j => ?_)
    fin_cases j <;> simp [hr.ne'] at e0 e1 e2 ⊢ <;> assumption
  vertical := by
    obtain ⟨δ, hδ, hv⟩ := γ.vertical
    refine ⟨r * δ, mul_pos hr hδ, fun i t ht => squeezeArc_of_vertical hr.ne' (hv i _ ?_)⟩
    rcases ht with ht | ht
    · exact .inl ((div_lt_iff₀ hr).2 (by linarith))
    · exact .inr ((lt_div_iff₀ hr).2 (by nlinarith))
  mem_slab i t ht := by
    by_cases hb : t ∈ Ioo c (c + r)
    · have hm := γ.mem_slab i ((t - c) / r)
        ⟨div_pos (by linarith [hb.1]) hr, (div_lt_one hr).2 (by linarith [hb.2])⟩
      simp [squeezeArc]
      constructor <;> nlinarith [hm.1, hm.2]
    · simpa [squeezeArc_of_notMem γ hr i hb] using ht
  injective i j s _ t _ he := by
    have h0 := congrArg (fun x : V => x 0) he
    have h1 := congrArg (fun x : V => x 1) he
    have h2 := congrArg (fun x : V => x 2) he
    simp [squeezeArc, hr.ne'] at h0 h1 h2
    obtain ⟨hij, hst⟩ := γ.eq_of_toFun_eq (i := i) (j := j) (s := (s - c) / r)
      (t := (t - c) / r) (PiLp.ext fun k => by fin_cases k <;> assumption)
    exact ⟨hij, by rwa [div_left_inj' hr.ne', sub_left_inj] at hst⟩
  avoids i t _ := by
    rintro ⟨k, hk0, hk1⟩
    exact γ.notMem_fixedLines i ((t - c) / r)
      ⟨k, by simpa [squeezeArc] using hk0, by simpa [squeezeArc] using hk1⟩

@[simp] theorem squeezeTangle_toFun {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hcr : c + r ≤ 1)
    (γ : SlabTangle n h) (i : Fin n) (t : ℝ) :
    (squeezeTangle c r hc hr hcr γ).toFun i t = squeezeArc c r (γ.toFun i) t := rfl

/-! ### Stacking at a level -/

/-- The arc `g` squeezed below the level `c` and `f` squeezed above it. -/
def stackAtArc (c : ℝ) (f g : ℝ → V) (t : ℝ) : V :=
  if t < c then squeezeArc 0 c g t else squeezeArc c (1 - c) f t

/-- Near the level both squeezed arcs of two tangles are vertical. -/
theorem eventually_stackAt_vertical {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (γ γ' : SlabTangle n h)
    (i : Fin n) : ∀ᶠ t in 𝓝 c, squeezeArc 0 c (γ'.toFun i) t = !₂[(i : ℝ) + 1, 0, t] ∧
      squeezeArc c (1 - c) (γ.toFun i) t = !₂[(i : ℝ) + 1, 0, t] := by
  obtain ⟨δ, hδ, hv⟩ := γ.vertical
  obtain ⟨δ', hδ', hv'⟩ := γ'.vertical
  have hc1 : 0 < 1 - c := by linarith [hc.2]
  filter_upwards [Ioo_mem_nhds (a := c - c * δ') (b := c + (1 - c) * δ)
    (by nlinarith [hc.1]) (by nlinarith)] with t ht
  refine ⟨squeezeArc_of_vertical hc.1.ne' (hv' i _ (.inr ?_)),
    squeezeArc_of_vertical hc1.ne' (hv i _ (.inl ?_))⟩
  · rw [lt_div_iff₀ hc.1]
    nlinarith [ht.1]
  · rw [div_lt_iff₀ hc1]
    nlinarith [ht.2]

/-- Near every parameter a stacked arc is one of the two squeezed arcs. -/
theorem eventually_stackAtArc_eq {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (γ γ' : SlabTangle n h)
    (i : Fin n) (t : ℝ) :
    (stackAtArc c (γ.toFun i) (γ'.toFun i) =ᶠ[𝓝 t] squeezeArc 0 c (γ'.toFun i)) ∨
      stackAtArc c (γ.toFun i) (γ'.toFun i) =ᶠ[𝓝 t] squeezeArc c (1 - c) (γ.toFun i) := by
  rcases lt_trichotomy t c with ht | rfl | ht
  · refine .inl ?_
    filter_upwards [eventually_lt_nhds ht] with u hu
    simp [stackAtArc, hu]
  · refine .inl ?_
    filter_upwards [eventually_stackAt_vertical hc γ γ' i] with u hu
    unfold stackAtArc
    split_ifs
    · rfl
    · rw [hu.1, hu.2]
  · refine .inr ?_
    filter_upwards [eventually_gt_nhds ht] with u hu
    simp [stackAtArc, not_lt.2 hu.le]

/-- `γ` above `γ'`, meeting at the height `c`. -/
def stackAt (c : ℝ) (hc : c ∈ Ioo (0 : ℝ) 1) (γ γ' : SlabTangle n h) : SlabTangle n h where
  toFun i := stackAtArc c (γ.toFun i) (γ'.toFun i)
  smooth i := contDiff_iff_contDiffAt.2 fun t => by
    rcases eventually_stackAtArc_eq hc γ γ' i t with he | he
    · exact ((squeezeTangle 0 c le_rfl hc.1 (by linarith [hc.2]) γ').smooth i).contDiffAt
        |>.congr_of_eventuallyEq he
    · exact ((squeezeTangle c (1 - c) hc.1.le (by linarith [hc.2]) (by linarith) γ).smooth i)
        |>.contDiffAt.congr_of_eventuallyEq he
  deriv_ne_zero i t ht := by
    rcases eventually_stackAtArc_eq hc γ γ' i t with he | he <;> rw [he.deriv_eq]
    · exact (squeezeTangle 0 c le_rfl hc.1 (by linarith [hc.2]) γ').deriv_ne_zero i t ht
    · exact (squeezeTangle c (1 - c) hc.1.le (by linarith [hc.2]) (by linarith) γ).deriv_ne_zero
        i t ht
  vertical := by
    obtain ⟨δ, hδ, hv⟩ := (squeezeTangle 0 c le_rfl hc.1 (by linarith [hc.2]) γ').vertical
    obtain ⟨δ', hδ', hv'⟩ :=
      (squeezeTangle c (1 - c) hc.1.le (by linarith [hc.2]) (by linarith) γ).vertical
    refine ⟨min (min δ δ') (min c (1 - c)),
      lt_min (lt_min hδ hδ') (lt_min hc.1 (by linarith [hc.2])), fun i t ht => ?_⟩
    have m1 := min_le_left (min δ δ') (min c (1 - c))
    have m2 := min_le_right (min δ δ') (min c (1 - c))
    rcases ht with ht | ht
    · rw [stackAtArc, if_pos (by linarith [min_le_left c (1 - c)])]
      exact hv i t (.inl (by linarith [min_le_left δ δ']))
    · rw [stackAtArc, if_neg (by linarith [min_le_right c (1 - c)])]
      exact hv' i t (.inr (by linarith [min_le_right δ δ']))
  mem_slab i t ht := by
    unfold stackAtArc
    split_ifs
    · exact (squeezeTangle 0 c le_rfl hc.1 (by linarith [hc.2]) γ').mem_slab i t ht
    · exact (squeezeTangle c (1 - c) hc.1.le (by linarith [hc.2]) (by linarith) γ).mem_slab i t ht
  injective i j s hs t ht he := by
    have hc1 : 0 < 1 - c := by linarith [hc.2]
    have hlo : ∀ k u, u < c → squeezeArc 0 c (γ'.toFun k) u 2 < c := fun k u hu => by
      by_cases hb : u ∈ Ioo (0 : ℝ) (0 + c)
      · have hm := γ'.mem_slab k ((u - 0) / c)
          ⟨div_pos (by linarith [hb.1]) hc.1, (div_lt_one hc.1).2 (by linarith [hb.2])⟩
        simp [squeezeArc] at hm ⊢
        nlinarith [hm.2, hc.1]
      · simpa [squeezeArc_of_notMem γ' hc.1 k hb] using hu
    have hhi : ∀ k u, c ≤ u → c ≤ squeezeArc c (1 - c) (γ.toFun k) u 2 := fun k u hu => by
      by_cases hb : u ∈ Ioo c (c + (1 - c))
      · have hm := γ.mem_slab k ((u - c) / (1 - c))
          ⟨div_pos (by linarith [hb.1]) hc1, (div_lt_one hc1).2 (by linarith [hb.2])⟩
        simp [squeezeArc]
        nlinarith [hm.1]
      · simpa [squeezeArc_of_notMem γ hc1 k hb] using hu
    unfold stackAtArc at he
    split_ifs at he with h1 h2
    · exact (squeezeTangle 0 c le_rfl hc.1 (by linarith) γ').injective i j s hs t ht he
    · exact absurd (congrArg (fun x : V => x 2) he)
        (ne_of_lt ((hlo i s h1).trans_le (hhi j t (not_lt.1 h2))))
    · exact absurd (congrArg (fun x : V => x 2) he).symm
        (ne_of_lt ((hlo j t ‹_›).trans_le (hhi i s (not_lt.1 h1))))
    · exact (squeezeTangle c (1 - c) hc.1.le hc1 (by linarith) γ).injective i j s hs t ht he
  avoids i t ht := by
    unfold stackAtArc
    split_ifs
    · exact (squeezeTangle 0 c le_rfl hc.1 (by linarith [hc.2]) γ').avoids i t ht
    · exact (squeezeTangle c (1 - c) hc.1.le (by linarith [hc.2]) (by linarith) γ).avoids i t ht

@[simp] theorem stackAt_toFun {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (γ γ' : SlabTangle n h) (i : Fin n)
    (t : ℝ) : (stackAt c hc γ γ').toFun i t = stackAtArc c (γ.toFun i) (γ'.toFun i) t := rfl

/-- The level one half. -/
theorem half_mem_Ioo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- `γ` stacked on `γ'`. -/
def stackOn (γ γ' : SlabTangle n h) : SlabTangle n h := stackAt (1 / 2) half_mem_Ioo γ γ'

/-- An arc of a stack is the union of the squeezed arcs. -/
theorem image_stackAt {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (γ γ' : SlabTangle n h) (i : Fin n) :
    (stackAt c hc γ γ').toFun i '' Icc 0 1 =
      squeezeArc c (1 - c) (γ.toFun i) '' Icc c 1 ∪
        squeezeArc 0 c (γ'.toFun i) '' Icc 0 c := by
  have hc1 : 0 < 1 - c := by linarith [hc.2]
  have hcc : squeezeArc 0 c (γ'.toFun i) c = squeezeArc c (1 - c) (γ.toFun i) c := by
    rw [squeezeArc_of_notMem γ' hc.1 i (by simp), squeezeArc_of_notMem γ hc1 i (by simp)]
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨t, ht, rfl⟩
    rcases lt_or_ge t c with h1 | h1
    · exact .inr ⟨t, ⟨ht.1, h1.le⟩, by simp [stackAtArc, h1]⟩
    · exact .inl ⟨t, ⟨h1, ht.2⟩, by simp [stackAtArc, not_lt.2 h1]⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ⟨hc.1.le.trans ht.1, ht.2⟩, by simp [stackAtArc, not_lt.2 ht.1]⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨t, ⟨ht.1, ht.2.trans hc.2.le⟩, ?_⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · subst h1
      simp [stackAtArc, hcc]
    · simp [stackAtArc, h1]

/-! ### Stacking and isotopy -/

/-- Tangles of smooth families, uniformly vertical near the ends and stacked at a smoothly
moving level, form a smooth family that is uniformly vertical near the ends. -/
theorem stackAt_family {Ψ Φ : ℝ → SlabTangle n h} {c : ℝ → ℝ}
    (hc : ∀ u, c u ∈ Ioo (0 : ℝ) 1) (hcs : ContDiff ℝ ∞ c) {m : ℝ} (hm : 0 < m)
    (hcm : ∀ u, m ≤ c u ∧ c u ≤ 1 - m)
    (hΨ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2)
    (hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (Φ q.1).toFun i q.2) {δ : ℝ} (hδ : 0 < δ)
    (hΨv : ∀ u i t, t < δ ∨ 1 - δ < t → (Ψ u).toFun i t = !₂[(i : ℝ) + 1, 0, t])
    (hΦv : ∀ u i t, t < δ ∨ 1 - δ < t → (Φ u).toFun i t = !₂[(i : ℝ) + 1, 0, t]) :
    (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        (stackAt (c q.1) (hc q.1) (Ψ q.1) (Φ q.1)).toFun i q.2) ∧
      ∃ ε > (0 : ℝ), ∀ u i t, t < ε ∨ 1 - ε < t →
        (stackAt (c u) (hc u) (Ψ u) (Φ u)).toFun i t = !₂[(i : ℝ) + 1, 0, t] := by
  refine ⟨fun i => ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun q => ?_
    have hlo : ContDiff ℝ ∞ fun r : ℝ × ℝ =>
        squeezeArc 0 (c r.1) ((Φ r.1).toFun i) r.2 :=
      contDiff_squeezeArc contDiff_const (hcs.comp contDiff_fst) (fun r => (hc r.1).1.ne')
        contDiff_snd (f := fun r s => (Φ r.1).toFun i s)
        ((hΦ i).comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2))
          ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
    have hhi : ContDiff ℝ ∞ fun r : ℝ × ℝ =>
        squeezeArc (c r.1) (1 - c r.1) ((Ψ r.1).toFun i) r.2 :=
      contDiff_squeezeArc (hcs.comp contDiff_fst) (contDiff_const.sub (hcs.comp contDiff_fst))
        (fun r => ne_of_gt (show 0 < 1 - c r.1 by linarith [(hc r.1).2])) contDiff_snd
        (f := fun r s => (Ψ r.1).toFun i s)
        ((hΨ i).comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2))
          ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
    have hcont : Continuous fun r : ℝ × ℝ => r.2 - c r.1 :=
      continuous_snd.sub (hcs.continuous.comp continuous_fst)
    rcases lt_trichotomy (q.2 - c q.1) 0 with hq | hq | hq
    · refine hlo.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hcont.continuousAt.eventually (eventually_lt_nhds hq)] with r hr
      simp [stackAtArc, show r.2 < c r.1 by linarith]
    · refine hlo.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hcont.continuousAt.eventually (Ioo_mem_nhds
        (show -(m * δ) < q.2 - c q.1 by rw [hq]; nlinarith)
        (show q.2 - c q.1 < m * δ by rw [hq]; nlinarith))] with r hr
      simp only [stackAt_toFun, stackAtArc]
      split_ifs with h1
      · rfl
      · have e1 := squeezeArc_of_vertical (t := r.2) (hc r.1).1.ne' (hΦv r.1 i ((r.2 - 0) / c r.1)
          (.inr (by rw [lt_div_iff₀ (hc r.1).1]; nlinarith [(hcm r.1).1])))
        have h1c : 0 < 1 - c r.1 := by linarith [(hc r.1).2]
        have e2 := squeezeArc_of_vertical (t := r.2) h1c.ne'
          (hΨv r.1 i ((r.2 - c r.1) / (1 - c r.1))
            (.inl (by rw [div_lt_iff₀ h1c]; nlinarith [hr.2, (hcm r.1).2])))
        rw [e1, e2]
    · refine hhi.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hcont.continuousAt.eventually (eventually_gt_nhds hq)] with r hr
      simp [stackAtArc, show ¬ r.2 < c r.1 by linarith]
  · refine ⟨min (m * δ) m, lt_min (mul_pos hm hδ) hm, fun u i t ht => ?_⟩
    have m1 := min_le_left (m * δ) m
    have m2 := min_le_right (m * δ) m
    have h1c : 0 < 1 - c u := by linarith [(hc u).2]
    rcases ht with ht | ht
    · simp only [stackAt_toFun, stackAtArc, if_pos (show t < c u by linarith [(hcm u).1])]
      refine squeezeArc_of_vertical (hc u).1.ne' (hΦv u i _ (.inl ?_))
      rw [div_lt_iff₀ (hc u).1]
      nlinarith [(hcm u).1]
    · simp only [stackAt_toFun, stackAtArc, if_neg (show ¬ t < c u by linarith [(hcm u).2])]
      refine squeezeArc_of_vertical h1c.ne' (hΨv u i _ (.inr ?_))
      rw [lt_div_iff₀ h1c]
      nlinarith [(hcm u).2]

/-- Isotopic tangles stack to isotopic tangles. -/
theorem IsIsotopic.stackOn {γ γ' δ δ' : SlabTangle n h} (hγ : γ.IsIsotopic γ')
    (hδ : δ.IsIsotopic δ') : (γ.stackOn δ).IsIsotopic (γ'.stackOn δ') := by
  obtain ⟨Ψ, hΨ, ⟨a, ha, hΨv⟩, hΨe⟩ := hγ.joined
  obtain ⟨Φ, hΦ, ⟨b, hb, hΦv⟩, hΦe⟩ := hδ.joined
  obtain ⟨hΩ, hΩv⟩ := stackAt_family (c := fun _ => 1 / 2)
    (fun _ => half_mem_Ioo) contDiff_const (m := 1 / 2) (by norm_num) (fun _ => by norm_num)
    hΨ hΦ (lt_min ha hb)
    (fun u i t ht => hΨv u i t (ht.imp (fun h => h.trans_le (min_le_left _ _))
      fun h => by linarith [min_le_left a b]))
    (fun u i t ht => hΦv u i t (ht.imp (fun h => h.trans_le (min_le_right _ _))
      fun h => by linarith [min_le_right a b]))
  refine .rel _ _ ⟨_, hΩ, hΩv, fun i t _ => ⟨?_, ?_⟩⟩
  · simp [SlabTangle.stackOn, funext (toFun_eq_of_eqOn (fun i t ht => (hΨe i t ht).1) i),
      funext (toFun_eq_of_eqOn (fun i t ht => (hΦe i t ht).1) i)]
  · simp [SlabTangle.stackOn, funext (toFun_eq_of_eqOn (fun i t ht => (hΨe i t ht).2) i),
      funext (toFun_eq_of_eqOn (fun i t ht => (hΦe i t ht).2) i)]

/-! ### Units and associativity -/

/-- A straight tangle squeezes to a straight tangle. -/
theorem squeezeArc_straight {c r : ℝ} (hr : r ≠ 0) (i : Fin n) (t : ℝ) :
    squeezeArc c r ((straight n h).toFun i) t = !₂[(i : ℝ) + 1, 0, t] :=
  squeezeArc_of_vertical hr rfl

/-- A tangle squeezed into a band inside the slab is isotopic to the tangle. -/
theorem squeezeTangle_isIsotopic {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hcr : c + r ≤ 1)
    (γ : SlabTangle n h) : (squeezeTangle c r hc hr hcr γ).IsIsotopic γ := by
  obtain ⟨δ, hδ, hv⟩ := γ.vertical
  set f : ℝ → ℝ := fun u => Real.smoothTransition u
  have hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hr1 : r ≤ 1 := by linarith
  set c' : ℝ → ℝ := fun u => (1 - f u) * c
  set r' : ℝ → ℝ := fun u => (1 - f u) * r + f u
  have hc' : ∀ u, 0 ≤ c' u := fun u => mul_nonneg (by linarith [(hf u).2]) hc
  have hr' : ∀ u, r ≤ r' u := fun u => by
    show r ≤ (1 - f u) * r + f u
    nlinarith [(hf u).1]
  have hcr' : ∀ u, c' u + r' u ≤ 1 := fun u => by
    show (1 - f u) * c + ((1 - f u) * r + f u) ≤ 1
    nlinarith [(hf u).2]
  have hfs : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff
  refine .rel _ _ ⟨fun u => squeezeTangle (c' u) (r' u) (hc' u) (hr.trans_le (hr' u)) (hcr' u) γ,
    fun i => ?_, ⟨r * δ, mul_pos hr hδ, fun u i t ht => ?_⟩, fun i t _ => ⟨?_, ?_⟩⟩
  · have hfu : ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.1 := hfs.comp contDiff_fst
    exact contDiff_squeezeArc ((contDiff_const.sub hfu).mul contDiff_const)
      (((contDiff_const.sub hfu).mul contDiff_const).add hfu)
      (fun q => (hr.trans_le (hr' q.1)).ne') contDiff_snd ((γ.smooth i).comp contDiff_snd)
  · have hru := hr.trans_le (hr' u)
    refine squeezeArc_of_vertical hru.ne' (hv i _ ?_)
    rcases ht with ht | ht
    · refine .inl ((div_lt_iff₀ hru).2 ?_)
      nlinarith [hc' u, hr' u]
    · refine .inr ((lt_div_iff₀ hru).2 ?_)
      nlinarith [hcr' u, hr' u]
  · simp [c', r', f, Real.smoothTransition.zero]
  · simp [c', r', f, Real.smoothTransition.one, squeezeArc]
    ext j
    fin_cases j <;> simp

/-- The straight tangle is a unit below, up to isotopy. -/
theorem stackOn_straight (γ : SlabTangle n h) : (γ.stackOn (straight n h)).IsIsotopic γ := by
  have hs := squeezeTangle_isIsotopic (c := 1 / 2) (r := 1 - 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) γ
  refine .trans _ _ _ (isIsotopic_of_image_eq fun i => ?_) hs
  refine image_congr fun t _ => ?_
  simp only [stackOn, stackAt_toFun, squeezeTangle_toFun, stackAtArc]
  split_ifs with h1
  · rw [squeezeArc_straight (by norm_num),
      squeezeArc_of_notMem γ (by norm_num) i (fun hm => by linarith [hm.1])]
  · rfl

/-- The straight tangle is a unit above, up to isotopy. -/
theorem straight_stackOn (γ : SlabTangle n h) : ((straight n h).stackOn γ).IsIsotopic γ := by
  have hs := squeezeTangle_isIsotopic (c := 0) (r := 1 / 2) le_rfl (by norm_num)
    (by norm_num) γ
  refine .trans _ _ _ (isIsotopic_of_image_eq fun i => ?_) hs
  refine image_congr fun t _ => ?_
  simp only [stackOn, stackAt_toFun, squeezeTangle_toFun, stackAtArc]
  split_ifs with h1
  · rfl
  · rw [squeezeArc_straight (by norm_num),
      squeezeArc_of_notMem γ (by norm_num) i (fun hm => h1 (by linarith [hm.2]))]

/-- Squeezing twice is squeezing once. -/
theorem squeezeArc_squeezeArc {c r c' r' : ℝ} (hr : r ≠ 0) (f : ℝ → V) (t : ℝ) :
    squeezeArc c r (squeezeArc c' r' f) t = squeezeArc (c + r * c') (r * r') f t := by
  have e : ((t - c) / r - c') / r' = (t - (c + r * c')) / (r * r') := by
    rw [div_sub' hr, div_div]
    ring_nf
  ext j
  fin_cases j <;> simp [squeezeArc, e]
  ring

/-- A squeezed stack consists of two squeezed arcs. -/
theorem squeezeArc_stackAtArc {c r p : ℝ} (hr : r ≠ 0) (f g : ℝ → V) (t : ℝ) :
    squeezeArc c r (stackAtArc p f g) t = if (t - c) / r < p then squeezeArc c (r * p) g t
      else squeezeArc (c + r * p) (r * (1 - p)) f t := by
  split_ifs with h1
  · rw [show squeezeArc c (r * p) g t = squeezeArc c r (squeezeArc 0 p g) t by
      rw [squeezeArc_squeezeArc hr, mul_zero, add_zero]]
    simp [squeezeArc, stackAtArc, h1]
  · rw [show squeezeArc (c + r * p) (r * (1 - p)) f t =
      squeezeArc c r (squeezeArc p (1 - p) f) t by rw [squeezeArc_squeezeArc hr]]
    simp [squeezeArc, stackAtArc, h1]

/-- Stacking is associative up to isotopy. -/
theorem stackOn_assoc (a b d : SlabTangle n h) :
    ((a.stackOn b).stackOn d).IsIsotopic (a.stackOn (b.stackOn d)) := by
  obtain ⟨δa, hδa, hva⟩ := a.vertical
  obtain ⟨δb, hδb, hvb⟩ := b.vertical
  obtain ⟨δd, hδd, hvd⟩ := d.vertical
  -- the two levels move from three quarters and one half to one half and one quarter
  set f : ℝ → ℝ := fun u => Real.smoothTransition u
  have hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hfs : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff
  set q : ℝ → ℝ := fun u => 3 / 4 - f u / 4
  set p : ℝ → ℝ := fun u => (2 - f u) / (3 - f u)
  have hq : ∀ u, q u ∈ Ioo (0 : ℝ) 1 := fun u =>
    ⟨show (0 : ℝ) < 3 / 4 - f u / 4 by linarith [(hf u).2],
      show 3 / 4 - f u / 4 < 1 by linarith [(hf u).1]⟩
  have hp' : ∀ u, 1 / 3 ≤ p u ∧ p u ≤ 1 - 1 / 3 := fun u => by
    have h3 : 0 < 3 - f u := by linarith [(hf u).2]
    exact ⟨(le_div_iff₀ h3).2 (by linarith [(hf u).2]), (div_le_iff₀ h3).2
      (by linarith [(hf u).1])⟩
  have hp : ∀ u, p u ∈ Ioo (0 : ℝ) 1 := fun u =>
    ⟨by linarith [(hp' u).1], by linarith [(hp' u).2]⟩
  have hps : ContDiff ℝ ∞ p :=
    (contDiff_const.sub hfs).div (contDiff_const.sub hfs) fun u => by
      linarith [(hf u).2]
  obtain ⟨hΩ, ε, hε, hΩv⟩ := stackAt_family (Ψ := fun _ => b) (Φ := fun _ => d)
    hp hps (m := 1 / 3) (by norm_num) hp' (fun i => (b.smooth i).comp contDiff_snd)
    (fun i => (d.smooth i).comp contDiff_snd) (lt_min hδb hδd)
    (fun u i t ht => hvb i t (ht.imp (fun h => h.trans_le (min_le_left _ _))
      fun h => by linarith [min_le_left δb δd]))
    (fun u i t ht => hvd i t (ht.imp (fun h => h.trans_le (min_le_right _ _))
      fun h => by linarith [min_le_right δb δd]))
  obtain ⟨hΘ, hΘv⟩ := stackAt_family (Ψ := fun _ => a)
    (Φ := fun u => stackAt (p u) (hp u) b d) hq
    (contDiff_const.sub (hfs.div_const _)) (m := 1 / 4) (by norm_num)
    (fun u => ⟨show (1 : ℝ) / 4 ≤ 3 / 4 - f u / 4 by linarith [(hf u).2],
      show 3 / 4 - f u / 4 ≤ 1 - 1 / 4 by linarith [(hf u).1]⟩)
    (fun i => (a.smooth i).comp contDiff_snd) hΩ (lt_min hδa hε)
    (fun u i t ht => hva i t (ht.imp (fun h => h.trans_le (min_le_left _ _))
      fun h => by linarith [min_le_left δa ε]))
    fun u i t ht => hΩv u i t (ht.imp (fun h => h.trans_le (min_le_right _ _))
      fun h => by linarith [min_le_right δa ε])
  have houter : Joined (stackAt (q 0) (hq 0) a (stackAt (p 0) (hp 0) b d))
      (stackAt (q 1) (hq 1) a (stackAt (p 1) (hp 1) b d)) :=
    ⟨_, hΘ, hΘv, fun i t _ => ⟨rfl, rfl⟩⟩
  refine .trans _ _ _ (isIsotopic_of_image_eq fun i => image_congr fun t _ => ?_)
    (.trans _ _ _ (.rel _ _ houter) (isIsotopic_of_image_eq fun i => image_congr fun t _ => ?_))
  · have e0 : q 0 = 3 / 4 := by simp [q, f, Real.smoothTransition.zero]
    have e1 : p 0 = 2 / 3 := by simp [p, f, Real.smoothTransition.zero]
    simp only [stackOn, stackAt_toFun, e0, e1]
    symm
    change stackAtArc (1 / 2) (stackAtArc (1 / 2) (a.toFun i) (b.toFun i)) (d.toFun i) t =
      stackAtArc (3 / 4) (a.toFun i) (stackAtArc (2 / 3) (b.toFun i) (d.toFun i)) t
    conv_lhs => rw [stackAtArc]
    conv_rhs => rw [stackAtArc]
    rw [squeezeArc_stackAtArc (by norm_num), squeezeArc_stackAtArc (by norm_num)]
    by_cases h1 : t < 1 / 2
    · rw [if_pos h1, if_pos (show t < 3 / 4 by linarith),
        if_pos (show (t - 0) / (3 / 4) < 2 / 3 by linarith)]
      norm_num
    · by_cases h2 : t < 3 / 4
      · rw [if_neg h1, if_pos h2,
          if_pos (show (t - 1 / 2) / (1 - 1 / 2) < 1 / 2 by norm_num; linarith),
          if_neg (show ¬ (t - 0) / (3 / 4) < 2 / 3 by linarith)]
        norm_num
      · rw [if_neg h1, if_neg h2,
          if_neg (show ¬ (t - 1 / 2) / (1 - 1 / 2) < 1 / 2 by norm_num; linarith)]
        norm_num
  · have e0 : q 1 = 1 / 2 := by simp [q, f, Real.smoothTransition.one]; norm_num
    have e1 : p 1 = 1 / 2 := by simp [p, f, Real.smoothTransition.one]; norm_num
    simp [stackOn, e0, e1]

/-! ### Stacking and congruence -/

/-- A stacked arc's points are the images of the arcs under the two changes of height. -/
theorem image_stackOn (γ γ' : SlabTangle n h) (i : Fin n) :
    (γ.stackOn γ').toFun i '' Icc 0 1 =
      heightMap (1 / 2) (1 / 2) (by norm_num) '' (γ.toFun i '' Icc 0 1) ∪
        heightMap (1 / 2) 0 (by norm_num) '' (γ'.toFun i '' Icc 0 1) := by
  rw [stackOn, image_stackAt]
  simp only [image_image, heightMap_apply]
  congr 1
  · rw [show Icc (1 / 2 : ℝ) 1 = (fun s : ℝ => 1 / 2 * s + 1 / 2) '' Icc 0 1 by
      rw [image_affine_Icc' (by norm_num)]; norm_num, image_image]
    refine image_congr fun s _ => ?_
    simp [squeezeArc]
    norm_num
  · rw [show Icc (0 : ℝ) (1 / 2) = (fun s : ℝ => 1 / 2 * s + 0) '' Icc 0 1 by
      rw [image_affine_Icc' (by norm_num)]; norm_num, image_image]
    refine image_congr fun s _ => ?_
    simp [squeezeArc]
    ring_nf
    simp

/-- A box in the slab, moved into a band of heights, is a box that misses the other band. -/
theorem IsInserted.heightMap_union {N : ℕ} {e : V → V} {obst : Finset (Fin N)}
    {X : Fin N → Set V} {γ γ' : SlabTangle n h} (hI : IsInserted e obst X γ γ')
    {r c r' c' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hc : 0 ≤ c) (hcr : c + r ≤ 1)
    (hdis : c' + r' ≤ c ∨ c + r ≤ c') (δ : SlabTangle n h) {Γ Γ' : SlabTangle n h}
    (hΓ : ∀ i, Γ.toFun i '' Icc 0 1 = heightMap r c hr.ne' '' (γ.toFun i '' Icc 0 1) ∪
      heightMap r' c' hr'.ne' '' (δ.toFun i '' Icc 0 1))
    (hΓ' : ∀ i, Γ'.toFun i '' Icc 0 1 = heightMap r c hr.ne' '' (γ'.toFun i '' Icc 0 1) ∪
      heightMap r' c' hr'.ne' '' (δ.toFun i '' Icc 0 1)) :
    IsInserted (heightMap r c hr.ne' ∘ e) obst X Γ Γ' := by
  obtain ⟨he, hslab, hfix, himg, himg', hag⟩ := hI
  set U := heightMap r c hr.ne'
  set L := heightMap r' c' hr'.ne'
  have hmiss : ∀ i, Disjoint (L '' (δ.toFun i '' Icc 0 1)) (U '' (e '' slotBox N)) := by
    refine fun i => disjoint_left.2 ?_
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ ⟨_, ⟨x, hx, rfl⟩, he'⟩
    have h2 := congrArg (fun v : V => v 2) he'
    have hs := hslab x hx
    have hd : δ.toFun i t 2 ∈ Icc (0 : ℝ) 1 := by
      by_cases h0 : t ∈ Ioo (0 : ℝ) 1
      · exact Ioo_subset_Icc_self (δ.mem_slab i t h0)
      · simpa [δ.toFun_of_notMem_Ioo i h0] using ht
    simp [U, L, heightMap_apply] at h2
    rcases hdis with hd' | hd' <;> nlinarith [hs.1, hs.2, hd.1, hd.2]
  have hfixU : ∀ v, U v ∈ fixedLines n h ↔ v ∈ fixedLines n h := fun v => by
    simp [U, heightMap_apply, fixedLines]
  have hinter : ∀ (ξ : SlabTangle n h) (Ξ : SlabTangle n h),
      (∀ i, Ξ.toFun i '' Icc 0 1 = U '' (ξ.toFun i '' Icc 0 1) ∪ L '' (δ.toFun i '' Icc 0 1)) →
      Ξ.image ∩ (U ∘ e) '' slotBox N = U '' (ξ.image ∩ e '' slotBox N) := fun ξ Ξ hΞ => by
    rw [image_comp, image_inter (f := ⇑U) U.injective]
    simp only [SlabTangle.image, hΞ, iUnion_union_distrib, ← image_iUnion,
      union_inter_distrib_right]
    rw [show (U : V → V) '' (⋃ i, ξ.toFun i '' Icc 0 1) ∩ U '' (e '' slotBox N) ∪
        L '' (⋃ i, δ.toFun i '' Icc 0 1) ∩ U '' (e '' slotBox N) =
        U '' (⋃ i, ξ.toFun i '' Icc 0 1) ∩ U '' (e '' slotBox N) from ?_]
    refine union_eq_left.2 ?_
    simp only [image_iUnion, iUnion_inter]
    exact iUnion_subset fun i => by simp [(hmiss i).inter_eq]
  refine ⟨Skein.isPositiveEmbedding_of_isOrientationPreserving
      (U.contMDiff.comp he.2.1) (U.injective.comp he.1.injective)
      ((BraidWord.isOrientationPreserving_coordMap (b := fun z => r * z + c) contDiff_id
        (by fun_prop) fun x => by simp [hr]).comp he.isOrientationPreserving
        (U.contMDiff.mdifferentiable (by simp)) (he.2.1.mdifferentiable (by simp))),
    fun x hx => ?_, ?_, ?_, ?_, fun i => ?_⟩
  · have hs := hslab x hx
    simp [U, heightMap_apply]
    constructor <;> nlinarith [hs.1, hs.2]
  · rw [image_comp, image_comp, ← hfix, image_inter (f := ⇑U) U.injective]
    ext v
    constructor
    · rintro ⟨hv, w, hw, rfl⟩
      exact ⟨⟨w, (hfixU w).1 hv, rfl⟩, w, hw, rfl⟩
    · rintro ⟨⟨w, hw, rfl⟩, hv⟩
      exact ⟨(hfixU w).2 hw, hv⟩
  · rw [hinter γ Γ hΓ, himg, image_comp]
  · rw [hinter γ' Γ' hΓ', himg', image_comp]
  · rw [hΓ, hΓ', image_comp, union_sdiff_distrib, union_sdiff_distrib,
      ← image_sdiff (f := ⇑U) U.injective, ← image_sdiff (f := ⇑U) U.injective, hag i]

/-- A box move on the upper tangle is a box move on the stack. -/
theorem IsBoxMove.stackOn_left {w : ℕ} {γ γ' : SlabTangle n h} (hm : IsBoxMove w γ γ')
    (δ : SlabTangle n h) : IsBoxMove w (γ.stackOn δ) (γ'.stackOn δ) := by
  obtain ⟨N, t, obst, X, e, ht, ho, hw, hX, hI⟩ := hm
  exact ⟨N, t, obst, X, _, ht, ho, hw, hX, hI.heightMap_union (r := 1 / 2) (c := 1 / 2)
    (r' := 1 / 2) (c' := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (.inl (by norm_num)) δ (image_stackOn γ δ) (image_stackOn γ' δ)⟩

/-- A box move on the lower tangle is a box move on the stack. -/
theorem IsBoxMove.stackOn_right {w : ℕ} {δ δ' : SlabTangle n h} (hm : IsBoxMove w δ δ')
    (γ : SlabTangle n h) : IsBoxMove w (γ.stackOn δ) (γ.stackOn δ') := by
  obtain ⟨N, t, obst, X, e, ht, ho, hw, hX, hI⟩ := hm
  exact ⟨N, t, obst, X, _, ht, ho, hw, hX, hI.heightMap_union (r := 1 / 2) (c := 0)
    (r' := 1 / 2) (c' := 1 / 2) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (.inr (by norm_num)) γ (fun i => by rw [image_stackOn, union_comm])
    (fun i => by rw [image_stackOn, union_comm])⟩

/-- Congruent tangles stack to congruent tangles. -/
theorem IsCongruent.stackOn {w : ℕ} {γ γ' δ δ' : SlabTangle n h} (hγ : IsCongruent w γ γ')
    (hδ : IsCongruent w δ δ') : IsCongruent w (γ.stackOn δ) (γ'.stackOn δ') := by
  have h1 : IsCongruent w (γ.stackOn δ) (γ'.stackOn δ) := by
    induction hγ with
    | rel a b hab =>
      rcases hab with hab | hab
      · exact .rel _ _ (.inl (hab.stackOn_left δ))
      · exact IsIsotopic.isCongruent ((IsIsotopic.stackOn (.rel _ _ hab) (.refl δ))) w
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b d _ _ ih ih' => exact .trans _ _ _ ih ih'
  refine .trans _ _ _ h1 ?_
  clear h1 hγ
  induction hδ with
  | rel a b hab =>
    rcases hab with hab | hab
    · exact .rel _ _ (.inl (hab.stackOn_right γ'))
    · exact IsIsotopic.isCongruent ((IsIsotopic.stackOn (.refl γ') (.rel _ _ hab))) w
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b d _ _ ih ih' => exact .trans _ _ _ ih ih'

end Canon.SlabTangle
