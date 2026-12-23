import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Segment
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Local

/-!
# The curves of a moved vector

The moved vector is the velocity of the moved point along a vector.  The moved point changes only
the coordinates of the link and those among them that the stratum uses, it is the point itself
away from the band, and along a vector in the band the retraction is defined for small times.

## Main results

* `CobordismSingularities.Extend.moveVector_of_label`: the moved vector at a label.
* `CobordismSingularities.Extend.moveVector_eq_self_of_le`: nothing moves away from the band.
* `CobordismSingularities.Extend.hasDerivAt_isotopy_sub`: the velocity of the isotopy depends on
  the target through its velocity alone.
* `CobordismSingularities.Extend.IsStage.retract_curve`: the retracted curve.
-/

open Filter HigherBord Set Topology Function
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

section Curves

/-- Curves that agree near zero have one start and velocity. -/
theorem curveVector_congr {γ γ' : ℝ → ℕ → ℝ} (h : ∀ᶠ t in 𝓝 0, γ t = γ' t) :
    curveVector γ = curveVector γ' :=
  Prod.ext h.self_of_nhds
    (funext fun c => (Filter.EventuallyEq.deriv_eq (h.mono fun _ ht => congrFun ht c)))

/-- A line has its start and direction. -/
theorem curveVector_line (v w : ℕ → ℝ) : curveVector (fun t => v + t • w) = (v, w) := by
  refine Prod.ext (by simp [curveVector]) (funext fun c => ?_)
  show deriv (fun t : ℝ => v c + t * w c) 0 = w c
  simp

/-- A function that vanishes with its derivative keeps doing so times a continuous one. -/
theorem hasDerivAt_mul_of_zero {f g : ℝ → ℝ} (hf : ContinuousAt f 0) (hg : HasDerivAt g 0 0)
    (h0 : g 0 = 0) : HasDerivAt (fun s => f s * g s) 0 0 := by
  rw [hasDerivAt_iff_isLittleO] at hg ⊢
  simp only [h0, mul_zero, sub_zero, smul_zero] at hg ⊢
  have h := hf.norm.isBoundedUnder_le.isBigO_one ℝ |>.mul_isLittleO hg
  simpa using h

/-- Adding a function that vanishes to first order keeps the derivative. -/
theorem deriv_add_of_zero {f g : ℝ → ℝ} (hg : HasDerivAt g 0 0) :
    deriv (fun s => f s + g s) 0 = deriv f 0 := by
  by_cases hf : DifferentiableAt ℝ f 0
  · exact (hf.hasDerivAt.fun_add hg).deriv.trans (add_zero _)
  · rw [deriv_zero_of_not_differentiableAt hf,
      deriv_zero_of_not_differentiableAt fun h => hf ?_]
    simpa using h.fun_sub hg.differentiableAt

/-- **The isotopy sees the target to first order alone**: targets that agree to first order give
curves that do. -/
theorem hasDerivAt_isotopy_sub {k i : ℕ} (δ : ℝ) {a c t : ℝ → ℝ} {q e e' : ℝ → ℕ → ℝ}
    (ha : ContinuousAt a 0) (ht : ContinuousAt t 0) (he : e 0 = e' 0)
    (hd : ∀ p, HasDerivAt (fun s => e s p - e' s p) 0 0) (p : ℕ) :
    HasDerivAt (fun s => isotopy k i δ (a s) (c s) (t s) (q s) (e s) p -
      isotopy k i δ (a s) (c s) (t s) (q s) (e' s) p) 0 0 := by
  have h0 : ∀ p, e 0 p - e' 0 p = 0 := fun p => by rw [he, sub_self]
  by_cases hp : ∃ b, blockCoord k i b = p
  swap
  · refine (hasDerivAt_mul_of_zero ht (hd p) (h0 p)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    simp only [isotopy_of_forall_ne _ _ _ _ _ _ (not_exists.1 hp)]
    ring
  obtain ⟨b, rfl⟩ := hp
  by_cases hb : b % 3 = 1
  · have h1 := hasDerivAt_mul_of_zero
      ((continuousAt_const (y := (1 : ℝ)).fun_sub ha).fun_mul ht)
      (hd (blockCoord k i b)) (h0 _)
    have h2 := hasDerivAt_mul_of_zero (ha.fun_mul ht) (hd (blockCoord k i (b / 3))) (h0 _)
    refine ((h1.add h2).congr_deriv (add_zero 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    simp only [isotopy, Pi.add_apply, Pi.smul_apply, spread_blockCoord, witness_blockCoord,
      smul_eq_mul, hb, if_true]
    ring
  · refine (hasDerivAt_mul_of_zero ((continuousAt_const (y := (1 : ℝ)).fun_sub ha).fun_mul ht)
      (hd (blockCoord k i b)) (h0 _)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    simp only [isotopy, Pi.add_apply, Pi.smul_apply, spread_blockCoord, witness_blockCoord,
      smul_eq_mul, hb, if_false]
    ring

/-- The squashed coordinates near zero vanish. -/
theorem squashCoord_eq_zero {W a : ℝ} (hW : 0 < W) (h : |a| ≤ W / 2) : squashCoord W a = 0 := by
  have h2 := pow_le_pow_left₀ (abs_nonneg a) h 2
  rw [sq_abs] at h2
  rw [squashCoord, Real.smoothTransition.zero_of_nonpos, mul_zero]
  rw [sub_nonpos, div_pow, mul_div_assoc', div_le_one (by positivity)]
  linarith

/-- The profile is one near zero. -/
theorem bandProfile_eq_one {W a : ℝ} (hW : 0 < W) (h : |a| ≤ W / 4) : bandProfile W a = 1 := by
  have h2 := pow_le_pow_left₀ (abs_nonneg a) h 2
  rw [sq_abs] at h2
  rw [bandProfile, Real.smoothTransition.zero_of_nonpos, sub_zero]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)
  rw [sub_nonpos, div_pow, div_le_one (by positivity)]
  linarith

/-- The profile vanishes outside the band. -/
theorem bandProfile_eq_zero {W a : ℝ} (hW : 0 < W) (h : W / 2 ≤ |a|) : bandProfile W a = 0 := by
  have h2 := pow_le_pow_left₀ (half_pos hW).le h 2
  rw [sq_abs] at h2
  rw [bandProfile, Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3), le_sub_iff_add_le, div_pow,
    le_div_iff₀ (by positivity)]
  linarith

end Curves

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l} {j : Fin ((i : ℕ) + 1)} {β : Fin m}
  {x : (X.toStructured.bundle i.succ).Base}

/-- The block coordinates are coordinates of the link and of every stratum in it. -/
theorem blockCoord_mem_coords {i : Fin k} {j : ℕ} (hj : j ≤ i) (b : ℕ) :
    blockCoord k i b ∈ range (linkCoord k i) ∧ blockCoord k i b ∈ stratumCoords k j := by
  have hle := le_blockCoord (k := k) (i := i) b
  have hb : blockCoord k i b - k + 1 = 2 ^ (i : ℕ) * (2 * b + 1) := by
    have : 0 < 2 ^ (i : ℕ) * (2 * b + 1) := by positivity
    simp only [blockCoord]
    omega
  refine ⟨(mem_range_linkCoord i.isLt).2 ⟨?_, ?_⟩, Or.inr ⟨hle, ?_⟩⟩
  · rintro (h | ⟨-, h⟩)
    · omega
    · rw [hb, pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)] at h
      omega
  · have := i.isLt
    unfold radialCoord
    omega
  · rw [hb]
    exact (pow_dvd_pow 2 hj).trans (dvd_mul_right _ _)

/-- The radial coordinate of the band is not one of the link. -/
theorem radialCoord_notMem_range (i : Fin k) : radialCoord k i ∉ range (linkCoord k i) := fun h =>
  ((mem_range_linkCoord i.isLt).1 h).2 rfl

/-- The free part forgets the coordinates outside those of the link. -/
theorem freePart_congr {y y' : ℕ → ℝ} (h : ∀ c ∈ range (linkCoord k i), y c = y' c) :
    freePart k i y = freePart k i y' := by
  rw [freePart_eq_indicator i.isLt.le, freePart_eq_indicator i.isLt.le]
  exact indicator_congr h

/-- The start of a line. -/
theorem lineMap_zero (z : FamilyVector n l) : lineMap z 0 = z.1 := by
  simp [lineMap]

/-- Lines are continuous. -/
theorem continuous_lineMap (z : FamilyVector n l) : Continuous (lineMap z) := by
  refine ((continuous_pi fun c => ?_).prodMk
    ((continuous_pi fun d => ?_).prodMk continuous_const)) <;>
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop

/-- **The moved vector at a label.** -/
theorem moveVector_of_label {zS : X.toStructured.Graph i.succ l} (hS : zS ∈ p.strata i.succ β)
    {z : FamilyVector n l} (hzS : zS.1 = stratumPart k i z) :
    moveVector X i R W τ A C G p j β z =
      (((curveVector fun t => movedPoint X i R W τ A C G zS.2.proj j β (lineMap z t)).1, z.1.2),
        ((curveVector fun t => movedPoint X i R W τ A C G zS.2.proj j β (lineMap z t)).2,
          z.2.2)) := by
  have h : ∃ zS ∈ p.strata i.succ β, zS.1 = stratumPart k i z := ⟨zS, hS, hzS⟩
  rw [moveVector, dif_pos h,
    eq_of_fst_eq (p.2.1 i.succ) β h.choose_spec.1 hS (h.choose_spec.2.trans hzS.symm)]

/-- **Away from the band nothing moves.** -/
theorem moveVector_eq_self_of_le (hW : 0 < W) {z : FamilyVector n l}
    (ha : 3 * W / 16 ≤ z.1.1 (radialCoord k i)) : moveVector X i R W τ A C G p j β z = z := by
  unfold moveVector
  split_ifs with h
  swap
  · rfl
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), W / 8 ≤ |(lineMap z t).1 (radialCoord k i)| := by
    have hc : Continuous fun t => (lineMap z t).1 (radialCoord k i) :=
      (continuous_apply _).comp (continuous_fst.comp (continuous_lineMap z))
    have : W / 8 < (lineMap z 0).1 (radialCoord k i) := by
      rw [lineMap_zero]
      linarith
    filter_upwards [(hc.tendsto 0).eventually (lt_mem_nhds this)] with t ht
    exact ht.le.trans (le_abs_self _)
  have he : curveVector (fun t => movedPoint X i R W τ A C G h.choose.2.proj j β (lineMap z t)) =
      (z.1.1, z.2.1) := by
    rw [← curveVector_line]
    refine curveVector_congr (hev.mono fun t ht => ?_)
    simp only [movedPoint, bandProfile_eq_zero (show 0 < W / 4 by linarith)
      (show W / 4 / 2 ≤ |(lineMap z t).1 (radialCoord k i)| by linarith), mul_zero,
      isotopy_time_zero, sub_add_cancel]
    rfl
  simp only [he]

variable {q : FamilyVector n l × PointVector} {zS : X.toStructured.Graph i.succ l} {a b : ℝ}

/-- The squashed point of the stratum along a line. -/
theorem continuous_squashLine (z : FamilyVector n l) :
    Continuous fun t => squashPoint k i W (stratumPoint k i (lineMap z t)) := by
  refine (continuous_squashPoint W).comp ((continuous_pi fun c => ?_).prodMk
    (continuous_snd.comp (continuous_lineMap z)))
  by_cases hc : c ∈ stratumCoords k ((i : ℕ) + 1)
  · simp only [indicator_of_mem hc]
    exact (continuous_apply c).comp (continuous_fst.comp (continuous_lineMap z))
  · simpa only [indicator_of_notMem hc] using continuous_const

/-- **The retracted curve along a vector in the band** is defined for small times, is
differentiable, and starts at the retracted value of the approximation at the source. -/
theorem IsStage.retract_curve (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x)
    (hk : k ≤ n) (hq : q ∈ wallSource p i j β)
    (hS : zS ∈ p.strata i.succ β) (hzS : zS.1 = q.1) :
    let e : ℝ → Fin (R zS.2.proj).N → ℝ := fun t =>
      restrictSeq (R zS.2.proj).N (approxValue i W G j β (lineMap (bandVector p i j β q a b) t))
    e 0 = segPoint R W G p j β zS.2.proj q 1 ∧ DifferentiableAt ℝ e 0 ∧
      ∀ᶠ t in 𝓝 0, (e t, 0) ∈ (R zS.2.proj).O j := by
  intro e
  set z := bandVector p i j β q a b
  have h0 : e 0 = segPoint R W G p j β zS.2.proj q 1 := by
    have hpt : stratumPoint k i z.1 = q.1.1 := congrArg Prod.fst (stratumPart_bandVector hq a b)
    simp only [e, lineMap_zero, approxValue, segPoint, sub_self, zero_smul, one_smul, zero_add,
      sourceApprox, hpt, z, (freePart_bandVector q a b).1]
  have hd : DifferentiableAt ℝ e 0 :=
    differentiableAt_pi.2 fun c => h.differentiableAt_approxValue hX hk hq a b c
  exact ⟨h0, hd, h.eventually_approx_mem hX hk hq hS hzS a b⟩

/-- The retracted value at a point where it is defined lies in the double. -/
theorem retract_mem_linkDouble {v : ℕ → ℝ}
    (hv : (restrictSeq (R x).N v, 0) ∈ (R x).O j) :
    ∃ e ∈ linkDouble X.toStructured i x (R x).N j,
      retract X i R x j v = extendZero (R x).N e :=
  ⟨_, (R x).isBandedRetraction.mem j _ hv, rfl⟩

/-- A point of a double vanishes off the coordinates of the link and of its stratum. -/
theorem apply_eq_zero_of_mem_linkDouble (hX : ∀ i x, X.IsLink i x) {N : ℕ} {e : Fin N → ℝ}
    (he : e ∈ linkDouble X.toStructured i x N j) {c : ℕ}
    (hc : c ∉ range (linkCoord k i) ∨ c ∉ stratumCoords k (j : ℕ)) : extendZero N e c = 0 := by
  obtain ⟨v, hv, hmem⟩ := he
  rw [hv]
  by_cases hr : c ∈ range (linkCoord k i)
  · obtain ⟨d, rfl⟩ := hr
    rw [linkEmb_apply_linkCoord i.isLt.le]
    refine eq_zero_of_mem_linkDouble (SingularityShape.isLinkFibre_toStructured hX i) hmem
      fun hd => (hc.resolve_left fun h => h ⟨d, rfl⟩) ?_
    exact linkCoord_mem_stratumCoords (Nat.le_of_lt_succ j.isLt) i.isLt.le hd
  · exact linkEmb_eq_zero (fun d hd => hr ⟨d, hd⟩) _

end CobordismSingularities.Extend
