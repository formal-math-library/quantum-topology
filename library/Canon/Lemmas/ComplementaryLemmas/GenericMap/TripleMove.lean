/-
The movie move in which a strand passes over the crossing of two others.
-/
import Canon.Lemmas.Geometry.Manifold.SelfCrossingSurface
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# The movie move of a triple crossing

Three fold surfaces over the unit square.  Each time slice consists of three strands that run from
the bottom of the square to its top and cross in pairs, at different slopes.  The ends of the
strands stay in place, and at the time `1/2` the third strand passes over the crossing of the other
two.

## Main results

* `ComplementaryLemmas.TripleMove.move`: the movie move.
* `ComplementaryLemmas.TripleMove.multijetEvents_sheet`: its only elementary change is the triple crossing.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.TripleMove

open GenericMap

/-! ### The three strands -/

/-- The heights of the strands at the bottom of the square. -/
def height : Fin 3 → ℝ := ![1 / 2, 1 / 4, 3 / 4]

/-- The slopes of the strands at the time `1/2`. -/
def slope : Fin 3 → ℝ := ![0, 1 / 2, -1 / 2]

/-- How fast the strands move. -/
def speed : Fin 3 → ℝ := ![0, 0, 1 / 2]

/-- The `k`-th strand at the time `u.2`, as a graph over the vertical side of the square. -/
def branch (k : Fin 3) (u : ℝ × ℝ) : ℝ :=
  height k + slope k * u.1 + speed k * (u.2 - 1 / 2) * (u.1 * (1 - u.1))

/-- The slope of that strand. -/
def slopeAt (k : Fin 3) (u : ℝ × ℝ) : ℝ := slope k + speed k * (u.2 - 1 / 2) * (1 - 2 * u.1)

/-- The differential of `branch k`. -/
def branchSlope (k : Fin 3) (u : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  slopeAt k u • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (speed k * (u.1 * (1 - u.1))) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The places on the vertical side and the times. -/
def square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

theorem branch_mem {u : ℝ × ℝ} (hu : u ∈ square) (k : Fin 3) : branch k u ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu
  have h5 : 0 ≤ u.1 * (1 - u.1) := mul_nonneg h1 (sub_nonneg.2 h2)
  have h6 : u.1 * (1 - u.1) ≤ 1 / 4 := by nlinarith [sq_nonneg (u.1 - 1 / 2)]
  have h7 : (u.2 - 1 / 2) * (u.1 * (1 - u.1)) ≤ 1 / 8 := by nlinarith
  have h8 : -(1 / 8) ≤ (u.2 - 1 / 2) * (u.1 * (1 - u.1)) := by nlinarith
  constructor <;> fin_cases k <;> simp [branch, height, slope, speed] <;> nlinarith

/-- At each time and height the strands have different slopes. -/
theorem slopeAt_injective {u : ℝ × ℝ} (hu : u ∈ square) :
    Function.Injective fun k => slopeAt k u := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu
  have h5 : (u.2 - 1 / 2) * (1 - 2 * u.1) ≤ 1 / 2 := by nlinarith
  have h6 : -(1 / 2) ≤ (u.2 - 1 / 2) * (1 - 2 * u.1) := by nlinarith
  intro k l h
  fin_cases k <;> fin_cases l <;> simp [slopeAt, slope, speed] at h ⊢ <;> nlinarith

/-- The ends of the strands are distinct and stay in place. -/
theorem branch_of_end {x : ℝ} (hx : x = 0 ∨ x = 1) (k : Fin 3) (t : ℝ) :
    branch k (x, t) = height k + slope k * x := by
  rcases hx with rfl | rfl <;> simp [branch]

theorem injective_of_end {x : ℝ} (hx : x = 0 ∨ x = 1) (t : ℝ) :
    Function.Injective fun k => branch k (x, t) := by
  intro k l h
  simp only [branch_of_end hx] at h
  rcases hx with rfl | rfl <;> fin_cases k <;> fin_cases l <;>
    simp [height, slope] at h ⊢ <;> norm_num at h

/-- The three strands have a common point only in the middle of the square at the time `1/2`. -/
theorem eq_half_of_branch {u : ℝ × ℝ} {c : ℝ} (h : ∀ k, c = branch k u) :
    c = 1 / 2 ∧ u = (1 / 2, 1 / 2) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [branch, height, slope, speed] at h0 h1 h2
  have h3 : u.1 = 1 / 2 := by linarith
  rw [h3] at h2
  exact ⟨by linarith, Prod.ext h3 (by linarith)⟩

theorem branch_half (k : Fin 3) : branch k (1 / 2, 1 / 2) = 1 / 2 := by
  fin_cases k <;> norm_num [branch, height, slope, speed]

theorem hasFDerivAt_branch (k : Fin 3) (u : ℝ × ℝ) :
    HasFDerivAt (branch k) (branchSlope k u) u := by
  have h1 : HasFDerivAt (fun u : ℝ × ℝ => u.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) u := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun u : ℝ × ℝ => u.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) u := hasFDerivAt_snd
  refine (((h1.const_mul (slope k)).const_add (height k)).add
    (((h2.sub_const (1 / 2)).const_mul (speed k)).mul (h1.mul (h1.const_sub 1)))).congr_fderiv ?_
  ext <;> simp [branchSlope, slopeAt] <;> ring

theorem contDiff_branch (k : Fin 3) : ContDiff ℝ ∞ (branch k) :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).add
    ((contDiff_const.mul (contDiff_snd.sub contDiff_const)).mul
      (contDiff_fst.mul (contDiff_const.sub contDiff_fst)))

/-! ### Tangent cones -/

/-- Tangent directions of a set on which a function is constant lie in the kernel of its
differential. -/
theorem tangentConeAt_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {p : E} (h : HasFDerivAt φ φ' p) (hS : ∀ᶠ x in 𝓝[S] p, φ x = φ p) :
    tangentConeAt ℝ S p ⊆ {v | φ' v = 0} := fun v hv => by
  obtain ⟨ι, l, hl, c, d, hd, hdS, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have h1 : Tendsto (fun n => p + d n) l (𝓝[S] p) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add hd, hdS⟩
  refine tendsto_nhds_unique (h.hasFDerivWithinAt.lim hd hdS hcd)
    (tendsto_const_nhds.congr' ((h1.eventually hS).mono fun n hn => ?_))
  simp [hn]

/-- The velocity of a curve with parameters in the unit interval is tangent to a set that contains
the curve. -/
theorem exists_smul_mem_tangentConeAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {F : ℝ → E} {F' : E} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h : HasDerivAt F F' x)
    (hS : MapsTo F (Icc 0 1) S) : ∃ c : ℝ, c ≠ 0 ∧ c • F' ∈ tangentConeAt ℝ S (F x) := by
  obtain ⟨y, hy, hne⟩ : ∃ y ∈ Icc (0 : ℝ) 1, y - x ≠ 0 := by
    by_cases h0 : x = 0
    · exact ⟨1, right_mem_Icc.2 zero_le_one, by simp [h0]⟩
    · exact ⟨0, left_mem_Icc.2 zero_le_one, by simpa using h0⟩
  refine ⟨y - x, hne, tangentConeAt_mono (image_subset_iff.2 hS) ?_⟩
  simpa using h.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone
    (mem_tangentConeAt_of_segment_subset ((convex_Icc (0 : ℝ) 1).segment_subset hx hy))

/-- The boundary of the unit square near a point over the interior of the bottom or the top. -/
theorem eventually_mem_frontier {p : Fin 2 → ℝ} (hp : p ∈ frontier (Icc (0 : Fin 2 → ℝ) 1))
    (h : p 0 ∈ Ioo (0 : ℝ) 1) :
    (p 1 = 0 ∨ p 1 = 1) ∧ ∀ᶠ q in 𝓝 p, q ∈ frontier (Icc (0 : Fin 2 → ℝ) 1) ↔ q 1 = p 1 := by
  have hmem (q : Fin 2 → ℝ) (hq : q 0 ∈ Ioo (0 : ℝ) 1) :
      q ∈ frontier (Icc (0 : Fin 2 → ℝ) 1) ↔ q 1 = 0 ∨ q 1 = 1 := by
    rw [isClosed_Icc.frontier_eq, ← pi_univ_Icc, interior_pi_set finite_univ,
      Set.mem_sdiff]
    simp only [Pi.zero_apply, Pi.one_apply, interior_Icc, mem_univ_pi, Fin.forall_fin_two, hq,
      Ioo_subset_Icc_self hq, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      rw [not_or] at h3
      exact h2 ⟨h1.1.lt_of_ne' h3.1, h1.2.lt_of_ne h3.2⟩
    · rintro (h1 | h1) <;> simp [h1]
  have h1 := (hmem p h).1 hp
  refine ⟨h1, ?_⟩
  have h2 : ∀ᶠ q in 𝓝 p, q 0 ∈ Ioo (0 : ℝ) 1 :=
    (continuous_apply 0).continuousAt (Ioo_mem_nhds h.1 h.2)
  have h3 : ∀ᶠ q in 𝓝 p, q 1 ∈ Ioo (p 1 - 1) (p 1 + 1) :=
    (continuous_apply 1).continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [h2, h3] with q hq hq'
  rw [hmem q hq]
  constructor
  · rintro (h4 | h4) <;> rcases h1 with h1 | h1 <;> rw [h4, h1] at hq' ⊢ <;> norm_num at hq'
  · rintro h4
    rwa [h4]

/-! ### The pictures at fixed times -/

/-- The `k`-th strand at the time `t`. -/
def strand (t : ℝ) (k : Fin 3) : Set (Fin 2 → ℝ) := {q | q 0 = branch k (q 1, t)} ∩ Icc 0 1

theorem hasDerivAt_branch (k : Fin 3) (x t : ℝ) :
    HasDerivAt (fun y => branch k (y, t)) (slopeAt k (x, t)) x := by
  have h : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have h' := (hasFDerivAt_branch k (x, t)).comp_hasDerivAt x h
  rwa [show branchSlope k (x, t) (1, 0) = slopeAt k (x, t) by simp [branchSlope]] at h'

theorem mem_strand {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (k : Fin 3) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ![branch k (x, t), x] ∈ strand t k := by
  have h := Ioo_subset_Icc_self (branch_mem (u := (x, t)) ⟨hx, ht⟩ k)
  refine ⟨rfl, ?_, ?_⟩ <;> intro i <;> fin_cases i
  exacts [h.1, hx.1, h.2, hx.2]

theorem eq_of_mem_strand {t : ℝ} {k : Fin 3} {q : Fin 2 → ℝ} (hq : q ∈ strand t k) :
    ![branch k (q 1, t), q 1] = q := by
  ext i
  fin_cases i
  exacts [hq.1.symm, rfl]

theorem tangentConeAt_strand_subset {t : ℝ} {k : Fin 3} {p : Fin 2 → ℝ} (hp : p ∈ strand t k) :
    tangentConeAt ℝ (strand t k) p ⊆ {v | v 0 = slopeAt k (p 1, t) * v 1} := by
  have h : HasFDerivAt (fun q : Fin 2 → ℝ => (q 1, t))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).prod 0) p :=
    (hasFDerivAt_apply 1 p).prodMk (hasFDerivAt_const t p)
  have h' := (hasFDerivAt_apply 0 p).fun_sub ((hasFDerivAt_branch k (p 1, t)).comp p h)
  refine (tangentConeAt_subset h' (eventually_nhdsWithin_of_forall fun q hq =>
    (sub_eq_zero.2 hq.1).trans (sub_eq_zero.2 hp.1).symm)).trans fun v hv => ?_
  simpa [branchSlope, sub_eq_zero] using hv

theorem exists_mem_tangentConeAt_strand {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {k : Fin 3}
    {p : Fin 2 → ℝ} (hp : p ∈ strand t k) :
    ∃ c : ℝ, c ≠ 0 ∧ ![c * slopeAt k (p 1, t), c] ∈ tangentConeAt ℝ (strand t k) p := by
  have h : HasDerivAt (fun x => ![branch k (x, t), x]) ![slopeAt k (p 1, t), 1] (p 1) := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    exacts [hasDerivAt_branch k (p 1) t, hasDerivAt_id (p 1)]
  obtain ⟨c, hc, hc'⟩ := exists_smul_mem_tangentConeAt ⟨hp.2.1 1, hp.2.2 1⟩ h
    fun x hx => mem_strand ht k hx
  rw [eq_of_mem_strand hp] at hc'
  exact ⟨c, hc, by simpa using hc'⟩

/-- The picture at a time other than `1/2`. -/
def strands {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t ≠ 1 / 2) :
    Graphic2D (Icc (0 : Fin 2 → ℝ) 1) where
  Curve := Fin 3
  curve := strand t
  foldIndex := fun _ => 1
  morse := ∅
  morseIndex := fun p => (Finset.notMem_empty _ p.2).elim
  cusp := ∅
  cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
  subset := by simp [strand]
  isPreconnected := fun k => by
    have h : strand t k = (fun x => ![branch k (x, t), x]) '' Icc 0 1 :=
      subset_antisymm (fun q hq => ⟨q 1, ⟨hq.2.1 1, hq.2.2 1⟩, eq_of_mem_strand hq⟩)
        (image_subset_iff.2 fun x hx => mem_strand ht k hx)
    rw [h]
    have := (contDiff_branch k).continuous
    exact isPreconnected_Icc.image _ (by fun_prop)
  isLocalGraph := fun k p _ => ⟨fun x => branch k (x, t),
    ((contDiff_branch k).comp (contDiff_id.prodMk contDiff_const)).contDiffAt, univ, univ_mem,
    by simp [strand]⟩
  closure_subset := fun k => by
    have := (contDiff_branch k).continuous
    have h : IsClosed (strand t k) := (isClosed_eq (by fun_prop) (by fun_prop)).inter isClosed_Icc
    rw [h.closure_eq]
    exact fun q hq => Or.inl (Or.inl hq.1)
  disjoint := fun _ => by simp
  disjoint_morse_cusp := by simp
  transverse := fun k l h p hp e => by
    obtain ⟨c, hc, hk⟩ := exists_mem_tangentConeAt_strand ht hp.1
    have hl := tangentConeAt_strand_subset hp.2 (e ▸ hk)
    have hu : (p 1, t) ∈ square := ⟨⟨hp.1.2.1 1, hp.1.2.2 1⟩, ht⟩
    exact h (slopeAt_injective hu (mul_left_cancel₀ hc (hl.trans (mul_comm _ _))))
  no_triple := fun c p hp => ht' <| congrArg Prod.snd <| And.right <|
    eq_half_of_branch (u := (p 1, t)) (c := p 0) fun k => by
      obtain ⟨i, rfl⟩ := Finite.surjective_of_injective c.injective k
      exact (hp i).1
  morse_model := fun p => (Finset.notMem_empty _ p.2).elim
  cusp_model := fun p => (Finset.notMem_empty _ p.2).elim

/-! ### The fold surfaces -/

/-- The surface that the `k`-th strand sweeps out. -/
def sheet (k : Fin 3) : Set (Fin 3 → ℝ) :=
  {y | y 0 = branch k (y 1, y 2)} ∩ prism (Icc 0 1) (Icc 0 1)

theorem mem_square {y : Fin 3 → ℝ} (hy : y ∈ prism (Icc 0 1) (Icc 0 1)) : (y 1, y 2) ∈ square :=
  ⟨⟨hy.1.1 1, hy.1.2 1⟩, hy.2⟩

theorem mem_sheet (k : Fin 3) {u : ℝ × ℝ} (hu : u ∈ square) :
    ![branch k u, u.1, u.2] ∈ sheet k :=
  ⟨rfl, (mem_strand hu.2 k hu.1).2, hu.2⟩

theorem eq_of_mem_sheet {k : Fin 3} {y : Fin 3 → ℝ} (hy : y ∈ sheet k) :
    ![branch k (y 1, y 2), y 1, y 2] = y := by
  ext i
  fin_cases i
  exacts [hy.1.symm, rfl, rfl]

theorem tangentConeAt_sheet_subset {k : Fin 3} {p : Fin 3 → ℝ} (hp : p ∈ sheet k) :
    tangentConeAt ℝ (sheet k) p ⊆ {v | v 0 = branchSlope k (p 1, p 2) (v 1, v 2)} := by
  have h : HasFDerivAt (fun q : Fin 3 → ℝ => (q 1, q 2))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).prod
        (ContinuousLinearMap.proj 2)) p :=
    (hasFDerivAt_apply 1 p).prodMk (hasFDerivAt_apply 2 p)
  have h' := (hasFDerivAt_apply 0 p).fun_sub ((hasFDerivAt_branch k (p 1, p 2)).comp p h)
  refine (tangentConeAt_subset h' (eventually_nhdsWithin_of_forall fun q hq =>
    (sub_eq_zero.2 hq.1).trans (sub_eq_zero.2 hp.1).symm)).trans fun v hv => ?_
  simpa [sub_eq_zero] using hv

theorem exists_mem_tangentConeAt_sheet {k : Fin 3} {p : Fin 3 → ℝ} (hp : p ∈ sheet k) :
    ∃ c : ℝ, c ≠ 0 ∧ ![c * slopeAt k (p 1, p 2), c, 0] ∈ tangentConeAt ℝ (sheet k) p := by
  have h : HasDerivAt (fun x => ![branch k (x, p 2), x, p 2]) ![slopeAt k (p 1, p 2), 1, 0]
      (p 1) := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    exacts [hasDerivAt_branch k (p 1) (p 2), hasDerivAt_id (p 1), hasDerivAt_const _ _]
  obtain ⟨c, hc, hc'⟩ := exists_smul_mem_tangentConeAt (mem_square hp.2).1 h
    fun x hx => mem_sheet k (u := (x, p 2)) ⟨hx, hp.2.2⟩
  rw [eq_of_mem_sheet hp] at hc'
  exact ⟨c, hc, by simpa using hc'⟩

/-- A local branch of a fold surface is that surface. -/
theorem exists_of_isLocalBranchAt {p : Fin 3 → ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsLocalBranchAt sheet p g) :
    ∃ k, p ∈ sheet k ∧ fderiv ℝ g (p 1, p 2) = branchSlope k (p 1, p 2) ∧
      ∀ᶠ u in 𝓝 (p 1, p 2), u ∈ square → g u = branch k u := by
  obtain ⟨hg, hp0, k, hk, U, hU, hb⟩ := h
  have hgd : DifferentiableAt ℝ g (p 1, p 2) := hg.differentiableAt (by simp)
  have hpt : ∀ c : ℝ × ℝ → ℝ, Tendsto c (𝓝 (p 1, p 2)) (𝓝 (p 0)) →
      Tendsto (fun u : ℝ × ℝ => ![c u, u.1, u.2]) (𝓝 (p 1, p 2)) (𝓝 p) := by
    intro c hc
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    exacts [hc, continuous_fst.tendsto (p 1, p 2), continuous_snd.tendsto (p 1, p 2)]
  have hev : ∀ᶠ u in 𝓝 (p 1, p 2), u ∈ square → g u = branch k u := by
    have hr := hpt (branch k) ((contDiff_branch k).continuous.tendsto' _ _ hk.1.symm)
    filter_upwards [hpt g (hp0 ▸ hgd.continuousAt) hU, hr hU] with u hu hu' hu2
    exact (hb _ hu _ ⟨mem_sheet k hu2, hu'⟩ rfl rfl rfl).1
  have hs : UniqueDiffWithinAt ℝ square (p 1, p 2) :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) _ (mem_square hk.2)
  exact ⟨k, hk, hs.eq hgd.hasFDerivAt.hasFDerivWithinAt
    ((hasFDerivAt_branch k _).hasFDerivWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.2 hev) (hev.self_of_nhds (mem_square hk.2))), hev⟩

/-- The surfaces are local branches at each of their points. -/
theorem isLocalBranchAt {k : Fin 3} {p : Fin 3 → ℝ} (hp : p ∈ sheet k) :
    IsLocalBranchAt sheet p (branch k) := by
  refine ⟨(contDiff_branch k).contDiffAt, hp.1.symm, k, hp, univ, univ_mem,
    fun q _ r hr h1 h2 hq => ?_⟩
  have h := mem_sheet k (u := (q 1, q 2)) (h1 ▸ h2 ▸ mem_square hr.1.2)
  rwa [← hq, show ![q 0, q 1, q 2] = q from by ext i; fin_cases i <;> rfl] at h

/-- Inside a time slice no two surfaces are tangent to each other. -/
theorem eq_zero_of_tangent {p : Fin 3 → ℝ} {g g' : ℝ × ℝ → ℝ}
    (h : IsLocalBranchAt sheet p g) (h' : IsLocalBranchAt sheet p g')
    (hne : fderiv ℝ g (p 1, p 2) ≠ fderiv ℝ g' (p 1, p 2)) {v : Fin 3 → ℝ} (hv : v 2 = 0)
    (h₁ : v 0 = fderiv ℝ g (p 1, p 2) (v 1, v 2))
    (h₂ : v 0 = fderiv ℝ g' (p 1, p 2) (v 1, v 2)) : v = 0 := by
  obtain ⟨k, hk, e, -⟩ := exists_of_isLocalBranchAt h
  obtain ⟨l, -, e', -⟩ := exists_of_isLocalBranchAt h'
  have hkl : slopeAt k (p 1, p 2) ≠ slopeAt l (p 1, p 2) := fun hkl =>
    hne (by rw [e, e', slopeAt_injective (mem_square hk.2) hkl])
  rw [e, hv] at h₁
  rw [e', hv] at h₂
  simp only [branchSlope, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, add_zero] at h₁ h₂
  have h1 : v 1 = 0 := by
    have h' : (slopeAt k (p 1, p 2) - slopeAt l (p 1, p 2)) * v 1 = 0 := by
      rw [sub_mul, ← h₁, ← h₂, sub_self]
    exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hkl)
  ext i
  fin_cases i
  exacts [by simpa [h1] using h₁, h1, hv]

/-- Branches with different tangent planes belong to different surfaces. -/
theorem exists_embedding {n : ℕ} {p : Fin 3 → ℝ} {g : Fin n → ℝ × ℝ → ℝ}
    (h : ∀ i, IsLocalBranchAt sheet p (g i))
    (hg : Pairwise fun i j => fderiv ℝ (g i) (p 1, p 2) ≠ fderiv ℝ (g j) (p 1, p 2)) :
    ∃ k : Fin n ↪ Fin 3, ∀ i, p ∈ sheet (k i) ∧
      fderiv ℝ (g i) (p 1, p 2) = branchSlope (k i) (p 1, p 2) := by
  choose k hp hk _ using fun i => exists_of_isLocalBranchAt (h i)
  refine ⟨⟨k, fun i j hij => ?_⟩, fun i => ⟨hp i, hk i⟩⟩
  by_contra hne
  exact hg hne (by rw [hk, hk, hij])

/-- The point at which the three surfaces cross. -/
def centre : Fin 3 → ℝ := fun _ => 1 / 2

theorem eq_centre {p : Fin 3 → ℝ} (h : ∀ k, p ∈ sheet k) : p = centre := by
  obtain ⟨h0, h1⟩ := eq_half_of_branch fun k => (h k).1
  ext i
  fin_cases i
  exacts [h0, congrArg Prod.fst h1, congrArg Prod.snd h1]

theorem centre_mem (k : Fin 3) : centre ∈ sheet k := by
  refine ⟨(branch_half k).symm, ⟨?_, ?_⟩, ?_, ?_⟩ <;> first | intro i; fin_cases i | skip
  all_goals norm_num [centre]

/-- The graphic over the unit square with the three fold surfaces. -/
def graphic : Graphic3D (Icc (0 : Fin 2 → ℝ) 1) where
  Sheet := Fin 3
  sheet := sheet
  sheetIndex := fun _ => 1
  Arc := Empty
  arc := fun a => a.elim
  arcLabel := fun a => a.elim
  point := ∅
  pointLabel := fun p => (Finset.notMem_empty _ p.2).elim
  ends := ![strands (t := 0) (by norm_num) (by norm_num),
    strands (t := 1) (by norm_num) (by norm_num)]
  subset := by
    rintro y ((hy | hy) | hy)
    · obtain ⟨k, hy⟩ := mem_iUnion.1 hy
      exact hy.2
    · obtain ⟨a, -⟩ := mem_iUnion.1 hy
      exact a.elim
    · simp at hy
  sheet_isPreconnected := fun k => by
    have h : sheet k = (fun u : ℝ × ℝ => ![branch k u, u.1, u.2]) '' square :=
      subset_antisymm (fun y hy => ⟨(y 1, y 2), mem_square hy.2, eq_of_mem_sheet hy⟩)
        (image_subset_iff.2 fun u hu => mem_sheet k hu)
    rw [h]
    have := (contDiff_branch k).continuous
    exact (isPreconnected_Icc.prod isPreconnected_Icc).image _ (by fun_prop)
  arc_isPreconnected := fun a => a.elim
  sheet_isLocalGraph := fun k p _ => by
    refine ⟨1, fun _ => branch k, fun _ => (contDiff_branch k).contDiffAt,
      fun i j hij => (hij (Subsingleton.elim i j)).elim, univ, univ_mem, ?_⟩
    simp [sheet, iUnion_const]
  arc_isLocalGraph := fun a => a.elim
  closure_sheet := fun k => by
    have := (contDiff_branch k).continuous
    have h : IsClosed (sheet k) := (isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_Icc.preimage (by fun_prop)).inter (isClosed_Icc.preimage (by fun_prop)))
    rw [h.closure_eq]
    exact fun q hq => Or.inl (Or.inl hq.1)
  closure_arc := fun a => a.elim
  disjoint_arc := fun a => a.elim
  disjoint_point := by simp
  transverse := fun k l h p hp e => by
    obtain ⟨c, hc, hk⟩ := exists_mem_tangentConeAt_sheet hp.1
    have hl := tangentConeAt_sheet_subset hp.2 (e ▸ hk)
    simp [branchSlope, mul_comm c, hc] at hl
    exact h (slopeAt_injective (mem_square hp.1.2) hl)
  transverse_branch := fun p g g' h h' e => by
    obtain ⟨k, hp, d, hk⟩ := exists_of_isLocalBranchAt h
    obtain ⟨l, -, d', hl⟩ := exists_of_isLocalBranchAt h'
    obtain rfl : k = l := slopeAt_injective (mem_square hp.2) <| by
      simpa [branchSlope] using
        congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) (d.symm.trans (e.trans d'))
    have ht : Tendsto (fun q : Fin 3 → ℝ => (q 1, q 2)) (𝓝 p) (𝓝 (p 1, p 2)) :=
      ((continuous_apply 1).prodMk (continuous_apply 2)).tendsto p
    refine ⟨_, ht.eventually (hk.and hl), fun q ⟨⟨hq, hq'⟩, hs⟩ => ?_⟩
    obtain ⟨i, hs⟩ := mem_iUnion.1 hs
    rw [hq (mem_square hs.2), hq' (mem_square hs.2)]
  transverse_arc := fun _ a => a.elim
  no_quadruple := fun p g hg h => by
    obtain ⟨k, -⟩ := exists_embedding hg h
    simpa using Fintype.card_le_of_embedding k
  finite_events := by
    refine finite_empty.subset ?_
    rintro p ⟨g, g', h, h', hne, v, hv, hv2, h₁, h₂⟩
    exact hv (eq_zero_of_tangent h h' hne hv2 h₁ h₂)
  transverse_triple := fun p g hg h v hv => by
    obtain ⟨k, hk⟩ := exists_embedding hg h
    have hk' := Finite.surjective_of_injective k.injective
    obtain rfl : p = centre := eq_centre fun l => by
      obtain ⟨i, rfl⟩ := hk' l
      exact (hk i).1
    have hv' : ∀ l, v 0 = branchSlope l (1 / 2, 1 / 2) (v 1, v 2) := fun l => by
      obtain ⟨i, rfl⟩ := hk' l
      exact (hv i).trans (by rw [(hk i).2]; rfl)
    have h0 := hv' 0
    have h1 := hv' 1
    have h2 := hv' 2
    simp [branchSlope, slopeAt, slope, speed] at h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · show v 1 = 0
      linarith
    · show v 2 = 0
      linarith
  nondegenerate_inversion := fun p g g' h h' hne v hv hv2 h₁ h₂ =>
    absurd (eq_zero_of_tangent h h' hne hv2 h₁ h₂) hv
  arc_model := fun a => a.elim
  point_model := fun p => (Finset.notMem_empty _ p.2).elim
  point_interior := by simp
  ends_fold := fun j ε => by
    have h (y : Fin 2 → ℝ) : ![y 0, y 1] = y := by ext i; fin_cases i <;> rfl
    ext y
    fin_cases j <;> simp [Graphic2D.foldLocus, strands, strand, sheet, prism, h, and_comm]
  ends_morse := fun j i => by
    ext y
    fin_cases j <;> simp [Graphic2D.morseLocus, strands]
  ends_cusp := fun j i => by
    ext y
    fin_cases j <;> simp [Graphic2D.cuspLocus, strands]

/-! ### The movie move -/

/-- The only elementary change of the movie is the crossing of all three surfaces. -/
theorem multijetEvents_sheet : multijetEvents sheet graphic.arc = {centre} := by
  refine subset_antisymm ?_ (singleton_subset_iff.2 (Or.inl ⟨branch, fun k =>
    isLocalBranchAt (centre_mem k), fun k l hkl => ?_⟩))
  · rintro p (⟨g, hg, h⟩ | ⟨-, a, -⟩ | ⟨g, g', h, h', hne, v, hv, hv2, h₁, h₂⟩)
    · obtain ⟨k, hk⟩ := exists_embedding hg h
      refine eq_centre fun l => ?_
      obtain ⟨i, rfl⟩ := Finite.surjective_of_injective k.injective l
      exact (hk i).1
    · exact a.elim
    · exact absurd (eq_zero_of_tangent h h' hne hv2 h₁ h₂) hv
  · beta_reduce
    rw [(hasFDerivAt_branch k _).fderiv, (hasFDerivAt_branch l _).fderiv]
    exact fun h => hkl (slopeAt_injective (mem_square (centre_mem 0).2) (by
      simpa [branchSlope] using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) h))

/-- A strand meets the boundary of the square at its two ends. -/
theorem end_of_mem_frontier {p : Fin 2 → ℝ} {t : ℝ} {k : Fin 3}
    (hp : p ∈ frontier (Icc (0 : Fin 2 → ℝ) 1)) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : p 0 = branch k (p 1, t)) : p 0 ∈ Ioo (0 : ℝ) 1 ∧ (p 1 = 0 ∨ p 1 = 1) := by
  have hI : p ∈ Icc (0 : Fin 2 → ℝ) 1 := isClosed_Icc.frontier_subset hp
  have h0 : p 0 ∈ Ioo (0 : ℝ) 1 := h ▸ branch_mem (u := (p 1, t)) ⟨⟨hI.1 1, hI.2 1⟩, ht⟩ k
  exact ⟨h0, (eventually_mem_frontier hp h0).1⟩

/-- The tangent directions of the boundary of the square at an end of a strand are horizontal. -/
theorem tangentConeAt_frontier {p : Fin 2 → ℝ} (hp : p ∈ frontier (Icc (0 : Fin 2 → ℝ) 1))
    (h : p 0 ∈ Ioo (0 : ℝ) 1) :
    tangentConeAt ℝ (frontier (Icc (0 : Fin 2 → ℝ) 1)) p = ↑(ℝ ∙ (Pi.single 0 1 : Fin 2 → ℝ)) := by
  have h0 := (eventually_mem_frontier hp h).2
  refine subset_antisymm ((tangentConeAt_subset (hasFDerivAt_apply 1 p) (eventually_nhdsWithin_iff.2
    (h0.mono fun q hq => hq.1))).trans fun v hv => ?_) fun v hv => ?_
  · refine Submodule.mem_span_singleton.2 ⟨v 0, ?_⟩
    have hv' : v 1 = 0 := hv
    ext i
    fin_cases i <;> simp [hv']
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2
      (eventuallyEq_set.2 h0 : _ =ᶠ[𝓝 p] {q | q 1 = p 1}))]
    have h1 := mem_tangentConeAt_of_segment_subset (x := p) (y := p + c • Pi.single 0 1)
      (s := {q | q 1 = p 1}) ?_
    · simpa using h1
    · rintro q ⟨a, b, -, -, hab, rfl⟩
      simp [← add_mul, hab]

/-- The pictures at the beginning and at the end are graphics relative to the boundary. -/
theorem exists_relative {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t ≠ 1 / 2) :
    ∃ (β : SingularityType.fold.Index → Finset (Fin 2 → ℝ))
      (H : RelativeGraphic2D (Icc (0 : Fin 2 → ℝ) 1) β), H.1 = strands ht ht' ∧
        ∀ ε, (β ε : Set (Fin 2 → ℝ)) =
          (strands ht ht').foldLocus ε ∩ frontier (Icc (0 : Fin 2 → ℝ) 1) := by
  have hmem (ε) (p) (hp : p ∈ (strands ht ht').foldLocus ε ∩ frontier (Icc (0 : Fin 2 → ℝ) 1)) :
      ∃ k, p ∈ strand t k ∩ frontier (Icc (0 : Fin 2 → ℝ) 1) := by
    obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hp.1
    exact ⟨k, hk, hp.2⟩
  have hfin (ε) : ((strands ht ht').foldLocus ε ∩ frontier (Icc (0 : Fin 2 → ℝ) 1)).Finite := by
    refine (finite_range fun i : Fin 3 × Fin 2 =>
      ![branch i.1 (((i.2 : ℕ) : ℝ), t), ((i.2 : ℕ) : ℝ)]).subset fun p hp => ?_
    obtain ⟨k, hk, hF⟩ := hmem ε p hp
    rcases (end_of_mem_frontier hF ht hk.1).2 with h | h
    · exact ⟨(k, 0), by simpa [h] using eq_of_mem_strand hk⟩
    · exact ⟨(k, 1), by simpa [h] using eq_of_mem_strand hk⟩
  refine ⟨fun ε => (hfin ε).toFinset, ⟨strands ht ht', fun ε => by simp, by simp [strands],
    fun k p hp hsub => ?_, fun k l hkl => ?_, fun ε p hp => ?_⟩, rfl, fun ε => by simp⟩
  · obtain ⟨c, hc, hc'⟩ := exists_mem_tangentConeAt_strand ht hp.1
    have h := hsub hc'
    rw [tangentConeAt_frontier hp.2 (end_of_mem_frontier hp.2 ht hp.1.1).1] at h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    exact hc (by simpa using (congrFun ha 1).symm)
  · refine disjoint_left.2 fun p hp hF => hkl ?_
    have h := (end_of_mem_frontier hF ht hp.1.1).2
    exact injective_of_end h t (hp.1.1.symm.trans hp.2.1)
  · obtain ⟨k, hk, hF⟩ := hmem ε p (by simpa using hp)
    refine ⟨Pi.single 0 1, fun h => ?_,
      tangentConeAt_frontier hF (end_of_mem_frontier hF ht hk.1).1⟩
    simpa using congrFun h 0

/-- The tangent directions of the walls at an end of a strand. -/
theorem tangentConeAt_prism_subset {p : Fin 3 → ℝ}
    (hp : p ∈ prism (frontier (Icc (0 : Fin 2 → ℝ) 1)) univ) (h : p 0 ∈ Ioo (0 : ℝ) 1) :
    tangentConeAt ℝ (prism (frontier (Icc (0 : Fin 2 → ℝ) 1)) univ) p ⊆ {v | v 1 = 0} := by
  refine tangentConeAt_subset (hasFDerivAt_apply 1 p) (eventually_nhdsWithin_iff.2 ?_)
  have h1 : Continuous fun y : Fin 3 → ℝ => ![y 0, y 1] := by fun_prop
  exact (h1.continuousAt.eventually (eventually_mem_frontier hp.1 h).2).mono
    fun y hy hy' => hy.1 hy'.1

/-- A branch at a wall is one of the surfaces, at one end of its strand. -/
theorem exists_of_mem_prism {p : Fin 3 → ℝ}
    (hp : p ∈ prism (frontier (Icc (0 : Fin 2 → ℝ) 1)) univ) {g : ℝ × ℝ → ℝ}
    (hg : IsLocalBranchAt sheet p g) : ∃ k, p 0 = branch k (p 1, p 2) ∧ p 0 ∈ Ioo (0 : ℝ) 1 ∧
      (p 1 = 0 ∨ p 1 = 1) ∧ fderiv ℝ g (p 1, p 2) = branchSlope k (p 1, p 2) := by
  obtain ⟨k, hk, e, -⟩ := exists_of_isLocalBranchAt hg
  have h := end_of_mem_frontier hp.1 hk.2.2 hk.1
  exact ⟨k, hk.1, h.1, h.2, e⟩

/-- The movie move in which the third strand passes over the crossing of the other two. -/
def move : MovieMove where
  toGraphic3D := graphic
  product := fun y hy t ht => by
    refine ⟨fun (k : Fin 3) hk => ?_, fun a => a.elim⟩
    have h : y 1 = 0 ∨ y 1 = 1 := (end_of_mem_frontier hy.1 hk.2.2 hk.1).2
    have h0 : y 0 = branch k (y 1, y 2) := hk.1
    rw [branch_of_end h] at h0
    exact ⟨h0.trans (branch_of_end h k t).symm, hk.2.1, ht⟩
  event := ⟨centre, by simpa [graphic] using multijetEvents_sheet⟩
  relative := by
    refine ⟨fun ε => (⋃ (s) (_ : graphic.sheetIndex s = ε), graphic.sheet s) ∩
      prism (frontier (Icc 0 1)) univ, fun _ => ∅, ⟨graphic, fun ε => rfl, fun l => ?_,
        by simp [graphic], fun p hp g hg hsub => ?_, fun a => a.elim, ?_, fun j => ?_, by simp,
        fun p hp g g' hg hg' hne => ?_⟩, rfl⟩
    · simp [graphic]
    · obtain ⟨k, -, h, -⟩ := exists_of_mem_prism hp hg
      exact one_ne_zero (tangentConeAt_prism_subset hp h
        (hsub (rfl : ![fderiv ℝ g (p 1, p 2) (1, 0), 1, 0] ∈ _)))
    · rw [show multijetEvents graphic.sheet graphic.arc = {centre} from multijetEvents_sheet]
      refine disjoint_singleton_left.2 fun h => ?_
      have := (end_of_mem_frontier h.1 (centre_mem 0).2.2 (centre_mem 0).1).2
      norm_num [centre] at this
    · obtain ⟨t, ht, ht', hj⟩ : ∃ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t ≠ 1 / 2),
          graphic.ends j = strands ht ht' := by
        fin_cases j
        exacts [⟨0, by norm_num, by norm_num, rfl⟩, ⟨1, by norm_num, by norm_num, rfl⟩]
      obtain ⟨β, H, hH, hβ⟩ := exists_relative ht ht'
      refine ⟨β, H, hH.trans hj.symm, fun ε => ?_⟩
      rw [hβ, ← hj, ← graphic.ends_fold]
      ext q
      have hq : ![q 0, q 1] = q := by ext i; fin_cases i <;> rfl
      simp [prism, hq]
    · obtain ⟨k, hk, -, h, e⟩ := exists_of_mem_prism hp hg
      obtain ⟨l, hl, -, -, e'⟩ := exists_of_mem_prism hp hg'
      exact absurd (by rw [e, e', injective_of_end h _ (hk.symm.trans hl)]) hne

end ComplementaryLemmas.TripleMove
