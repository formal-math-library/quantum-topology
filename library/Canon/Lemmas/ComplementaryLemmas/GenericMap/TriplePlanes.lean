/-
Three fold planes that cross at one point.
-/
import Canon.Lemmas.Geometry.Manifold.SelfCrossingSurface

/-!
# Three fold planes that cross at one point

The graphic in `ℝ² × I` with the three fold planes `y₀ = 0`, `y₀ = y₁` and
`y₀ = 2 y₁ + (y₂ - 1/2)`.  They are in general position and meet at the point `(0, 0, 1/2)`; inside
each time slice they are lines of different slopes, which cross in pairs at all times other than
`1/2`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.TriplePlanes

open GenericMap

/-- The slopes of the lines inside a time slice. -/
def slope : Fin 3 → ℝ := ![0, 1, 2]

/-- The speeds of the lines. -/
def speed : Fin 3 → ℝ := ![0, 0, 1]

/-- The height of a line of the slice at time `t`, over `0`. -/
def shift (t : ℝ) (k : Fin 3) : ℝ := speed k * (t - 1 / 2)

/-- The lines of the slice at time `t`. -/
def line (t : ℝ) (k : Fin 3) : Set (Fin 2 → ℝ) := {q | q 0 = slope k * q 1 + shift t k}

/-- The three fold planes. -/
def plane (k : Fin 3) : Set (Fin 3 → ℝ) :=
  {y | y 0 = slope k * y 1 + shift (y 2) k ∧ y 2 ∈ Icc (0 : ℝ) 1}

theorem slope_injective : Function.Injective slope := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp [slope] at h ⊢

/-- The three lines of a slice have a common point only at time `1/2`. -/
theorem eq_half_of_mem_line {t : ℝ} {q : Fin 2 → ℝ} (h : ∀ k, q ∈ line t k) : t = 1 / 2 := by
  have h0 : q 0 = slope 0 * q 1 + shift t 0 := h 0
  have h1 : q 0 = slope 1 * q 1 + shift t 1 := h 1
  have h2 : q 0 = slope 2 * q 1 + shift t 2 := h 2
  simp [slope, shift, speed] at h0 h1 h2
  linarith

/-- The tangent directions of a line are those of the parallel line through the origin. -/
theorem tangentConeAt_line {t : ℝ} {k : Fin 3} {p : Fin 2 → ℝ} (hp : p ∈ line t k) :
    tangentConeAt ℝ (line t k) p = {v | v 0 = slope k * v 1} := by
  have hp' : p 0 = slope k * p 1 + shift t k := hp
  have hc (i : Fin 2) : Continuous fun q : Fin 2 → ℝ => q i := continuous_apply i
  refine subset_antisymm (fun v hv => ?_) fun v hv => ?_
  · have hcl : IsClosed {v : Fin 2 → ℝ | v 0 = slope k * v 1} :=
      isClosed_eq (hc 0) (continuous_const.mul (hc 1))
    obtain ⟨α, l, hl, c, d, -, hd, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
    refine hcl.mem_of_tendsto hcd (hd.mono fun n hn => ?_)
    have hn' : p 0 + d n 0 = slope k * (p 1 + d n 1) + shift t k := hn
    show c n * d n 0 = slope k * (c n * d n 1)
    linear_combination c n * hn' - c n * hp'
  · have h := mem_tangentConeAt_of_segment_subset (x := p) (y := p + v) (s := line t k) ?_
    · simpa using h
    · rintro q ⟨a, c, -, -, hac, rfl⟩
      have hv' : v 0 = slope k * v 1 := hv
      show a * p 0 + c * (p 0 + v 0) = slope k * (a * p 1 + c * (p 1 + v 1)) + shift t k
      rw [hv', hp']
      linear_combination (shift t k) * hac

/-- The graphic in the plane with the three lines of a slice at a time other than `1/2`. -/
def lines {t : ℝ} (ht : t ≠ 1 / 2) : Graphic2D (univ : Set (Fin 2 → ℝ)) where
  Curve := Fin 3
  curve := line t
  foldIndex := fun _ => 1
  morse := ∅
  morseIndex := fun p => (Finset.notMem_empty _ p.2).elim
  cusp := ∅
  cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
  subset := subset_univ _
  isPreconnected := fun k => by
    refine Convex.isPreconnected fun x hx y hy a c _ _ hac => ?_
    have hx' : x 0 = slope k * x 1 + shift t k := hx
    have hy' : y 0 = slope k * y 1 + shift t k := hy
    show a * x 0 + c * y 0 = slope k * (a * x 1 + c * y 1) + shift t k
    rw [hx', hy']
    linear_combination (shift t k) * hac
  isLocalGraph := fun k p _ => ⟨fun s => slope k * s + shift t k,
    (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const, univ, univ_mem, by simp [line]⟩
  closure_subset := fun k => by
    have hc (i : Fin 2) : Continuous fun q : Fin 2 → ℝ => q i := continuous_apply i
    have h : IsClosed (line t k) :=
      isClosed_eq (hc 0) ((continuous_const.mul (hc 1)).add continuous_const)
    rw [h.closure_eq]
    exact fun q hq => Or.inl (Or.inl hq.1)
  disjoint := fun _ => by simp
  disjoint_morse_cusp := by simp
  transverse := fun k l h p hp e => by
    rw [tangentConeAt_line hp.1, tangentConeAt_line hp.2] at e
    have hm : (![slope k, 1] : Fin 2 → ℝ) ∈ {v : Fin 2 → ℝ | v 0 = slope l * v 1} := e ▸ (by simp)
    exact h (slope_injective (by simpa using hm))
  no_triple := fun c p hp => ht <| eq_half_of_mem_line (q := p) fun k => by
    obtain ⟨i, rfl⟩ := Finite.surjective_of_injective c.injective k
    exact hp i
  morse_model := fun p => (Finset.notMem_empty _ p.2).elim
  cusp_model := fun p => (Finset.notMem_empty _ p.2).elim

/-- The function whose graph is the `k`-th plane. -/
def branch (k : Fin 3) (u : ℝ × ℝ) : ℝ := slope k * u.1 + shift u.2 k

/-- The differential of that function. -/
def branchSlope (k : Fin 3) : ℝ × ℝ →L[ℝ] ℝ :=
  slope k • ContinuousLinearMap.fst ℝ ℝ ℝ + speed k • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem hasFDerivAt_branch (k : Fin 3) (u : ℝ × ℝ) :
    HasFDerivAt (branch k) (branchSlope k) u := by
  have h : branch k = fun u => branchSlope k u + -(speed k * (1 / 2)) := by
    funext u
    simp only [branch, shift, branchSlope, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  rw [h]
  exact (branchSlope k).hasFDerivAt.add_const _

theorem contDiff_branch (k : Fin 3) : ContDiff ℝ ∞ (branch k) :=
  (contDiff_const.mul contDiff_fst).add (contDiff_const.mul (contDiff_snd.sub contDiff_const))

theorem branchSlope_injective : Function.Injective branchSlope := fun k l h =>
  slope_injective (by simpa [branchSlope] using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) h)

/-- A local branch of a fold plane is that plane. -/
theorem exists_of_isLocalBranchAt {p : Fin 3 → ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsLocalBranchAt plane p g) :
    ∃ k, p ∈ plane k ∧ fderiv ℝ g (p 1, p 2) = branchSlope k ∧
      ∀ᶠ u in 𝓝 (p 1, p 2), u.2 ∈ Icc (0 : ℝ) 1 → g u = branch k u := by
  obtain ⟨hg, hp0, k, hk, U, hU, hb⟩ := h
  have hgd : DifferentiableAt ℝ g (p 1, p 2) := hg.differentiableAt (by simp)
  have hpt : ∀ c : ℝ × ℝ → ℝ, Tendsto c (𝓝 (p 1, p 2)) (𝓝 (p 0)) →
      Tendsto (fun u : ℝ × ℝ => ![c u, u.1, u.2]) (𝓝 (p 1, p 2)) (𝓝 p) := by
    intro c hc
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    exacts [hc, continuous_fst.tendsto (p 1, p 2), continuous_snd.tendsto (p 1, p 2)]
  have hev : ∀ᶠ u in 𝓝 (p 1, p 2), u.2 ∈ Icc (0 : ℝ) 1 → g u = branch k u := by
    have hr := hpt (branch k) ((contDiff_branch k).continuous.tendsto' _ _ hk.1.symm)
    filter_upwards [hpt g (hp0 ▸ hgd.continuousAt) hU, hr hU] with u hu hu' hu2
    exact (hb _ hu _ ⟨⟨rfl, hu2⟩, hu'⟩ rfl rfl rfl).1
  exact ⟨k, hk, SelfCrossing.fderiv_eq_of_slab hk.2 hgd (hasFDerivAt_branch k _) hev, hev⟩

/-- The planes are local branches at each of their points. -/
theorem isLocalBranchAt {k : Fin 3} {p : Fin 3 → ℝ} (hp : p ∈ plane k) :
    IsLocalBranchAt plane p (branch k) :=
  ⟨(contDiff_branch k).contDiffAt, hp.1.symm, k, hp, univ, univ_mem,
    fun _ _ _ hr _ h2 hq => ⟨hq, h2 ▸ hr.1.2⟩⟩

/-- Two branches in different tangent planes meet in a line transverse to the time slices. -/
theorem eq_zero_of_tangent {p : Fin 3 → ℝ} {g g' : ℝ × ℝ → ℝ}
    (h : IsLocalBranchAt plane p g) (h' : IsLocalBranchAt plane p g')
    (hne : fderiv ℝ g (p 1, p 2) ≠ fderiv ℝ g' (p 1, p 2)) {v : Fin 3 → ℝ} (hv : v 2 = 0)
    (h₁ : v 0 = fderiv ℝ g (p 1, p 2) (v 1, v 2))
    (h₂ : v 0 = fderiv ℝ g' (p 1, p 2) (v 1, v 2)) : v = 0 := by
  obtain ⟨k, -, e, -⟩ := exists_of_isLocalBranchAt h
  obtain ⟨l, -, e', -⟩ := exists_of_isLocalBranchAt h'
  have hkl : slope k ≠ slope l := fun hkl => hne (by rw [e, e', slope_injective hkl])
  rw [e, hv] at h₁
  rw [e', hv] at h₂
  simp only [branchSlope, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, add_zero] at h₁ h₂
  have h1 : v 1 = 0 := by
    have h' : (slope k - slope l) * v 1 = 0 := by rw [sub_mul, ← h₁, ← h₂, sub_self]
    exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hkl)
  ext i
  fin_cases i
  exacts [by simpa [h1] using h₁, h1, hv]

/-- The direction of a plane inside the time slice is tangent to it. -/
theorem mem_tangentConeAt_plane {k : Fin 3} {p : Fin 3 → ℝ} (hp : p ∈ plane k) :
    ![slope k, 1, 0] ∈ tangentConeAt ℝ (plane k) p := by
  have h := mem_tangentConeAt_of_segment_subset (x := p) (y := p + ![slope k, 1, 0])
    (s := plane k) ?_
  · simpa using h
  · rintro q ⟨a, c, -, -, hac, rfl⟩
    have h2 : a * p 2 + c * (p 2 + 0) = p 2 := by rw [add_zero, ← add_mul, hac, one_mul]
    refine ⟨?_, ?_⟩
    · show a * p 0 + c * (p 0 + slope k) =
        slope k * (a * p 1 + c * (p 1 + 1)) + shift (a * p 2 + c * (p 2 + 0)) k
      rw [h2, hp.1]
      linear_combination (shift (p 2) k) * hac
    · show a * p 2 + c * (p 2 + 0) ∈ Icc (0 : ℝ) 1
      rw [h2]
      exact hp.2

/-- The tangent directions of a fold plane lie in its tangent plane. -/
theorem tangentConeAt_plane_subset {k : Fin 3} {p : Fin 3 → ℝ} (hp : p ∈ plane k) :
    tangentConeAt ℝ (plane k) p ⊆ {v | v 0 = slope k * v 1 + speed k * v 2} := fun v hv => by
  have hc (i : Fin 3) : Continuous fun q : Fin 3 → ℝ => q i := continuous_apply i
  have hcl : IsClosed {v : Fin 3 → ℝ | v 0 = slope k * v 1 + speed k * v 2} :=
    isClosed_eq (hc 0) ((continuous_const.mul (hc 1)).add (continuous_const.mul (hc 2)))
  obtain ⟨α, l, hl, c, d, -, hd, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  refine hcl.mem_of_tendsto hcd (hd.mono fun n hn => ?_)
  have hn' : p 0 + d n 0 = slope k * (p 1 + d n 1) + speed k * (p 2 + d n 2 - 1 / 2) := hn.1
  have hp' : p 0 = slope k * p 1 + speed k * (p 2 - 1 / 2) := hp.1
  show c n * d n 0 = slope k * (c n * d n 1) + speed k * (c n * d n 2)
  linear_combination c n * hn' - c n * hp'

theorem convex_plane (k : Fin 3) : Convex ℝ (plane k) := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a c ha hc hac
  refine ⟨?_, (convex_Icc (0 : ℝ) 1) hx' hy' ha hc hac⟩
  show a * x 0 + c * y 0 =
    slope k * (a * x 1 + c * y 1) + speed k * (a * x 2 + c * y 2 - 1 / 2)
  rw [hx, hy, shift, shift]
  linear_combination (speed k * (1 / 2)) * (-hac)

theorem isClosed_plane (k : Fin 3) : IsClosed (plane k) := by
  have hc (i : Fin 3) : Continuous fun y : Fin 3 → ℝ => y i := continuous_apply i
  exact (isClosed_eq (hc 0) ((continuous_const.mul (hc 1)).add
    (continuous_const.mul ((hc 2).sub continuous_const)))).inter (isClosed_Icc.preimage (hc 2))

/-- At most three branches have different tangent planes at a point. -/
theorem not_pairwise {n : ℕ} (hn : 3 < n) {p : Fin 3 → ℝ} {g : Fin n → ℝ × ℝ → ℝ}
    (h : ∀ i, IsLocalBranchAt plane p (g i)) :
    ¬ Pairwise fun i j => fderiv ℝ (g i) (p 1, p 2) ≠ fderiv ℝ (g j) (p 1, p 2) := by
  intro hg
  choose k _ hk _ using fun i => exists_of_isLocalBranchAt (h i)
  have hinj : Function.Injective k := fun i j hij => by
    by_contra hne
    exact hg hne (by rw [hk, hk, hij])
  have := Fintype.card_le_of_injective k hinj
  simp at this
  omega

/-- The graphic in `ℝ² × I` with the three fold planes. -/
def graphic : Graphic3D (univ : Set (Fin 2 → ℝ)) where
  Sheet := Fin 3
  sheet := plane
  sheetIndex := fun _ => 1
  Arc := Empty
  arc := fun a => a.elim
  arcLabel := fun a => a.elim
  point := ∅
  pointLabel := fun p => (Finset.notMem_empty _ p.2).elim
  ends := ![lines (t := 0) (by norm_num), lines (t := 1) (by norm_num)]
  subset := by
    rintro y ((hy | hy) | hy)
    · obtain ⟨k, hy⟩ := mem_iUnion.1 hy
      exact ⟨mem_univ _, hy.2⟩
    · obtain ⟨a, -⟩ := mem_iUnion.1 hy
      exact a.elim
    · simp at hy
  sheet_isPreconnected := fun k => (convex_plane k).isPreconnected
  arc_isPreconnected := fun a => a.elim
  sheet_isLocalGraph := fun k p _ => by
    refine ⟨1, fun _ => branch k, fun _ => (contDiff_branch k).contDiffAt,
      fun i j hij => (hij (Subsingleton.elim i j)).elim, univ, univ_mem, ?_⟩
    ext q
    simp [plane, prism, branch]
  arc_isLocalGraph := fun a => a.elim
  closure_sheet := fun k => by
    rw [(isClosed_plane k).closure_eq]
    exact fun q hq => Or.inl (Or.inl hq.1)
  closure_arc := fun a => a.elim
  disjoint_arc := fun a => a.elim
  disjoint_point := by simp
  transverse := fun k l h p hp e => h <| slope_injective <| by
    have := tangentConeAt_plane_subset hp.2 (e ▸ mem_tangentConeAt_plane hp.1)
    simpa using this
  transverse_branch := fun p g g' h h' e => by
    obtain ⟨k, -, d, hk⟩ := exists_of_isLocalBranchAt h
    obtain ⟨l, -, d', hl⟩ := exists_of_isLocalBranchAt h'
    obtain rfl : k = l := branchSlope_injective (d.symm.trans (e.trans d'))
    have ht : Tendsto (fun q : Fin 3 → ℝ => (q 1, q 2)) (𝓝 p) (𝓝 (p 1, p 2)) :=
      ((continuous_apply 1).prodMk (continuous_apply 2)).tendsto p
    refine ⟨_, ht.eventually (hk.and hl), fun q ⟨⟨hq, hq'⟩, hs⟩ => ?_⟩
    obtain ⟨i, hs⟩ := mem_iUnion.1 hs
    rw [hq hs.2, hq' hs.2]
  transverse_arc := fun _ a => a.elim
  no_quadruple := fun p g hg => not_pairwise (by norm_num) hg
  finite_events := by
    refine finite_empty.subset ?_
    rintro p ⟨g, g', h, h', hne, v, hv, hv2, h₁, h₂⟩
    exact hv (eq_zero_of_tangent h h' hne hv2 h₁ h₂)
  transverse_triple := fun p g hg h v hv => by
    choose k _ hk _ using fun i => exists_of_isLocalBranchAt (hg i)
    have hinj : Function.Injective k := fun i j hij => by
      by_contra hne
      exact h hne (by rw [hk, hk, hij])
    have hv' : ∀ l, v 0 = slope l * v 1 + speed l * v 2 := fun l => by
      obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hinj l
      simpa [hk, branchSlope] using hv i
    have h0 := hv' 0
    have h1 := hv' 1
    have h2 := hv' 2
    simp [slope, speed] at h0 h1 h2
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
    ext y
    fin_cases j <;> simp [Graphic2D.foldLocus, lines, plane, line, and_comm]
  ends_morse := fun j i => by
    ext y
    fin_cases j <;> simp [Graphic2D.morseLocus, lines]
  ends_cusp := fun j i => by
    ext y
    fin_cases j <;> simp [Graphic2D.cuspLocus, lines]

end ComplementaryLemmas.TriplePlanes
