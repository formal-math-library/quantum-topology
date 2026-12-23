/-
The jump of the domain of a polygon across the curves of one of its edges.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Jump
import Canon.Lemmas.FloerAnalysis.TRI.CornerIdentity

/-!
# The jump formula for polygons

Cut the boundary circle of a disc in the symmetric product into edges, each lifted to angles on
a family of curves.  Across a curve of one family, at a point off the others, the windings about
the divisors jump by the passages of the angle on the edge of that family.  This is the jump
formula of Whitney disks for any number of edges, in particular for triangles.

## Main results

* `FloerAnalysis.sum_turns_eq`: whole turns along the edges give the winding of a product.
* `FloerAnalysis.hasJump_polygon`: the jump formula.
-/

noncomputable section

open Set Filter Metric Topology Complex
open HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.DivisorLift
open scoped Manifold ContDiff Real

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- Let `g` be on the circle the product of `R` over the tuple.  When, along each edge, `arg R`
plus whole turns is continuous, the winding of `g` is the sum of the increases of the turns. -/
theorem sum_turns_eq {R : S → ℂ} {g : ℂ → ℂ} {n : ℤ} (hg : HasWinding g n)
    (hgc : ContinuousOn g (sphere 0 1))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {m : ℕ} {t : ℕ → ℝ}
    (hmono : ∀ i < m, t i ≤ t (i + 1)) (hend : t m = t 0 + 2 * π)
    {c : ℕ → Fin d → Circle → S} {v : ℕ → Fin d → ℝ → ℝ}
    (hv : ∀ i < m, IsBoundaryLift (c i) u (t i) (t (i + 1)) (v i))
    (hprod : ∀ s : ℝ, ∀ P, SymmetricProductSpace.mk P =
      diskExtension u (Complex.exp (s * I)) → g (Complex.exp (s * I)) = ∏ k, R (P k))
    (N : ℕ → Fin d → ℝ → ℤ) (hne : ∀ i < m, ∀ k φ, R (c i k (Circle.exp φ)) ≠ 0)
    (hN : ∀ i < m, ∀ k,
      Continuous fun φ : ℝ => (R (c i k (Circle.exp φ))).arg + 2 * π * (N i k φ : ℝ)) :
    ∑ i ∈ Finset.range m, ∑ k, (N i k (v i k (t (i + 1))) - N i k (v i k (t i))) = n := by
  classical
  set A : ℕ → ℝ → ℝ := fun i s => ∑ k, (R (c i k (Circle.exp (v i k s)))).arg with hA
  have hϑ : ∀ i < m, ∀ s ∈ Icc (t i) (t (i + 1)),
      Complex.exp (((∑ k, ((R (c i k (Circle.exp (v i k s)))).arg +
        2 * π * (N i k (v i k s) : ℝ)) : ℝ) : ℂ) * I) =
        g (Complex.exp (s * I)) / ‖g (Complex.exp (s * I))‖ := by
    intro i hi s hs
    rw [hprod s _ ((hv i hi).2 s hs), norm_prod, ofReal_prod, ← Finset.prod_div_distrib]
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [add_mul, Complex.exp_add,
      show 2 * (π : ℂ) * (N i k (v i k s) : ℂ) * I = (N i k (v i k s) : ℂ) * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hn : ((‖R (c i k (Circle.exp (v i k s)))‖ : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne i hi k _))
    rw [eq_div_iff hn, mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have hkey := sum_angle_increase_eq hg hgc hmono hend
    (ϑ := fun i s => ∑ k, ((R (c i k (Circle.exp (v i k s)))).arg +
      2 * π * (N i k (v i k s) : ℝ)))
    (fun i hi => continuousOn_finsetSum _ fun k _ =>
      (hN i hi k).comp_continuousOn ((hv i hi).1 k)) hϑ
  set F : ℕ → ℝ := fun i => if i < m then A i (t i) else A 0 (t 0) with hF
  have hsym : ∀ (c c' : Fin d → Circle → S) (σ σ' : Fin d → ℝ),
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (σ k))) =
        SymmetricProductSpace.mk (fun k => c' k (Circle.exp (σ' k))) →
      ∑ k, (R (c k (Circle.exp (σ k)))).arg = ∑ k, (R (c' k (Circle.exp (σ' k)))).arg := by
    intro c c' σ σ' h
    obtain ⟨e, he⟩ := (mk_fibres _ _).1 h
    conv_rhs => arg 2; ext k; rw [show c' k (Circle.exp (σ' k)) =
      c (e k) (Circle.exp (σ (e k))) from congrFun he k]
    exact (Equiv.sum_comp e fun k => (R (c k (Circle.exp (σ k)))).arg).symm
  have hnext : ∀ i < m, A i (t (i + 1)) = F (i + 1) := by
    intro i hi
    have hr := (hv i hi).2 _ (right_mem_Icc.2 (hmono i hi))
    simp only [hF]
    split_ifs with h
    · exact hsym _ _ _ _ (hr.trans ((hv (i + 1) h).2 _ (left_mem_Icc.2 (hmono _ h))).symm)
    · refine hsym _ _ _ _ (hr.trans ?_)
      rw [show i + 1 = m by omega, hend, exp_add_two_pi_mul_I]
      exact ((hv 0 (by omega)).2 _ (left_mem_Icc.2 (hmono 0 (by omega)))).symm
  have hedge : ∀ i ∈ Finset.range m,
      ∑ k, ((R (c i k (Circle.exp (v i k (t (i + 1)))))).arg +
          2 * π * (N i k (v i k (t (i + 1))) : ℝ)) -
        ∑ k, ((R (c i k (Circle.exp (v i k (t i))))).arg + 2 * π * (N i k (v i k (t i)) : ℝ)) =
      2 * π * ((∑ k, (N i k (v i k (t (i + 1))) - N i k (v i k (t i))) : ℤ) : ℝ) +
        (F (i + 1) - F i) := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    rw [← hnext i hi, show F i = A i (t i) by simp [hF, hi]]
    push_cast
    simp only [hA, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hF0 : F m = F 0 := by
    simp only [hF, lt_irrefl, if_false]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl hedge, Finset.sum_add_distrib, Finset.sum_range_sub F, hF0, sub_self,
    add_zero, ← Finset.mul_sum, ← Int.cast_sum] at hkey
  exact_mod_cast mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) hkey

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- **The jump formula for polygons.**  The function `f` gives the windings of the disc at the
points off all the families `c i` of its edges.  Across a curve of the family of the edge `i₀`,
at a point off the families of the other edges, it jumps by the passages on that edge. -/
theorem hasJump_polygon {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {m : ℕ}
    (hm : 2 ≤ m) {t : ℕ → ℝ} (hmono : ∀ i < m, t i ≤ t (i + 1)) (hend : t m = t 0 + 2 * π)
    {c : ℕ → Fin d → Circle → S} (hc : ∀ i < m, CurveFamily.IsCurveFamily (c i))
    {v : ℕ → Fin d → ℝ → ℝ} (hv : ∀ i < m, IsBoundaryLift (c i) u (t i) (t (i + 1)) (v i))
    {f : S → ℤ} (hf : ∀ w, (∀ i < m, ∀ k, w ∉ range (c i k)) → HasWindingAt w u (f w))
    {i₀ : ℕ} (hi₀ : i₀ < m) (k₀ : Fin d) (θ : ℝ)
    (hp : ∀ i < m, i ≠ i₀ → ∀ j, c i₀ k₀ (Circle.exp θ) ∉ range (c i j)) :
    HasJump f (c i₀ k₀) θ (crossCount θ (v i₀ k₀ (t i₀)) (v i₀ k₀ (t (i₀ + 1)))) := by
  classical
  -- the ends of the edge lie on the neighbouring edges
  have hcirc : ∀ i < m, ∀ s ∈ Icc (t i) (t (i + 1)),
      diskExtension u (Complex.exp (s * I)) ∈ torus (range ∘ c i) := fun i hi s hs =>
    ⟨fun k => c i k (Circle.exp (v i k s)), fun k => mem_range_self _, (hv i hi).2 s hs⟩
  obtain ⟨iR, hR, hRne, hRmem⟩ : ∃ i < m, i ≠ i₀ ∧
      diskExtension u (Complex.exp (t (i₀ + 1) * I)) ∈ torus (range ∘ c i) := by
    by_cases h : i₀ + 1 < m
    · exact ⟨i₀ + 1, h, by omega, hcirc _ h _ (left_mem_Icc.2 (hmono _ h))⟩
    · refine ⟨0, by omega, by omega, ?_⟩
      rw [show i₀ + 1 = m by omega, hend, exp_add_two_pi_mul_I]
      exact hcirc 0 (by omega) _ (left_mem_Icc.2 (hmono 0 (by omega)))
  obtain ⟨iL, hL, hLne, hLmem⟩ : ∃ i < m, i ≠ i₀ ∧
      diskExtension u (Complex.exp (t i₀ * I)) ∈ torus (range ∘ c i) := by
    rcases Nat.eq_zero_or_pos i₀ with rfl | h
    · refine ⟨m - 1, by omega, by omega, ?_⟩
      rw [← exp_add_two_pi_mul_I, ← hend]
      have := hcirc (m - 1) (by omega) _ (right_mem_Icc.2 (hmono _ (by omega)))
      rwa [show m - 1 + 1 = m by omega] at this
    · have := hcirc (i₀ - 1) (by omega) _ (right_mem_Icc.2 (hmono _ (by omega)))
      rw [show i₀ - 1 + 1 = i₀ by omega] at this
      exact ⟨i₀ - 1, by omega, by omega, this⟩
  have hright : SymmetricProductSpace.mk (fun k => c i₀ k (Circle.exp (v i₀ k (t (i₀ + 1))))) ∈
      torus (range ∘ c iR) := by
    rw [(hv i₀ hi₀).2 _ (right_mem_Icc.2 (hmono _ hi₀))]
    exact hRmem
  have hleft : SymmetricProductSpace.mk (fun k => c i₀ k (Circle.exp (v i₀ k (t i₀)))) ∈
      torus (range ∘ c iL) := by
    rw [(hv i₀ hi₀).2 _ (left_mem_Icc.2 (hmono _ hi₀))]
    exact hLmem
  -- small forms at the point see the turns of `c i₀ k₀` alone
  have hsmall := (Filter.eventually_all_finset (Finset.range m)).2 fun i hi =>
    show ∀ᶠ ε : ℝ in 𝓝[>] 0, i ≠ i₀ → ∀ κ : ℂ,
        κ = ε * (I * velocity (c i₀ k₀) (Circle.exp θ)) →
      (∀ s, (∃ k, s ∈ range (c i₀ k) ∪ range (c i k)) →
        pencilForm (c i₀ k₀ (Circle.exp θ)) κ s ≠ 0 ∧
          pencilForm (c i₀ k₀ (Circle.exp θ)) (-κ) s ≠ 0) ∧
      (∀ k, Continuous fun φ : ℝ => (pencilRatio (c i₀ k₀ (Circle.exp θ)) κ
          (c i₀ k (Circle.exp φ))).arg +
        2 * π * (((if k = k₀ then ⌈(φ - θ) / (2 * π)⌉ - 1 else 0 : ℤ)) : ℝ)) ∧
      ∀ k, Continuous fun φ : ℝ => (pencilRatio (c i₀ k₀ (Circle.exp θ)) κ
          (c i k (Circle.exp φ))).arg + 2 * π * ((0 : ℤ) : ℝ) by
      by_cases h : i = i₀
      · exact Eventually.of_forall fun ε hne => absurd h hne
      · exact (eventually_arguments (hc i₀ hi₀) (hc i (Finset.mem_range.1 hi)) k₀ θ
          (hp i (Finset.mem_range.1 hi) h)).mono fun ε hε _ => hε
  obtain ⟨ε, hεt, hside⟩ := exists_sidePoint_eq (c i₀ k₀) θ
  filter_upwards [hside, hεt.eventually hsmall] with η ⟨h1, h2⟩ h
  set p := c i₀ k₀ (Circle.exp θ)
  set κ : ℂ := ε η * (I * velocity (c i₀ k₀) (Circle.exp θ))
  have hforms : ∀ i < m, ∀ k, ∀ s ∈ range (c i k),
      pencilForm p κ s ≠ 0 ∧ pencilForm p (-κ) s ≠ 0 := by
    intro i hi k s hs
    by_cases hii : i = i₀
    · subst hii
      exact (h iR (Finset.mem_range.2 hR) hRne κ rfl).1 s ⟨k, Or.inl hs⟩
    · exact (h i (Finset.mem_range.2 hi) hii κ rfl).1 s ⟨k, Or.inr hs⟩
  set N : ℕ → Fin d → ℝ → ℤ := fun i k φ =>
    if i = i₀ then (if k = k₀ then ⌈(φ - θ) / (2 * π)⌉ - 1 else 0) else 0 with hN
  have hNc : ∀ i < m, ∀ k, Continuous fun φ : ℝ =>
      (pencilRatio p κ (c i k (Circle.exp φ))).arg + 2 * π * (N i k φ : ℝ) := by
    intro i hi k
    by_cases hii : i = i₀
    · subst hii
      simp only [hN, if_true]
      exact (h iR (Finset.mem_range.2 hR) hRne κ rfl).2.1 k
    · simp only [hN, if_neg hii]
      exact (h i (Finset.mem_range.2 hi) hii κ rfl).2.2 k
  -- the forms at the two points along a section
  obtain ⟨G, hG, hGl⟩ := exists_lift p SymmetricProductSpace.isQuotientMap_mk mk_fibres
    (isCompact_closedBall (0 : ℂ) 1)
    (fun z hz r hr => (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem
      (mem_closedBall_self zero_le_one) hz hr)
    (MultiplicityUnique.continuousOn_diskExtension u)
  have hcurve : ∀ z : ℂ, ‖z‖ = 1 → ∀ P, SymmetricProductSpace.mk P = diskExtension u z →
      ∀ k, ∃ i < m, ∃ j, P k ∈ range (c i j) := by
    intro z hz P hP k
    obtain ⟨i, hi, s, hs, rfl⟩ := exists_mem_arc hend z hz
    obtain ⟨e, he⟩ := (mk_fibres _ _).1 (((hv i hi).2 s hs).trans hP.symm)
    exact ⟨i, hi, e k, _, (congrFun he k).symm⟩
  have hwind : ∀ μ, μ = κ ∨ μ = -κ →
      HasWinding (fun z => pencilEval μ (G z)) (f (pencilPoint p μ)) := by
    intro μ hμ
    have hoff : ∀ i < m, ∀ k, pencilPoint p μ ∉ range (c i k) := by
      intro i hi k hk
      have hk' := hforms i hi k _ hk
      rcases hμ with rfl | rfl
      · exact hk'.1 ((pencilForm_eq_zero_iff p _).2 rfl)
      · exact hk'.2 ((pencilForm_eq_zero_iff p _).2 rfl)
    refine hasWinding_pencilEval_of_hasDiscWinding hG hGl (fun z hz P hP k e => ?_) (hf _ hoff)
    obtain ⟨i, hi, j, hj⟩ := hcurve z (mem_sphere_zero_iff_norm.1 hz) P hP k
    exact hoff i hi j (e ▸ hj)
  have hw₀ := hwind κ (Or.inl rfl)
  have hw₁ := hwind (-κ) (Or.inr rfl)
  set g : ℂ → ℂ := fun z => pencilEval κ (G z) / pencilEval (-κ) (G z) with hg
  have hgc : ContinuousOn g (sphere 0 1) :=
    (((continuous_pencilEval κ).comp_continuousOn (hG.mono sphere_subset_closedBall))).div
      ((continuous_pencilEval (-κ)).comp_continuousOn (hG.mono sphere_subset_closedBall))
      fun z hz => hw₁.ne_zero (mem_sphere_zero_iff_norm.1 hz)
  obtain ⟨n, hn⟩ := exists_hasWinding hgc fun z hz =>
    div_ne_zero (hw₀.ne_zero hz)
      (hw₁.ne_zero hz)
  have hsum : f (pencilPoint p κ) = n + f (pencilPoint p (-κ)) :=
    hw₀.unique ((hn.mul hw₁).congr fun z hz => by
      simp only [hg]
      rw [div_mul_cancel₀ _ (hw₁.ne_zero hz)])
  have hturns := sum_turns_eq (R := pencilRatio p κ) hn hgc hmono hend hv
    (fun s P hP => by
      obtain ⟨α, hα, e⟩ := hGl _ (by simp [Complex.norm_exp_ofReal_mul_I]) P hP
      simp only [hg, e, pencilEval_smul_coordVec, pencilRatio, Finset.prod_div_distrib]
      rw [mul_div_mul_left _ _ hα])
    N (fun i hi k φ => div_ne_zero (hforms i hi k _ ⟨_, rfl⟩).1 (hforms i hi k _ ⟨_, rfl⟩).2) hNc
  rw [Finset.sum_eq_single i₀ (fun i _ hne => by simp [hN, hne])
      (fun h' => absurd (Finset.mem_range.2 hi₀) h'),
    Finset.sum_eq_single k₀ (fun k _ hk => by simp [hN, hk]) (by simp)] at hturns
  simp only [hN, if_true] at hturns
  rw [← ceil_sub_ceil_eq_crossCount (endAngle_ne hleft (hp iL hL hLne))
    (endAngle_ne hright (hp iR hR hRne)), ← h1, ← h2, hsum]
  omega

end FloerAnalysis
