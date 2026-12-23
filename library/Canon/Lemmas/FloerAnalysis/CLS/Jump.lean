/-
The jump of the domain of a Whitney disk across a curve.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SideRatio
import Canon.Lemmas.FloerAnalysis.TRI.PencilDiscWinding

/-!
# The jump formula

Let `u` be a Whitney disk of two curve families with boundary angles `v` on the arc of the
family `a`.  Across `a k` at an angle `θ`, at a point off `b`, the windings about the divisors
jump by the number of times that `v k` passes `θ`; the same holds for `b` with the arc from `i`
to `-i`.  The proof takes one section of the lines at the point of the curve: its forms at the two
side points wind the two windings, and their quotient is on the boundary the product over the
tuple of the ratio of the side points, whose argument is known along every curve.

## Main results

* `FloerAnalysis.hasJump_lower`, `FloerAnalysis.hasJump_upper`: the jump formula.
-/

noncomputable section

open Set Filter Metric Topology Complex
open HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.DivisorLift
open scoped Manifold ContDiff Real

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- Continuous arguments of `R` along the curves of two families give the winding of the product
of `R` over the tuple of a boundary loop: when the arguments are `arg R` plus whole turns, the
whole turns are all that is left. -/
theorem hasWinding_prod_of_arguments {R : S → ℂ} {g : ℂ → ℂ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {c₁ c₂ : Fin d → Circle → S}
    {v₁ v₂ : Fin d → ℝ → ℝ} (h₁ : IsBoundaryLift c₁ u (-(π / 2)) (π / 2) v₁)
    (h₂ : IsBoundaryLift c₂ u (π / 2) (3 * π / 2) v₂) (N₁ N₂ : Fin d → ℝ → ℤ)
    (hne₁ : ∀ k φ, R (c₁ k (Circle.exp φ)) ≠ 0) (hne₂ : ∀ k φ, R (c₂ k (Circle.exp φ)) ≠ 0)
    (hc₁ : ∀ k, Continuous fun φ : ℝ => (R (c₁ k (Circle.exp φ))).arg + 2 * π * (N₁ k φ : ℝ))
    (hc₂ : ∀ k, Continuous fun φ : ℝ => (R (c₂ k (Circle.exp φ))).arg + 2 * π * (N₂ k φ : ℝ))
    (hg : ∀ t : ℝ, ∀ p, SymmetricProductSpace.mk p =
      diskExtension u (Complex.exp (t * Complex.I)) → g (Complex.exp (t * Complex.I)) = ∏ k, R (p k)) :
    HasWinding g (∑ k, (N₁ k (v₁ k (π / 2)) - N₁ k (v₁ k (-(π / 2)))) +
      ∑ k, (N₂ k (v₂ k (3 * π / 2)) - N₂ k (v₂ k (π / 2)))) := by
  have harc : ∀ {c : Fin d → Circle → S} {v : Fin d → ℝ → ℝ} {t₀ t₁ : ℝ}
      (N : Fin d → ℝ → ℤ), IsBoundaryLift c u t₀ t₁ v →
      (∀ k φ, R (c k (Circle.exp φ)) ≠ 0) →
      (∀ k, Continuous fun φ : ℝ => (R (c k (Circle.exp φ))).arg + 2 * π * (N k φ : ℝ)) →
      ContinuousOn
        (fun t => ∑ k, ((R (c k (Circle.exp (v k t)))).arg + 2 * π * (N k (v k t) : ℝ)))
        (Icc t₀ t₁) ∧
      ∀ t ∈ Icc t₀ t₁,
        Complex.exp ((∑ k, ((R (c k (Circle.exp (v k t)))).arg + 2 * π * (N k (v k t) : ℝ)) :
          ℝ) * Complex.I) =
        g (Complex.exp (t * Complex.I)) / ‖g (Complex.exp (t * Complex.I))‖ := by
    intro c v t₀ t₁ N hv hne hc
    refine ⟨continuousOn_finsetSum _ fun k _ => (hc k).comp_continuousOn (hv.1 k),
      fun t ht => ?_⟩
    rw [hg t _ (hv.2 t ht), norm_prod, Complex.ofReal_prod, ← Finset.prod_div_distrib]
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [add_mul, Complex.exp_add,
      show 2 * (π : ℂ) * (N k (v k t) : ℂ) * Complex.I = (N k (v k t) : ℂ) * (2 * π * Complex.I)
        by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hn : ((‖R (c k (Circle.exp (v k t)))‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne k _))
    rw [eq_div_iff hn, mul_comm, Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨cA, eA⟩ := harc N₁ h₁ hne₁ hc₁
  obtain ⟨cB, eB⟩ := harc N₂ h₂ hne₂ hc₂
  refine ⟨_, _, cA, cB, eA, eB, ?_⟩
  have ends : ∀ {c c' : Fin d → Circle → S} {σ σ' : Fin d → ℝ},
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (σ k))) =
        SymmetricProductSpace.mk (fun k => c' k (Circle.exp (σ' k))) →
      ∑ k, (R (c k (Circle.exp (σ k)))).arg = ∑ k, (R (c' k (Circle.exp (σ' k)))).arg := by
    intro c c' σ σ' h
    obtain ⟨e, he⟩ := (mk_fibres _ _).1 h
    conv_rhs => arg 2; ext k; rw [show c' k (Circle.exp (σ' k)) =
      c (e k) (Circle.exp (σ (e k))) from congrFun he k]
    exact (Equiv.sum_comp e fun k => (R (c k (Circle.exp (σ k)))).arg).symm
  have hπ := neg_pi_div_two_le_pi_div_two
  have hπ' := pi_div_two_le_three_pi_div_two
  have e₁ : ∑ k, (R (c₁ k (Circle.exp (v₁ k (π / 2))))).arg =
      ∑ k, (R (c₂ k (Circle.exp (v₂ k (π / 2))))).arg :=
    ends ((h₁.2 _ (right_mem_Icc.2 hπ)).trans (h₂.2 _ (left_mem_Icc.2 hπ')).symm)
  have e₂ : ∑ k, (R (c₁ k (Circle.exp (v₁ k (-(π / 2)))))).arg =
      ∑ k, (R (c₂ k (Circle.exp (v₂ k (3 * π / 2))))).arg := by
    refine ends ((h₁.2 _ (left_mem_Icc.2 hπ)).trans ?_)
    rw [ModelDisk.exp_neg_pi_div_two_mul_I, h₂.2 _ (right_mem_Icc.2 hπ'), ModelDisk.exp_three_pi_div_two_mul_I]
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

omit [RiemannSurface S] [Nonempty S] in
/-- The side points are the points of the forms of `± ε i v`. -/
theorem exists_sidePoint_eq (c : Circle → S) (θ : ℝ) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝[>] 0) ∧ ∀ᶠ η in 𝓝[>] 0,
      pencilPoint (c (Circle.exp θ)) (ε η * (I * velocity c (Circle.exp θ))) =
        sidePoint c θ η ∧
      pencilPoint (c (Circle.exp θ)) (-(ε η * (I * velocity c (Circle.exp θ)))) =
        sidePoint c θ (-η) := by
  set p := c (Circle.exp θ)
  set v := velocity c (Circle.exp θ)
  have hr := radius_pos p
  have hden : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < radius p - η * ‖v‖ := by
    have h : Continuous fun η : ℝ => radius p - η * ‖v‖ := by fun_prop
    exact ((h.tendsto' 0 (radius p) (by simp)).mono_left nhdsWithin_le_nhds).eventually
      (eventually_gt_nhds hr)
  refine ⟨fun η => η / (radius p - η * ‖v‖), tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩, ?_⟩
  · have h : ContinuousAt (fun η : ℝ => η / (radius p - η * ‖v‖)) 0 :=
      continuousAt_id.div (by fun_prop) (by simpa using hr.ne')
    have := h.tendsto
    simp only [zero_mul, sub_zero, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [hden, self_mem_nhdsWithin] with η h1 h2
    exact mem_Ioi.2 (div_pos h2 h1)
  · filter_upwards [hden, self_mem_nhdsWithin] with η h1 h2
    have h2 : 0 < η := h2
    set e := η / (radius p - η * ‖v‖) with he
    have hnorm : ‖(e : ℂ) * (I * v)‖ = e * ‖v‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, one_mul, Real.norm_eq_abs,
        abs_of_pos (div_pos h2 h1)]
    have hval : e * (radius p / (1 + e * ‖v‖)) = η := by
      rw [he]
      field_simp
      ring_nf
    have hc : ((e : ℂ) * (I * v)) * ((radius p / (1 + e * ‖v‖) : ℝ) : ℂ) =
        (η : ℂ) * (I * v) := by
      conv_rhs => rw [← hval]
      push_cast
      ring
    constructor
    · simp only [pencilPoint, pencilCoord, sidePoint, hnorm, hc, p, v]
    · simp only [pencilPoint, pencilCoord, sidePoint, norm_neg, hnorm, neg_mul, hc, p, v,
        Complex.ofReal_neg]

/-- The windings at the two side points of a curve differ by the whole turns of the arguments of
the ratio. -/
theorem jump_eq_of_arguments {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    {va vb : Fin d → ℝ → ℝ} (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va)
    (hvb : IsBoundaryLift b u (π / 2) (3 * π / 2) vb) {p : S} {κ : ℂ}
    (hforms : ∀ s, (∃ k, s ∈ range (a k) ∪ range (b k)) →
      pencilForm p κ s ≠ 0 ∧ pencilForm p (-κ) s ≠ 0)
    (Na Nb : Fin d → ℝ → ℤ)
    (hca : ∀ k, Continuous fun φ : ℝ =>
      (pencilRatio p κ (a k (Circle.exp φ))).arg + 2 * π * (Na k φ : ℝ))
    (hcb : ∀ k, Continuous fun φ : ℝ =>
      (pencilRatio p κ (b k (Circle.exp φ))).arg + 2 * π * (Nb k φ : ℝ))
    {f : S → ℤ}
    (hf : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → HasWindingAt w u (f w)) :
    f (pencilPoint p κ) - f (pencilPoint p (-κ)) =
      ∑ k, (Na k (va k (π / 2)) - Na k (va k (-(π / 2)))) +
        ∑ k, (Nb k (vb k (3 * π / 2)) - Nb k (vb k (π / 2))) := by
  have hcurve : ∀ z : ℂ, ‖z‖ = 1 → ∀ P, SymmetricProductSpace.mk P = diskExtension u z →
      ∀ k, ∃ j, P k ∈ range (a j) ∪ range (b j) := by
    intro z hz P hP k
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    rw [diskExtension, dif_pos hzb] at hP
    rcases le_total 0 z.re with hre | hre
    · obtain ⟨P', hP', hq'⟩ := hu.2.2.1 ⟨z, hzb⟩ hz hre
      obtain ⟨e, rfl⟩ := (mk_fibres P' P).1 (hq'.trans hP.symm)
      exact ⟨e k, Or.inl (hP' (e k))⟩
    · obtain ⟨P', hP', hq'⟩ := hu.2.2.2 ⟨z, hzb⟩ hz hre
      obtain ⟨e, rfl⟩ := (mk_fibres P' P).1 (hq'.trans hP.symm)
      exact ⟨e k, Or.inr (hP' (e k))⟩
  have hside : ∀ μ, μ = κ ∨ μ = -κ →
      (∀ k, pencilPoint p μ ∉ range (a k)) ∧ (∀ k, pencilPoint p μ ∉ range (b k)) := by
    intro μ hμ
    have key : ∀ s, (∃ k, s ∈ range (a k) ∪ range (b k)) → s ≠ pencilPoint p μ := by
      intro s hs e
      have h := hforms s hs
      rcases hμ with rfl | rfl
      · exact h.1 ((pencilForm_eq_zero_iff p _).2 e)
      · exact h.2 ((pencilForm_eq_zero_iff p _).2 e)
    exact ⟨fun k hk => key _ ⟨k, Or.inl hk⟩ rfl, fun k hk => key _ ⟨k, Or.inr hk⟩ rfl⟩
  obtain ⟨G, hG, hGl⟩ := exists_lift p SymmetricProductSpace.isQuotientMap_mk mk_fibres
    (isCompact_closedBall (0 : ℂ) 1)
    (fun z hz t ht => (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem
      (mem_closedBall_self zero_le_one) hz ht)
    (MultiplicityUnique.continuousOn_diskExtension u)
  have hwind : ∀ μ, μ = κ ∨ μ = -κ →
      HasWinding (fun z => pencilEval μ (G z)) (f (pencilPoint p μ)) := by
    intro μ hμ
    refine hasWinding_pencilEval_of_hasDiscWinding hG hGl (fun z hz P hP k e => ?_)
      (hf _ (hside μ hμ).1 (hside μ hμ).2)
    obtain ⟨j, hj⟩ := hcurve z (mem_sphere_zero_iff_norm.1 hz) P hP k
    rw [e] at hj
    rcases hj with hj | hj
    · exact (hside μ hμ).1 j hj
    · exact (hside μ hμ).2 j hj
  have hne : ∀ {c : Fin d → Circle → S}, (∀ k, ∀ s ∈ range (c k),
      ∃ j, s ∈ range (a j) ∪ range (b j)) → ∀ k φ, pencilRatio p κ (c k (Circle.exp φ)) ≠ 0 :=
    fun hc k φ => div_ne_zero (hforms _ (hc k _ ⟨_, rfl⟩)).1 (hforms _ (hc k _ ⟨_, rfl⟩)).2
  have hg := hasWinding_prod_of_arguments (R := pencilRatio p κ)
    (g := fun z => pencilEval κ (G z) / pencilEval (-κ) (G z)) hva hvb Na Nb
    (hne fun k s hs => ⟨k, Or.inl hs⟩) (hne fun k s hs => ⟨k, Or.inr hs⟩) hca hcb
    fun t P hP => by
      obtain ⟨α, hα, e⟩ := hGl _ (by simp [Complex.norm_exp_ofReal_mul_I]) P hP
      simp only [e, pencilEval_smul_coordVec, pencilRatio, Finset.prod_div_distrib]
      rw [mul_div_mul_left _ _ hα]
  have := ((hg.mul (hwind (-κ) (Or.inr rfl))).congr (h := fun z => pencilEval κ (G z))
    fun z hz => by rw [div_mul_cancel₀ _ ((hwind (-κ) (Or.inr rfl)).ne_zero hz)]).unique (hwind κ (Or.inl rfl))
  omega

omit [Nonempty S] in
/-- Near a point of one curve of a family that is off the other family: the whole turns of the
arguments of the ratio are those of that curve, and nowhere else. -/
theorem eventually_arguments {c e : Fin d → Circle → S} (hc : CurveFamily.IsCurveFamily c)
    (he : CurveFamily.IsCurveFamily e) (k₀ : Fin d) (θ : ℝ)
    (hp : ∀ j, c k₀ (Circle.exp θ) ∉ range (e j)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ κ : ℂ, κ = ε * (I * velocity (c k₀) (Circle.exp θ)) →
      (∀ s, (∃ k, s ∈ range (c k) ∪ range (e k)) →
        pencilForm (c k₀ (Circle.exp θ)) κ s ≠ 0 ∧
          pencilForm (c k₀ (Circle.exp θ)) (-κ) s ≠ 0) ∧
      (∀ k, Continuous fun φ : ℝ => (pencilRatio (c k₀ (Circle.exp θ)) κ
          (c k (Circle.exp φ))).arg +
        2 * π * (((if k = k₀ then ⌈(φ - θ) / (2 * π)⌉ - 1 else 0 : ℤ)) : ℝ)) ∧
      ∀ k, Continuous fun φ : ℝ => (pencilRatio (c k₀ (Circle.exp θ)) κ
          (e k (Circle.exp φ))).arg + 2 * π * ((0 : ℤ) : ℝ) := by
  set p := c k₀ (Circle.exp θ) with hpdef
  set K := (⋃ j, range (e j)) ∪ ⋃ j ∈ ({k₀}ᶜ : Set (Fin d)), range (c j) with hKdef
  have hK : IsClosed K :=
    (isClosed_iUnion_of_finite fun j => (isCompact_range (he.continuous j)).isClosed).union
      ((Set.toFinite _).isClosed_biUnion fun j _ => (isCompact_range (hc.continuous j)).isClosed)
  have hpK : p ∉ K := by
    rintro (h | h)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hp j hj
    · simp only [mem_iUnion] at h
      obtain ⟨j, hj, hs⟩ := h
      exact Set.disjoint_left.1 (hc.disjoint (show j ≠ k₀ from hj)) hs ⟨_, rfl⟩
  filter_upwards [eventually_sideRatio (hc.injective k₀) (hc.contMDiff k₀) θ
    (hc.velocity_ne_zero k₀ _) hK hpK] with ε hε κ hκ
  obtain ⟨hforms, hre, hcont⟩ := hε κ hκ
  have small : ∀ {g : Circle → S}, Continuous g → range g ⊆ K →
      Continuous fun φ : ℝ => (pencilRatio p κ (g (Circle.exp φ))).arg + 2 * π * ((0 : ℤ) : ℝ) := by
    intro g hg hgK
    refine Continuous.add ?_ continuous_const
    refine continuous_iff_continuousAt.2 fun φ => ?_
    have hmem : g (Circle.exp φ) ∈ K := hgK ⟨_, rfl⟩
    exact ContinuousAt.comp (g := Complex.arg) (f := fun ψ : ℝ => pencilRatio p κ (g (Circle.exp ψ)))
      (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (hre _ hmem))))
      (ContinuousAt.comp (g := pencilRatio p κ)
        (continuousAt_pencilRatio (hforms _ (Or.inl hmem)).2)
        (hg.comp Circle.exp.continuous).continuousAt)
  refine ⟨?_, fun k => ?_, fun k =>
    small (he.continuous k) fun s hs => Or.inl (mem_iUnion.2 ⟨k, hs⟩)⟩
  · rintro s ⟨k, hk | hk⟩
    · rcases eq_or_ne k k₀ with rfl | hne
      · exact hforms s (Or.inr hk)
      · exact hforms s (Or.inl (Or.inr (mem_biUnion (x := k) hne hk)))
    · exact hforms s (Or.inl (Or.inl (mem_iUnion.2 ⟨k, hk⟩)))
  · rcases eq_or_ne k k₀ with rfl | hne
    · simpa only [if_pos] using hcont
    · simp only [if_neg hne]
      exact small (hc.continuous k) fun s hs => Or.inr (mem_biUnion (x := k) hne hs)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- An endpoint of the boundary angles at a generator passes no angle off the other family. -/
theorem endAngle_ne {c e : Fin d → Circle → S} {σ : Fin d → ℝ}
    (h : SymmetricProductSpace.mk (fun k => c k (Circle.exp (σ k))) ∈ torus (range ∘ e))
    {k₀ : Fin d} {θ : ℝ} (hp : ∀ j, c k₀ (Circle.exp θ) ∉ range (e j)) (i : ℤ) :
    σ k₀ ≠ θ + i * (2 * π) := by
  intro he
  obtain ⟨P, hP, hq⟩ := h
  obtain ⟨τ, hτ⟩ := (mk_fibres P _).1 hq
  refine hp (τ k₀) ?_
  have hexp : Circle.exp θ = Circle.exp (σ k₀) := Circle.exp_eq_exp.2 ⟨-i, by rw [he]; push_cast; ring⟩
  rw [hexp, show c k₀ (Circle.exp (σ k₀)) = P (τ k₀) from congrFun hτ k₀]
  exact hP (τ k₀)

variable {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- The jump formula across a curve of the family on the arc from `-i` to `i`. -/
theorem hasJump_lower (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    {va : Fin d → ℝ → ℝ} (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va)
    {f : S → ℤ}
    (hf : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → HasWindingAt w u (f w))
    (k₀ : Fin d) (θ : ℝ) (hp : ∀ j, a k₀ (Circle.exp θ) ∉ range (b j)) :
    HasJump f (a k₀) θ (crossCount θ (va k₀ (-(π / 2))) (va k₀ (π / 2))) := by
  have hπ := neg_pi_div_two_le_pi_div_two
  have harc : ∀ t ∈ Icc (π / 2) (3 * π / 2),
      diskExtension u (Complex.exp (t * Complex.I)) ∈ torus (range ∘ b) := fun t ht => by
    have hn : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hn.le)]
    refine hu.2.2.2 ⟨_, mem_closedBall_zero_iff.2 hn.le⟩ hn ?_
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  obtain ⟨vb, hvb⟩ := exists_isBoundaryLift hb harc
  have hy : SymmetricProductSpace.mk (fun k => a k (Circle.exp (va k (π / 2)))) ∈
      torus (range ∘ b) := by
    rw [hva.2 _ (right_mem_Icc.2 hπ)]
    exact harc _ (left_mem_Icc.2 pi_div_two_le_three_pi_div_two)
  have hx : SymmetricProductSpace.mk (fun k => a k (Circle.exp (va k (-(π / 2))))) ∈
      torus (range ∘ b) := by
    rw [hva.2 _ (left_mem_Icc.2 hπ), ModelDisk.exp_neg_pi_div_two_mul_I, ← ModelDisk.exp_three_pi_div_two_mul_I]
    exact harc _ (right_mem_Icc.2 pi_div_two_le_three_pi_div_two)
  obtain ⟨ε, hεt, hside⟩ := exists_sidePoint_eq (a k₀) θ
  filter_upwards [hside, hεt.eventually (eventually_arguments ha hb k₀ θ hp)] with η ⟨h1, h2⟩ h
  obtain ⟨hforms, hca, hcb⟩ := h _ rfl
  rw [← h1, ← h2, jump_eq_of_arguments hu hva hvb hforms _ _ hca hcb hf,
    ← ceil_sub_ceil_eq_crossCount (endAngle_ne hx hp) (endAngle_ne hy hp)]
  rw [Finset.sum_eq_single k₀ (fun k _ hk => by simp [hk]) (by simp)]
  simp

/-- The jump formula across a curve of the family on the arc from `i` to `-i`. -/
theorem hasJump_upper (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    {vb : Fin d → ℝ → ℝ} (hvb : IsBoundaryLift b u (π / 2) (3 * π / 2) vb)
    {f : S → ℤ}
    (hf : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → HasWindingAt w u (f w))
    (k₀ : Fin d) (θ : ℝ) (hp : ∀ j, b k₀ (Circle.exp θ) ∉ range (a j)) :
    HasJump f (b k₀) θ (crossCount θ (vb k₀ (π / 2)) (vb k₀ (3 * π / 2))) := by
  have hπ := pi_div_two_le_three_pi_div_two
  have harc : ∀ t ∈ Icc (-(π / 2)) (π / 2),
      diskExtension u (Complex.exp (t * Complex.I)) ∈ torus (range ∘ a) := fun t ht => by
    have hn : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hn.le)]
    refine hu.2.2.1 ⟨_, mem_closedBall_zero_iff.2 hn.le⟩ hn ?_
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc ht
  obtain ⟨va, hva⟩ := exists_isBoundaryLift ha harc
  have hy : SymmetricProductSpace.mk (fun k => b k (Circle.exp (vb k (π / 2)))) ∈
      torus (range ∘ a) := by
    rw [hvb.2 _ (left_mem_Icc.2 hπ)]
    exact harc _ (right_mem_Icc.2 neg_pi_div_two_le_pi_div_two)
  have hx : SymmetricProductSpace.mk (fun k => b k (Circle.exp (vb k (3 * π / 2)))) ∈
      torus (range ∘ a) := by
    rw [hvb.2 _ (right_mem_Icc.2 hπ), ModelDisk.exp_three_pi_div_two_mul_I, ← ModelDisk.exp_neg_pi_div_two_mul_I]
    exact harc _ (left_mem_Icc.2 neg_pi_div_two_le_pi_div_two)
  obtain ⟨ε, hεt, hside⟩ := exists_sidePoint_eq (b k₀) θ
  filter_upwards [hside, hεt.eventually (eventually_arguments hb ha k₀ θ hp)] with η ⟨h1, h2⟩ h
  obtain ⟨hforms, hcb, hca⟩ := h _ rfl
  rw [← h1, ← h2, jump_eq_of_arguments hu hva hvb
      (fun s ⟨k, hk⟩ => hforms s ⟨k, (union_comm _ _).subset hk⟩) _ _ hca hcb hf,
    ← ceil_sub_ceil_eq_crossCount (endAngle_ne hy hp) (endAngle_ne hx hp)]
  rw [Finset.sum_eq_single (f := fun k => (if k = k₀ then _ else _) - _) k₀
    (fun k _ hk => by simp [hk]) (by simp)]
  simp

end FloerAnalysis
