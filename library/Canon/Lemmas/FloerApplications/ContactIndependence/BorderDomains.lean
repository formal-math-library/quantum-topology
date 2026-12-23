/-
The domains of discs that agree with a glued disc on the boundary circle.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.CLS.NoJumpConstant
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SurfaceChange
import Canon.Lemmas.FloerAnalysis.Stab.ModelTurns

/-!
# Domains and glued boundaries

Let a part of a surface be carried holomorphically to another surface, with two families of curves,
to which one more curve each is added there.  A disc of the second surface whose boundary is that of
a disc of the first one, carried and with a fixed point added, has on the carried part the domain of
the first disc, up to a constant: both jump alike across the carried curves.

## Main results

* `Supplements.ContactIndependence.hasJump_comp`: jumps are read back along a holomorphic map.
* `Supplements.ContactIndependence.exists_domain_eq_add`: the domains.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab SymmetricProductSpace

noncomputable section

namespace Supplements.ContactIndependence

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']

omit [RiemannSurface S] in
/-- The side point at distance zero is the point of the curve. -/
theorem sidePoint_zero (c : Circle → S) (θ : ℝ) : sidePoint c θ 0 = c (Circle.exp θ) := by
  simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
  exact (chartAt ℂ _).left_inv (mem_chart_source ℂ _)

omit [RiemannSurface S] [RiemannSurface S'] in
/-- A velocity that does not vanish is multiplied by the derivative of a holomorphic map. -/
theorem velocity_comp {e : S → S'} {c : Circle → S} {s : Circle} (hc : Continuous c)
    (he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (c s)) (hv : velocity c s ≠ 0) :
    velocity (e ∘ c) s = Transport.derivFactor e (c s) * velocity c s := by
  have hd : DifferentiableAt ℝ (fun t : ℝ => chartAt ℂ (c s) (c (s * Circle.exp t))) 0 :=
    differentiableAt_of_deriv_ne_zero hv
  have hr : ContinuousAt (fun t : ℝ => c (s * Circle.exp t)) 0 :=
    (hc.comp (continuous_const.mul Circle.exp.continuous)).continuousAt
  exact (Transport.hasFDerivAt_chart_comp he (z₀ := (0 : ℝ)) (by simp) hr
    hd.hasDerivAt.hasFDerivAt).hasDerivAt.deriv.trans (by simp [velocity])

/-- **Jumps are read back** along a map that is holomorphic at the point, for a function that is
constant near the points off the image of the curve. -/
theorem hasJump_comp {e : S → S'} {c : Circle → S} {θ : ℝ} (hc : Continuous c)
    (he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (c (Circle.exp θ))) (hv : velocity c (Circle.exp θ) ≠ 0)
    (hinj : Injective (e ∘ c))
    (hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => (e ∘ c) (Circle.exp θ))
    (hv' : ∀ s, velocity (e ∘ c) s ≠ 0) {g : S' → ℤ}
    (hg : ∀ᶠ y in 𝓝 ((e ∘ c) (Circle.exp θ)), y ∉ range (e ∘ c) → ∀ᶠ z in 𝓝 y, g z = g y) {n : ℤ}
    (hn : HasJump g (e ∘ c) θ n) : HasJump (g ∘ e) c θ n := by
  set p := c (Circle.exp θ) with hp
  have hcv : coordVelocity (e ∘ c) (e p) (Circle.exp θ) =
      Transport.derivFactor e p * velocity c (Circle.exp θ) := by
    rw [coordVelocity, comp_apply, ← hp, tangentCoordChange_self (mem_extChartAt_source (e p))]
    exact velocity_comp hc he hv
  obtain ⟨L, R, hLR⟩ := exists_sides hinj hc' hv' (x₀ := e p) (mem_chart_source ℂ (e p)) hg
  obtain ⟨hsrc, hσ⟩ := hLR.self_of_nhds
  have him : 0 < (conj (coordVelocity (e ∘ c) (e p) (Circle.exp θ)) *
      (Complex.I * coordVelocity (e ∘ c) (e p) (Circle.exp θ))).im := by
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (coordVelocity_ne_zero (hv' _) hsrc)
  have h1 := hσ (sidePoint (e ∘ c) θ) (sidePoint_zero _ _) (by
    rw [ContinuousAt, sidePoint_zero]
    exact tendsto_sidePoint _ _) _ (hasDerivAt_chartAt_sidePoint hsrc) him
  have hcont : ContinuousAt (sidePoint c θ) 0 := by
    rw [ContinuousAt, sidePoint_zero]
    exact tendsto_sidePoint _ _
  have h2 := hσ (fun ε => e (sidePoint c θ ε)) (congrArg e (sidePoint_zero c θ))
    (ContinuousAt.comp_of_eq he.continuousAt hcont (sidePoint_zero c θ)) _
    ((Transport.hasFDerivAt_chart_comp he (sidePoint_zero c θ) hcont
      (hasDerivAt_chartAt_sidePoint (mem_chart_source ℂ p)).hasFDerivAt).hasDerivAt.congr_deriv
        (by
          rw [hcv, show coordVelocity c p (Circle.exp θ) = velocity c (Circle.exp θ) by
            rw [coordVelocity, ← hp, tangentCoordChange_self (mem_extChartAt_source p)]]
          simp
          ring)) him
  obtain rfl : n = L - R := by
    obtain ⟨ε, hε, -, -, hL, hR⟩ := ((hn : ∀ᶠ ε in _, _).and h1).exists
    rw [← hε, hL, hR]
  filter_upwards [h2] with ε ⟨_, _, hL, hR⟩
  rw [comp_apply, comp_apply, hL, hR]

/-- Near a point of a curve of one family off the other family only this curve passes. -/
theorem eventually_mem_offCurves {n : ℕ} {a b : Fin n → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) {k : Fin n} {p : S} (hp : p ∈ range (a k)) (hpb : ∀ j, p ∉ range (b j)) :
    ∀ᶠ y in 𝓝 p, y ∉ range (a k) → y ∈ offCurves (range ∘ a) (range ∘ b) := by
  have hc : IsClosed ((⋃ (i) (_ : i ≠ k), range (a i)) ∪ ⋃ j, range (b j)) :=
    ((Set.toFinite _).isClosed_biUnion fun i _ => ha.isClosed_range i).union
      (isClosed_iUnion_of_finite hb.isClosed_range)
  filter_upwards [hc.isOpen_compl.mem_nhds (x := p) (by
    rintro (h | h)
    · obtain ⟨i, hi, hm⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (ha.disjoint hi) hm hp
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hpb j hj)] with y hy hyk
  rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
  · rcases eq_or_ne i k with rfl | hik
    exacts [hyk hi, hy (Or.inl (mem_iUnion₂.2 ⟨i, hik, hi⟩))]
  · exact hy (Or.inr (mem_iUnion.2 ⟨i, hi⟩))

variable {d : ℕ} {e : OpenPartialHomeomorph S S'} {a b : Fin d → Circle → S} {A B : Circle → S'}
  {f₀ : S → ℤ} {g : S' → ℤ} {n : ℤ}

/-- A function on the second surface that is one of the first with a constant added jumps as it
across the carried curves. -/
theorem hasJump_of_carried (he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b)
    (ha' : IsCurveFamily (Fin.cons A fun k => e ∘ a k : Fin (d + 1) → Circle → S'))
    (hb' : IsCurveFamily (Fin.cons B fun k => e ∘ b k : Fin (d + 1) → Circle → S'))
    (hg : ∀ q ∈ offCurves (range ∘ (Fin.cons A fun k => e ∘ a k : Fin (d + 1) → Circle → S'))
      (range ∘ (Fin.cons B fun k => e ∘ b k : Fin (d + 1) → Circle → S')), ∀ᶠ z in 𝓝 q, g z = g q)
    (hfg : ∀ p ∈ e.source, p ∈ offCurves (range ∘ a) (range ∘ b) → g (e p) = f₀ p + n) {k : Fin d}
    {θ : ℝ} (hs : a k (Circle.exp θ) ∈ e.source) (hθ : ∀ j, a k (Circle.exp θ) ∉ range (b j))
    (hθ' : ∀ j, e (a k (Circle.exp θ)) ∉
      range ((Fin.cons B fun k => e ∘ b k : Fin (d + 1) → Circle → S') j)) {m : ℤ}
    (h : HasJump g (e ∘ a k) θ m) : HasJump f₀ (a k) θ m := by
  have h1 := hasJump_comp (ha.continuous k)
    ((he _ hs).mdifferentiableAt (e.open_source.mem_nhds hs)) (ha.velocity_ne_zero k _)
    (ha'.injective k.succ) (ha'.contMDiff k.succ)
    (ha'.velocity_ne_zero k.succ) ((eventually_mem_offCurves ha' hb' (k := k.succ)
      ⟨Circle.exp θ, rfl⟩ hθ').mono fun y hy hyk => hg y (hy hyk)) h
  have hneg : Tendsto (fun ε : ℝ => sidePoint (a k) θ (-ε)) (𝓝[>] 0) (𝓝 _) :=
    (tendsto_sidePoint _ _).comp
      ((continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds)
  filter_upwards [h1, eventually_sidePoint_mem_offCurves ha hb hθ,
    ((tendsto_sidePoint (a k) θ).mono_left nhdsWithin_le_nhds).eventually
      (e.open_source.mem_nhds hs), hneg.eventually (e.open_source.mem_nhds hs)] with ε hε ho hp hn
  rw [comp_apply, comp_apply, hfg _ hp ho.1, hfg _ hn ho.2] at hε
  linarith

omit [ChartedSpace ℂ S] [RiemannSurface S] [ChartedSpace ℂ S'] [RiemannSurface S'] in
/-- Boundary angles of a disc with a fixed point added. -/
theorem isBoundaryLift_cons {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1))} {t : ℝ}
    (h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → v z = gluePoint e (u z, A (Circle.exp t)))
    {t₀ t₁ : ℝ} {va : Fin d → ℝ → ℝ} (hva : IsBoundaryLift a u t₀ t₁ va) :
    IsBoundaryLift (Fin.cons A fun k => e ∘ a k : Fin (d + 1) → Circle → S') v t₀ t₁
      (Fin.cons (fun _ => t) va) := by
  refine ⟨fun k => ?_, fun s hs => ?_⟩
  · refine Fin.cases continuousOn_const (fun k => ?_) k
    exact hva.1 k
  · have hball : Complex.exp (s * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le
    have h1 := hva.2 s hs
    rw [diskExtension, dif_pos hball] at h1 ⊢
    rw [h _ (Complex.norm_exp_ofReal_mul_I s), ← h1, gluePoint_mk]
    exact congrArg SymmetricProductSpace.mk (funext fun k => Fin.cases rfl (fun _ => rfl) k)

variable [Nonempty S] [Nonempty S'] {x y : SymmetricProductSpace S d}
  {x' y' : SymmetricProductSpace S' (d + 1)}

/-- **Domains and glued boundaries.**  A disc whose boundary is that of another one, carried and
with a fixed point added, has on the carried part the domain of that one, up to a constant. -/
theorem exists_domain_eq_add [PreconnectedSpace S] (he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (ha' : IsCurveFamily (Fin.cons A fun k => e ∘ a k : Fin (d + 1) → Circle → S'))
    (hb' : IsCurveFamily (Fin.cons B fun k => e ∘ b k : Fin (d + 1) → Circle → S'))
    (has : ∀ k, range (a k) ⊆ e.source) (hbs : ∀ k, range (b k) ⊆ e.source)
    (hA : Disjoint e.target (range A)) (hB : Disjoint e.target (range B)) {c : S'}
    (hcA : c ∈ range A) (hcB : c ∈ range B)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1))}
    (hv : IsWhitneyDisk
      (torus (range ∘ (Fin.cons A fun k => e ∘ a k : Fin (d + 1) → Circle → S')))
      (torus (range ∘ (Fin.cons B fun k => e ∘ b k : Fin (d + 1) → Circle → S'))) x' y' v)
    (h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → v z = gluePoint e (u z, c)) {f : S → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) (Quot.mk _ ⟨u, hu⟩) f)
    (hg : ∀ q ∈ offCurves (range ∘ (Fin.cons A fun k => e ∘ a k : Fin (d + 1) → Circle → S'))
      (range ∘ (Fin.cons B fun k => e ∘ b k : Fin (d + 1) → Circle → S')),
      HasWindingAt q v (g q) ∧ ∀ᶠ z in 𝓝 q, g z = g q)
    (hf₀ : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f₀ z = f₀ p)
    (hfg : ∀ p ∈ e.source, p ∈ offCurves (range ∘ a) (range ∘ b) → g (e p) = f₀ p + n) :
    ∃ m : ℤ, ∀ p ∈ offCurves (range ∘ a) (range ∘ b), f₀ p = f p + m := by
  rcases (offCurves (range ∘ a) (range ∘ b)).eq_empty_or_nonempty with h0 | ⟨o, ho⟩
  · exact ⟨0, fun p hp => absurd hp (by rw [h0]; exact notMem_empty p)⟩
  refine ⟨f₀ o - f o, fun p hp => ?_⟩
  obtain ⟨tA, htA⟩ : ∃ t : ℝ, A (Circle.exp t) = c := by
    obtain ⟨s, rfl⟩ := hcA
    exact (Circle.exp_surjective s).imp fun t ht => congrArg A ht
  obtain ⟨tB, htB⟩ : ∃ t : ℝ, B (Circle.exp t) = c := by
    obtain ⟨s, rfl⟩ := hcB
    exact (Circle.exp_surjective s).imp fun t ht => congrArg B ht
  have hball : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  obtain ⟨va, hva⟩ := exists_isBoundaryLift (u := u) (t₀ := -(π / 2)) (t₁ := π / 2) ha
    fun t ht => by
      rw [diskExtension, dif_pos (hball t)]
      refine hu.2.2.1 ⟨_, hball t⟩ (Complex.norm_exp_ofReal_mul_I t) ?_
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht
  obtain ⟨vb, hvb⟩ := exists_isBoundaryLift (u := u) (t₀ := π / 2) (t₁ := 3 * π / 2) hb
    fun t ht => by
      rw [diskExtension, dif_pos (hball t)]
      refine hu.2.2.2 ⟨_, hball t⟩ (Complex.norm_exp_ofReal_mul_I t) ?_
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  have hva' := isBoundaryLift_cons (e := e) (v := v) (A := A) (fun z hz => htA ▸ h z hz) hva
  have hvb' := isBoundaryLift_cons (e := e) (v := v) (A := B) (fun z hz => htB ▸ h z hz) hvb
  have hwf := fun w hwa hwb => hasWindingAt_of_isDomain hu hf (w := w) hwa hwb
  have hwg : ∀ w, (∀ k, w ∉ range ((Fin.cons A fun k => e ∘ a k : Fin (d + 1) → Circle → S') k)) →
      (∀ k, w ∉ range ((Fin.cons B fun k => e ∘ b k : Fin (d + 1) → Circle → S') k)) →
      HasWindingAt w v (g w) := fun w hwa hwb => (hg w fun h => h.elim
    (fun h => (mem_iUnion.1 h).elim hwa) fun h => (mem_iUnion.1 h).elim hwb).1
  have hoff : ∀ {d : ℕ} {a b : Fin d → Circle → S} {B : Circle → S'} {k : Fin d} {θ : ℝ},
      range (a k) ⊆ e.source → (∀ j, range (b j) ⊆ e.source) → Disjoint e.target (range B) →
      (∀ j, a k (Circle.exp θ) ∉ range (b j)) → ∀ j, e (a k (Circle.exp θ)) ∉
        range ((Fin.cons B fun k => e ∘ b k : Fin (d + 1) → Circle → S') j) :=
    fun {d a b B k θ} ha hb hB hθ j => by
      refine Fin.cases (fun hm => ?_) (fun j => ?_) j
      · exact disjoint_left.1 hB (e.map_source (ha (mem_range_self _))) hm
      · rintro ⟨s, hs⟩
        exact hθ j ⟨s, e.injOn (hb j (mem_range_self s)) (ha (mem_range_self _)) hs⟩
  have key := eq_of_forall_hasJump_zero (f := f₀ - f) ha hb hab (fun q hq => by
      filter_upwards [hf₀ q hq, hf.eventually_eq ha hb hq] with w h1 h2
      simp [h1, h2])
    (fun k θ hk => by
      have h1 := hoff (has k) hbs hB hk
      simpa using (hasJump_of_carried he ha hb ha' hb'
        (fun q hq => (hg q hq).2) hfg (has k (mem_range_self _)) hk h1
          (hasJump_lower ha' hb' hv hva' hwg k.succ θ h1)).sub
        (hasJump_lower ha hb hu hva hwf k θ hk))
    (fun k θ hk => by
      have h1 := hoff (hbs k) has hA hk
      simpa using (hasJump_of_carried he hb ha hb' ha'
        (fun q hq => (hg q fun h => hq h.symm).2)
          (fun p hp hpo => hfg p hp fun h => hpo h.symm) (hbs k (mem_range_self _)) hk h1
          (hasJump_upper ha' hb' hv hvb' hwg k.succ θ h1)).sub
        (hasJump_upper ha hb hu hvb hwf k θ hk)) hp ho
  simp only [Pi.sub_apply] at key
  linarith

end Supplements.ContactIndependence

end
