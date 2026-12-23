/-
Double point loops and circles of corners; discs and arcs covering discs and filled corners.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Circles
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.DoubleLoop
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Gathered
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# Loops and surfaces of a corner plan

A circle of a corner is freely homotopic to the loop of its double point, so in a set holding the
open disc and the filled corner one of them dies if and only if the other does.  Discs and filled
corners are covered by finitely many smooth discs, and the lines round the double points are
smooth arcs inside the discs.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.homotopic_refl_doubleLoop`: the double point loops die.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.nullhomotopic_of_gatheredRim`: the circles die with discs
  on their gathered lines.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_discs_arcs`: the discs and arcs.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding.PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)}

/-- The double point loop dies in any set where a loop of the corner dies and is freely homotopic
to it. -/
theorem homotopic_refl_of_homotopic {W : Set M} {α β : C(Circle, ↥W)}
    (hα : ∀ s : ℝ, (α (Circle.exp (2 * Real.pi * s)) : M) = P.loop pq ((s : ℂ), 0))
    (hβ : ∀ t : I, (β (Circle.exp (2 * Real.pi * t)) : M) =
      C.toFun pq.1.1 ((1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2, 0))
    (hαβ : α.Homotopic β)
    (hcorner : ∀ (x : ↥W) (γ : Path x x),
      (∀ t : I, (γ t : M) = P.loop pq (((t : ℝ) : ℂ), 0)) → γ.Homotopic (Path.refl x))
    {x : ↥W} (γ : Path x x)
    (hγ : ∀ t : I, (γ t : M) = C.toFun pq.1.1 ((1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2, 0)) :
    γ.Homotopic (Path.refl x) := by
  have hnull : α.Nullhomotopic := (FundamentalGroup.circleLoop_homotopic_refl_iff α).1
    (hcorner _ (FundamentalGroup.circleLoop α) fun t => hα t)
  obtain ⟨c, hc⟩ := hnull
  have hb := (FundamentalGroup.circleLoop_homotopic_refl_iff β).2 ⟨c, hαβ.symm.trans hc⟩
  have h0 : β 1 = x := Subtype.ext (by
    have := (hβ 0).trans (hγ 0).symm
    simpa using this)
  refine Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => ?_) (hb.pathCast h0.symm h0.symm)
  · exact Subtype.ext ((hγ t).trans (hβ t).symm)
  · exact h0.symm

/-- **The double point loop of a pair dies** where the loop of its corner dies, in a set holding
the open disc and the filled corner. -/
theorem homotopic_refl_doubleLoop (h : pq ∈ C.pairs) {W : Set M}
    (hdisc : ∀ x : ℂ, ‖x‖ < 1 → C.toFun pq.1.1 (x, 0) ∈ W) (hfin : P.fin pq ⊆ W)
    (hcorner : ∀ (x : ↥W) (γ : Path x x),
      (∀ t : I, (γ t : M) = P.loop pq (((t : ℝ) : ℂ), 0)) → γ.Homotopic (Path.refl x))
    {x : ↥W} (γ : Path x x)
    (hγ : ∀ t : I, (γ t : M) = C.toFun pq.1.1 ((1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2, 0)) :
    γ.Homotopic (Path.refl x) :=
  let ⟨_, _, hα, hβ, hαβ⟩ := P.exists_homotopic_doubleLoop h hdisc hfin
  P.homotopic_refl_of_homotopic hα hβ hαβ hcorner γ hγ

/-- **The circle of a corner dies with a disc on its gathered line.** -/
theorem nullhomotopic_of_gatheredRim {ι' : Type*} (D : PlumbedDiscs J M ι') (k : ι')
    (hrim : ∀ s : ℝ, D.toFun k (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), 0) =
      P.loop pq ((cornerGather s : ℂ), 0))
    {V : Set M} (hdisc : D.disc k ⊆ V) (γ : C(Circle, ↥V))
    (hγ : ∀ s : ℝ, (γ (Circle.exp (2 * Real.pi * s)) : M) = P.loop pq ((s : ℂ), 0)) :
    γ.Nullhomotopic := by
  have hball : ∀ (t : I) (z : Circle), ((1 - (t : ℝ)) • (z : ℂ)) ∈ closedBall (0 : ℂ) 1 :=
    fun t z => mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [t.2.2])]
      linarith [t.2.1])
  have hcore : Continuous fun q : I × Circle =>
      D.toFun k ((1 - (q.1 : ℝ)) • (q.2 : ℂ), 0) :=
    (D.contMDiffOn k).continuousOn.comp_continuous (by fun_prop) fun q =>
      ⟨closedBall_subset_ball one_lt_two (hball q.1 q.2), mem_ball_self D.radius_pos⟩
  let H : C(I × Circle, ↥V) :=
    ⟨fun q => ⟨D.toFun k ((1 - (q.1 : ℝ)) • (q.2 : ℂ), 0), hdisc ⟨_, hball q.1 q.2, rfl⟩⟩,
      hcore.subtype_mk _⟩
  let β : C(Circle, ↥V) := H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _))
  have hβ : β.Nullhomotopic :=
    ⟨H (1, 1), ⟨{ toContinuousMap := H
                  map_zero_left := fun z => rfl
                  map_one_left := fun z => Subtype.ext (by simp [H]) }⟩⟩
  let place : I × I → ℝ := fun q =>
    (1 - (q.1 : ℝ)) * (q.2 : ℝ) + (q.1 : ℝ) * cornerGather q.2
  let F : C(I × I, ↥V) := ⟨fun q => γ (Circle.exp (2 * Real.pi * place q)), by
    have := contDiff_cornerGather.continuous
    fun_prop⟩
  obtain ⟨c, hc⟩ := hβ
  refine ⟨c, (FundamentalGroup.homotopic_of_square F (fun u => congrArg γ ?_)
    (γ₀ := γ) (γ₁ := β) (fun t => ?_) fun t => ?_).trans hc⟩
  · rw [Circle.exp_eq_exp]
    refine ⟨-1, ?_⟩
    have h1 : cornerGather 1 = cornerGather 0 + 1 := by
      simpa using cornerGather_add_int 0 1
    simp only [place, Set.Icc.coe_zero, Set.Icc.coe_one, h1]
    push_cast
    ring
  · simp [F, place]
  · refine Subtype.ext (Eq.trans ?_ (hγ _).symm)
    show D.toFun k ((1 - ((0 : I) : ℝ)) • (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ), 0) = _
    rw [Set.Icc.coe_zero, sub_zero, one_smul, Circle.coe_exp, hrim]
    simp [place]

variable [Finite ι]

/-- **Discs and arcs for a plan.**  Finitely many families of discs, the discs of the plan and the
filled corners are covered by finitely many smooth closed discs, and the lines round the double
points by finitely many smooth arcs on the discs of the plan. -/
theorem exists_discs_arcs {α : Type*} [Finite α] {κ : α → Type*} [∀ a, Finite (κ a)]
    (D : ∀ a, PlumbedDiscs J M (κ a)) :
    ∃ (n m : ℕ) (S : Fin n → ℂ → M) (γ : Fin m → ℝ → M),
      (∀ k, ContMDiffOn 𝓘(ℝ, ℂ) J 1 (S k) (ball 0 2)) ∧
      (∀ t, ContMDiffOn 𝓘(ℝ, ℝ) J 1 (γ t) (Ioo (-1) 2)) ∧
      (⋃ a, (D a).support) ∪ C.support ∪ P.fins ⊆
        (⋃ k, S k '' closedBall 0 1) ∪ (⋃ t, γ t '' Icc 0 1) ∧
      (∀ t, γ t '' Icc 0 1 ⊆ C.support) ∧
      ∀ pq ∈ C.pairs, ∀ s : ℝ, P.crossMap pq ((s : ℂ), 0) ∈ ⋃ t, γ t '' Icc 0 1 := by
  classical
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ((Σ a, κ a) ⊕ ι ⊕ C.pairs)
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin C.pairs
  let sq : ℂ → ℝ × ℝ := fun x => ((1 + 2 * x.re) / 2, (1 + 2 * x.im) / 2)
  let fill : C.pairs → ℂ → M := fun z x =>
    C.toFun z.1.1.1 ((z.1.1.2, 0) + (sq x).1 • P.cornerPlace (sq x).2)
  let S : ((Σ a, κ a) ⊕ ι ⊕ C.pairs) → ℂ → M := fun k => Sum.elim
    (fun ai x => (D ai.1).toFun ai.2 (x, 0)) (Sum.elim (fun i x => C.toFun i (x, 0)) fill) k
  let γ : C.pairs → ℝ → M := fun z s => P.crossMap z.1 ((s : ℂ), 0)
  have hline : ∀ (z : C.pairs) (s : ℝ), P.crossMap z.1 ((s : ℂ), 0) =
      C.toFun z.1.1.1 (z.1.1.2 + P.crossPlace (s : ℂ), 0) := fun z s => by
    simp [crossMap]
  have hnorm : ∀ s : ℝ, ‖P.crossPlace (s : ℂ)‖ < C.radius := fun s => by
    linarith [(P.norm_crossPlace (z := (s : ℂ)) (by simpa using ht)).2.2]
  have hfoot : ∀ τ : ℝ, τ < 5 / 2 → cornerFoot τ < 5 / 2 := fun τ hτ => by
    rcases le_or_gt τ 0 with h | h
    · rw [cornerFoot_of_nonpos h]; norm_num
    · exact (cornerFoot_le_self h.le).trans_lt hτ
  have hfill : ∀ (z : C.pairs) (x : ℂ), ‖x‖ < 2 →
      (z.1.1.2, (0 : ℂ)) + (sq x).1 • P.cornerPlace (sq x).2 ∈
        ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) C.radius := fun z x hx => by
    refine P.box_subset_domain z.2 ?_
    obtain ⟨hr1, hr2⟩ := abs_lt.1 ((abs_re_le_norm x).trans_lt hx)
    obtain ⟨hi1, hi2⟩ := abs_lt.1 ((abs_im_le_norm x).trans_lt hx)
    have hu : |(sq x).1| ≤ 5 / 2 := abs_le.2 ⟨by simp only [sq]; linarith,
      by simp only [sq]; linarith⟩
    have h1 : cornerFoot (sq x).2 < 5 / 2 := hfoot _ (by simp only [sq]; linarith)
    have h2 : cornerFoot (1 - (sq x).2) < 5 / 2 := hfoot _ (by simp only [sq]; linarith)
    have key : ∀ c : ℝ, 0 ≤ c → c < 5 / 2 → |(sq x).1| * (P.scale * c) < 8 * P.scale :=
      fun c hc hc' => (mul_le_mul hu (mul_le_mul_of_nonneg_left hc'.le ht.le) (by positivity)
        (by norm_num)).trans_lt (by linarith)
    refine max_lt ?_ ?_ <;>
      simp only [cornerPlace, Prod.smul_mk, norm_smul, norm_real, Real.norm_eq_abs, abs_neg,
        abs_mul, abs_of_pos ht, abs_of_nonneg (cornerFoot_nonneg _)]
    exacts [key _ (cornerFoot_nonneg _) h1, key _ (cornerFoot_nonneg _) h2]
  refine ⟨n, m, fun k => S (e.symm k), fun t => γ (f.symm t), fun k => ?_, fun t => ?_, ?_,
    fun t => ?_, fun pq hpq s => ?_⟩
  · show ContMDiffOn 𝓘(ℝ, ℂ) J 1 (S (e.symm k)) (ball 0 2)
    rcases e.symm k with ai | i | z
    · exact (((D ai.1).contMDiffOn ai.2).comp
        (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
        fun x hx => ⟨hx, mem_ball_self (D ai.1).radius_pos⟩).of_le (m := 1) (by simp)
    · exact ((C.contMDiffOn i).comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
        fun x hx => ⟨hx, mem_ball_self C.radius_pos⟩).of_le (m := 1) (by simp)
    · refine ((C.contMDiffOn z.1.1.1).comp (ContDiff.contMDiff (n := ∞) ?_).contMDiffOn
        fun x hx => hfill z x (mem_ball_zero_iff.1 hx)).of_le (m := 1) (by simp)
      have := contDiff_cornerFoot
      have hre : ContDiff ℝ ∞ Complex.re := reCLM.contDiff
      have him : ContDiff ℝ ∞ Complex.im := imCLM.contDiff
      have hof : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := ofRealCLM.contDiff
      simp only [sq, cornerPlace]
      fun_prop
  · refine ((C.contMDiffOn (f.symm t).1.1.1).comp
      ((contDiff_const (c := ((f.symm t).1.1.2, (0 : ℂ)))).add
        ((?_ : ContDiff ℝ ∞ fun s : ℝ => P.crossPlace (s : ℂ)).prodMk
          (contDiff_const (c := (0 : ℂ))))).contMDiff.contMDiffOn fun s _ => ?_).of_le (m := 1) (by simp)
      |>.congr fun s _ => ?_
    · exact contDiff_polarPoint.comp ((contDiff_const.add (imCLM.contDiff.comp
        ofRealCLM.contDiff)).prodMk (reCLM.contDiff.comp ofRealCLM.contDiff))
    · refine ⟨mem_ball_zero_iff.2 ?_, by simpa using C.radius_pos⟩
      simpa using (mem_closedBall_zero_iff.1
        (add_mem_closedBall_fst (f.symm t).2 (hnorm s))).trans_lt one_lt_two
    · simp [γ, hline]
  · refine union_subset (union_subset (iUnion_subset fun a => iUnion_subset fun i => ?_)
      (iUnion_subset fun i => ?_)) (iUnion₂_subset fun pq hpq => ?_)
    · refine (subset_of_eq ?_).trans
        ((subset_iUnion _ (e (.inl ⟨a, i⟩))).trans subset_union_left)
      simp [S, PlumbedDiscs.disc]
    · refine (subset_of_eq ?_).trans
        ((subset_iUnion _ (e (.inr (.inl i)))).trans subset_union_left)
      simp [S, PlumbedDiscs.disc]
    · rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
      refine Or.inl (mem_iUnion.2 ⟨e (.inr (.inr ⟨pq, hpq⟩)),
        ((u.1 - 1 / 2 : ℝ) : ℂ) + ((u.2 - 1 / 2 : ℝ) : ℂ) * Complex.I, mem_closedBall_zero_iff.2 ?_, ?_⟩)
      · refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, norm_real, norm_real]
        have h1 : ‖u.1 - 1 / 2‖ ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu1.1], by linarith [hu1.2]⟩
        have h2 : ‖u.2 - 1 / 2‖ ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu2.1], by linarith [hu2.2]⟩
        linarith
      · simp only [S, Equiv.symm_apply_apply, Sum.elim_inr, fill]
        have : sq (((u.1 - 1 / 2 : ℝ) : ℂ) + ((u.2 - 1 / 2 : ℝ) : ℂ) * Complex.I) = u := by
          ext <;> simp [sq] <;> ring
        rw [this]
  · rintro _ ⟨s, -, rfl⟩
    simp only [γ, hline]
    exact mem_iUnion.2 ⟨_, _, add_mem_closedBall_fst (f.symm t).2 (hnorm s), rfl⟩
  · refine mem_iUnion.2 ⟨f ⟨pq, hpq⟩, Int.fract s,
      ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    simp only [γ, Equiv.symm_apply_apply]
    have := P.crossMap_add (pq := pq) (((Int.fract s : ℝ) : ℂ), 0)
      (n := ((⌊s⌋ : ℤ) : ℂ)) (mem_circlePeriods.2 ⟨⌊s⌋, rfl⟩)
    rw [← this]
    congr 2
    show ((Int.fract s : ℝ) : ℂ) + _ = _
    exact_mod_cast Int.fract_add_floor s

end DiscEmbedding.PlumbedDiscs.CornerPlan

end
