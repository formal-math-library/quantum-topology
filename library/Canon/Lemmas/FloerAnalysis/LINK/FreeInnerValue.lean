/-
The value of the point inside, in the scale of the small pair.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeInnerTimes
import Canon.Lemmas.FloerAnalysis.LINK.FreePairCurve

/-!
# The point inside

Where one point of a tuple of a small pair is inside `‖ζ‖ < t ^ 6`, indeed inside `‖ζ‖ ≤ t ^ 26`,
its coordinate over the factor `t ^ 40` is continuous in the tuple, on the new circles it lies on
the circle of the plane, and along a solution it is holomorphic: where a point is in the outer
band the path is the complex structure, and elsewhere the tuple is split.

## Main definitions

* `FloerAnalysis.Link.scaledInnerValue`: the value.

## Main results

* `FloerAnalysis.Link.IsFreeNeckModel.differentiableOn_scaledInnerValue`: it is holomorphic.
* `FloerAnalysis.Link.scaledInnerValue_mem_spheres`: the values on the tori.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d : ℕ}
  {c : BoundaryCoordinates X 1} {t : ℝ}

/-- The coordinate of the point inside over the factor `t ^ 40`. -/
def scaledInnerValue (c : BoundaryCoordinates X 1) (t : ℝ) (y : SymmetricProductSpace X d) : ℂ :=
  (discValues c (t ^ 7) y).sum / (t ^ 40 : ℝ)

open Classical in
/-- The point inside is the only one inside `t ^ 7`, and none is on that circle. -/
theorem exists_inner_point (hc : (c.coord 0).target = ball 0 4) (ht : 0 < t) (ht1 : t < 1)
    {y : SymmetricProductSpace X d}
    (h1 : (points y).countP (· ∈ coordDisc c (t ^ 6)) = 1)
    (hle : ∀ a ∈ points y, a ∈ coordDisc c (t ^ 6) → ‖c.coord 0 a‖ ≤ t ^ 26) :
    ∃ a ∈ points y, a ∈ coordDisc c (t ^ 7) ∧ discValues c (t ^ 7) y = {c.coord 0 a} ∧
      scaledInnerValue c t y = c.coord 0 a / (t ^ 40 : ℝ) ∧
      ∀ b ∈ points y, b ∈ coordDisc c (t ^ 7) ∨ b ∉ closure (coordDisc c (t ^ 7)) := by
  have h76 : t ^ 7 < t ^ 6 := pow_lt_pow_right_of_lt_one₀ ht ht1 (by norm_num)
  have hiff : ∀ b ∈ points y, b ∈ coordDisc c (t ^ 6) ↔ b ∈ coordDisc c (t ^ 7) := fun b hb =>
    ⟨fun h => ⟨h.1, mem_ball_zero_iff.2 ((hle b hb h).trans_lt
      (pow_lt_pow_right_of_lt_one₀ ht ht1 (by norm_num)))⟩,
    fun h => ⟨h.1, mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 h.2).trans h76)⟩⟩
  rw [Multiset.countP_congr rfl (fun b hb => propext (hiff b hb)),
    Multiset.countP_eq_card_filter, Multiset.card_eq_one] at h1
  obtain ⟨a, ha⟩ := h1
  have hmem : a ∈ points y ∧ a ∈ coordDisc c (t ^ 7) :=
    Multiset.mem_filter.1 (ha ▸ Multiset.mem_singleton_self a)
  have hval : discValues c (t ^ 7) y = {c.coord 0 a} := by rw [discValues, ha]; rfl
  refine ⟨a, hmem.1, hmem.2, hval, by rw [scaledInnerValue, hval, Multiset.sum_singleton],
    fun b hb => ?_⟩
  refine or_iff_not_imp_left.2 fun hb7 hcl => ?_
  have hsub : closedBall (0 : ℂ) (t ^ 7) ⊆ (c.coord 0).target := by
    rw [hc]
    exact closedBall_subset_ball ((pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num))
  have hK : closure (coordDisc c (t ^ 7)) ⊆ (c.coord 0).symm '' closedBall 0 (t ^ 7) :=
    closure_minimal (fun x hx => ⟨_, ball_subset_closedBall hx.2, (c.coord 0).left_inv hx.1⟩)
      ((isCompact_closedBall _ _).image_of_continuousOn
        ((c.coord 0).continuousOn_symm.mono hsub)).isClosed
  obtain ⟨w, hw, rfl⟩ := hK hcl
  refine hb7 ((hiff _ hb).1 ⟨(c.coord 0).map_target (hsub hw), ?_⟩)
  rw [mem_preimage, (c.coord 0).right_inv (hsub hw), mem_ball_zero_iff]
  exact (mem_closedBall_zero_iff.1 hw).trans_lt h76

open Classical in
/-- The value is continuous at such a tuple. -/
theorem continuousAt_scaledInnerValue (hc : (c.coord 0).target = ball 0 4) (ht : 0 < t) (ht1 : t < 1)
    {y : SymmetricProductSpace X (d + 1)}
    (h1 : (points y).countP (· ∈ coordDisc c (t ^ 6)) = 1)
    (hle : ∀ a ∈ points y, a ∈ coordDisc c (t ^ 6) → ‖c.coord 0 a‖ ≤ t ^ 26) :
    ContinuousAt (scaledInnerValue c t) y := by
  obtain ⟨a, -, -, hval, -, hfr⟩ := exists_inner_point hc ht ht1 h1 hle
  obtain ⟨p, rfl⟩ := mk_surjective y
  have hev : (fun p' => scaledInnerValue c t (SymmetricProductSpace.mk p')) =ᶠ[𝓝 p] fun p' =>
      ((Finset.univ.filter fun n => p n ∈ coordDisc c (t ^ 7)).sum
        fun n => c.coord 0 (p' n)) / (t ^ 40 : ℝ) := by
    filter_upwards [eventually_mem_coordDisc_iff (c := c) (δ := t ^ 7)
      fun n => hfr _ (mem_points_mk.2 ⟨n, rfl⟩)] with p' hp'
    rw [scaledInnerValue, discValues, points_mk, ← Fin.univ_val_map, Multiset.filter_map,
      Multiset.map_map, ← Finset.filter_val]
    refine congrArg (· / _) ?_
    exact Finset.sum_congr (Finset.filter_congr fun n _ => hp' n) fun n _ => rfl
  have hsum : ContinuousAt (fun p' : Fin (d + 1) → X =>
      ((Finset.univ.filter fun n => p n ∈ coordDisc c (t ^ 7)).sum
        fun n => c.coord 0 (p' n)) / (t ^ 40 : ℝ)) p :=
    (tendsto_finsetSum _ fun n hn => ((c.coord 0).continuousAt (Finset.mem_filter.1 hn).2.1).comp
      (f := fun p' : Fin (d + 1) → X => p' n) (continuous_apply n).continuousAt).div_const _
  have hmap : map (SymmetricProductSpace.mk : (Fin (d + 1) → X) → _) (𝓝 p) =
      𝓝 (SymmetricProductSpace.mk p) :=
    le_antisymm (SymmetricProductSpace.mk.continuous.tendsto p)
      (SymmetricProductSpace.isOpenMap_mk.nhds_le p)
  rw [ContinuousAt, ← hmap, tendsto_map'_iff]
  exact hsum.congr hev.symm

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η : ℝ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {h : IsFreeScale τ (t ^ 40)}
  {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}

open Classical in
/-- **The value is holomorphic along a solution.** -/
theorem IsFreeNeckModel.differentiableOn_scaledInnerValue (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')
    {T₀ T₁ : Set (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
    {v : ℝ × ℝ → SymmetricProductSpace P.D.Surface (P.D.d + 1)}
    (hv : IsStripSolution T₀ T₁ (fun z => J' z.1) univ v) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hre : ∀ w ∈ Ω, w.re ∈ Ioo (0 : ℝ) 1)
    (hfin : {w ∈ Ω | ¬ (points (v (Complex.equivRealProdCLM w))).Nodup}.Finite)
    (heq : ∀ w ∈ Ω, ∀ (p : Fin (P.D.d + 1) → P.D.Surface) (a b : Fin (P.D.d + 1) → ℂ),
      IsVectorLift (v ∘ Complex.equivRealProdCLM) w p a b →
      J' w.re (SymmetricProductSpace.mk p) (mkDeriv p a) = mkDeriv p b)
    (h1 : ∀ w ∈ Ω,
      (points (v (Complex.equivRealProdCLM w))).countP (· ∈ coordDisc S.coord (t ^ 6)) = 1)
    (hle : ∀ w ∈ Ω, ∀ a ∈ points (v (Complex.equivRealProdCLM w)),
      a ∈ coordDisc S.coord (t ^ 6) → ‖S.coord.coord 0 a‖ ≤ t ^ 26) :
    DifferentiableOn ℂ (fun w => scaledInnerValue S.coord t (v (Complex.equivRealProdCLM w))) Ω := by
  set e := Complex.equivRealProdCLM with he
  have ht := hM.pos
  have ht1 : t < 1 := by linarith [hM.lt_half]
  have hΩO : ∀ w ∈ Ω, e w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun w hw =>
    ⟨hre w hw, mem_univ _⟩
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) ∞ (v ∘ e) Ω :=
    hv.contMDiffOn.comp e.toContinuousLinearMap.contMDiff.contMDiffOn fun y hy =>
      ⟨mem_univ _, prod_mono Ioo_subset_Icc_self Subset.rfl (hΩO y hy)⟩
  have hc : ContinuousOn (fun w => scaledInnerValue S.coord t (v (e w))) Ω := fun w hw =>
    (continuousAt_scaledInnerValue S.target ht ht1 (h1 w hw) (hle w hw)).comp_continuousWithinAt
      (f := fun w => v (e w))
      (show ContinuousWithinAt (fun w => v (e w)) Ω w from hsm.continuousOn w hw)
  intro w hw
  refine ((Stab.eventually_differentiableAt_of_finite hΩ hfin hc (fun z hz hzn => ?_)
    hw).self_of_nhds).differentiableWithinAt
  have hn : (points (v (e z))).Nodup := not_not.1 fun h => hzn ⟨hz, h⟩
  obtain ⟨a, ha, ha7, -, -, hfr⟩ := exists_inner_point S.target ht ht1 (h1 z hz) (hle z hz)
  set U := coordDisc S.coord (t ^ 7) with hU
  have hUsub : U ⊆ coordDisc S.coord (t ^ 6) := fun x hx => ⟨hx.1, mem_ball_zero_iff.2
    ((mem_ball_zero_iff.1 hx.2).trans (pow_lt_pow_right_of_lt_one₀ ht ht1 (by norm_num)))⟩
  have hkey : ∀ (f : ℂ → P.D.Surface), ContinuousAt f z → f z ∈ U →
      (∀ᶠ y in 𝓝 z, f y ∈ points (v (e y))) →
      (∀ᶠ y in 𝓝 z, DifferentiableAt ℂ (fun x => S.coord.coord 0 (f x)) y) →
      DifferentiableAt ℂ (fun y => scaledInnerValue S.coord t (v (e y))) z := by
    intro f hfc hfU hfp hfd
    refine (hfd.self_of_nhds.div_const ((t ^ 40 : ℝ) : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [hfp, hfc.eventually ((isOpen_coordDisc _ _).mem_nhds hfU), hΩ.mem_nhds hz]
      with y hy hyU hyΩ
    obtain ⟨b, hb, hb7, hval, hiv, -⟩ := exists_inner_point S.target ht ht1 (h1 y hyΩ) (hle y hyΩ)
    have hmem : S.coord.coord 0 (f y) ∈ discValues S.coord (t ^ 7) (v (e y)) :=
      Multiset.mem_map.2 ⟨f y, Multiset.mem_filter.2 ⟨hy, hyU⟩, rfl⟩
    rw [hval, Multiset.mem_singleton] at hmem
    rw [hiv, hmem]
  by_cases hband : ∃ b ∈ points (v (e z)), b ∈ coordBand S.coord (t ^ 7) 2
  · -- the path is `i` near the time
    obtain ⟨W, Q, hzW, hQ⟩ := exists_isLocalLift hΩ hsm hz hn
    obtain ⟨hmk, hinj, hmd, -⟩ := hQ.2 z hzW
    have hmk' : SymmetricProductSpace.mk (Q z) = v (e z) := hmk
    rw [← hmk'] at ha
    obtain ⟨n, rfl⟩ := mem_points_mk.1 ha
    obtain ⟨b, hb, hbB⟩ := hband
    rw [← hmk'] at hb
    obtain ⟨m, rfl⟩ := mem_points_mk.1 hb
    refine hkey (fun y => Q y n) (hmd n).continuousAt ha7 ?_ ?_
    · filter_upwards [hQ.1.mem_nhds hzW] with y hy
      have h' : SymmetricProductSpace.mk (Q y) = v (e y) := (hQ.2 y hy).1
      exact h' ▸ mem_points_mk.2 ⟨n, rfl⟩
    · have hopen : IsOpen (coordBand S.coord (t ^ 7) 2) := by
        refine (S.coord.coord 0).isOpen_inter_preimage ?_
        exact (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      filter_upwards [hQ.1.mem_nhds hzW, hΩ.mem_nhds hz,
        (hmd m).continuousAt.eventually (hopen.mem_nhds hbB),
        (hmd n).continuousAt.eventually
          ((S.coord.coord 0).open_source.mem_nhds ha7.1)] with y hyW hyΩ hyB hys
      obtain ⟨hmky, hinjy, hmdy, hdy⟩ := hQ.2 y hyW
      have hab := heq y hyΩ (Q y) _ _ ⟨hmky, hinjy, hdy 1, hdy Complex.I⟩
      rw [hM.eq_I_band y.re (Ioo_subset_Icc_self (hre y hyΩ)) (SymmetricProductSpace.mk (Q y))
        ⟨Q y m, mem_points_mk.2 ⟨m, rfl⟩, hyB⟩, ← mkDeriv_smul_I] at hab
      exact mdifferentiableAt_iff_differentiableAt.1
        ((((contMDiffOn_of_mem_maximalAtlas (S.coord.coord_mem 0)).contMDiffAt
          ((S.coord.coord 0).open_source.mem_nhds hys)).mdifferentiableAt (by simp)).comp y
          (Stab.mdifferentiableAt_complex_of_real (hmdy n)
            (congrFun ((bijective_mkDeriv hinjy).1 hab).symm n)))
  · -- the tuple is split
    rcases hM.mem_or_isSingleComponent hUsub (isOpen_coordDisc _ _) (S.coord.coord_mem 0)
      inter_subset_left hv (hΩO z hz) ⟨a, ha, ha7⟩ with hin | hsc
    · obtain ⟨-, h2 | h2⟩ := hin
      · exact absurd h2 (by rw [h1 z hz]; norm_num)
      · exact absurd h2 hband
    · rw [e.symm_apply_apply] at hsc
      obtain ⟨f, hfc, hf⟩ := hsc
      exact hkey f hfc (hf.self_of_nhds.2.1 a ha ha7 ▸ ha7)
        (hf.mono fun y hy => hy.1) (hf.mono fun y hy => hy.2.2)

open Classical in
/-- **The values on the tori.**  On the torus of the lower circles the value is on the first
circle of the plane, on that of the upper ones on the second. -/
theorem scaledInnerValue_mem_spheres (ht : 0 < t) (ht1 : t < 1)
    {y : SymmetricProductSpace P.D.Surface (P.D.d + 1)}
    (h1 : (points y).countP (· ∈ coordDisc S.coord (t ^ 6)) = 1)
    (hle : ∀ a ∈ points y, a ∈ coordDisc S.coord (t ^ 6) → ‖S.coord.coord 0 a‖ ≤ t ^ 26) :
    (y ∈ torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower) →
      scaledInnerValue S.coord t y ∈ sphere (-Complex.I / (τ : ℂ)) (lowerRadius τ)) ∧
    (y ∈ torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper) →
      scaledInnerValue S.coord t y ∈ sphere ((τ : ℂ) * Complex.I) (upperRadius τ)) := by
  obtain ⟨a, ha, ha7, -, hiv, -⟩ := exists_inner_point S.target ht ht1 h1 hle
  have key : ∀ e : ℂ, ((t ^ 40 : ℝ) : ℂ) * e ∈ (S.coord.coord 0).target →
      a = freePoint S.coord (t ^ 40) e → scaledInnerValue S.coord t y = e := fun e he hae => by
    rw [hiv, hae, freePoint, (S.coord.coord 0).right_inv he, mul_comm,
      mul_div_assoc, div_self (Complex.ofReal_ne_zero.2 h.pos.ne'), mul_one]
  constructor <;> intro hy <;> obtain ⟨p, hp, rfl⟩ := hy <;>
    obtain ⟨j, rfl⟩ := mem_points_mk.1 ha <;> have hj := hp j <;>
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ j
  · have hj' : p 0 ∈ range (freeLower S.coord τ (t ^ 40)) := by simpa [freePairData] using hj
    rw [range_freeLower S.coord h] at hj'
    obtain ⟨e, he, hae⟩ := hj'
    rwa [key e ((h.sphere_mem_target S.target).1 e he) hae.symm]
  · obtain ⟨σ, hσ⟩ : p i.succ ∈ range (P.D.lower i) := by simpa using hj
    exact (notMem_of_mem_source S.disjoint ha7.1
      (Or.inl (Or.inl (mem_iUnion.2 ⟨i, σ, hσ⟩)))).elim
  · have hj' : p 0 ∈ range (freeUpper S.coord τ (t ^ 40)) := by simpa [freePairData] using hj
    rw [range_freeUpper S.coord h] at hj'
    obtain ⟨e, he, hae⟩ := hj'
    rwa [key e ((h.sphere_mem_target S.target).2 e he) hae.symm]
  · obtain ⟨σ, hσ⟩ : p i.succ ∈ range (P.D.upper i) := by simpa using hj
    exact (notMem_of_mem_source S.disjoint ha7.1
      (Or.inl (Or.inr (mem_iUnion.2 ⟨i, σ, hσ⟩)))).elim

open Classical in
/-- The value at a generator. -/
theorem scaledInnerValue_freeGenerators (x : P.D.Generator) (b : Bool)
    (hl : (t ^ 40 : ℝ) < t ^ 7) :
    scaledInnerValue S.coord t (freeGenerators S.target S.disjoint h (x, b) :
      SymmetricProductSpace P.D.Surface (P.D.d + 1)) = if b then -1 else 1 := by
  set e : ℂ := if b then -1 else 1 with he
  have he1 : ‖e‖ = 1 := by rw [he]; split_ifs <;> simp
  have htar : ((t ^ 40 : ℝ) : ℂ) * e ∈ (S.coord.coord 0).target :=
    (h.sphere_mem_target S.target).1 _ ((mem_both_iff h.ne_zero).2 (by
      rw [he]; cases b <;> simp)).1
  have hin : freePoint S.coord (t ^ 40) e ∈ coordDisc S.coord (t ^ 7) := by
    refine ⟨(S.coord.coord 0).map_target htar, ?_⟩
    rw [mem_preimage, freePoint, (S.coord.coord 0).right_inv htar, mem_ball_zero_iff, norm_mul,
      he1, mul_one, Complex.norm_real, Real.norm_of_nonneg h.pos.le]
    exact hl
  have hout : ∀ a ∈ points (x : SymmetricProductSpace P.D.Surface P.D.d),
      a ∉ coordDisc S.coord (t ^ 7) := fun a ha hd => by
    obtain ⟨p, hp, hpx⟩ := x.2.1
    rw [← hpx] at ha
    obtain ⟨i, rfl⟩ := mem_points_mk.1 ha
    exact notMem_of_mem_source S.disjoint hd.1 (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hp i⟩)))
  rw [scaledInnerValue, discValues, coe_freeGenerators, points_appendPoint,
    Multiset.filter_cons_of_pos _ hin, Multiset.filter_eq_nil.2 hout, Multiset.map_cons,
    Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero, add_zero, freePoint,
    (S.coord.coord 0).right_inv htar, mul_comm, mul_div_assoc,
    div_self (Complex.ofReal_ne_zero.2 h.pos.ne'), mul_one]

end FloerAnalysis.Link

end
