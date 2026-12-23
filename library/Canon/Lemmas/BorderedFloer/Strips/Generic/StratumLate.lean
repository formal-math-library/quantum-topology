/-
Late curves in a stratum have one moving critical value in each box, and it converges.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.Strata
import Canon.Lemmas.BorderedFloer.Strips.Source.StratumTransfer

/-!
# Late curves in a stratum

A point over which a simple curve has fewer points than the genus is a critical value.  Near each
critical value of a limit late curves have such a point: otherwise their sheets over a small disc
would be separated, but around the critical point the values of the limit on the surface pass from
one sheet to another.  So in a stratum the one critical value of a late curve in a box converges to
that of the limit, and these are the hypotheses of the transfer in a stratum.  The parameters it
returns lie in the subspace of moved values and heights.

## Main definitions

* `BorderedFloer.Strips.DeformationData.stratumParameters`: moved values and heights.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.mem_criticalValues_of_ncard_ne`: defective fibres are over
  critical values.
* `BorderedFloer.Strips.IsApproximation.eventually_exists_ramified_near`: late curves branch near
  every critical value of the limit.
* `BorderedFloer.Strips.IsApproximation.eventually_ncard_eq_of_stratum`,
  `BorderedFloer.Strips.IsApproximation.exists_eventually_subsingleton_of_stratum`: the hypotheses
  of `BorderedFloer.Strips.IsApproximation.exists_stratumTransfer`.
* `BorderedFloer.Strips.IsApproximation.exists_stratumTransfer_of_stratum`: **the transfer**.
* `BorderedFloer.Strips.DeformationData.finrank_stratumParameters_le`: the dimension.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer Metric StripCover DiscBranchedCover

noncomputable section

namespace BorderedFloer.Strips

namespace DeformationData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {v : X → ℂ}
  {ι κ : Type*} (D : DeformationData v ι κ)

/-- The parameters of a stratum: only constant coefficients, equal at centres of equal value, and
any heights. -/
def stratumParameters : Submodule ℝ D.Parameter where
  carrier := {b | (∀ i (j : Fin (D.order i - 1)), (j : ℕ) ≠ 0 → b.1 i j = 0) ∧
    ∀ i i' (j : Fin (D.order i - 1)) (j' : Fin (D.order i' - 1)), D.value i = D.value i' →
      (j : ℕ) = 0 → (j' : ℕ) = 0 → b.1 i j = b.1 i' j'}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  add_mem' {a b} ha hb := ⟨fun i j h => by simp [ha.1 i j h, hb.1 i j h],
    fun i i' j j' h h0 h0' => by simp [ha.2 i i' j j' h h0 h0', hb.2 i i' j j' h h0 h0']⟩
  smul_mem' c b hb := ⟨fun i j h => by simp [hb.1 i j h],
    fun i i' j j' h h0 h0' => by simp [hb.2 i i' j j' h h0 h0']⟩

/-- A stratum has no more parameters than the deformations. -/
theorem finrank_stratumParameters_le [Fintype ι] [Fintype κ] :
    Module.finrank ℝ D.stratumParameters ≤ Module.finrank ℝ D.Parameter :=
  Submodule.finrank_le _

end DeformationData

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*}

/-- Over every point of the closed strip that is no critical value a simple curve has as many
points as the genus. -/
theorem IsSimpleCurve.mem_criticalValues_of_ncard_ne (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    {c : ℂ} (hc : c.re ∈ Icc (0 : ℝ) 1)
    (hne : {q | q ∉ Pm ∪ Pp ∧ v q = c}.ncard ≠ H.genus) : c ∈ criticalValues v := by
  have := h.source.1
  have := h.source.2
  obtain ⟨hf, hnc, hd, -⟩ := h.exists_fibre_count
  by_contra hnot
  refine hne ?_
  rw [← h.isStripMap.completion_fibre hc]
  refine hd _ (norm_toDisc_le hc) fun q hq => ?_
  by_contra hns
  obtain ⟨hqP, hvq⟩ := (h.isStripMap.completion_fibre hc).subset hq
  refine hnot ⟨q, ⟨fun hb => hns (hf.isSimplePoint_of_mem_boundary hnc hb),
    fun U hU hinj => hns ?_⟩, hvq⟩
  refine ⟨U ∩ (Pm ∪ Pp)ᶜ,
    inter_mem hU (h.isStripMap.finite.isClosed.isOpen_compl.mem_nhds hqP),
    fun a ha b hb hab => hinj ha.1 hb.1 ?_⟩
  rw [IsStripMap.completion_of_notMem ha.2, IsStripMap.completion_of_notMem hb.2] at hab
  exact toDisc_inj (h.strip a ha.2) (h.strip b hb.2) hab

namespace IsApproximation

variable [Fintype ι] [Fintype κ]

/-- **Late curves branch near every critical value of the limit.** -/
theorem eventually_exists_ramified_near
    (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    (D : DeformationData v ι κ) {c₀ : ℂ} (hc₀ : c₀ ∈ criticalValues v) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ n in atTop, ∃ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 ∧ ‖c - c₀‖ < σ ∧
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = c}.ncard ≠ H.genus := by
  classical
  have := hA.toApproximationOn.borderedRiemannSurface
  have := hA.toApproximationOn.compactSpace
  have hv := hA.toApproximationOn.isStripMap
  have hsc := hA.curve
  obtain ⟨q, ⟨hq, hninj⟩, rfl⟩ := hc₀
  obtain ⟨hf, hnc, -, -⟩ := hsc.exists_fibre_count
  set f := completion v Pm Pp
  obtain ⟨δ, hδ, hδsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (ball_mem_nhds (v q) hσ)
    ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (hv.re_mem_Ioo hq)))
  obtain ⟨m, Φ, hm, hqs, hΦq, -, hΦv, -, hone⟩ := hv.exists_disc hq (N := univ) univ_mem
  have hm2 : 1 < m := by
    rcases (show m = 1 ∨ 1 < m by omega) with h | h
    · exact absurd (hone h) (hninj _ (Φ.open_source.mem_nhds hqs))
    · exact h
  -- the circle about the critical point
  obtain ⟨ε, hε, hεt⟩ := nhds_basis_closedBall.mem_iff.1
    (Φ.open_target.mem_nhds (hΦq ▸ Φ.map_source hqs))
  set bad : Set X := {p | ¬ IsSimplePoint f p} ∪
    {p | p ∉ (𝓡∂ 2).boundary X ∧ ∃ p', p' ∉ (𝓡∂ 2).boundary X ∧ p' ≠ p ∧ v p' = v p ∧ u p' = u p}
  have hbad : bad.Finite := by
    refine (hf.finite_not_isSimplePoint hnc).union ((hsc.simple.image Prod.fst).subset ?_)
    rintro p ⟨hp, p', hp', hne, hv', hu'⟩
    exact ⟨(p, p'), ⟨hne.symm, fun h => hp (hsc.punctures.2.1 h),
      fun h => hp' (hsc.punctures.2.1 h), hu'.symm, hv'.symm⟩, rfl⟩
  obtain ⟨r, hr, hrbad⟩ := ((Ioo_infinite
    (show (0 : ℝ) < min (min ε 1) δ from lt_min (lt_min hε one_pos) hδ)).sdiff
      (hbad.image fun p => ‖Φ p‖)).nonempty
  obtain ⟨hr0, hr1⟩ := hr
  simp only [lt_min_iff] at hr1
  set z : ℝ → ℂ := fun θ => r * Complex.exp (θ * Complex.I)
  have hz : ∀ θ, ‖z θ‖ = r := fun θ => by
    simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr0]
  have hzt : ∀ θ, z θ ∈ Φ.target := fun θ =>
    hεt (mem_closedBall_zero_iff.2 ((hz θ).le.trans hr1.1.1.le))
  set p : ℝ → X := fun θ => Φ.symm (z θ)
  set g : ℝ → ℂ := fun θ => v q + z θ ^ m
  have hpc : Continuous p := Φ.continuousOn_symm.comp_continuous (by fun_prop) hzt
  have hpin : ∀ θ, p θ ∉ (𝓡∂ 2).boundary X ∧ v (p θ) = g θ := fun θ => by
    obtain ⟨h1, h2⟩ := hΦv _ (Φ.map_target (hzt θ))
    exact ⟨h1, by rw [h2, Φ.right_inv (hzt θ)]⟩
  have hgC : ∀ θ, g θ ∈ closedBall (v q) δ := fun θ => by
    rw [mem_closedBall, dist_eq_norm, show g θ - v q = z θ ^ m from add_sub_cancel_left _ _,
      norm_pow, hz]
    exact (pow_le_of_le_one hr0.le hr1.1.2.le hm.ne').trans hr1.2.le
  have hCre : ∀ c ∈ closedBall (v q) δ, c.re ∈ Icc (0 : ℝ) 1 := fun c hc =>
    Ioo_subset_Icc_self (hδsub hc).2
  have hfp : ∀ θ, f (p θ) = toDisc (g θ) := fun θ => by
    rw [← (hpin θ).2]
    exact IsStripMap.completion_of_notMem fun h => (hpin θ).1 (hv.subset_boundary h)
  have hgood : ∀ θ, p θ ∉ bad := fun θ h =>
    hrbad ⟨_, h, (congrArg norm (Φ.right_inv (hzt θ))).trans (hz θ)⟩
  have hLsimple : ∀ a ∈ range p, IsSimplePoint f a := by
    rintro _ ⟨θ, rfl⟩
    exact not_not.1 fun h => hgood θ (.inl h)
  have hLsep : ∀ a ∈ range p, ∀ a', f a' = f a → u a' = u a → a' = a := by
    rintro _ ⟨θ, rfl⟩ a' hfa hu
    by_contra hne
    obtain ⟨ha'P, ha'v⟩ :=
      (hv.completion_fibre (hCre _ (hgC θ))).subset (hfa.trans (hfp θ))
    refine hgood θ (.inr ⟨(hpin θ).1, a', fun hb => ?_, hne, ha'v.trans (hpin θ).2.symm, hu⟩)
    have h1 := (hδsub (hgC θ)).2
    rcases hv.boundary a' hb ha'P with h | h <;> rw [ha'v] at h <;> simp [h] at h1
  have hLc : IsCompact (range p) := by
    have h : range p = Φ.symm '' sphere 0 r := by
      refine Subset.antisymm (range_subset_iff.2 fun θ => ⟨z θ, by simp [hz], rfl⟩) ?_
      rintro _ ⟨c, hc, rfl⟩
      refine ⟨c.arg, congrArg Φ.symm ?_⟩
      show (r : ℂ) * _ = c
      rw [← mem_sphere_zero_iff_norm.1 hc, Complex.norm_mul_exp_arg_mul_I]
    rw [h]
    exact (isCompact_sphere _ _).image_of_continuousOn (Φ.continuousOn_symm.mono
      (sphere_subset_closedBall.trans ((closedBall_subset_closedBall hr1.1.1.le).trans hεt)))
  -- two sheets told apart
  set θ₁ : ℝ := 2 * π / m
  have hz₁ : z θ₁ = r * Complex.exp (2 * π * Complex.I / m) := by
    simp only [z, θ₁]
    push_cast
    ring_nf
  have hprim := Complex.isPrimitiveRoot_exp m hm.ne'
  have hne₁ : z θ₁ ≠ z 0 := by
    intro h
    rw [hz₁] at h
    exact hprim.ne_one hm2 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne')
      (h.trans (by simp [z])))
  have hg₁ : g θ₁ = g 0 := by
    simp only [g, hz₁, mul_pow, hprim.pow_eq_one]
    simp [z]
  have hu₁ : u (p θ₁) ≠ u (p 0) := fun h => hne₁ (Φ.symm.injOn (hzt _) (hzt _)
    (hLsep _ (mem_range_self 0) _ (by rw [hfp, hfp, hg₁]) h))
  obtain ⟨N₁, N₀, hN₁, hN₀, hN₁m, hN₀m, hN⟩ := t2_separation hu₁
  obtain ⟨W₁, hW₁, hW₁d, hW₁N⟩ := exists_nhds_diagonal (hN₁.mem_nhds hN₁m)
  obtain ⟨W₀, hW₀, hW₀d, hW₀N⟩ := exists_nhds_diagonal (hN₀.mem_nhds hN₀m)
  have hb : Tendsto (fun _ : ℕ => (0 : D.Parameter)) atTop (𝓝 0) := tendsto_const_nhds
  obtain ⟨W, hW, hWd, hsep⟩ := hA.exists_separating hb hLc hLsimple hLsep
  filter_upwards [hsep, hA.eventually_exists_near hb hLc hLsimple hLsep
    (W := W ∩ (W₁ ∩ W₀)) (hW.inter (hW₁.inter hW₀)) fun a => ⟨hWd a, hW₁d a, hW₀d a⟩]
    with n hu hx
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  have := (hA.curves n).source.1
  have := (hA.curves n).source.2
  set fn := completion (vn n) (Pmn n) (Ppn n)
  have hvn := (hA.curves n).isStripMap
  have hfull : ∀ c ∈ closedBall (v q) δ, (fn ⁻¹' {toDisc c}).ncard = H.genus := fun c hc => by
    rw [hvn.completion_fibre (hCre c hc)]
    exact hall c (hCre c hc) (by simpa [dist_eq_norm] using (hδsub hc).1)
  obtain ⟨hfn, hncn, hdn, hcn⟩ := (hA.curves n).exists_fibre_count
  have hdeg : ∀ c : ℂ, ‖c‖ ≤ 1 → (fn ⁻¹' {c}).ncard ≤ H.genus := fun c hc => by
    obtain ⟨d, hd⟩ := hfn.exists_degree hncn
    have hs : ∀ a, fn a = 1 → IsSimplePoint fn a := fun a ha =>
      hcn a ((congrArg norm ha).trans norm_one)
    rw [← hdn 1 (by simp) hs, (hd 1 (by simp)).2 hs]
    exact (hd c hc).1
  obtain ⟨S, hS, hSv, hSi, hSall⟩ := hfn.exists_sections hncn hdeg (convex_closedBall (v q) δ)
    ⟨v q, mem_closedBall_self hδ.le⟩
    (fun c hc => (show ContinuousAt toDisc c from ContinuousAt.div (by fun_prop) (by fun_prop)
      (exp_add_I_ne_zero (hCre c hc))).continuousWithinAt)
    (fun c hc => norm_toDisc_le (hCre c hc)) hfull
  simp only [DeformationData.deform_zero] at hu hx
  obtain ⟨j, hj⟩ := exists_subset_of_isPreconnected (isPreconnected_univ (α := ℝ)) univ_nonempty
    (U := fun j => {θ | (u (p θ), un n (S j (g θ))) ∈ W ∩ (W₁ ∩ W₀)})
    (fun j θ _ hθ => mem_nhdsWithin_of_mem_nhds (((hsc.continuous.1.comp hpc).prodMk
      ((hA.curves n).continuous.1.comp
        ((hS j).comp_continuous (by fun_prop) hgC))).continuousAt.preimage_mem_nhds
          ((hW.inter (hW₁.inter hW₀)).mem_nhds hθ))) fun θ _ => by
    obtain ⟨a, ha, haW⟩ := hx _ (mem_range_self θ)
    obtain ⟨i, rfl⟩ := hSall _ (hgC θ) a (ha.trans (hfp θ))
    exact ⟨i, haW, fun i' hi' => hSi _ (hgC θ) (hu _ (mem_range_self θ) _ _
      ((hSv i' _ (hgC θ)).trans (hfp θ).symm) hi'.1 ha haW.1)⟩
  have h1 := hW₁N.self_of_nhds _ (hj (mem_univ θ₁)).2.1
  have h0 := hW₀N.self_of_nhds _ (hj (mem_univ (0 : ℝ))).2.2
  rw [hg₁] at h1
  exact disjoint_left.1 hN h1 h0

variable {t : StratumType H} {D : DeformationData v ι κ}

/-- **No other exceptional value.**  In a stratum late curves have full fibres away from the
critical values of the limit. -/
theorem eventually_ncard_eq_of_stratum
    (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    (ht : IsInStratum H t u v) (hn : ∀ᶠ n in atTop, IsInStratum H t (un n) (vn n))
    (hD : criticalValues v ⊆ range D.value) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → (∀ i, σ ≤ ‖c - D.value i‖) →
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = c}.ncard = H.genus := by
  choose c hc hcu using ht.2.2.2
  choose δ hδ hδsub using fun i =>
    Metric.isOpen_iff.1 (isOpen_ratBox (t.box i)) (c i) (hc i).2
  filter_upwards [hn, eventually_all.2 fun i =>
    hA.eventually_exists_ramified_near D (hc i).1 (lt_min (hδ i) hσ)] with n hst hnear a ha hfar
  by_contra hfull
  have hcrit := (hA.curves n).mem_criticalValues_of_ncard_ne ha hfull
  obtain ⟨j, hj⟩ := hst.2.2.1 a hcrit
  obtain ⟨b, hb, hbc, hbfull⟩ := hnear j
  obtain rfl : a = b := (hst.2.2.2 j).unique ⟨hcrit, hj⟩
    ⟨(hA.curves n).mem_criticalValues_of_ncard_ne hb hbfull,
      hδsub j (mem_ball_iff_norm.2 (hbc.trans_le (min_le_left _ _)))⟩
  obtain ⟨i, hi⟩ := hD (hc j).1
  exact ((hfar i).trans_lt (hi ▸ hbc)).not_ge (min_le_right _ _)

omit [Fintype ι] [Fintype κ] in
/-- **One exceptional value.**  In a stratum late curves have at most one defective fibre near
each critical value of the limit. -/
theorem exists_eventually_subsingleton_of_stratum
    (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    (ht : IsInStratum H t u v) (hn : ∀ᶠ n in atTop, IsInStratum H t (un n) (vn n))
    {i : ι} (hD : D.value i ∈ criticalValues v) :
    ∃ σ > 0, ∀ᶠ n in atTop, {c : ℂ | c.re ∈ Icc (0 : ℝ) 1 ∧
      ‖c - D.value i‖ < σ ∧ {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = c}.ncard ≠ H.genus}.Subsingleton := by
  obtain ⟨j, hj⟩ := ht.2.2.1 _ hD
  obtain ⟨σ, hσ, hsub⟩ := Metric.isOpen_iff.1 (isOpen_ratBox (t.box j)) _ hj
  exact ⟨σ, hσ, hn.mono fun n hst a ⟨ha, had, hane⟩ b ⟨hb, hbd, hbne⟩ => (hst.2.2.2 j).unique
    ⟨(hA.curves n).mem_criticalValues_of_ncard_ne ha hane, hsub (mem_ball_iff_norm.2 had)⟩
    ⟨(hA.curves n).mem_criticalValues_of_ncard_ne hb hbne, hsub (mem_ball_iff_norm.2 hbd)⟩⟩

/-- **The transfer of a stratum.**  Late curves in the stratum of the limit are, for parameters
of the stratum tending to zero, maps of the deformed source. -/
theorem exists_stratumTransfer_of_stratum {D : DeformationData v ι (Fin ρs.length)}
    (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    (ht : IsInStratum H t u v) (hn : ∀ᶠ n in atTop, IsInStratum H t (un n) (vn n))
    (hD : range D.value = criticalValues v) {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hne : ∀ ρ ∈ ρs, ρ.Nonempty) (hord : ∀ i, 2 ≤ D.order i)
    {s : Fin ρs.length → ℝ} (hs : StrictMono s)
    (hcentre : ∀ l, D.centre l = 1 + s l * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (D.centre l) (D.bump l).rOut)
      (closedBall (D.centre l') (D.bump l').rOut))
    (hEt : ∀ q ∈ E, ∃ l, v q = D.centre l) :
    ∃ (b : ℕ → D.stratumParameters) (Φ : ∀ n, X → Xn n), Tendsto b atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, IsHomeomorph (Φ n) ∧ Φ n '' Pm = Pmn n ∧ Φ n '' Pp = Ppn n ∧
        Φ n '' E = En n ∧
        (∀ r, Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
        ∀ r ∉ Pm ∪ Pp, vn n (Φ n r) = D.deform (b n) r) ∧
      ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r)) := by
  obtain ⟨b, Φ, hb, hb1, hb2, hΦ, hlim⟩ := hA.exists_stratumTransfer hV hJ hne hord hs hcentre hsep
    hEt (fun σ hσ => hA.eventually_ncard_eq_of_stratum ht hn hD.superset hσ)
    fun i => hA.exists_eventually_subsingleton_of_stratum ht hn (hD.subset (mem_range_self i))
  exact ⟨fun n => ⟨b n, hb1 n, hb2 n⟩, Φ, tendsto_subtype_rng.2 hb, hΦ, hlim⟩

end IsApproximation

/-- The values at the centres of the data of the critical points are the critical values. -/
theorem range_value_eq_criticalValues {S : Finset X} {D : DeformationData v S κ}
    (hS : ∀ q, q ∈ S ↔ q ∉ (𝓡∂ 2).boundary X ∧ ∀ U ∈ 𝓝 q, ¬ InjOn v U)
    (hval : ∀ i : S, D.value i = v i) : range D.value = criticalValues v := by
  ext c
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (hS i).1 i.2, (hval i).symm⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, (hS q).2 hq⟩, hval _⟩

end BorderedFloer.Strips

end
