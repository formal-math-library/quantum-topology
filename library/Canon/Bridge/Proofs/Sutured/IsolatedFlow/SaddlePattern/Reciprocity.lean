/-
Circle-valued maps on a sheet, read off the separatrices of a flow along it.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.BranchAxis
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Topology.ExtendFrom

/-!
# Reciprocity of loops and separatrices on a sheet

Off the arcs into its saddles a sheet flow pushes the open sheet to the rim, so a map to the
circle that is one there has a logarithm, and a logarithm off the arcs extends across them when
along the separatrices out of each saddle it tends to one value at the saddle.  Let the open sheet
be an open piece of a space on which the separatrices out of each saddle lie on a simple loop
`α z` and the arcs into it are where a map `w z` is `-1`.  Then along a loop in the sheet the
degree of a map that is one off a compact part of the sheet is the sum over the saddles of its
degrees along the `α z` times those of the `w z` along the loop, with the opposite signs of the
crossings.

## Main results

* `Canon.Sutured.SheetFlow.IsBranchChart.flow_plane`
* `Canon.Sutured.SheetFlow.exists_log_exiting`, `Canon.Sutured.SheetFlow.exists_log_of_tendsto`
* `Canon.Sutured.SheetFlow.degree_comp_eq_neg_sum`: reciprocity.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff Real

namespace Canon.Sutured.SheetFlow

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A point of the circle other than `-1` is off the cut of the argument. -/
private theorem mem_slitPlane_of_ne_neg_one {z : Circle} (hz : z ≠ -1) :
    (z : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  refine hz (Circle.ext (Complex.ext ?_ (by simpa using h.2)))
  have h1 : (z : ℂ).re * (z : ℂ).re = 1 := by
    have := Circle.normSq_coe z
    rwa [Complex.normSq_apply, h.2, mul_zero, add_zero] at this
  simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re]
  nlinarith [h.1]

/-- A loop along which a map is the exponential of a real function times powers of other maps. -/
private theorem degree_eq_sum_mul {ι : Type*} [Fintype ι] (A : ι → ℤ) (f : C(Circle, Circle))
    (g : ι → C(Circle, Circle)) (F : C(Circle, ℝ))
    (h : ∀ t, f t = Circle.exp (F t) * ∏ i, g i t ^ A i) :
    Circle.degree f = ∑ i, A i * Circle.degree (g i) := by
  classical
  have hexp : ∀ (t : Finset ι) (x : ι → ℝ),
      Circle.exp (∑ i ∈ t, (A i : ℝ) * x i) = ∏ i ∈ t, Circle.exp (x i) ^ A i := fun t x => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, Circle.exp_add, Circle.exp_intCast_mul, ih]
  choose l hl using fun i => Circle.exists_lift (g i)
  refine Circle.degree_eq_of_lift (F := fun t => F (Circle.exp t) + ∑ i, (A i : ℝ) * l i t)
    (by fun_prop) (fun t => ?_) (t := 0) ?_
  · simp only [Circle.exp_add, hexp, hl, h]
  · simp only [Circle.exp_add, Circle.exp_two_pi, mul_one,
      Circle.lift_add_two_pi (l _).continuous (hl _), mul_add, Finset.sum_add_distrib, Int.cast_sum,
      Int.cast_mul, Finset.sum_mul]
    simp only [mul_assoc, add_assoc]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {o : Manifold.Orientation (𝓡 3) N} {P : Piece N}
  {s : N → ℝ} {φ : N → ℂ} {θ : ℝ → N → N} {G : SheetFlow o P.height s φ} {z : Fin G.size}
  {a b : ℝ} {Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) N}

/-- Backwards on the first axis of a branch chart the orbit is linear. -/
theorem IsBranchChart.flow_plane (hΦ : G.IsBranchChart z a b Φ) (hθ : IsFlowOf θ G.field)
    {u t : ℝ} (ht : t ≤ 0) (hseg : ∀ c : ℝ, |c| ≤ |u| → point c 0 0 ∈ Φ.source) :
    θ t (Φ (point u 0 0)) = Φ (point (u * Real.exp t) 0 0) := by
  let Q : ℝ → E3 := fun r => point (u * Real.exp r) 0 0
  have hl : Continuous fun c : ℝ => point c 0 0 :=
    (contDiff_point (n := ∞) contDiff_id contDiff_const contDiff_const).continuous
  obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.1
    (Φ.open_source.preimage (hl.comp (by fun_prop : Continuous fun r => u * Real.exp r))) 0
    (by simpa using hseg u le_rfl)
  have hsub : ∀ r ∈ Ioo (t - 1) η, Q r ∈ Φ.source := fun r hr => by
    rcases le_or_gt r 0 with h | h
    · refine hseg _ ?_
      rw [abs_mul, Real.abs_exp]
      exact mul_le_of_le_one_right (abs_nonneg u) (Real.exp_le_one_iff.2 h)
    · exact hηU (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.2])
  have hcur : IsMIntegralCurveOn (I := 𝓡 3) (fun r => Φ (Q r)) (fun y => G.field y)
      (Ioo (t - 1) η) := fun r hr => by
    have hQd : HasDerivAt Q (point (Q r 0) (-(Q r 1)) 0) r := by
      have hpi : HasDerivAt (fun r => ![u * Real.exp r, (0 : ℝ), 0])
          ![u * Real.exp r, -(0 : ℝ), 0] r := hasDerivAt_pi.2 fun i => by
        fin_cases i
        · exact ((Real.hasDerivAt_exp r).const_mul u)
        · exact (hasDerivAt_const r 0).congr_deriv (by simp)
        · exact hasDerivAt_const r 0
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt r hpi
    have hp : Q r ∈ Φ.source := hsub r hr
    have hM : HasMFDerivAt (𝓡 3) (𝓡 3) Φ (Q r) (mfderiv (𝓡 3) (𝓡 3) Φ (Q r)) :=
      (((contMDiffOn_symm_of_mem_maximalAtlas hΦ.mem_atlas).contMDiffAt
        (Φ.open_source.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
    refine ((hM.comp r hQd.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_).hasMFDerivWithinAt
    refine ContinuousLinearMap.ext fun w => ?_
    exact ((mfderiv (𝓡 3) (𝓡 3) Φ (Q r)).map_smul w _).trans
      (congrArg (fun y : E3 => (show ℝ from w) • y) (hΦ.field_eq _ hp rfl))
  have h := eq_flow_Ioo G.contMDiff_field hθ (t₀ := 0) (t := t) hcur ⟨by linarith, hη⟩
    ⟨by linarith, by linarith⟩
  simpa [Q] using h.symm

variable [CompactSpace N]

/-- A map to the circle that is one where the orbits leave has a logarithm where they leave, which
is zero at the points whose whole way out is where the map is one. -/
theorem exists_log_exiting (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hθ : IsFlowOf θ G.field) {W : N → Circle} (hWc : ContinuousOn W (P.sheet φ))
    (hW : ∀ x ∈ P.sheet φ, P.height x = 0 → 0 < s x → W x = 1) :
    ∃ L : N → ℝ, ContinuousOn L G.exiting ∧ (∀ x ∈ G.exiting, Circle.exp (L x) = W x) ∧
      ∀ x ∈ G.exiting, (∀ t ≥ (0 : ℝ), 0 < P.height (θ t x) → φ (θ t x) = 1 →
        (∀ u ∈ Icc 0 t, 0 < P.height (θ u x)) → W (θ t x) = 1) → L x = 0 := by
  classical
  obtain ⟨τ, hτc, hτ⟩ := G.exists_continuousOn_exit hφ hs hθ
  have hmem : ∀ p : unitInterval × G.exiting,
      θ ((1 - (p.1 : ℝ)) * τ p.2) p.2 ∈ P.sheet φ := fun p =>
    (hτ _ p.2.2).2.2.2.2 _ ⟨mul_nonneg (sub_nonneg.2 p.1.2.2) (hτ _ p.2.2).1.le,
      mul_le_of_le_one_left (hτ _ p.2.2).1.le (by linarith [p.1.2.1])⟩
  have hc : Continuous fun p : unitInterval × G.exiting =>
      θ ((1 - (p.1 : ℝ)) * τ p.2) (p.2 : N) :=
    hθ.continuous.comp (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuousOn_iff_continuous_domRestrict.1 hτc).comp continuous_snd)).prodMk
        (continuous_subtype_val.comp continuous_snd))
  let H : C(unitInterval × G.exiting, Circle) :=
    ⟨fun p => W (θ ((1 - (p.1 : ℝ)) * τ p.2) p.2), hWc.comp_continuous hc hmem⟩
  have H0 : ∀ x : G.exiting, H (0, x) = Circle.exp ((0 : C(G.exiting, ℝ)) x) := fun x => by
    simp only [ContinuousMap.zero_apply, Circle.exp_zero]
    refine hW _ (hmem _) ?_ ?_ <;> simp only [Set.Icc.coe_zero, sub_zero, one_mul]
    exacts [(hτ _ x.2).2.1, (hτ _ x.2).2.2.1]
  let L := Circle.isCoveringMap_exp.liftHomotopy H 0 H0
  have hL : ∀ p, Circle.exp (L p) = H p :=
    fun p => congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H 0 H0) p
  refine ⟨fun x => if hx : x ∈ G.exiting then L (1, ⟨x, hx⟩) else 0, ?_, fun x hx => ?_,
    fun x hx h1 => ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    convert L.continuous.comp
      ((continuous_const (y := (1 : unitInterval))).prodMk continuous_id) using 1
    funext x
    simp [domRestrict]
  · simp only [dif_pos hx, hL]
    show W _ = W x
    simp [hθ.map_zero]
  · simp only [dif_pos hx]
    have hone : ∀ r : unitInterval, H (r, ⟨x, hx⟩) = 1 := fun r => by
      obtain ⟨hT, h0, hsT, hin, hsh⟩ := hτ x hx
      set t := (1 - (r : ℝ)) * τ x
      have ht : t ∈ Icc 0 (τ x) := ⟨mul_nonneg (sub_nonneg.2 r.2.2) hT.le,
        mul_le_of_le_one_left hT.le (by linarith [r.2.1])⟩
      show W (θ t x) = 1
      rcases ht.2.lt_or_eq with hlt | he
      · exact h1 t ht.1 (hin t ⟨ht.1, hlt⟩) (hsh t ht).2
          fun u hu => hin u ⟨hu.1, hu.2.trans_lt hlt⟩
      · rw [he]
        exact hW _ (hsh _ ⟨hT.le, le_rfl⟩) h0 hsT
    have hz : Circle.exp ∘ (fun r : unitInterval => L (r, ⟨x, hx⟩)) =
        Circle.exp ∘ fun _ => (0 : ℝ) := funext fun r => by
      simp only [Function.comp_apply, hL, hone, Circle.exp_zero]
    have h0 : L (0, ⟨x, hx⟩) = 0 := by
      rw [Circle.isCoveringMap_exp.liftHomotopy_zero]
      rfl
    exact congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
      (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const hz 0 h0) 1

/-- **Extension across the arcs.**  A logarithm of a map off the arcs into the saddles extends to
the open sheet if along the separatrices out of each saddle it tends to one value there. -/
theorem exists_log_of_tendsto (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hθ : IsFlowOf θ G.field) {f : N → Circle} {M : N → ℝ}
    (hf : ContinuousOn f {x | 0 < P.height x ∧ φ x = 1}) (hMc : ContinuousOn M G.exiting)
    (hM : ∀ x ∈ G.exiting, Circle.exp (M x) = f x)
    (hlim : ∀ z, ∃ y, Tendsto M
      (𝓝[({x | φ x = 1} ∩ unstableIn P.height G.field (G.saddle z)) \ {G.saddle z}] G.saddle z)
      (𝓝 y)) :
    ∃ E : N → ℝ, ContinuousOn E {x | 0 < P.height x ∧ φ x = 1} ∧
      ∀ x, 0 < P.height x → φ x = 1 → Circle.exp (E x) = f x := by
  classical
  set O : Set N := {x | 0 < P.height x ∧ φ x = 1}
  have hsub : G.exiting ⊆ O := fun y hy => ⟨hy.1, hy.2.1⟩
  have hhc := P.isCompactSide.contMDiff.continuous
  choose a b Φ S using fun z => G.exists_branchChart hφ hs hθ z
  set κ : Fin G.size → ℝ × ℝ → N := fun z q => Φ z (point q.1 q.2 0) with hκ
  have hplane : Continuous fun q : ℝ × ℝ => point q.1 q.2 0 :=
    (contDiff_point (n := ∞) contDiff_fst contDiff_snd contDiff_const).continuous
  have haxis : ∀ z, IsClosed ((fun v => Φ z (point 0 v 0)) '' Icc (b z) (a z)) := fun z =>
    (isCompact_Icc.image_of_continuousOn ((Φ z).continuousOn.comp continuous_axis.continuousOn
      fun v hv => (S z).segment_subset v hv)).isClosed
  -- near a point of the arcs
  have hlocal : ∀ z, ∀ v₀ ∈ Ioo (b z) (a z), ∃ ε > 0, ∃ (ℓ : ℝ × ℝ → ℝ) (m n : ℤ),
      ContinuousOn ℓ (Ioo (-ε) ε ×ˢ Ioo (v₀ - ε) (v₀ + ε)) ∧
      ∀ q ∈ Ioo (-ε) ε ×ˢ Ioo (v₀ - ε) (v₀ + ε),
        point q.1 q.2 0 ∈ (Φ z).source ∧ κ z q ∈ O ∧ q.2 ∈ Ioo (b z) (a z) ∧
        (q.1 ≠ 0 → κ z q ∈ G.exiting) ∧ (q.1 < 0 → M (κ z q) = ℓ q + m * (2 * π)) ∧
        (0 < q.1 → M (κ z q) = ℓ q + n * (2 * π)) := by
    intro z v₀ hv₀
    have hsrc₀ : point ((0 : ℝ), v₀).1 ((0 : ℝ), v₀).2 0 ∈ (Φ z).source :=
      (S z).segment_subset v₀ (Ioo_subset_Icc_self hv₀)
    have hκc : ContinuousAt (κ z) (0, v₀) :=
      ((Φ z).continuousAt hsrc₀).comp (x := ((0 : ℝ), v₀)) hplane.continuousAt
    have h0 : 0 < P.height (κ z (0, v₀)) := (S z).height_pos v₀ hv₀
    have h1 : φ (κ z (0, v₀)) = 1 := ((S z).sheet_iff _ hsrc₀ h0.le).2 rfl
    have hst : κ z (0, v₀) ∈ stableIn P.height G.field (G.saddle z) :=
      ((S z).mem_stableIn_iff_axis hφ hs hθ h0 h1).2 ⟨v₀, hv₀, rfl⟩
    have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), v₀), (q.2 ∈ Ioo (b z) (a z) ∧
        point q.1 q.2 0 ∈ (Φ z).source) ∧ κ z q ∈ O ∧
        ∀ z', z' ≠ z → κ z q ∉ (fun v => Φ z' (point 0 v 0)) '' Icc (b z') (a z') := by
      have e3 : ∀ᶠ q in 𝓝 ((0 : ℝ), v₀), ∀ z', z' ≠ z →
          κ z q ∉ (fun v => Φ z' (point 0 v 0)) '' Icc (b z') (a z') := by
        refine eventually_all.2 fun z' => ?_
        by_cases hz : z' = z
        · exact .of_forall fun q h => absurd hz h
        · refine Filter.Eventually.mono
            (hκc.preimage_mem_nhds ((haxis z').isOpen_compl.mem_nhds ?_)) fun q hq _ => hq
          rintro ⟨v, hv, hve⟩
          have hvi : v ∈ Ioo (b z') (a z') := by
            refine ⟨hv.1.lt_of_ne fun e => ?_, hv.2.lt_of_ne fun e => ?_⟩
            · exact h0.ne' (hve ▸ ((S z').ends v (Or.inr e.symm)).1)
            · exact h0.ne' (hve ▸ ((S z').ends v (Or.inl e)).1)
          exact hz (G.eq_of_mem_stableIn hθ
            (((S z').mem_stableIn_iff_axis hφ hs hθ h0 h1).2 ⟨v, hvi, hve.symm⟩) hst)
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hv₀),
        (hhc.continuousAt.comp hκc).preimage_mem_nhds (Ioi_mem_nhds h0), e3,
        hplane.continuousAt.preimage_mem_nhds ((Φ z).open_source.mem_nhds hsrc₀)]
        with q hq hq2 hq3 hsrc
      exact ⟨⟨hq, hsrc⟩, ⟨hq2, ((S z).sheet_iff _ hsrc (le_of_lt hq2)).2 rfl⟩, hq3⟩
    -- a branch of the logarithm
    obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (f (κ z (0, v₀)))
    set w : ℝ × ℝ → Circle := fun q => f (κ z q) / f (κ z (0, v₀)) with hw
    have hWκ : ∀ q, κ z q ∈ O → ContinuousAt (κ z) q → (∀ᶠ r in 𝓝 q, κ z r ∈ O) →
        ContinuousAt w q := fun q hq hc he => Tendsto.div_const' (G := Circle)
      (((hf _ hq).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hc, he⟩)) (f (κ z (0, v₀)))
    have hw0 : ∀ᶠ q in 𝓝 ((0 : ℝ), v₀), (w q : ℂ) ∈ Complex.slitPlane := by
      refine (continuous_subtype_val.continuousAt.comp (hWκ _ ⟨h0, h1⟩ hκc
        (hev.mono fun q hq => hq.2.1))).preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds ?_)
      show ((f (κ z (0, v₀)) / f (κ z (0, v₀)) : Circle) : ℂ) ∈ Complex.slitPlane
      rw [div_self', Circle.coe_one]
      exact Complex.one_mem_slitPlane
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and hw0)
    set Q := Ioo (-ε) ε ×ˢ Ioo (v₀ - ε) (v₀ + ε)
    have hQo : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
    have hQ : ∀ q ∈ Q, _ := fun (q : ℝ × ℝ) (hq : q ∈ Q) => hball (y := q) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (abs_lt.2 hq.1) (abs_lt.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩))
    set ℓ : ℝ × ℝ → ℝ := fun q => t₀ + Complex.arg (w q) with hℓ
    have hκQ : ∀ q ∈ Q, ContinuousAt (κ z) q := fun q hq =>
      ((Φ z).continuousAt (hQ q hq).1.1.2).comp (f := fun q : ℝ × ℝ => point q.1 q.2 0)
        hplane.continuousAt
    have hℓc : ContinuousOn ℓ Q := fun q hq => by
      have hwv : ContinuousAt (fun r => (w r : ℂ)) q :=
        (continuous_subtype_val.continuousAt (x := w q)).comp
          (hWκ q (hQ q hq).1.2.1 (hκQ q hq) (by
            filter_upwards [hQo.mem_nhds hq] with r hr
            exact (hQ r hr).1.2.1))
      exact (continuousAt_const.add ((Complex.continuousAt_arg (hQ q hq).2).comp
        (f := fun r => (w r : ℂ)) hwv)).continuousWithinAt
    have hexit : ∀ q ∈ Q, q.1 ≠ 0 → κ z q ∈ G.exiting := fun q hq hne => by
      obtain ⟨⟨⟨-, hsrc⟩, ⟨hq0, hq1⟩, hq'⟩, -⟩ := hQ q hq
      refine ⟨hq0, hq1, fun z' hz' => ?_⟩
      obtain ⟨v, hv, he⟩ := ((S z').mem_stableIn_iff_axis hφ hs hθ hq0 hq1).1 hz'
      by_cases hz : z' = z
      · subst hz
        exact hne (congrArg (fun p : E3 => p 0)
          ((Φ z').injOn hsrc ((S z').segment_subset v (Ioo_subset_Icc_self hv)) he))
      · exact hq' z' hz ⟨v, Ioo_subset_Icc_self hv, he.symm⟩
    have hside : ∀ I : Set ℝ, IsPreconnected I → I.Nonempty → I ⊆ Ioo (-ε) ε → (0 : ℝ) ∉ I →
        ∃ k : ℤ, ∀ q ∈ I ×ˢ Ioo (v₀ - ε) (v₀ + ε), M (κ z q) = ℓ q + k * (2 * π) := by
      intro I hI hne hsub h0I
      set Q' := I ×ˢ Ioo (v₀ - ε) (v₀ + ε)
      have hQ' : Q' ⊆ Q := prod_mono hsub Subset.rfl
      have : PreconnectedSpace Q' :=
        isPreconnected_iff_preconnectedSpace.1 (hI.prod isPreconnected_Ioo)
      have : Nonempty Q' :=
        (hne.prod (nonempty_Ioo.2 (by linarith))).to_subtype
      have hne' : ∀ q ∈ Q', q.1 ≠ 0 := fun q hq e => h0I (e ▸ hq.1)
      obtain ⟨k, hk⟩ := Circle.exists_int_of_exp_eq (A := Q')
        (F := fun q => M (κ z q)) (G := fun q => ℓ q)
        (continuousOn_iff_continuous_domRestrict.1
          (hMc.comp (fun q hq => (hκQ q (hQ' hq)).continuousWithinAt)
            fun q hq => hexit q (hQ' hq) (hne' q hq)))
        (continuousOn_iff_continuous_domRestrict.1 (hℓc.mono hQ')) fun q => by
          rw [hM _ (hexit _ (hQ' q.2) (hne' _ q.2)), hℓ, Circle.exp_add, ht₀, Circle.exp_arg, hw,
            mul_div_cancel]
      exact ⟨k, fun q hq => hk ⟨q, hq⟩⟩
    obtain ⟨m, hm⟩ := hside (Ioo (-ε) 0) isPreconnected_Ioo (nonempty_Ioo.2 (by linarith))
      (Ioo_subset_Ioo_right hε.le) (fun h => lt_irrefl _ h.2)
    obtain ⟨n, hn⟩ := hside (Ioo 0 ε) isPreconnected_Ioo (nonempty_Ioo.2 hε)
      (Ioo_subset_Ioo_left (by linarith)) (fun h => lt_irrefl _ h.1)
    exact ⟨ε, hε, ℓ, m, n, hℓc, fun q hq => ⟨(hQ q hq).1.1.2, (hQ q hq).1.2.1, (hQ q hq).1.1.1,
      hexit q hq, fun h => hm q ⟨⟨hq.1.1, h⟩, hq.2⟩, fun h => hn q ⟨⟨h, hq.1.2⟩, hq.2⟩⟩⟩
  -- the jump across the arcs of a saddle is constant, and zero at the saddle
  let J : Fin G.size → ℝ → ℤ → Prop := fun z v j =>
    ∀ᶠ u in 𝓝[>] (0 : ℝ), |M (κ z (u, v)) - M (κ z (-u, v)) - j * (2 * π)| < π
  have hJuniq : ∀ {z v j j'}, J z v j → J z v j' → j = j' := fun {z v j j'} h h' => by
    obtain ⟨u, h1, h2⟩ := (h.and h').exists
    by_contra hne
    have h3 : (1 : ℝ) ≤ |((j - j' : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
    have h4 : |((j - j' : ℤ) : ℝ) * (2 * π)| < 2 * π := by
      push_cast
      rw [abs_lt] at h1 h2 ⊢
      constructor <;> linarith
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h4
    nlinarith [Real.two_pi_pos]
  have hjump : ∀ z, ∀ v₀ ∈ Ioo (b z) (a z), ∀ {ε : ℝ} {ℓ : ℝ × ℝ → ℝ} {m n : ℤ}, 0 < ε →
      ContinuousOn ℓ (Ioo (-ε) ε ×ˢ Ioo (v₀ - ε) (v₀ + ε)) →
      (∀ q ∈ Ioo (-ε) ε ×ˢ Ioo (v₀ - ε) (v₀ + ε),
        (q.1 < 0 → M (κ z q) = ℓ q + m * (2 * π)) ∧
        (0 < q.1 → M (κ z q) = ℓ q + n * (2 * π))) →
      ∀ v ∈ Ioo (v₀ - ε) (v₀ + ε), J z v (n - m) := by
    intro z v₀ _ ε ℓ m n hε hℓc hq v hv
    have hat : ContinuousAt ℓ (0, v) :=
      hℓc.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith, hε⟩, hv⟩)
    have h1 : Tendsto (fun u : ℝ => ℓ (u, v) - ℓ (-u, v)) (𝓝 0) (𝓝 0) := by
      have e1 : Tendsto (fun u : ℝ => (u, v)) (𝓝 0) (𝓝 (0, v)) :=
        (continuous_id.prodMk continuous_const).tendsto' 0 _ rfl
      have e2 : Tendsto (fun u : ℝ => (-u, v)) (𝓝 0) (𝓝 (0, v)) :=
        (continuous_neg.prodMk continuous_const).tendsto' 0 _ (by simp)
      simpa using (hat.tendsto.comp e1).sub (hat.tendsto.comp e2)
    filter_upwards [nhdsWithin_le_nhds (h1.eventually (Metric.ball_mem_nhds (0 : ℝ) Real.pi_pos)),
      Ioo_mem_nhdsGT hε] with u hu hu'
    rw [(hq (u, v) ⟨⟨by linarith [hu'.1], hu'.2⟩, hv⟩).2 hu'.1,
      (hq (-u, v) ⟨⟨neg_lt_neg hu'.2, by linarith [hu'.1]⟩, hv⟩).1 (neg_neg_of_pos hu'.1)]
    simp only [Real.dist_eq, sub_zero] at hu
    push_cast
    convert hu using 2
    ring
  have hzero : ∀ z, J z 0 0 := fun z => by
    obtain ⟨ε, hε, ℓ, m, n, -, hq⟩ := hlocal z 0 ⟨(S z).neg, (S z).pos⟩
    obtain ⟨y, hy⟩ := hlim z
    have hQm : ∀ {c : ℝ}, |c| < ε → (c, (0 : ℝ)) ∈ Ioo (-ε) ε ×ˢ Ioo (0 - ε) (0 + ε) :=
      fun {c} h => ⟨abs_lt.1 h, by linarith, by linarith⟩
    have hseg : ∀ {u : ℝ}, |u| < ε → ∀ c : ℝ, |c| ≤ |u| → point c 0 0 ∈ (Φ z).source :=
      fun hu c hc => (hq _ (hQm (hc.trans_lt hu))).1
    have hin : ∀ u, u ≠ 0 → |u| < ε → κ z (u, 0) ∈
        ({x | φ x = 1} ∩ unstableIn P.height G.field (G.saddle z)) \ {G.saddle z} := by
      intro u hu0 hu
      refine ⟨⟨(hq _ (hQm hu)).2.1.2, mem_unstableIn_of_flow hθ (fun t ht => ?_) ?_⟩, fun e => ?_⟩
      · rw [(S z).flow_plane hθ ht (hseg hu)]
        refine (hq _ (hQm (c := u * Real.exp t) ?_)).2.1.1
        rw [abs_mul, Real.abs_exp]
        exact (mul_le_of_le_one_right (abs_nonneg u) (Real.exp_le_one_iff.2 ht)).trans_lt hu
      · have h1 : Tendsto (fun t => point (u * Real.exp t) 0 0) atBot (𝓝 (point 0 0 0)) :=
          ((contDiff_point (n := ∞) contDiff_id contDiff_const contDiff_const).continuous.tendsto
            0).comp (by simpa using Real.tendsto_exp_atBot.const_mul u)
        have h2 := ((Φ z).continuousAt (by
          simpa using hseg hu 0 (by simp))).tendsto.comp h1
        rw [(S z).map_zero] at h2
        exact h2.congr' ((eventually_le_atBot 0).mono fun t ht =>
          ((S z).flow_plane hθ ht (hseg hu)).symm)
      · refine hu0 (congrArg (fun p : E3 => p 0) ((Φ z).injOn (hq _ (hQm hu)).1
          (by simpa using hseg hu 0 (by simp)) ((e : _ = G.saddle z).trans (S z).map_zero.symm)))
    have hlim' : ∀ c : ℝ, c = 1 ∨ c = -1 →
        Tendsto (fun u : ℝ => M (κ z (c * u, 0))) (𝓝[>] 0) (𝓝 y) := fun c hc => by
      refine hy.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h1 : Tendsto (fun u : ℝ => point (c * u) 0 0) (𝓝 0) (𝓝 (point 0 0 0)) :=
          ((contDiff_point (n := ∞) (contDiff_const.mul contDiff_id) contDiff_const
            contDiff_const).continuous).tendsto' 0 _ (by simp)
        have h2 := ((Φ z).continuousAt ((S z).segment_subset 0
          ⟨(S z).neg.le, (S z).pos.le⟩)).tendsto.comp h1
        rw [(S z).map_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hε] with u hu
        refine hin _ ?_ ?_ <;> rcases hc with rfl | rfl <;>
          simp [hu.1.ne', abs_of_pos hu.1, hu.2]
    have h := (hlim' 1 (Or.inl rfl)).sub (hlim' (-1) (Or.inr rfl))
    rw [sub_self] at h
    filter_upwards [h.eventually (Metric.ball_mem_nhds (0 : ℝ) Real.pi_pos)] with u hu
    simpa [Real.dist_eq] using hu
  have hJ0 : ∀ z, ∀ v ∈ Ioo (b z) (a z), J z v 0 := fun z v hv => by
    have hex : ∀ v, ∃ j, v ∈ Ioo (b z) (a z) → J z v j := fun v => by
      by_cases hv : v ∈ Ioo (b z) (a z)
      · obtain ⟨ε, hε, ℓ, m, n, hℓc, hq⟩ := hlocal z v hv
        exact ⟨n - m, fun _ => hjump z v hv hε hℓc (fun q h => (hq q h).2.2.2.2) v
          ⟨by linarith, by linarith⟩⟩
      · exact ⟨0, fun h => absurd h hv⟩
    choose j hj using hex
    have hjc : ContinuousOn j (Ioo (b z) (a z)) := fun w hw => by
      obtain ⟨ε, hε, ℓ, m, n, hℓc, hq⟩ := hlocal z w hw
      have hloc := hjump z w hw hε hℓc fun q h => (hq q h).2.2.2.2
      refine (continuousWithinAt_const (b := n - m)).congr_of_eventuallyEq ?_
        (hJuniq (hj w hw) (hloc w ⟨by linarith, by linarith⟩))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (Ioo_mem_nhds (show w - ε < w by linarith) (show w < w + ε by linarith))] with r hr hr'
      exact hJuniq (hj r hr) (hloc r hr')
    have h0 := hJuniq (hj 0 ⟨(S z).neg, (S z).pos⟩) (hzero z)
    rw [isPreconnected_Ioo.constant hjc ⟨(S z).neg, (S z).pos⟩ hv] at h0
    rw [← h0]
    exact hj v hv
  have hkey : ∀ x ∈ O, x ∈ closure G.exiting ∧ ∃ y, Tendsto M (𝓝[G.exiting] x) (𝓝 y) := by
    intro x hx
    by_cases hex : x ∈ G.exiting
    · exact ⟨subset_closure hex, _, (hMc x hex).tendsto⟩
    obtain ⟨z, hz⟩ : ∃ z, x ∈ stableIn P.height G.field (G.saddle z) := by
      by_contra! h
      exact hex ⟨hx.1, hx.2, h⟩
    obtain ⟨v₀, hv₀, rfl⟩ := ((S z).mem_stableIn_iff_axis hφ hs hθ hx.1 hx.2).1 hz
    obtain ⟨ε, hε, ℓ, m, n, hℓc, hq⟩ := hlocal z v₀ hv₀
    obtain rfl : m = n := by
      have := hJuniq (hJ0 z v₀ hv₀) (hjump z v₀ hv₀ hε hℓc (fun q h => (hq q h).2.2.2.2) v₀
        ⟨by linarith, by linarith⟩)
      omega
    set Q := Ioo (-ε) ε ×ˢ Ioo (v₀ - ε) (v₀ + ε)
    have hq₀ : ((0 : ℝ), v₀) ∈ Q := ⟨⟨by linarith, hε⟩, ⟨by linarith, by linarith⟩⟩
    have hQn : Q ∈ 𝓝 ((0 : ℝ), v₀) := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq₀
    have hsrc₀ := (S z).segment_subset v₀ (Ioo_subset_Icc_self hv₀)
    refine ⟨?_, ?_⟩
    · have hlim : Tendsto (fun u : ℝ => κ z (u, v₀)) (𝓝[>] 0) (𝓝 (Φ z (point 0 v₀ 0))) := by
        have := ((Φ z).continuousAt hsrc₀).tendsto.comp ((hplane.comp
          (continuous_id.prodMk (continuous_const (y := v₀)))).tendsto' 0 _ rfl)
        exact this.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hε] with u hu
      exact (hq (u, v₀) ⟨⟨by linarith [hu.1], hu.2⟩, hq₀.2⟩).2.2.2.1 hu.1.ne'
    · let coords : N → ℝ × ℝ := fun y => ((Φ z).symm y 0, (Φ z).symm y 1)
      have hxt := (Φ z).map_source hsrc₀
      have hcc : ContinuousAt coords (Φ z (point 0 v₀ 0)) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).continuousAt.comp
          ((Φ z).continuousAt_symm hxt)).prodMk
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).continuousAt.comp
            ((Φ z).continuousAt_symm hxt))
      have hc0 : coords (Φ z (point 0 v₀ 0)) = ((0 : ℝ), v₀) := by
        simp [coords, (Φ z).left_inv hsrc₀]
      refine ⟨_, ((((hℓc.continuousAt hQn).comp_of_eq hcc hc0).add
        (continuousAt_const (y := m * (2 * π)))).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((Φ z).open_target.mem_nhds hxt),
        nhdsWithin_le_nhds (hcc.preimage_mem_nhds (hc0 ▸ hQn))] with y hy hyt hyQ
      obtain ⟨-, -, hvI, -, hl, hr⟩ := hq _ hyQ
      have hp2 : (Φ z).symm y 2 = 0 := ((S z).sheet_iff _ ((Φ z).map_target hyt)
        (by rw [(Φ z).right_inv hyt]; exact hy.1.le)).1
          (by rw [(Φ z).right_inv hyt]; exact hy.2.1)
      have hy' : Φ z (point (coords y).1 (coords y).2 0) = y := by
        rw [← hp2, point_eta, (Φ z).right_inv hyt]
      simp only [hκ, hy'] at hl hr
      rcases lt_trichotomy (coords y).1 0 with hu | hu | hu
      · exact (hl hu).symm
      · rw [hu] at hy'
        exact absurd (((S z).mem_stableIn_iff_axis hφ hs hθ hy.1 hy.2.1).2
          ⟨_, hvI, hy'.symm⟩) (hy.2.2 z)
      · exact (hr hu).symm
  refine ⟨extendFrom G.exiting M, continuousOn_extendFrom (fun x hx => (hkey x hx).1)
    (fun x hx => (hkey x hx).2), fun x h0 h1 => ?_⟩
  have hne : (𝓝[G.exiting] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hkey x ⟨h0, h1⟩).1
  obtain ⟨y, hy⟩ := (hkey x ⟨h0, h1⟩).2
  rw [extendFrom_eq (hkey x ⟨h0, h1⟩).1 hy]
  exact tendsto_nhds_unique (((Circle.exp.continuous.tendsto y).comp hy).congr'
    (eventually_nhdsWithin_of_forall hM)) ((hf x ⟨h0, h1⟩).mono hsub).tendsto

/-- **Reciprocity.**  Let the open sheet be an open piece of `S` on which the separatrices out
of each saddle lie on a simple loop and the arcs into it are where a map to the circle is `-1`,
crossing there with a sign.  A map that is one off a compact part of the sheet has along a loop in
the sheet minus the sum of its degrees along the loops of the saddles times the signs times the
degrees of their maps along the given loop. -/
theorem degree_comp_eq_neg_sum (G : SheetFlow o P.height s φ) (hφ : P.IsSheet φ)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) {S : Type*} [TopologicalSpace S] [T2Space S]
    {e : N → S} (he : IsOpenEmbedding fun x : {x | 0 < P.height x ∧ φ x = 1} => e x)
    {α : Fin G.size → C(Circle, S)} (hαi : ∀ z, Injective (α z))
    {w : Fin G.size → C(S, Circle)} {ν : Fin G.size → ℤˣ}
    (hα : ∀ z x, 0 < P.height x → φ x = 1 →
      (e x ∈ range (α z) ↔ x ∈ unstableIn P.height G.field (G.saddle z)))
    (hw : ∀ z x, 0 < P.height x → φ x = 1 →
      (w z (e x) = -1 ↔ x ∈ stableIn P.height G.field (G.saddle z)))
    (hcross : ∀ z t, α z (Circle.exp t) = e (G.saddle z) → ∀ᶠ r in 𝓝[≠] t,
      0 < ((ν z : ℤ) : ℝ) * (r - t) * (w z (α z (Circle.exp r)) : ℂ).im)
    {K : Set N} (hK : IsCompact K) (hKO : K ⊆ {x | 0 < P.height x ∧ φ x = 1})
    {W : C(S, Circle)} (hW : ∀ y ∉ e '' K, W y = 1) (c : C(Circle, S))
    (hc : range c ⊆ e '' {x | 0 < P.height x ∧ φ x = 1}) :
    Circle.degree (W.comp c) =
      -∑ z, Circle.degree (W.comp (α z)) * ((ν z : ℤ) * Circle.degree ((w z).comp c)) := by
  classical
  rcases isEmpty_or_nonempty N with hN | hN
  · obtain ⟨x, -⟩ := hc (mem_range_self 1)
    exact isEmptyElim x
  obtain ⟨θ, hθ⟩ := exists_isFlowOf G.contMDiff_field
  have hhc := P.isCompactSide.contMDiff.continuous
  set O : Set N := {x | 0 < P.height x ∧ φ x = 1} with hO
  have heO : IsOpen (e '' O) := by
    simpa [range_comp, image_eq_range] using he.isOpen_range
  have hec : ContinuousOn e O := continuousOn_iff_continuous_domRestrict.2 he.continuous
  have hei : InjOn e O := fun x hx y hy h =>
    congrArg Subtype.val (he.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
  set inv : S → N := Function.invFunOn e O with hinv
  have hinvO : ∀ {y}, y ∈ e '' O → inv y ∈ O ∧ e (inv y) = y := fun {y} hy => by
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨Function.invFunOn_mem ⟨x, hx, hxy⟩, Function.invFunOn_eq ⟨x, hx, hxy⟩⟩
  have hinve : ∀ {x}, x ∈ O → inv (e x) = x := fun {x} hx =>
    hei (hinvO (mem_image_of_mem e hx)).1 hx (hinvO (mem_image_of_mem e hx)).2
  have hinvc : ContinuousOn inv (e '' O) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    let f : e '' O → O := fun y => ⟨inv y, (hinvO y.2).1⟩
    have hf : Continuous f := he.isInducing.continuous_iff.2
      (continuous_subtype_val.congr fun y => (hinvO y.2).2.symm)
    exact continuous_subtype_val.comp hf
  -- the map on the sheet
  set W' : N → Circle := fun x => if x ∈ O then W (e x) else 1 with hW'
  have hW'K : ∀ {x}, x ∉ K → W' x = 1 := fun {x} hx => by
    simp only [hW']
    split_ifs with hxO
    · exact hW _ fun ⟨k, hk, hke⟩ => hx (hei (hKO hk) hxO hke ▸ hk)
    · rfl
  have hW'c : ContinuousOn W' (P.sheet φ) := fun x hx => by
    by_cases hxO : x ∈ O
    · exact ((W.continuous.continuousAt.comp_continuousWithinAt (hec x hxO)).congr
        (fun y hy => if_pos hy) (if_pos hxO)).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (hhc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hxO.1))))
          fun y hy => ⟨hy.2, hy.1.2⟩)
    · refine (continuousWithinAt_const (b := (1 : Circle))).congr_of_eventuallyEq ?_
        (hW'K fun h => hxO (hKO h))
      filter_upwards [nhdsWithin_le_nhds
        (hK.isClosed.isOpen_compl.mem_nhds fun h => hxO (hKO h))] with y hy
      exact hW'K hy
  obtain ⟨L, hLc, hL, hL0⟩ := exists_log_exiting hφ hs hθ hW'c
    fun x _ h0 _ => hW'K fun h => (hKO h).1.ne' h0
  -- the degrees on the loops of the saddles
  set d : Fin G.size → ℤ := fun z => Circle.degree (W.comp (α z)) * (ν z : ℤ) with hd
  set f : N → Circle := fun x => W (e x) * ∏ z, w z (e x) ^ d z with hf
  set M : N → ℝ := fun x => L x + ∑ z, (d z : ℝ) * Complex.arg (w z (e x) : ℂ) with hM
  have hfc : ContinuousOn f O := (W.continuous.comp_continuousOn hec).mul
    (continuousOn_finsetProd _ fun z _ =>
      (continuous_zpow (d z)).comp_continuousOn ((w z).continuous.comp_continuousOn hec))
  have hargc : ∀ z, ∀ x ∈ O, x ∉ stableIn P.height G.field (G.saddle z) →
      ContinuousWithinAt (fun y => Complex.arg (w z (e y) : ℂ)) O x := fun z x hx hst => by
    have hm := mem_slitPlane_of_ne_neg_one fun h => hst ((hw z x hx.1 hx.2).1 h)
    exact ((Complex.continuousAt_arg hm).comp_continuousWithinAt
      (f := fun y => (w z (e y) : ℂ))
      ((continuous_subtype_val.comp (w z).continuous).continuousAt.comp_continuousWithinAt
        (hec x hx)))
  have hsub : G.exiting ⊆ O := fun y hy => ⟨hy.1, hy.2.1⟩
  have hMc : ContinuousOn M G.exiting := hLc.add (continuousOn_finsetSum _ fun z _ =>
    continuousOn_const.mul fun x hx => (hargc z x (hsub hx) (hx.2.2 z)).mono hsub)
  have hMexp : ∀ x ∈ G.exiting, Circle.exp (M x) = f x := fun x hx => by
    have hprod : ∀ t : Finset (Fin G.size), Circle.exp (∑ z ∈ t,
        (d z : ℝ) * Complex.arg (w z (e x) : ℂ)) = ∏ z ∈ t, w z (e x) ^ d z := fun t => by
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi, Circle.exp_add, Circle.exp_intCast_mul,
          Circle.exp_arg, ih]
    simp only [hM, hf, Circle.exp_add, hprod, hL x hx, hW', if_pos (hsub hx)]
  have hlim : ∀ z, ∃ y, Tendsto M
      (𝓝[({x | φ x = 1} ∩ unstableIn P.height G.field (G.saddle z)) \ {G.saddle z}] G.saddle z)
      (𝓝 y) := by
    intro z
    set A : Set N := ({x | φ x = 1} ∩ unstableIn P.height G.field (G.saddle z)) \ {G.saddle z}
    have hzO : G.saddle z ∈ O := ⟨(G.saddle_mem z).1, (G.saddle_mem z).2.1⟩
    have hAO : A ⊆ O := fun x hx =>
      ⟨by simpa [hθ.map_zero] using
        ((mem_unstableIn_iff G.contMDiff_field hθ).1 hx.1.2).1 0 le_rfl, hx.1.1⟩
    have hAex : A ⊆ G.exiting := fun x hx => ⟨(hAO hx).1, (hAO hx).2,
      fun z' hz' => hx.2 (G.no_connection z z' x ⟨hx.1.2, hz'⟩ hx.1.1)⟩
    have hfix : ∀ t, θ t (G.saddle z) = G.saddle z :=
      hθ.eq_self_of_field_eq_zero G.contMDiff_field (G.saddle_mem z).2.2
    have hzu : G.saddle z ∈ unstableIn P.height G.field (G.saddle z) :=
      mem_unstableIn_of_flow hθ (fun t _ => (hfix t).symm ▸ hzO.1)
        (tendsto_const_nhds.congr fun t => (hfix t).symm)
    have hzs : G.saddle z ∈ stableIn P.height G.field (G.saddle z) :=
      mem_stableIn_of_flow hθ (fun t _ => (hfix t).symm ▸ hzO.1)
        (tendsto_const_nhds.congr fun t => (hfix t).symm)
    -- the part of the separatrices that goes back to the compact part
    obtain ⟨C, hC, hCO, hC0⟩ : ∃ C : Set N, IsCompact C ∧ C ⊆ O ∧
        ∀ x ∈ A, x ∉ C → L x = 0 := by
      have hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s := hs.mdifferentiable (by simp)
      obtain ⟨a, b, Ψ, hΨ⟩ := (G.reverse hsd).exists_branchChart hφ hs.neg hθ.reverse z
      have hax : ∀ x, x ∈ O → (x ∈ unstableIn P.height G.field (G.saddle z) ↔
          ∃ v ∈ Ioo b a, x = Ψ (point 0 v 0)) := fun x hx => by
        have h := hΨ.mem_stableIn_iff_axis hφ hs.neg hθ.reverse hx.1 hx.2
        rwa [show (G.reverse hsd).field = fun y => -G.field y from rfl,
          show (G.reverse hsd).saddle z = G.saddle z from rfl, stableIn_neg] at h
      have hΨc : ContinuousOn (fun v => Ψ (point 0 v 0)) (Icc b a) :=
        Ψ.continuousOn.comp continuous_axis.continuousOn hΨ.segment_subset
      set Kv : Set ℝ := Icc b a ∩ (fun v => Ψ (point 0 v 0)) ⁻¹' K
      have hKv : IsCompact Kv :=
        isCompact_Icc.of_isClosed_subset (hΨc.preimage_isClosed_of_isClosed isClosed_Icc
          hK.isClosed) inter_subset_left
      have hKvI : insert 0 Kv ⊆ Ioo b a := by
        rintro v (rfl | ⟨hv, hvK⟩)
        · exact ⟨hΨ.neg, hΨ.pos⟩
        · refine ⟨hv.1.lt_of_ne fun h => ?_, hv.2.lt_of_ne fun h => ?_⟩
          · exact (hKO hvK).1.ne' (hΨ.ends v (Or.inr h.symm)).1
          · exact (hKO hvK).1.ne' (hΨ.ends v (Or.inl h)).1
      have hne : (insert 0 Kv).Nonempty := insert_nonempty _ _
      have hcp := hKv.insert 0
      set lo := sInf (insert 0 Kv)
      set hi := sSup (insert 0 Kv)
      have hIcc : Icc lo hi ⊆ Ioo b a :=
        Icc_subset_Ioo (hKvI (hcp.sInf_mem hne)).1 (hKvI (hcp.sSup_mem hne)).2
      refine ⟨(fun v => Ψ (point 0 v 0)) '' Icc lo hi,
        isCompact_Icc.image_of_continuousOn (hΨc.mono (hIcc.trans Ioo_subset_Icc_self)), ?_,
        fun x hx hxC => hL0 x (hAex hx) fun t ht h0 h1 hseg => ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        have hp := hΨ.height_pos v (hIcc hv)
        exact ⟨hp, (hΨ.sheet_iff _ (hΨ.segment_subset v (Ioo_subset_Icc_self (hIcc hv)))
          hp.le).2 rfl⟩
      · by_contra hne1
        have hk : θ t x ∈ K := by_contra fun h => hne1 (hW'K h)
        obtain ⟨hxpos, hxlim⟩ := (mem_unstableIn_iff G.contMDiff_field hθ).1 hx.1.2
        have hku : θ t x ∈ unstableIn P.height G.field (G.saddle z) := by
          refine mem_unstableIn_of_flow hθ (fun r hr => ?_) ?_
          · rw [← hθ.map_add]
            rcases le_total (r + t) 0 with h | h
            exacts [hxpos _ h, hseg _ ⟨h, by linarith⟩]
          · simp_rw [← hθ.map_add]
            exact hxlim.comp (tendsto_atBot_add_const_right _ t tendsto_id)
        obtain ⟨v, hv, hve⟩ := (hax _ ⟨h0, h1⟩).1 hku
        have hvK : v ∈ insert 0 Kv := Or.inr ⟨Ioo_subset_Icc_self hv, by
          simpa [mem_preimage, ← hve] using hk⟩
        refine hxC ⟨v * Real.exp (-t), ?_, ?_⟩
        · have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          have h2 := Real.exp_pos (-t)
          have h3 := csInf_le hcp.bddBelow hvK
          have h4 := le_csSup hcp.bddAbove hvK
          have h5 := csInf_le hcp.bddBelow (mem_insert 0 Kv)
          have h6 := le_csSup hcp.bddAbove (mem_insert 0 Kv)
          constructor <;> nlinarith
        · have h := hΨ.flow_axis_of_nonneg hθ.reverse (Ioo_subset_Icc_self hv) ht
          rw [← hve] at h
          show Ψ (point 0 (v * Real.exp (-t)) 0) = x
          rw [← h, ← hθ.map_add, neg_add_cancel, hθ.map_zero]
    -- the logarithm on the loop of the saddle
    set q := e (G.saddle z) with hq
    obtain ⟨t₀, ht₀⟩ : ∃ t, α z (Circle.exp t) = q := by
      obtain ⟨u, hu⟩ := (hα z _ hzO.1 hzO.2).2 hzu
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      exact ⟨t, hu⟩
    set Λ : S → ℝ := fun y => if y ∈ e '' O then L (inv y) else 0 with hΛ
    have hA : ∀ {y}, y ∈ range (α z) \ {q} → y ∈ e '' O → inv y ∈ A := fun {y} hy hyO => by
      obtain ⟨hyI, hye⟩ := hinvO hyO
      exact ⟨⟨hyI.2, (hα z _ hyI.1 hyI.2).1 (hye.symm ▸ hy.1)⟩,
        fun h => hy.2 (by rw [mem_singleton_iff, hq, ← hye, (h : inv y = G.saddle z)])⟩
    have hΛc : ContinuousOn Λ (range (α z) \ {q}) := fun y hy => by
      by_cases hyC : y ∈ e '' C
      · have hyO : y ∈ e '' O := image_mono hCO hyC
        have h1 : Tendsto inv (𝓝[range (α z) \ {q}] y) (𝓝[G.exiting] (inv y)) := by
          refine tendsto_nhdsWithin_iff.2
            ⟨((hinvc.continuousAt (heO.mem_nhds hyO)).tendsto.mono_left nhdsWithin_le_nhds), ?_⟩
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (heO.mem_nhds hyO)]
            with r hr hrO
          exact hAex (hA hr hrO)
        refine ((hLc _ (hAex (hA hy hyO))).tendsto.comp h1).congr' ?_ |>.trans_eq ?_
        · filter_upwards [nhdsWithin_le_nhds (heO.mem_nhds hyO)] with r hr
          simp only [comp_apply, hΛ, if_pos hr]
        · simp only [hΛ, if_pos hyO]
      · have h0 : ∀ r ∈ range (α z) \ {q}, r ∉ e '' C → Λ r = 0 := fun r hr hrC => by
          simp only [hΛ]
          split_ifs with hrO
          · exact hC0 _ (hA hr hrO) fun h => hrC ⟨_, h, (hinvO hrO).2⟩
          · rfl
        refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (h0 y hy hyC)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((hC.image_of_continuousOn (hec.mono hCO)).isClosed.isOpen_compl.mem_nhds hyC)]
          with r hr hrC
        exact h0 r hr hrC
    have hΛexp : ∀ y ∈ range (α z) \ {q}, Circle.exp (Λ y) = W y := fun y hy => by
      simp only [hΛ]
      split_ifs with hyO
      · rw [hL _ (hAex (hA hy hyO)), hW']
        simp only [if_pos (hinvO hyO).1, (hinvO hyO).2]
      · rw [Circle.exp_zero, hW y fun h => hyO (image_mono hKO h)]
    obtain ⟨l, hl⟩ := Circle.exists_lift (W.comp (α z))
    set δ : ℝ := ((Circle.degree (W.comp (α z)) : ℤ) : ℝ) with hδ
    have hper : ∀ t, l (t + 2 * π) = l t + δ * (2 * π) :=
      Circle.lift_add_two_pi l.continuous hl
    set g : ℝ → ℝ := fun t => Λ (α z (Circle.exp t)) with hg
    have hoff : ∀ t ∈ Ioo t₀ (t₀ + 2 * π), α z (Circle.exp t) ∈ range (α z) \ {q} := by
      intro t ht
      refine ⟨mem_range_self _, fun h => ?_⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hαi z ((h : _ = q).trans ht₀.symm))
      have h1 : (0 : ℝ) < m := by nlinarith [Real.two_pi_pos, ht.1]
      have h2 : (m : ℝ) < 1 := by nlinarith [Real.two_pi_pos, ht.2]
      have h3 : (0 : ℤ) < m := by exact_mod_cast h1
      have h4 : m < 1 := by exact_mod_cast h2
      omega
    obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ t ∈ Ioo t₀ (t₀ + 2 * π), g t = l t + k * (2 * π) := by
      have : Nonempty (Ioo t₀ (t₀ + 2 * π)) :=
        (nonempty_Ioo.2 (by linarith [Real.two_pi_pos])).to_subtype
      have : PreconnectedSpace (Ioo t₀ (t₀ + 2 * π)) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
      obtain ⟨k, hk⟩ := Circle.exists_int_of_exp_eq (A := Ioo t₀ (t₀ + 2 * π))
        (F := fun t => g t) (G := fun t => l t)
        (continuousOn_iff_continuous_domRestrict.1 (hΛc.comp
          ((α z).continuous.comp Circle.exp.continuous).continuousOn hoff))
        (l.continuous.comp continuous_subtype_val)
        fun t => (hΛexp _ (hoff t t.2)).trans (hl t).symm
      exact ⟨k, fun t ht => hk ⟨t, ht⟩⟩
    -- the two sides of the saddle
    set γ : ℝ → S := fun t => α z (Circle.exp t) with hγ
    have hwq : (w z q : ℂ) = -1 := by
      rw [(hw z _ hzO.1 hzO.2).2 hzs, Circle.coe_neg, Circle.coe_one]
    have hwγ : Tendsto (fun t => (w z (γ t) : ℂ)) (𝓝 t₀) (𝓝 (-1)) :=
      (continuous_subtype_val.comp ((w z).continuous.comp
        ((α z).continuous.comp Circle.exp.continuous))).tendsto' _ _
        (by
          show (w z (α z (Circle.exp t₀)) : ℂ) = -1
          rw [ht₀, hwq])
    have hargγ : Tendsto
        (fun t => ((ν z : ℤ) : ℝ) * Complex.arg (w z (γ t) : ℂ)) (𝓝[>] t₀) (𝓝 π) ∧
        Tendsto (fun t => ((ν z : ℤ) : ℝ) * Complex.arg (w z (γ t) : ℂ))
          (𝓝[<] t₀) (𝓝 (-π)) := by
      have hup : ∀ {l' : Filter ℝ}, l' ≤ 𝓝 t₀ → (∀ᶠ t in l', 0 < (w z (γ t) : ℂ).im) →
          Tendsto (fun t => Complex.arg (w z (γ t) : ℂ)) l' (𝓝 π) := fun {l'} hle hev =>
        (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := -1) (by simp)
          (by simp)).comp
          (tendsto_nhdsWithin_iff.2 ⟨hwγ.mono_left hle, hev.mono fun t ht => ht.le⟩)
      have hdown : ∀ {l' : Filter ℝ}, l' ≤ 𝓝 t₀ → (∀ᶠ t in l', (w z (γ t) : ℂ).im < 0) →
          Tendsto (fun t => Complex.arg (w z (γ t) : ℂ)) l' (𝓝 (-π)) := fun {l'} hle hev =>
        (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1) (by simp)
          (by simp)).comp (tendsto_nhdsWithin_iff.2 ⟨hwγ.mono_left hle, hev⟩)
      have hR := ((hcross z t₀ ht₀).filter_mono (nhdsGT_le_nhdsNE t₀)).and self_mem_nhdsWithin
      have hL' := ((hcross z t₀ ht₀).filter_mono (nhdsLT_le_nhdsNE t₀)).and self_mem_nhdsWithin
      rcases Int.units_eq_one_or (ν z) with h | h <;> simp only [h, Units.val_one, Units.val_neg,
        Int.cast_one, Int.cast_neg, one_mul, neg_mul, neg_pos] at hR hL' ⊢
      · exact ⟨hup nhdsWithin_le_nhds (hR.mono fun t ⟨ht, (hlt : t₀ < t)⟩ =>
            pos_of_mul_pos_right ht (by linarith)),
          hdown nhdsWithin_le_nhds (hL'.mono fun t ⟨ht, (hlt : t < t₀)⟩ => by nlinarith)⟩
      · refine ⟨?_, ?_⟩
        · simpa using (hdown nhdsWithin_le_nhds
            (hR.mono fun t ⟨ht, (hlt : t₀ < t)⟩ => by nlinarith)).neg
        · simpa using (hup nhdsWithin_le_nhds
            (hL'.mono fun t ⟨ht, (hlt : t < t₀)⟩ => by nlinarith)).neg
    set Mz : S → ℝ := fun y => Λ y + (d z : ℝ) * Complex.arg (w z y : ℂ) with hMz
    set y₀ : ℝ := l t₀ + k * (2 * π) + δ * π with hy₀
    have hdν : ∀ r : ℝ, (d z : ℝ) * r = δ * (((ν z : ℤ) : ℝ) * r) := fun r => by
      simp only [hd, hδ, Int.cast_mul, mul_assoc]
    have hγlim : Tendsto (Mz ∘ γ) (𝓝[≠] t₀) (𝓝 y₀) := by
      rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
      constructor
      · have h := ((l.continuous.tendsto t₀).mono_left nhdsWithin_le_nhds).add
          (((hargγ.2).const_mul δ).add
            (tendsto_const_nhds (x := δ * (2 * π) + k * (2 * π))))
        have hy : l t₀ + (δ * -π + (δ * (2 * π) + k * (2 * π))) = y₀ := by rw [hy₀]; ring
        rw [hy] at h
        refine h.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (show t₀ - 2 * π < t₀ by linarith [Real.two_pi_pos])]
          with t ht
        have hgt := hk (t + 2 * π) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simp only [hg, Circle.exp_add, Circle.exp_two_pi, mul_one, hper] at hgt
        simp only [comp_apply, hMz, hγ, hgt, hdν]
        ring
      · have h := ((l.continuous.tendsto t₀).mono_left nhdsWithin_le_nhds).add
          (((hargγ.1).const_mul δ).add (tendsto_const_nhds (x := k * (2 * π))))
        have hy : l t₀ + (δ * π + k * (2 * π)) = y₀ := by rw [hy₀]; ring
        rw [hy] at h
        refine h.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show t₀ < t₀ + 2 * π by linarith [Real.two_pi_pos])]
          with t ht
        have hgt := hk t ht
        simp only [hg] at hgt
        simp only [comp_apply, hMz, hγ, hgt, hdν]
        ring
    have hemb : IsEmbedding (α z) := ((α z).continuous.isClosedEmbedding (hαi z)).isEmbedding
    have hfilter : 𝓝[range (α z) \ {q}] q ≤ map γ (𝓝[≠] t₀) := by
      intro U hU
      rw [mem_map, mem_nhdsWithin] at hU
      obtain ⟨T, hT, ht0T, hTU⟩ := hU
      obtain ⟨V, hV, hVT⟩ := hemb.isInducing.isOpen_iff.1
        (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap T hT)
      refine mem_nhdsWithin.2 ⟨V, hV, ?_, ?_⟩
      · rw [← ht₀, ← mem_preimage, hVT]
        exact mem_image_of_mem _ ht0T
      · rintro _ ⟨hyV, ⟨u, rfl⟩, hne⟩
        rw [← mem_preimage, hVT] at hyV
        obtain ⟨t, htT, rfl⟩ := hyV
        exact hTU ⟨htT, fun h : t = t₀ => hne (by rw [mem_singleton_iff, h, ht₀])⟩
    have hone : Tendsto (fun x => L x + (d z : ℝ) * Complex.arg (w z (e x) : ℂ))
        (𝓝[A] G.saddle z) (𝓝 y₀) := by
      have h1 : Tendsto e (𝓝[A] G.saddle z) (𝓝[range (α z) \ {q}] q) := by
        refine tendsto_nhdsWithin_iff.2 ⟨((hec _ hzO).mono hAO).tendsto, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact ⟨(hα z x (hAO hx).1 (hAO hx).2).2 hx.1.2,
          fun h => hx.2 (hei (hAO hx) hzO h)⟩
      refine ((tendsto_map'_iff.2 hγlim).mono_left hfilter |>.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [comp_apply, hMz, hΛ, if_pos (mem_image_of_mem e (hAO hx)), hinve (hAO hx)]
    have hrest : ContinuousWithinAt
        (fun x => ∑ z' ∈ Finset.univ.erase z, (d z' : ℝ) * Complex.arg (w z' (e x) : ℂ))
        A (G.saddle z) := tendsto_finsetSum _ fun z' hz' =>
      (continuousWithinAt_const.mul ((hargc z' _ hzO fun h =>
        (Finset.mem_erase.1 hz').1 (G.eq_of_mem_stableIn hθ h hzs)).mono hAO)).tendsto
    refine ⟨_, (hone.add hrest.tendsto).congr fun x => ?_⟩
    simp only [hM, ← Finset.add_sum_erase _ _ (Finset.mem_univ z), add_assoc]
  obtain ⟨E, hEc, hE⟩ := exists_log_of_tendsto hφ hs hθ hfc hMc hMexp hlim
  have hcO : ∀ t, c t ∈ e '' O := fun t => hc (mem_range_self t)
  rw [degree_eq_sum_mul (fun z => -d z) (W.comp c) (fun z => (w z).comp c)
    ⟨fun t => E (inv (c t)), (hEc.comp hinvc fun y hy => (hinvO hy).1).comp_continuous
      c.continuous hcO⟩ fun t => ?_]
  · simp only [hd, ← Finset.sum_neg_distrib, neg_mul, mul_assoc]
  · obtain ⟨hO', hee⟩ := hinvO (hcO t)
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hE _ hO'.1 hO'.2, hf, hee,
      zpow_neg, Finset.prod_inv_distrib, mul_inv_cancel_right]

end Canon.Sutured.SheetFlow

end
