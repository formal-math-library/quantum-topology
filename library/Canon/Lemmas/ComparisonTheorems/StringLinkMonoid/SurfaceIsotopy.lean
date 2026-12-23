/-
Isotopy of string links in vertical position over a surface is ambient isotopy of their links.
-/
import Canon.Lemmas.ComparisonTheorems.StringLinkMonoid.Heights
import Canon.Lemmas.Clasper.VerticalStringLinkLink
import Canon.Lemmas.Skein.Relative.CurveCarry

/-!
# Isotopy of string links in a thickened surface

String links in vertical position are compared by smooth families of string links that are all
vertical near the two faces of the thickened surface.  The links that they trace are compared by
ambient isotopies that fix the end points of the arcs and nothing else.  Over a surface the two
relations agree.

* An isotopy through vertical string links extends to an ambient isotopy that fixes both faces.
* An ambient isotopy moves the link through links that need not be vertical near their ends.  Near
  the end points the strands are contracted to the vertical lines, and their heights are pulled
  towards the parameter, with strengths that depend on the parameter alone.  No strand meets another
  one, because near the end points there is only one strand, which rises all the time.

## Main results

* `ComparisonTheorems.StringLinkMonoid.isotopic_of_isotopic_toStringLink`: string links in vertical
  position whose links are isotopic relative to their end points are isotopic through string links
  in vertical position.
* `ComparisonTheorems.StringLinkMonoid.isotopic_iff_equivalent_toStringLink`: over a surface, string links
  in vertical position are isotopic if and only if their links are equivalent.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.StringLinkMonoid

open Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-! ### Contractions -/

/-- Small neighbourhoods `U` of an interior point `p` of a manifold can be contracted to `p`: the
map `B (w, ·)` draws the points of `U` towards `p`, up to `p` itself for `w = 0`. -/
theorem exists_contraction [IsManifold I ∞ S] {p : S} (hp : p ∈ I.interior S) {N : Set S}
    (hN : N ∈ 𝓝 p) : ∃ (U : Set S) (B : ℝ × S → S), IsOpen U ∧ p ∈ U ∧ U ⊆ N ∧
      (∀ y, B (1, y) = y) ∧ (∀ w, B (w, p) = p) ∧ (∀ y ∈ U, B (0, y) = p) ∧
      ∀ w ∈ Icc (0 : ℝ) 1, ∀ y ∈ U,
        B (w, y) ∈ U ∧ ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ B (w, y) := by
  classical
  set φ := extChartAt I p with hφ
  have h1 : φ.target ∩ φ.symm ⁻¹' N ∈ 𝓝 (φ p) := by
    refine inter_mem (mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hp)) ?_
    refine (continuousAt_extChartAt_symm p).preimage_mem_nhds ?_
    rwa [extChartAt_to_inv]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h1
  set U := φ.source ∩ φ ⁻¹' Metric.ball (φ p) r with hU
  have hUo : IsOpen U := (continuousOn_extChartAt p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) Metric.isOpen_ball
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, Metric.mem_ball_self hr⟩
  have hq : ∀ w ∈ Icc (0 : ℝ) 1, ∀ y ∈ U, φ p + w • (φ y - φ p) ∈ Metric.ball (φ p) r :=
    fun w hw y hy => by
      have h2 : ‖φ y - φ p‖ < r := mem_ball_iff_norm.1 hy.2
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw.2).trans_lt h2
  refine ⟨U, fun z => if z.2 ∈ U then φ.symm (φ p + z.1 • (φ z.2 - φ p)) else z.2, hUo, hpU,
    fun y hy => ?_, fun y => ?_, fun w => ?_, fun y hy => ?_, fun w hw y hy => ⟨?_, ?_⟩⟩
  · have := (hball hy.2).2
    rwa [mem_preimage, φ.left_inv hy.1] at this
  · dsimp only
    split_ifs with h
    · rw [one_smul, add_sub_cancel, φ.left_inv h.1]
    · rfl
  · simp [hφ]
  · simp [if_pos hy, hφ]
  · simp only [if_pos hy]
    have h2 := hq w hw y hy
    exact ⟨φ.map_target (hball h2).1, by rwa [mem_preimage, φ.right_inv (hball h2).1]⟩
  · have h2 : (fun z : ℝ × S => if z.2 ∈ U then φ.symm (φ p + z.1 • (φ z.2 - φ p)) else z.2)
        =ᶠ[𝓝 (w, y)] fun z => φ.symm (φ p + z.1 • (φ z.2 - φ p)) := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hUo.mem_nhds hy)] with z hz
      exact if_pos hz
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h2
    have h3 := hq w hw y hy
    have h4 : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (φ p + w • (φ y - φ p)) :=
      (contMDiffOn_extChartAt_symm p).contMDiffAt
        (mem_of_superset (Metric.isOpen_ball.mem_nhds h3) fun z hz => (hball hz).1)
    have h5 : ContMDiffAt I 𝓘(ℝ, E) ∞ φ y :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact hy.1)
    have h6 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ (fun z : ℝ × S => φ z.2) (w, y) :=
      h5.comp (w, y) contMDiffAt_snd
    exact h4.comp (w, y) (contMDiffAt_const.add (contMDiffAt_fst.smul (h6.sub contMDiffAt_const)))

/-! ### The arcs of an isotopy near their ends -/

section Arcs

variable {x : Fin n → S}

/-- The points near an end point of an isotopy of string links are the points of the same strand
near that end. -/
theorem exists_nhds_end [T2Space S] {Φ : ℝ → StringLink I x}
    (hΦ : Published3.ProperLink.IsIsotopy Φ) (i : Fin n) {e : unitInterval}
    (he : e = 0 ∨ e = 1) {r : ℝ} (hr : 0 < r) : ∃ N ∈ 𝓝 (x i, e),
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ j s, (Φ t).arc j s ∈ N → j = i ∧ |(s : ℝ) - e| < r := by
  have hend : ∀ t, (Φ t).arc i e = (x i, e) := fun t => by
    rcases he with rfl | rfl
    · exact (Φ t).arc_zero i
    · exact (Φ t).arc_one i
  have hK : IsClosed (⋃ j, (fun z : ℝ × unitInterval => (Φ z.1).arc j z.2) ''
      (Icc (0 : ℝ) 1 ×ˢ {s : unitInterval | j = i → r ≤ |(s : ℝ) - e|})) := by
    refine isClosed_iUnion_of_finite fun j => (IsCompact.image (isCompact_Icc.prod
      (IsClosed.isCompact ?_)) (hΦ.contMDiff_arc j).continuous).isClosed
    by_cases hj : j = i
    · simp only [hj, true_imp_iff]
      exact isClosed_le continuous_const (by fun_prop)
    · simp only [hj, false_imp_iff, ofPred_true, isClosed_univ]
  refine ⟨_, hK.isOpen_compl.mem_nhds fun hmem => ?_, fun t ht j s hs => ?_⟩
  · obtain ⟨j, ⟨t, s⟩, ⟨-, hne⟩, h⟩ := mem_iUnion.1 hmem
    obtain ⟨hj, hs⟩ := (Φ t).arc_injective (h.trans (hend t).symm)
    have := hne hj
    rw [show s = e from hs, sub_self, abs_zero] at this
    linarith
  · by_contra hn
    refine hs (mem_iUnion.2 ⟨j, (t, s), ⟨ht, fun hj => ?_⟩, rfl⟩)
    by_contra hlt
    exact hn ⟨hj, not_le.1 hlt⟩

/-- Near its ends an isotopy of string links stays near the end points. -/
theorem eventually_arc_mem {Φ : ℝ → StringLink I x}
    (hΦ : Published3.ProperLink.IsIsotopy Φ) {U : Fin n → Set S} (hU : ∀ i, U i ∈ 𝓝 (x i))
    {c : ℝ} (hc : 0 < c) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i e, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ s : unitInterval, |(s : ℝ) - (e : unitInterval)| ≤ δ →
        ((Φ t).arc i s).1 ∈ U i ∧ |(((Φ t).arc i s).2 : ℝ) - e| < c := by
  have h1 : ∀ i e, e = 0 ∨ e = 1 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ s : unitInterval, |(s : ℝ) - (e : unitInterval)| ≤ δ →
        ((Φ t).arc i s).1 ∈ U i ∧ |(((Φ t).arc i s).2 : ℝ) - e| < c := by
    intro i e he
    have h2 : ∀ᶠ s in 𝓝 e, ∀ t ∈ Icc (0 : ℝ) 1,
        ((Φ t).arc i s).1 ∈ U i ∧ |(((Φ t).arc i s).2 : ℝ) - e| < c := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have hcont : Continuous fun z : unitInterval × ℝ => (Φ z.2).arc i z.1 :=
        (hΦ.contMDiff_arc i).continuous.comp continuous_swap
      have he' : (Φ t).arc i e = (x i, e) := by
        rcases he with rfl | rfl
        · exact (Φ t).arc_zero i
        · exact (Φ t).arc_one i
      refine (continuous_fst.comp hcont).continuousAt.eventually_mem ?_ |>.and
        ((((continuous_subtype_val.comp (continuous_snd.comp hcont)).sub
          continuous_const).abs).continuousAt.eventually (gt_mem_nhds ?_))
      · simpa [he'] using hU i
      · simpa [he'] using hc
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 h2
    filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ t ht s hs
    exact hball (by rw [Subtype.dist_eq, Real.dist_eq]; exact hs.trans_lt hδ.2) t ht
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, _ := eventually_all.2 fun i =>
    (h1 i 0 (.inl rfl)).and (h1 i 1 (.inr rfl))
  filter_upwards [h2] with δ hδ i e he
  rcases he with rfl | rfl
  · exact (hδ i).1
  · exact (hδ i).2

end Arcs

/-! ### Ambient isotopies -/

variable {x : Fin n ↪ I.interior S}

/-- A nonzero linear map of the line is injective. -/
theorem injective_of_ne_zero {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {L : ℝ →L[ℝ] F} (h : L ≠ 0) : Function.Injective L := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => by_contra fun hne => h ?_
  refine ContinuousLinearMap.ext_ring ?_
  rw [← mul_one w, ← smul_eq_mul, map_smul] at hw
  exact (smul_eq_zero.1 hw).resolve_left hne

/-- Between its ends a strand of a string link in vertical position, as a curve in the thickened
manifold, is immersed. -/
theorem injective_mfderiv_strand (v : VerticalStringLink I x) (i : Fin n) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : Function.Injective (mfderiv 𝓘(ℝ, ℝ) (I.prod (𝓡∂ 1))
      (fun s => (v.strand i s, projIcc (0 : ℝ) 1 zero_le_one (v.height i s))) s) := by
  have hh : v.height i s ∈ Ioo (0 : ℝ) 1 := v.height_mem_Ioo i hs.1 hs.2
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (v.strand i) s :=
    (v.contMDiff_strand i).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1)
      (fun s => projIcc (0 : ℝ) 1 zero_le_one (v.height i s)) s :=
    ((contMDiffOn_projIcc.contMDiffAt (Icc_mem_nhds hh.1 hh.2)).comp s
      (v.contDiff_height i).contMDiff.contMDiffAt).mdifferentiableAt (n := ∞) (by simp)
  refine injective_of_ne_zero fun h0 => ?_
  rw [mfderiv_prodMk h1 h2] at h0
  rcases v.velocity_ne_zero i s with h | h
  · exact h (ContinuousLinearMap.ext fun w => congrArg Prod.fst (DFunLike.congr_fun h0 w))
  · have e : (Subtype.val : unitInterval → ℝ) ∘
        (fun s => projIcc (0 : ℝ) 1 zero_le_one (v.height i s)) =ᶠ[𝓝 s] v.height i := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      exact coe_projIcc_of_mem (v.height_mem_Icc i (Ioo_subset_Icc_self hu))
    have h3 := mfderiv_comp s (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero) h2
    have h4 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1)
        (fun s => projIcc (0 : ℝ) 1 zero_le_one (v.height i s)) s = 0 :=
      ContinuousLinearMap.ext fun w => congrArg Prod.snd (DFunLike.congr_fun h0 w)
    rw [e.mfderiv_eq, h4, mfderiv_eq_fderiv] at h3
    have h5 : fderiv ℝ (v.height i) s = 0 := h3.trans (ContinuousLinearMap.comp_zero _)
    exact h (by rw [← fderiv_apply_one_eq_deriv, h5]; rfl)

variable [T2Space S]

/-- **Isotopy extension.**  Isotopic string links in vertical position over a surface have
equivalent links: an ambient isotopy of the thickened surface that fixes its two faces carries the
one to the other. -/
theorem equivalent_toStringLink_of_isotopic [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    (hE : Module.finrank ℝ E = 2) {v v' : VerticalStringLink I x} (h : v.Isotopic v') :
    v.toStringLink.Equivalent v'.toStringLink := by
  obtain ⟨Γ, ⟨⟨ε, hε, hcol⟩, hs, hh⟩, rfl, rfl⟩ := h
  let P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  let C : ℝ → Fin n → ℝ → S × unitInterval := fun u i s => ((Γ u).strand i s, P ((Γ u).height i s))
  have hCs : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡∂ 1)) ∞ (fun q : ℝ × ℝ => C q.1 i q.2)
      (univ ×ˢ Icc (0 : ℝ) 1) := fun i =>
    (hs i).contMDiffOn.prodMk (contMDiffOn_projIcc.comp (hh i).contMDiff.contMDiffOn
      fun q hq => (Γ q.1).height_mem_Icc i hq.2)
  have hE3 : Module.finrank ℝ (E × EuclideanSpace ℝ (Fin 1)) = 3 := by simp [hE]
  obtain ⟨Θ, hΘ, hΘ0, hΘZ, hΘ1⟩ := (Skein.isotopyCarriesFixing_of_curves (I := I.prod (𝓡∂ 1)) hE3
    (C := C) (fun i => (hCs i).continuousOn) (S := fun _ => Icc 0 1 ∩ Icc ε (1 - ε))
    (O := fun _ => Ioo 0 1) (fun _ => isCompact_Icc.inter_right isClosed_Icc)
    (fun _ => inter_subset_left) (fun _ => isOpen_Ioo)
    (fun _ s hs => ⟨hε.trans_le hs.2.1, by linarith [hs.2.2]⟩)
    (fun i => (hCs i).mono (prod_mono_right Ioo_subset_Icc_self))
    (fun i s hs hs' u _ => by
      have h : s ≤ ε ∨ 1 - ε ≤ s := by
        by_contra! h
        exact hs' ⟨hs, h.1.le, by linarith⟩
      simp only [C, (hcol u i s h).1, (hcol u i s h).2, (hcol 0 i s h).1, (hcol 0 i s h).2])
    (Z := {q | q.2 = 0 ∨ q.2 = 1})
    ((isClosed_singleton.preimage continuous_snd).union
      (isClosed_singleton.preimage continuous_snd))
    (fun u _ i s hs => by
      have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hε.trans_le hs.2.1, by linarith [hs.2.2]⟩
      have hk := (Γ u).height_mem_Ioo i hs1.1 hs1.2
      have hP : ((P ((Γ u).height i s) : unitInterval) : ℝ) = (Γ u).height i s :=
        coe_projIcc_of_mem ⟨hk.1.le, hk.2.le⟩
      have hP01 : ¬((P ((Γ u).height i s) : ℝ) = 0 ∨ (P ((Γ u).height i s) : ℝ) = 1) := by
        rw [hP, not_or]
        exact ⟨hk.1.ne', hk.2.ne⟩
      refine ⟨?_, fun h => hP01 (h.imp (congrArg Subtype.val) (congrArg Subtype.val)),
        injective_mfderiv_strand (Γ u) i hs1⟩
      show C u i s ∈ (I.prod (𝓡∂ 1)).interior (S × unitInterval)
      rw [ModelWithCorners.interior_prod]
      refine ⟨(Γ u).strand_mem_interior i s, ?_⟩
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_unitInterval_iff]
      exact hP01)
    fun u _ j s' hs' i s hs h => by
      have hk := congrArg (fun q : S × unitInterval => (q.2 : ℝ)) h
      simp only [C, P, coe_projIcc_of_mem ((Γ u).height_mem_Icc _ hs),
        coe_projIcc_of_mem ((Γ u).height_mem_Icc _ hs'.1)] at hk
      obtain ⟨hij, hss⟩ := (Γ u).eq_of_eq (congrArg Prod.fst h) hk
      exact ⟨hij, 0, by simp [hss], by simp⟩).exists_diffeomorph_family
  refine ⟨Θ, hΘ, Diffeomorph.ext hΘ0, fun u e => hΘZ u _ ?_, fun i => ⟨Diffeomorph.refl _ _ _, rfl,
    fun t => (hΘ1 (i, (t : ℝ)) ⟨trivial, t.2⟩).symm⟩, fun j => j.elim0⟩
  obtain ⟨i, b⟩ := e
  cases b
  · exact .inl rfl
  · exact .inr rfl

/-! ### Isotopies of links -/

/-- Let a point of an isotopy of string links lie over a small neighbourhood `N i` of `x i` and
close to one of the two faces.  Then it lies on the `i`-th strand, near its end in this face. -/
theorem exists_end_nhds {Φ : ℝ → StringLink I fun i => (x i : S)}
    (hΦ : Published3.ProperLink.IsIsotopy Φ) {r : ℝ} (hr : 0 < r) :
    ∃ N : Fin n → Set S, (∀ i, N i ∈ 𝓝 (x i : S)) ∧ Pairwise (Function.onFun Disjoint N) ∧
      ∃ c ∈ Ioc (0 : ℝ) (1 / 2), ∀ i e, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ j s,
        ((Φ t).arc j s).1 ∈ N i → |(((Φ t).arc j s).2 : ℝ) - (e : unitInterval)| < c →
          j = i ∧ |(s : ℝ) - e| < r := by
  obtain ⟨D, hD, hDd⟩ := (finite_range fun i => (x i : S)).t2_separation
  have h1 : ∀ i e, e = 0 ∨ e = 1 → ∃ A ∈ 𝓝 (x i : S), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ j s, ((Φ t).arc j s).1 ∈ A →
        |(((Φ t).arc j s).2 : ℝ) - (e : unitInterval)| < c → j = i ∧ |(s : ℝ) - e| < r := by
    intro i e he
    obtain ⟨N, hN, hNr⟩ := exists_nhds_end hΦ i he hr
    obtain ⟨A, hA, V, hV, hAV⟩ := mem_nhds_prod_iff.1 hN
    obtain ⟨c, hc, hball⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨A, hA, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hc] with c' hc' t ht j s hs hs'
    exact hNr t ht j s (hAV ⟨hs, hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      exact hs'.trans hc'.2)⟩)
  choose A hA hAc using h1
  have h2 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i, _ := eventually_all.2 fun i =>
    (hAc i 0 (.inl rfl)).and (hAc i 1 (.inr rfl))
  obtain ⟨c, hc, hc'⟩ := (h2.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  refine ⟨fun i => D (x i) ∩ (A i 0 (.inl rfl) ∩ A i 1 (.inr rfl)), fun i => inter_mem
    ((hD _).2.mem_nhds (hD _).1) (inter_mem (hA _ _ _) (hA _ _ _)), fun i j hij => ?_, c,
    ⟨hc'.1, hc'.2.le⟩, ?_⟩
  · exact (hDd (mem_range_self i) (mem_range_self j) fun h => hij (x.injective
      (Subtype.ext h))).mono inter_subset_left inter_subset_left
  · rintro i e (rfl | rfl) t ht j s hs hs'
    · exact (hc i).1 t ht j s hs.2.1 hs'
    · exact (hc i).2 t ht j s hs.2.2 hs'

/-- **Vertical position.**  If the links of two string links in vertical position are isotopic
relative to their end points, then the two are isotopic through string links in vertical
position. -/
theorem isotopic_of_isotopic_toStringLink [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    {v v' : VerticalStringLink I x}
    (h : Published3.ProperLink.Isotopic v.toStringLink v'.toStringLink) : v.Isotopic v' := by
  obtain ⟨Φ, hΦ, h0, h1⟩ := h
  choose G hG hGΦ using exists_heights (x := fun i => (x i : S)) hΦ
  have hGt : ∀ i t, ContDiff ℝ ∞ fun s => G i (t, s) := fun i t => (hG i).comp (by fun_prop)
  have hGend : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G i (t, 0) = 0 ∧ G i (t, 1) = 1 := fun i t ht => by
    have e0 := hGΦ i t ht 0
    have e1 := hGΦ i t ht 1
    rw [(Φ t).arc_zero] at e0
    rw [(Φ t).arc_one] at e1
    exact ⟨by simpa using e0, by simpa using e1⟩
  have hGpos : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < deriv (fun s => G i (t, s)) 0 ∧ 0 < deriv (fun s => G i (t, s)) 1 := fun i t ht => by
    have hd := (hGt i t).differentiable (by simp)
    exact ⟨deriv_height_pos (x := fun i => (x i : S)) (Φ t) (e := 0) (hd _) (hGΦ i t ht) (.inl rfl),
      deriv_height_pos (x := fun i => (x i : S)) (Φ t) (e := 1) (hd _) (hGΦ i t ht) (.inr rfl)⟩
  obtain ⟨r, hW, hr⟩ := ((eventually_exists_weight hG isCompact_Icc hGend hGpos).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  obtain ⟨N, hN, hNd, c, hc, hNr⟩ := exists_end_nhds hΦ hr.1
  choose U B hUo hxU hUN hB1 hBx hB0 hB using fun i => exists_contraction (x i).2
    (inter_mem (hN i) ((I.isOpen_interior (M := S) (n := ∞) (by simp)).mem_nhds (x i).2))
  obtain ⟨ε, hε, -, hv⟩ := v.exists_collar
  obtain ⟨ε', hε', -, hv'⟩ := v'.exists_collar
  obtain ⟨δ, hδU, hδ0, hδ⟩ := ((eventually_arc_mem hΦ (fun i => (hUo i).mem_nhds (hxU i)) hc.1).and
    (Ioo_mem_nhdsGT (lt_min (lt_min hr.1 hc.1) (lt_min hε hε')))).exists
  obtain ⟨⟨hδr, hδc⟩, hδε, hδε'⟩ : (δ < r ∧ δ < c) ∧ δ < ε ∧ δ < ε' := by
    simpa only [lt_min_iff] using hδ
  obtain ⟨W, hWc, hW01, ⟨a, ha, hWa⟩, hW1, hWd⟩ := hW δ hδ0
  set P : ℝ → unitInterval := projIcc 0 1 zero_le_one with hP
  have hPs : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), P s = ⟨s, hs⟩ := fun s hs => projIcc_of_mem _ hs
  let X : ℝ → Fin n → ℝ → S := fun t i s => B i (W s, ((Φ t).arc i (P s)).1)
  let k : ℝ → Fin n → ℝ → ℝ := fun t i s => s + W s * (G i (t, s) - s)
  have hkc : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => k z.1 i z.2 := fun i =>
    contDiff_snd.add ((hWc.comp contDiff_snd).mul ((hG i).sub contDiff_snd))
  -- parameters near the ends
  have hend : ∀ s, s ≤ δ ∨ 1 - δ ≤ s → ∃ e : unitInterval, (e = 0 ∨ e = 1) ∧
      |(P s : ℝ) - e| ≤ δ := fun s hs => by
    rw [hP, coe_projIcc]
    rcases hs with hs | hs
    · refine ⟨0, .inl rfl, ?_⟩
      rw [Icc.coe_zero, sub_zero, abs_of_nonneg (le_max_left _ _)]
      exact max_le hδ0.le ((min_le_right _ _).trans hs)
    · refine ⟨1, .inr rfl, ?_⟩
      rw [Icc.coe_one, abs_sub_comm, abs_of_nonneg (by simp), sub_le_comm]
      exact (le_min (by linarith) hs).trans (le_max_right _ _)
  have hXU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i s, s ≤ δ ∨ 1 - δ ≤ s → ((Φ t).arc i (P s)).1 ∈ U i :=
    fun t ht i s hs => by
      obtain ⟨e, he, hse⟩ := hend s hs
      exact (hδU i e he t ht (P s) hse).1
  -- the ends are vertical
  have hvert : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i s, s ≤ min a δ ∨ 1 - min a δ ≤ s →
      X t i s = x i ∧ k t i s = s := fun t ht i s hs => by
    have hW0 : W s = 0 := hWa s (hs.imp (fun h => h.trans (min_le_left _ _))
      fun h => by linarith [min_le_left a δ])
    simp only [X, k, hW0, zero_mul, add_zero, and_true]
    exact hB0 i _ (hXU t ht i s (hs.imp (fun h => h.trans (min_le_right _ _))
      fun h => by linarith [min_le_right a δ]))
  -- the middle part is unchanged
  have hmid : ∀ t i, ∀ s ∈ Icc δ (1 - δ), X t i s = ((Φ t).arc i (P s)).1 ∧ k t i s = G i (t, s) :=
    fun t i s hs => by
      simp only [X, k, hW1 s hs, hB1, one_mul, add_sub_cancel, and_self]
  have hGP : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, G i (t, s) = ((Φ t).arc i (P s)).2 :=
    fun t ht i s hs => by rw [hPs s hs, ← hGΦ i t ht]
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1,
      ((Φ t).arc i (P s)).1 ∈ I.interior S ∧ k t i s ∈ Ioo (0 : ℝ) 1 := fun t ht i s hs => by
    have hs' := Ioo_subset_Icc_self hs
    have h := ((Φ t).arc_mem_interior_iff i (P s)).2 (by rwa [hPs s hs'])
    rw [ModelWithCorners.interior_prod] at h
    have h2 := h.2
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_unitInterval_iff,
      not_or, ← hGP t ht i s hs'] at h2
    have h3 := ((Φ t).arc i (P s)).2.2
    rw [← hGP t ht i s hs'] at h3
    exact ⟨h.1, (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem hs
      ⟨h3.1.lt_of_ne' h2.1, h3.2.lt_of_ne h2.2⟩ (hW01 s)⟩
  -- the strands are disjoint
  have hnear : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i e, e = 0 ∨ e = 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      |s - (e : unitInterval)| ≤ δ → X t i s ∈ U i ∧ |k t i s - e| < c :=
    fun t ht i e he s hs hse => by
      obtain ⟨h2, h3⟩ := hδU i e he t ht (P s) (by rwa [hPs s hs])
      rw [← hGP t ht i s hs] at h3
      exact ⟨(hB i (W s) (hW01 s) _ h2).1, (convex_ball (e : ℝ) c).add_smul_sub_mem
        (show s ∈ Metric.ball (e : ℝ) c from hse.trans_lt hδc) h3 (hW01 s)⟩
  have hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i e, e = 0 ∨ e = 1 → ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
      X t j s ∈ U i → |k t j s - (e : unitInterval)| < c → j = i ∧ |s - e| < r := by
    intro t ht i e he j s hs hX hk
    by_cases h : s ≤ δ ∨ 1 - δ ≤ s
    · obtain ⟨e', he', hse⟩ := hend s h
      rw [hPs s hs] at hse
      obtain ⟨h2, h3⟩ := hnear t ht j e' he' s hs hse
      have hji : j = i := by
        by_contra hji
        exact (hNd hji).notMem_of_mem_left (hUN j h2).1 (hUN i hX).1
      have hee : e = e' := by
        rw [abs_lt] at hk h3
        rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
          first | rfl | (simp at hk h3; linarith [hc.2])
      exact ⟨hji, hee ▸ hse.trans_lt hδr⟩
    · rw [not_or, not_le, not_le] at h
      obtain ⟨h2, h3⟩ := hmid t j s ⟨h.1.le, h.2.le⟩
      rw [h2] at hX
      rw [h3, hGP t ht j s hs] at hk
      have := hNr i e he t ht j (P s) (hUN i hX).1 hk
      rwa [hPs s hs] at this
  have hkd : ∀ i t, ContDiff ℝ ∞ (k t i) := fun i t => (hkc i).comp (contDiff_prodMk_right t)
  have hmono : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i e, e = 0 ∨ e = 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ s' ∈ Icc (0 : ℝ) 1, |s - (e : unitInterval)| ≤ r → |s' - e| ≤ r → k t i s = k t i s' →
        s = s' := by
    intro t ht i e he s hs s' hs' hse hse' h
    have hm : StrictMonoOn (k t i) (Icc 0 1 ∩ Metric.closedBall (e : ℝ) r) := by
      refine strictMonoOn_of_deriv_pos ((convex_Icc 0 1).inter (convex_closedBall (e : ℝ) r))
        (hkd i t).continuous.continuousOn fun u hu => ?_
      obtain ⟨hu, hue⟩ := interior_subset hu
      refine (hWd i t ht u hu ?_).1
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hue
      rcases he with rfl | rfl
      · exact .inl (by simpa using hue.2)
      · exact .inr (by simp at hue; linarith [hue.1])
    exact hm.injOn ⟨hs, hse⟩ ⟨hs', hse'⟩ h
  have hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      X t i s = X t j s' → k t i s = k t j s' → i = j ∧ s = s' := by
    intro t ht i j s hs s' hs' hX hk
    have h1 : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, X t i s = X t j s' →
        k t i s = k t j s' → s ≤ δ ∨ 1 - δ ≤ s → i = j ∧ s = s' := by
      intro i j s hs s' hs' hX hk h
      obtain ⟨e, he, hse⟩ := hend s h
      rw [hPs s hs] at hse
      obtain ⟨h2, h3⟩ := hnear t ht i e he s hs hse
      obtain ⟨rfl, h4⟩ := hsep t ht i e he j s' hs' (hX ▸ h2) (hk ▸ h3)
      exact ⟨rfl, hmono t ht j e he s hs s' hs' (hse.trans hδr.le) h4.le hk⟩
    by_cases h : s ≤ δ ∨ 1 - δ ≤ s
    · exact h1 i j s hs s' hs' hX hk h
    by_cases h' : s' ≤ δ ∨ 1 - δ ≤ s'
    · exact (h1 j i s' hs' s hs hX.symm hk.symm h').imp Eq.symm Eq.symm
    · rw [not_or, not_le, not_le] at h h'
      obtain ⟨a1, a2⟩ := hmid t i s ⟨h.1.le, h.2.le⟩
      obtain ⟨b1, b2⟩ := hmid t j s' ⟨h'.1.le, h'.2.le⟩
      rw [a1, b1] at hX
      rw [a2, b2, hGP t ht i s hs, hGP t ht j s' hs'] at hk
      obtain ⟨hij, h2⟩ := (Φ t).arc_injective (Prod.ext hX (Subtype.ext hk))
      rw [hPs s hs, hPs s' hs'] at h2
      exact ⟨hij, congrArg Subtype.val h2⟩
  have hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∉ Icc (0 : ℝ) 1, X t i s = x i ∧ k t i s = s :=
    fun t ht i s hs => hvert t ht i s (by
      by_contra! h
      exact hs ⟨(lt_min ha hδ0).le.trans h.1.le, by linarith [h.2, lt_min ha hδ0]⟩)
  have hkI : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, k t i s ∈ Icc (0 : ℝ) 1 :=
    fun t ht i s hs => (convex_Icc (0 : ℝ) 1).add_smul_sub_mem hs
      (by rw [hGP t ht i s hs]; exact ((Φ t).arc i (P s)).2.2) (hW01 s)
  -- the strands are smooth
  have hT : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hnhds : ∀ s, (∀ᶠ s' in 𝓝 s, s' ≤ min a δ ∨ 1 - min a δ ≤ s') ∨ s ∈ Ioo (0 : ℝ) 1 :=
    fun s => by
      have h0 := lt_min ha hδ0
      rcases lt_or_ge s (min a δ) with h | h
      · exact .inl ((gt_mem_nhds h).mono fun s' hs' => .inl (le_of_lt hs'))
      rcases lt_or_ge (1 - min a δ) s with h' | h'
      · exact .inl ((lt_mem_nhds h').mono fun s' hs' => .inr (le_of_lt hs'))
      · exact .inr ⟨by linarith, by linarith⟩
  have hXs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞
      fun p : ℝ × ℝ => X (Real.smoothTransition p.1) i p.2 := by
    rintro i ⟨u, s⟩
    rcases hnhds s with h | h
    · exact (contMDiffAt_const (c := (x i : S))).congr_of_eventuallyEq
        ((continuous_snd.continuousAt.eventually h).mono fun p hp => (hvert _ (hT p.1) i p.2 hp).1)
    have harc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun p : ℝ × ℝ => ((Φ (Real.smoothTransition p.1)).arc i (P p.2)).1) (u, s) := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞ (fun p : ℝ × ℝ => P p.2) (u, s) :=
        ((contMDiffOn_projIcc s (Ioo_subset_Icc_self h)).contMDiffAt
          (Icc_mem_nhds h.1 h.2)).comp (u, s) contDiff_snd.contMDiff.contMDiffAt
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × ℝ => Real.smoothTransition p.1) (u, s) :=
        (Real.smoothTransition.contDiff.comp contDiff_fst).contMDiff.contMDiffAt
      exact contMDiffAt_fst.comp (u, s)
        ((hΦ.contMDiff_arc i).contMDiffAt.comp (u, s) (h2.prodMk h1))
    by_cases h' : s ≤ δ ∨ 1 - δ ≤ s
    · have h1 := (hB i (W s) (hW01 s) _ (hXU _ (hT u) i s h')).2
      exact h1.comp (u, s) ((hWc.comp contDiff_snd).contMDiff.contMDiffAt.prodMk harc)
    · rw [not_or, not_le, not_le] at h'
      refine harc.congr_of_eventuallyEq ((continuous_snd.continuousAt.eventually
        (Ioo_mem_nhds h'.1 h'.2)).mono fun p hp => ?_)
      exact (hmid _ i p.2 (Ioo_subset_Icc_self hp)).1
  have himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i s,
      mfderiv 𝓘(ℝ, ℝ) I (X t i) s ≠ 0 ∨ deriv (k t i) s ≠ 0 := fun t ht i s => by
    rcases hnhds s with h | h
    · have h1 : k t i =ᶠ[𝓝 s] fun s => s := h.mono fun s' hs' => (hvert t ht i s' hs').2
      rw [h1.deriv_eq, deriv_id'']
      exact .inr one_ne_zero
    by_cases h' : s ≤ δ ∨ 1 - δ ≤ s
    · exact .inr (hWd i t ht s (Ioo_subset_Icc_self h)
        (h'.imp (fun h => by linarith) fun h => by linarith)).1.ne'
    · rw [not_or, not_le, not_le] at h'
      have h2 : ∀ᶠ s in 𝓝 s, X t i s = ((Φ t).arc i (P s)).1 ∧ k t i s = G i (t, s) := by
        filter_upwards [Ioo_mem_nhds h'.1 h'.2] with s' hs'
        exact hmid t i s' (Ioo_subset_Icc_self hs')
      have h3 : X t i =ᶠ[𝓝 s] fun s => ((Φ t).arc i (P s)).1 := h2.mono fun s' hs' => hs'.1
      have h4 : k t i =ᶠ[𝓝 s] fun s => G i (t, s) := h2.mono fun s' hs' => hs'.2
      rw [h3.mfderiv_eq, h4.deriv_eq]
      exact mfderiv_ne_zero_or_deriv_ne_zero (x := fun i => (x i : S)) (Φ t) h
        ((hGt i t).differentiable (by simp) s) (hGΦ i t ht)
  have hV : ∀ u, IsVerticalStringLink I x (X (Real.smoothTransition u))
      (k (Real.smoothTransition u)) := fun u => by
    have ht := hT u
    refine ⟨fun i => (hXs i).comp (contDiff_prodMk_right u).contMDiff, fun i => hkd i _,
      ⟨min a δ, lt_min ha hδ0, hvert _ ht⟩, fun i s => ?_, fun i s hs hs' => ?_, himm _ ht,
      fun i j s s' hX hk => ?_⟩
    · by_cases h : s ≤ δ ∨ 1 - δ ≤ s
      · exact (hUN i (hB i (W s) (hW01 s) _ (hXU _ ht i s h)).1).2
      · rw [not_or, not_le, not_le] at h
        rw [(hmid _ i s ⟨h.1.le, h.2.le⟩).1]
        exact (hint _ ht i s ⟨hδ0.trans h.1, by linarith [h.2]⟩).1
    · exact (hint _ ht i s ⟨hs, hs'⟩).2
    · by_cases h : s ∈ Icc (0 : ℝ) 1 <;> by_cases h' : s' ∈ Icc (0 : ℝ) 1
      · exact hinj _ ht i j s h s' h' hX hk
      · have := hkI _ ht i s h
        rw [hk, (hout _ ht j s' h').2] at this
        exact absurd this h'
      · have := hkI _ ht j s' h'
        rw [← hk, (hout _ ht i s h).2] at this
        exact absurd this h
      · obtain ⟨a1, a2⟩ := hout _ ht i s h
        obtain ⟨b1, b2⟩ := hout _ ht j s' h'
        exact ⟨x.injective (Subtype.ext (a1.symm.trans (hX.trans b1))), a2.symm.trans (hk.trans b2)⟩
  -- at its two ends the family is unchanged
  have hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : VerticalStringLink I x, Φ t = w.toStringLink →
      (∀ i s, s ≤ δ ∨ 1 - δ ≤ s → w.strand i s = x i ∧ w.height i s = s) →
      ∀ i s, X t i s = w.strand i s ∧ k t i s = w.height i s := by
    intro t ht w hw hwδ i s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · have e1 : ((Φ t).arc i (P s)).1 = w.strand i s := by rw [hw, hPs s hs]; rfl
      have e2 : G i (t, s) = w.height i s := by
        rw [hGP t ht i s hs, hw, w.coe_toStringLink_arc_snd, hPs s hs]
      by_cases h : s ≤ δ ∨ 1 - δ ≤ s
      · obtain ⟨h1, h2⟩ := hwδ i s h
        simp only [X, k, e1, e2, h1, h2, hBx, sub_self, mul_zero, add_zero, and_self]
      · rw [not_or, not_le, not_le] at h
        rw [← e1, ← e2]
        exact hmid t i s ⟨h.1.le, h.2.le⟩
    · have h : s ≤ δ ∨ 1 - δ ≤ s := by
        by_contra! h
        exact hs ⟨hδ0.le.trans h.1.le, by linarith [h.2]⟩
      rw [(hwδ i s h).1, (hwδ i s h).2]
      exact hout t ht i s hs
  refine ⟨fun u => ⟨(_, _), hV u⟩, ⟨⟨min a δ, lt_min ha hδ0, fun u i s hs => hvert _ (hT u) i s hs⟩,
    hXs, fun i => (hkc i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      contDiff_snd)⟩, ?_, ?_⟩
  · have h := hfix _ (hT 0) v (by rw [Real.smoothTransition.zero, h0]) fun i s hs =>
      hv i s (hs.imp (fun h => by linarith) fun h => by linarith)
    exact VerticalStringLink.ext (fun i s => (h i s).1) fun i s => (h i s).2
  · have h := hfix _ (hT 1) v' (by rw [Real.smoothTransition.one, h1]) fun i s hs =>
      hv' i s (hs.imp (fun h => by linarith) fun h => by linarith)
    exact VerticalStringLink.ext (fun i s => (h i s).1) fun i s => (h i s).2

/-- Over a surface, two string links in vertical position are isotopic if and only if an ambient
isotopy relative to the end points carries the link of the one onto the link of the other. -/
theorem isotopic_iff_equivalent_toStringLink [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    (hE : Module.finrank ℝ E = 2) {v v' : VerticalStringLink I x} :
    v.Isotopic v' ↔ v.toStringLink.Equivalent v'.toStringLink :=
  ⟨equivalent_toStringLink_of_isotopic hE, fun h =>
    isotopic_of_isotopic_toStringLink (Published3.ProperLink.isotopic_of_equivalent h)⟩

end ComparisonTheorems.StringLinkMonoid
