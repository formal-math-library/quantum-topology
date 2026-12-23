/-
Branched covers of the sphere have a limit over the plane without finitely many points.
-/
import Canon.Lemmas.BareCurves.BranchedCover
import Canon.Lemmas.BareCurves.Degeneration
import Canon.Lemmas.Bordism.Covering.Charts

/-!
# Limits of branched covers in one scale

Let the branch values of covers of the sphere tend, in coordinates of the plane, to a finite set of
ends.  Along an ultrafilter the covers have a limit off the ends, and the limit is a function on a
compact Riemann surface without finitely many points.

## Main results

* `BareCurves.exists_scaleLimit`: the limit in one scale.
-/

open Filter Function Metric Set Topology TopologicalSpace
open Manifold StableMappingClass.Moduli
open scoped ContDiff OnePoint

noncomputable section

namespace BareCurves

section

variable {ι : Type*} (p : ι → ℂ) {ρ : ι → ℝ} {R : ℝ}

/-- The end of the plane without the points `p` as a point of the sphere. -/
private def endPoint : Option ι → OnePoint ℂ
  | none => ∞
  | some i => p i

/-- The parameter of an end tends to it. -/
private theorem tendsto_endValue (hR : 0 < R) (o : Option ι) :
    Tendsto (fun w => (endValue p ρ R o w : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 (endPoint p o)) := by
  cases o with
  | none =>
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine ((tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).const_mul_atTop hR).congr fun w => ?_
    rw [endValue, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_eq_mul_inv, norm_inv]
  | some i =>
    refine (OnePoint.continuous_coe.tendsto (p i)).comp ?_
    have h : Tendsto (fun w : ℂ => p i + ρ i * w) (𝓝 0) (𝓝 (p i + ρ i * 0)) :=
      tendsto_const_nhds.add (tendsto_id.const_mul _)
    rw [mul_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds

/-- Near an end every value is one of its parameter. -/
private theorem exists_endValue_eq (hρ : ∀ i, 0 < ρ i) (hR : 0 < R) (o : Option ι) {δ : ℝ}
    (hδ : 0 < δ) : ∃ U ∈ 𝓝 (endPoint p o), ∀ v : ℂ, (v : OnePoint ℂ) ∈ U → v ∉ range p →
      ∃ w, 0 < ‖w‖ ∧ ‖w‖ < δ ∧ endValue p ρ R o w = v := by
  refine mem_comap.1 (?_ : {v : ℂ | v ∉ range p → ∃ w, 0 < ‖w‖ ∧ ‖w‖ < δ ∧
    endValue p ρ R o w = v} ∈ comap (↑) (𝓝 (endPoint p o)))
  cases o with
  | none =>
    rw [endPoint, OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact,
      ← cobounded_eq_cocompact]
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop (R / δ)] with v hv _
    have hv0 : 0 < ‖v‖ := (div_pos hR hδ).trans hv
    have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
    refine ⟨R / v, ?_, ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact div_pos hR hv0
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_iff₀ hv0]
      rwa [div_lt_iff₀ hδ, mul_comm] at hv
    · rw [endValue, div_div_cancel₀ hRC]
  | some i =>
    rw [endPoint, ← OnePoint.isOpenEmbedding_coe.isInducing.nhds_eq_comap]
    have hρC : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ i).ne'
    filter_upwards [ball_mem_nhds (p i) (mul_pos (hρ i) hδ)] with v hv hvp
    rw [mem_ball, dist_eq_norm] at hv
    refine ⟨(v - p i) / ρ i, ?_, ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
      exact div_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h => hvp ⟨i, h.symm⟩)) (hρ i)
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hρ i).le, div_lt_iff₀ (hρ i)]
      rwa [mul_comm] at hv
    · rw [endValue, mul_div_cancel₀ _ hρC, add_sub_cancel]

end

variable {α : Type*} {l : Ultrafilter α} {D : α → Type*} [∀ a, TopologicalSpace (D a)]
  [∀ a, ChartedSpace ℂ (D a)] [∀ a, RiemannSurface (D a)] [∀ a, CompactSpace (D a)]
  [∀ a, Nonempty (D a)] {f : ∀ a, D a → ℂ} {P : ∀ a, Finset (D a)} {Z : α → Finset ℂ} {d : ℕ}

/-- **Branched covers have a limit in one scale.** -/
theorem exists_scaleLimit (hf : ∀ a, IsBranchedCover (f a) (P a) (Z a) d) {c : α → ℂ} {r : α → ℝ}
    {E : Finset (OnePoint ℂ)} (hr : ∀ᶠ a in l, 0 < r a) (hE : (∞ : OnePoint ℂ) ∈ E)
    (hZ : ∀ K, IsCompactOff E K → ∀ᶠ a in l, ∀ v ∈ K, c a + r a * v ∉ Z a) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (_ : CompactSpace X) (Q : Finset X) (φ : X → ℂ) (ψ : ∀ a, X → D a),
      (∀ y ∉ Q, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω φ y ∧ (φ y : OnePoint ℂ) ∉ E) ∧
      (∀ q ∈ Q, ∃ e ∈ E, Tendsto (fun y => (φ y : OnePoint ℂ)) (𝓝[≠] q) (𝓝 e)) ∧
      (∀ e ∈ E, ∃ A ⊆ Q, A.card ≤ d ∧ ∀ W : X → Set X, (∀ q ∈ A, W q ∈ 𝓝 q) →
        ∃ U ∈ 𝓝 e, ∀ y ∉ Q, (φ y : OnePoint ℂ) ∈ U → ∃ q ∈ A, y ∈ W q) ∧
      ∀ K, IsCompactOff E K → ∃ O : Set X, IsOpen O ∧ {y | y ∉ Q ∧ φ y ∈ K} ⊆ O ∧
        ∀ᶠ a in l, InjOn (ψ a) O ∧ (∀ y ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ a) y ∧ ψ a y ∉ P a ∧
          f a (ψ a y) = c a + r a * φ y) ∧
          ∀ x ∉ P a, ∀ v ∈ K, f a x = c a + r a * v → ∃ y ∉ Q, φ y = v ∧ ψ a y = x := by
  classical
  -- the finite ends
  let ι := {v : ℂ // (v : OnePoint ℂ) ∈ E}
  have : Finite ι := Finite.of_injective (fun i : ι => (⟨_, i.2⟩ : E)) fun i j h =>
    Subtype.ext (OnePoint.coe_injective (congrArg Subtype.val h))
  have := Fintype.ofFinite ι
  let p : ι → ℂ := Subtype.val
  have hp (v : ℂ) : v ∈ range p ↔ (v : OnePoint ℂ) ∈ E :=
    ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun h => ⟨⟨v, h⟩, rfl⟩⟩
  have hV : IsOpen (range p)ᶜ := (finite_range p).isClosed.isOpen_compl
  -- the functions off the poles
  let O (a : α) : Opens (D a) := ⟨(P a : Set (D a))ᶜ, (P a).finite_toSet.isClosed.isOpen_compl⟩
  have hO (a : α) : Nonempty (O a) := by
    obtain ⟨x, -, hx, -⟩ := (hf a).exists_eq isClopen_univ univ_nonempty 0
    exact ⟨⟨x, hx⟩⟩
  let F (a : α) (x : O a) : ℂ := (f a x - c a) / (r a : ℂ)
  have hF : ∀ K ⊆ (range p)ᶜ, IsCompact K → ∀ᶠ a in l, IsCoveringMapOn (F a) K ∧
      ∀ x ∈ K, (F a ⁻¹' {x}).encard = d := by
    intro K hK hKc
    filter_upwards [hr, hZ K ⟨hKc, fun v hv h => hK hv ((hp v).2 h)⟩] with a hra hZa
    obtain ⟨h1, h2⟩ := (hf a).isCoveringMapOn (O := O a) rfl
    let T := affineHomeomorph (r a : ℂ) (c a) (Complex.ofReal_ne_zero.2 hra.ne')
    have hsub : T '' K ⊆ (↑(Z a))ᶜ := by
      rintro _ ⟨v, hv, rfl⟩ h
      exact hZa v hv (by rwa [add_comm])
    refine ⟨?_, fun v hv => ?_⟩
    · have := (h1.mono hsub).homeomorph_comp T.symm
      rwa [Homeomorph.symm_symm, T.injective.preimage_image] at this
    · rw [← h2 (T v) (hsub (mem_image_of_mem T hv))]
      congr 1
      ext x
      exact T.symm_apply_eq
  obtain ⟨Y, tY, q, e, hT2, hloc, hcov, hrange, hd, hlim⟩ := exists_sheetLimit l hV d F hF
  let _ := hloc.pullbackChartedSpace (H := ℂ)
  have := hloc.isManifold_pullbackChartedSpace 𝓘(ℂ) ω
  have : RiemannSurface Y := { toIsManifold := ‹_›, toT2Space := hT2 }
  have hqd := hloc.isLocalDiffeomorph_pullbackChartedSpace 𝓘(ℂ) ω
  obtain ⟨z₀, hz₀⟩ : ((range p)ᶜ).Nonempty :=
    nonempty_compl.2 fun h => absurd (h ▸ finite_range p) infinite_univ
  have hd0 : 0 < d := by
    obtain ⟨a, -⟩ := hr.exists
    exact (hf a).pos
  have : Nonempty Y := ⟨((encard_ne_zero (s := q ⁻¹' {z₀})).1
    (by rw [hd z₀ hz₀]; exact_mod_cast hd0.ne')).some⟩
  -- disjoint discs round the ends
  obtain ⟨ρ, hρ, hρp⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ i j : ι, i ≠ j → ρ + ρ ≤ dist (p i) (p j) := by
    have h1 : Tendsto (fun ρ : ℝ => ρ + ρ) (𝓝[>] 0) (𝓝 (0 + 0)) :=
      (tendsto_id.add tendsto_id).mono_left nhdsWithin_le_nhds
    rw [add_zero] at h1
    have h2 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ i j : ι, i ≠ j → ρ + ρ ≤ dist (p i) (p j) := by
      simp only [eventually_all]
      exact fun i j hij => h1.eventually_le_const (dist_pos.2 (Subtype.val_injective.ne hij))
    obtain ⟨ρ, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨ρ, h4, h3⟩
  obtain ⟨R, hR, hRp⟩ : ∃ R : ℝ, 0 < R ∧ ∀ i, ‖p i‖ + ρ ≤ R := by
    obtain ⟨R, hR⟩ := (finite_range fun i => ‖p i‖ + ρ).bddAbove
    exact ⟨max R 1, lt_max_of_lt_right one_pos, fun i => le_max_of_le_left (hR ⟨i, rfl⟩)⟩
  obtain ⟨X, tX, cX, rX, hX, j, m, o, k, z, hj, hjd, hk, hz, hzd, hz0, hzcov, hzq, hzend, hsum⟩ :=
    exists_compactCover hqd p hrange hcov hd (ρ := fun _ => ρ) (fun _ => hρ)
      (fun i i' hii' => ball_disjoint_ball (hρp i i' hii')) hR hRp
  let φ : X → ℂ := extend j q fun _ => 0
  let ψ (a : α) : X → D a := extend j (fun y => (e a y : D a)) fun _ => Classical.arbitrary _
  have hφj (y) : φ (j y) = q y := hj.injective.extend_apply _ _ y
  have hψj (a y) : ψ a (j y) = e a y := hj.injective.extend_apply _ _ y
  let Q : Finset X := Finset.univ.image fun b => (z b).symm 0
  have hQ (b) : (z b).symm 0 ∈ Q := Finset.mem_image_of_mem _ (Finset.mem_univ b)
  have hQj (y) : j y ∉ Q := fun h => by
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h
    exact hz0 b ⟨y, hb.symm⟩
  have hnot (x) (hx : x ∉ Q) : ∃ y, j y = x := by
    refine (eq_univ_iff_forall.1 hzcov x).resolve_right ?_
    rintro ⟨b, rfl⟩
    exact hx (hQ b)
  have hφd (y) : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω φ (j y) := by
    have h1 : (hjd y).localInverse (j y) = y :=
      (hjd y).localInverse_left_inv (hjd y).localInverse_mem_target
    have hinv : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (hjd y).localInverse (j y) :=
      ⟨(hjd y).localInverse, (hjd y).localInverse_mem_source, fun _ _ => rfl⟩
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ hinv (h1.symm ▸ hqd y)) ?_
    filter_upwards [(hjd y).localInverse_eventuallyEq_right] with x hx
    have hx' : j ((hjd y).localInverse x) = x := hx
    conv_rhs => rw [← hx', hφj]
    rfl
  have hend (o : Option ι) : endPoint p o ∈ E := by
    cases o with
    | none => exact hE
    | some i => exact i.2
  have hcen (b) (y) (hy : y ∈ (z b).source) (hyb : y ≠ (z b).symm 0) :
      z b y ∈ ring 0 1 ∧ φ y = endValue p (fun _ => ρ) R (o b) (z b y ^ k b) := by
    have hu : ‖z b y‖ < 1 := mem_ball_zero_iff.1 ((hz b).2 ▸ (z b).map_source hy)
    have hu0 : z b y ≠ 0 := fun h => hyb (by rw [← h, (z b).left_inv hy])
    obtain ⟨y', hy', hqy⟩ := hzq b (z b y) ⟨norm_pos_iff.2 hu0, hu⟩
    rw [(z b).left_inv hy] at hy'
    rw [← hqy, ← hφj, hy']
    exact ⟨⟨norm_pos_iff.2 hu0, hu⟩, rfl⟩
  have h0 (b) : (0 : ℂ) ∈ (z b).target := (hz b).2 ▸ mem_ball_self one_pos
  refine ⟨X, tX, cX, rX, hX, Q, φ, ψ, fun x hx => ?_, fun x hx => ?_, fun v hv => ?_,
    fun K hK => ?_⟩
  · obtain ⟨y, rfl⟩ := hnot x hx
    exact ⟨hφd y, hφj y ▸ fun h => hrange (mem_range_self y) ((hp _).2 h)⟩
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨_, hend (o b), ?_⟩
    have hs := (z b).map_target (h0 b)
    have h1 : ContinuousAt (fun y => z b y ^ k b) ((z b).symm 0) := ((z b).continuousAt hs).pow _
    have h2 : ∀ᶠ y in 𝓝[≠] (z b).symm 0, y ∈ (z b).source ∧ y ≠ (z b).symm 0 :=
      (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
        ((z b).open_source.eventually_mem hs))).mono fun y hy => ⟨hy.2, hy.1⟩
    refine ((tendsto_endValue p (ρ := fun _ => ρ) hR (o b)).comp (tendsto_nhdsWithin_iff.2
      ⟨by simpa [ContinuousAt, (z b).right_inv (h0 b), (hk b).ne'] using
        h1.mono_left nhdsWithin_le_nhds, h2.mono fun y hy => ?_⟩)).congr' (h2.mono fun y hy => ?_)
    · exact pow_ne_zero _ (norm_pos_iff.1 (hcen b y hy.1 hy.2).1.1)
    · exact congrArg OnePoint.some (hcen b y hy.1 hy.2).2.symm
  · obtain ⟨o', rfl⟩ : ∃ o', endPoint p o' = v := by
      induction v using OnePoint.rec with
      | infty => exact ⟨none, rfl⟩
      | coe v => exact ⟨some ⟨v, hv⟩, rfl⟩
    refine ⟨(Finset.univ.filter (o · = o')).image fun b => (z b).symm 0,
      Finset.image_subset_image (Finset.filter_subset _ _), ?_, fun W hW => ?_⟩
    · refine Finset.card_image_le.trans ?_
      rw [← hsum o', Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun b _ => hk b
    obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ b, o b = o' → ∀ u, ‖u‖ < t →
        (z b).symm u ∈ W ((z b).symm 0) := by
      have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ b, o b = o' → ∀ u, ‖u‖ < t →
          (z b).symm u ∈ W ((z b).symm 0) := by
        simp only [eventually_all]
        intro b hb
        obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 (((z b).continuousAt_symm (h0 b)
          ).preimage_mem_nhds (hW _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩))))
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε)] with t ht u hu
        exact h2 (mem_ball_zero_iff.2 (hu.trans ht))
      obtain ⟨t, ⟨h2, h3⟩, h4⟩ := ((h1.and (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))).and
        self_mem_nhdsWithin).exists
      exact ⟨t, h4, h3, h2⟩
    obtain ⟨U, hU, h1⟩ := exists_endValue_eq p (fun _ => hρ) hR o' (pow_pos ht0 d)
    refine ⟨U, hU, fun y hy hyU => ?_⟩
    obtain ⟨y, rfl⟩ := hnot y hy
    obtain ⟨w, hw0, hw, hwy⟩ := h1 _ hyU (hφj y ▸ hrange (mem_range_self y))
    obtain ⟨g, hg, hgS, -, -⟩ := exists_equiv_endSet p (fun _ => hρ) hR o'
    obtain ⟨v, hv, hvw⟩ := hgS.ge (show w ∈ ring 0 1 from
      ⟨hw0, hw.trans_le (pow_le_one₀ ht0.le ht1.le)⟩)
    obtain ⟨b, rfl, hb⟩ := hzend o' y (by
      rw [← hφj, ← hwy, ← hg, ← hvw, g.symm_apply_apply]
      exact hv)
    have hyb : j y ≠ (z b).symm 0 := fun h => hz0 b ⟨y, h⟩
    have h2 := hcen b _ hb hyb
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ b, rfl⟩), ?_⟩
    have h3 := ht b rfl (z b (j y)) ?_
    · rwa [(z b).left_inv hb] at h3
    rw [← hwy, ← hg] at h2
    have h4 := congrArg norm (g.symm.injective h2.2)
    rw [norm_pow] at h4
    refine lt_of_pow_lt_pow_left₀ (k b) ht0.le ((h4 ▸ hw).trans_le ?_)
    refine pow_le_pow_of_le_one ht0.le ht1.le ?_
    rw [← hsum (o b)]
    exact Finset.single_le_sum (f := k) (fun c _ => Nat.zero_le _)
      (Finset.mem_filter.2 ⟨Finset.mem_univ b, rfl⟩)
  · have hKV : K ⊆ (range p)ᶜ := fun v hv h => hK.2 v hv ((hp v).1 h)
    obtain ⟨δ, hδ, hδV⟩ := hK.1.exists_cthickening_subset_open hV hKV
    obtain ⟨U, -, hU, -, hlim⟩ := hlim _ hδV hK.1.cthickening
    have hKδ : K ⊆ thickening δ K := self_subset_thickening hδ K
    have hδU := (thickening_subset_cthickening δ K).trans hU
    have hδo : IsOpen (q ⁻¹' thickening δ K) := isOpen_thickening.preimage hloc.continuous
    refine ⟨j '' (q ⁻¹' thickening δ K), hj.isOpenMap _ hδo, fun y hy => ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := hnot y hy.1
      exact mem_image_of_mem j (hKδ (hφj y ▸ hy.2))
    filter_upwards [hlim, hr, hZ _ ⟨hK.1.cthickening, fun v hv h => hδV hv ((hp v).2 h)⟩]
      with a ⟨hec, hei, hesurj, hecomm, heopen⟩ hra hZa
    have hrC : (r a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hra.ne'
    have hFq (x : O a) (v : ℂ) : F a x = v ↔ f a x = c a + r a * v := by
      rw [div_eq_iff hrC, sub_eq_iff_eq_add', mul_comm]
    refine ⟨?_, ?_, fun x hx v hv hxv => ?_⟩
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h
      rw [hψj, hψj] at h
      rw [hei (hδU hy) (hδU hy') (Subtype.ext h)]
    · rintro _ ⟨y, hy, rfl⟩
      have h1 (y) (hy : q y ∈ thickening δ K) : f a (ψ a (j y)) = c a + r a * φ (j y) := by
        rw [hψj, hφj, ← hFq]
        exact hecomm y (hδU hy)
      refine ⟨?_, by rw [hψj]; exact (e a y).2, h1 y hy⟩
      have h2 : ContinuousAt (ψ a) (j y) := by
        rw [← hj.continuousAt_iff]
        refine ContinuousAt.congr ?_ (Eventually.of_forall fun y' => (hψj a y').symm)
        exact continuous_subtype_val.continuousAt.comp (hec.continuousAt
          (mem_of_superset (hδo.mem_nhds hy) (preimage_mono hδU)))
      have h3 := (hf a).isLocalDiffeomorphAt (ψ a (j y)) (by rw [hψj]; exact (e a y).2) (by
        rw [h1 y hy, hφj]
        exact hZa _ (thickening_subset_cthickening δ K hy))
      have h4 : ψ a =ᶠ[𝓝 (j y)] fun x => h3.localInverse (c a + r a * φ x) := by
        filter_upwards [h2.eventually h3.localInverse_eventuallyEq_left,
          (hj.isOpenMap _ hδo).mem_nhds (mem_image_of_mem j hy)] with x hx hx'
        obtain ⟨y', hy', rfl⟩ := hx'
        rw [← h1 y' hy']
        exact hx.symm
      refine MDifferentiableAt.congr_of_eventuallyEq ?_ h4
      have h5 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h3.localInverse (c a + r a * φ (j y)) := by
        rw [← h1 y hy]
        exact h3.localInverse_mdifferentiableAt (by simp)
      refine MDifferentiableAt.comp (j y) h5 ?_
      exact mdifferentiableAt_const.add (mdifferentiableAt_const.mul
        ((hφd y).mdifferentiableAt (by simp)))
    · obtain ⟨y, hy, hyx⟩ := hesurj.ge (show (⟨x, hx⟩ : O a) ∈ F a ⁻¹' U by
        rw [mem_preimage, (hFq ⟨x, hx⟩ v).2 hxv]
        exact hδU (hKδ hv))
      refine ⟨j y, hQj y, ?_, ?_⟩
      · rw [hφj, ← hecomm y hy, hyx, (hFq ⟨x, hx⟩ v).2 hxv]
      · rw [hψj, hyx]

end BareCurves
